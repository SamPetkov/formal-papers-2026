module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Resolution of the Herzog-Schonheim Conjecture (Erdos Problem #274) for
All Finite Almost Simple Groups",
Hexagon 2612.01969v1 (2026), https://hexagonmath.org/2612.01969v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/herzog-schonheim-almost-simple-lean/tree/7719ab671bae327a550715d7b77bfc9793b1ef05
-/

public import Papers.herzog_schonheim_almost_simple.ExactCertificatesPart1

/-!
# Exact Rational Index-Sum Certificates for Almost Simple Socles (Part 2)
-/

namespace Papers.herzog_schonheim_almost_simple

@[expose] public section

open scoped BigOperators Pointwise
open CosetFiberHS QuotientHS

namespace ExactCertificates

theorem sum_divisors_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b) :
    ∑ d ∈ N.divisors, f d =
      ∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p + 1), f (p ^ k) := by
  induction hn : N.primeFactors.card generalizing N with
  | zero =>
    have hN1 : N = 1 := by
      by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hN⟩
      have hpos : 0 < N.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hN1
    simp [hf1]
  | succ m ih =>
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < N.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    let e : ℕ := N.factorization p
    have he_pos : 0 < e := hp.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp_mem)
    let A : ℕ := p ^ e
    have hA_dvd : A ∣ N := Nat.ordProj_dvd N p
    let B : ℕ := N / A
    have hAB : A * B = N := Nat.mul_div_cancel' hA_dvd
    have hB_ne : B ≠ 0 := by intro hB0; rw [hB0, mul_zero] at hAB; exact hN hAB.symm
    have hp_not_dvd_B : ¬ p ∣ B := by
      intro hpd
      have hdvd1 : p ^ (e + 1) ∣ N := by
        rcases hpd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc N = A * B := hAB.symm
          _ = p ^ e * (p * c) := by rw [hc]
          _ = p ^ (e + 1) * c := by rw [pow_succ]; ring
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hN).mp hdvd1
      omega
    have hcop : A.Coprime B := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_B).pow_left e
    have hB_pf : B.primeFactors = N.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase]
      constructor
      · rintro ⟨hq, hqB, _⟩
        refine ⟨fun hqp => hp_not_dvd_B (hqp ▸ hqB), hq, dvd_trans hqB ⟨A, by rw [mul_comm, hAB]⟩,
          hN⟩
      · rintro ⟨hqp, hq, hqN, _⟩
        refine ⟨hq, ?_, hB_ne⟩
        rw [← hAB] at hqN
        rcases hq.dvd_mul.mp hqN with hqA | hqB
        · exfalso; exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqA))
        · exact hqB
    have hB_card : B.primeFactors.card = m := by
      rw [hB_pf, Finset.card_erase_of_mem hp_mem, hn]; omega
    have hB_fac : ∀ q ∈ B.primeFactors, B.factorization q = N.factorization q := by
      intro q hq
      have hqp : q ≠ p := (Finset.mem_erase.mp (hB_pf ▸ hq)).1
      rw [← hAB, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hB_ne, add_apply]
      have hAq : A.factorization q = 0 := by
        change (p ^ e).factorization q = 0
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hp.factorization,
            Finsupp.single_eq_of_ne hqp, mul_zero]
      rw [hAq, zero_add]
    -- Bijection A.divisors ×ˢ B.divisors ≃ (A * B).divisors
    have hsum_mul : ∑ d ∈ N.divisors, f d = (∑ a ∈ A.divisors, f a) * (∑ b ∈ B.divisors, f b) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_).symm
      · rintro ⟨a, b⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rw [Nat.mem_divisors] at ha hb ⊢
        exact ⟨hAB ▸ mul_dvd_mul ha.1 hb.1, hN⟩
      · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        dsimp only at heq
        rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
        rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
        have hda1 : a₁ ∣ A := (Nat.mem_divisors.mp ha1).1
        have hdb1 : b₁ ∣ B := (Nat.mem_divisors.mp hb1).1
        have hda2 : a₂ ∣ A := (Nat.mem_divisors.mp ha2).1
        have hdb2 : b₂ ∣ B := (Nat.mem_divisors.mp hb2).1
        have hcop12 : a₁.Coprime b₂ := hcop.coprime_dvd_left hda1 |>.coprime_dvd_right hdb2
        have hcop21 : a₂.Coprime b₁ := hcop.coprime_dvd_left hda2 |>.coprime_dvd_right hdb1
        have ha1_dvd_a2 : a₁ ∣ a₂ := hcop12.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩
        have ha2_dvd_a1 : a₂ ∣ a₁ := hcop21.dvd_of_dvd_mul_right ⟨b₂, heq⟩
        have ha_eq : a₁ = a₂ := Nat.dvd_antisymm ha1_dvd_a2 ha2_dvd_a1
        have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos hda1 (pow_pos hp.pos e)
        have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ heq)
        exact Prod.ext ha_eq hb_eq
      · intro d hd
        rw [Nat.mem_divisors, ← hAB] at hd
        obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd.1
        refine ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, pow_ne_zero e hp.ne_zero⟩,
          Nat.mem_divisors.mpr ⟨hb, hB_ne⟩⟩, rfl⟩
      · rintro ⟨a, b⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact (hfmul a b (hcop.coprime_dvd_left (Nat.mem_divisors.mp ha).1 |>.coprime_dvd_right
          (Nat.mem_divisors.mp hb).1)).symm
    have hsum_A : ∑ a ∈ A.divisors, f a = ∑ k ∈ Finset.range (e + 1), f (p ^ k) := by
      change ∑ a ∈ (p ^ e).divisors, f a = _
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      rfl
    rw [hsum_mul, hsum_A, ih hB_ne hB_card]
    have hprod_eq :
        ∏ q ∈ B.primeFactors, ∑ k ∈ Finset.range (B.factorization q + 1), f (q ^ k) =
        ∏ q ∈ N.primeFactors.erase p, ∑ k ∈ Finset.range (N.factorization q + 1), f (q ^ k) := by
      rw [← hB_pf]
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [hB_fac q hq]
    rw [hprod_eq]
    exact Finset.mul_prod_erase N.primeFactors
      (fun q => ∑ k ∈ Finset.range (N.factorization q + 1), f (q ^ k)) hp_mem

/-- Exact finite-exponent Rankin divisor-tail bound for arbitrary `0 < α < 1`. -/
theorem rankin_divisor_tail_finite {N P : ℕ} (hN : N ≠ 0) (hP : 1 ≤ P)
    {α : ℝ} (hα0 : 0 < α) :
    (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      (P : ℝ) ^ (-α) *
        ∏ p ∈ N.primeFactors,
          ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hstep1 :
      (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      (P : ℝ) ^ (-α) * ∑ d ∈ N.divisors, (d : ℝ) ^ (-(1 - α)) := by
    rw [Finset.mul_sum]
    calc
      ∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ N.divisors.filter (P ≤ ·), (P : ℝ) ^ (-α) * (d : ℝ) ^ (-(1 - α)) := by
            apply Finset.sum_le_sum
            intro d hd
            have hdP : P ≤ d := (Finset.mem_filter.mp hd).2
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hle_d : (P : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdP
            have hsplit : (1 : ℝ) / (d : ℝ) = (d : ℝ) ^ (-α) * (d : ℝ) ^ (-(1 - α)) := by
              rw [← Real.rpow_add hd_pos]
              have hexp : -α + -(1 - α) = (-1 : ℝ) := by ring
              rw [hexp, Real.rpow_neg_one, one_div]
            rw [hsplit]
            have hpow_le : (d : ℝ) ^ (-α) ≤ (P : ℝ) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos hP_pos hle_d (by linarith)
            exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (le_of_lt hd_pos) _)
      _ ≤ ∑ d ∈ N.divisors, (P : ℝ) ^ (-α) * (d : ℝ) ^ (-(1 - α)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro d _ _
            exact mul_nonneg (Real.rpow_nonneg (le_of_lt hP_pos) _)
              (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hmul : ∑ d ∈ N.divisors, (d : ℝ) ^ (-(1 - α)) =
      ∏ p ∈ N.primeFactors,
        ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k := by
    have h := sum_divisors_eq_prod_primeFactors hN (fun d => (d : ℝ) ^ (-(1 - α)))
      (by simp) (fun a b _ => by rw [Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)])
    rw [h]
    refine Finset.prod_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  rw [← hmul]
  exact hstep1

/-- **General Rankin Divisor-Tail Bound (Infinite Geometric Product):**
For any `N ≥ 1`, `P ≥ 1`, and `0 < α < 1`,
`∑_{d | N, d ≥ P} 1/d ≤ P^(-α) · ∏_{p | N} (1 - p^(-(1 - α)))⁻¹`. -/
theorem rankin_divisor_tail_bound {N P : ℕ} (hN : N ≠ 0) (hP : 1 ≤ P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      (P : ℝ) ^ (-α) *
        ∏ p ∈ N.primeFactors, (1 - (p : ℝ) ^ (-(1 - α)))⁻¹ := by
  refine le_trans (rankin_divisor_tail_finite hN hP hα0) ?_
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg P) _
  refine mul_le_mul_of_nonneg_left ?_ hP_nn
  have hterm : ∀ p ∈ N.primeFactors,
      (∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤
        (1 - (p : ℝ) ^ (-(1 - α)))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set x : ℝ := (p : ℝ) ^ (-(1 - α))
    have hx_nn : 0 ≤ x := Real.rpow_nonneg (le_of_lt hp_pos) _
    have hx_lt1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have h1mx : 0 < 1 - x := by linarith
    have hgeom : (∑ k ∈ Finset.range (N.factorization p + 1), x ^ k) * (1 - x) =
        1 - x ^ (N.factorization p + 1) := by
      have h1 := geom_sum_mul_neg x (N.factorization p + 1)
      linarith
    have hle1 : (∑ k ∈ Finset.range (N.factorization p + 1), x ^ k) * (1 - x) ≤ 1 := by
      rw [hgeom]; linarith [pow_nonneg hx_nn (N.factorization p + 1)]
    rw [← one_div, le_div_iff₀ h1mx]
    exact hle1
  have hprod_le : ∀ s : Finset ℕ, s ⊆ N.primeFactors →
      (∏ p ∈ s, ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤
        ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 - α)))⁻¹ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hp_mem : p ∈ N.primeFactors := hs (Finset.mem_insert_self p s)
      have hs_sub : s ⊆ N.primeFactors := fun q hq => hs (Finset.mem_insert_of_mem hq)
      have hf_nn : 0 ≤ ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.sum_nonneg fun k _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) k
      have hfs_nn : 0 ≤ ∏ q ∈ s,
          ∑ k ∈ Finset.range (N.factorization q + 1), ((q : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.prod_nonneg fun q _ =>
          Finset.sum_nonneg fun k _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) k
      exact mul_le_mul (hterm p hp_mem) (ih hs_sub) hfs_nn (le_trans hf_nn (hterm p hp_mem))
  exact hprod_le N.primeFactors (Finset.Subset.refl _)

/-- Hybrid rational factor bound for a prime power `p ^ e` with rational upper bound `qp ≥
    p^(-(1-α))`. -/
def hybridFactor (e : ℕ) (qp : ℚ) : ℚ :=
  match e with
  | 0 => 1
  | 1 => 1 + qp
  | 2 => 1 + qp + qp ^ 2
  | 3 => 1 + qp + qp ^ 2 + qp ^ 3
  | _ => (1 - qp)⁻¹

/-- **Pure-Rational Hybrid Rankin Certifier:**
Verifies `∑_{d | N, d ≥ P} 1/d ≤ R * ∏ hybridFactor e qp` using ONLY rational/integer checks. -/
theorem rankin_hybrid_rat_cert {a b N P : ℕ} {R : ℚ} {facs : List (ℕ × ℕ × ℚ)}
    (ha : 0 < a) (hab : a < b) (hP : 1 ≤ P)
    (hR0 : 0 ≤ R) (hRP : (1 : ℚ) ≤ R ^ b * (P : ℚ) ^ a)
    (hnodup : (facs.map Prod.fst).Nodup)
    (hfacs : ∀ x ∈ facs, x.1.Prime ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 < 1 ∧
      (1 : ℚ) ≤ x.2.2 ^ b * (x.1 : ℚ) ^ (b - a))
    (hN_eq : N = (facs.map (fun x => x.1 ^ x.2.1)).prod) :
    (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤
      ((R * (facs.map (fun x => hybridFactor x.2.1 x.2.2)).prod : ℚ) : ℝ) := by
  have hb_pos : 0 < b := by omega
  have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hN_pos : 0 < N := by
    rw [hN_eq]
    refine List.prod_pos fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact pow_pos (hfacs x hx).1.pos _
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  let α : ℝ := (a : ℝ) / (b : ℝ)
  have hα0 : 0 < α := div_pos (by exact_mod_cast ha) hb_real
  -- Helper: q ≥ m^(-c/b) from 1 ≤ q^b * m^c
  have hpow_bound : ∀ (m c : ℕ) (q : ℚ), 1 ≤ m → 0 ≤ q →
      (1 : ℚ) ≤ q ^ b * (m : ℚ) ^ c → (m : ℝ) ^ (-((c : ℝ) / (b : ℝ))) ≤ (q : ℝ) := by
    intro m c q hm hq0 hqm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlhs_nn : 0 ≤ (m : ℝ) ^ (-((c : ℝ) / (b : ℝ))) := Real.rpow_nonneg (le_of_lt hm_pos) _
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hqm_r : (1 : ℝ) ≤ (q : ℝ) ^ b * (m : ℝ) ^ c := by exact_mod_cast hqm
    have hpow_le : ((m : ℝ) ^ (-((c : ℝ) / (b : ℝ)))) ^ b ≤ (q : ℝ) ^ b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]
      have hexp : -((c : ℝ) / (b : ℝ)) * (b : ℝ) = -(c : ℝ) := by field_simp [ne_of_gt hb_real]
      rw [hexp, Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast]
      have hmc_pos : (0 : ℝ) < (m : ℝ) ^ c := pow_pos hm_pos c
      rw [inv_le_iff_one_le_mul₀ hmc_pos]
      exact hqm_r
    exact le_of_pow_le_pow_left₀ (ne_of_gt hb_pos) hq_nn hpow_le
  have hP_le : (P : ℝ) ^ (-α) ≤ (R : ℝ) := hpow_bound P a R hP hR0 hRP
  -- Identify N.primeFactors and N.factorization via induction on facs
  have hprod_equiv : ∀ (L : List (ℕ × ℕ × ℚ)),
      (L.map Prod.fst).Nodup →
      (∀ x ∈ L, x.1.Prime ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 < 1 ∧
        (1 : ℚ) ≤ x.2.2 ^ b * (x.1 : ℚ) ^ (b - a)) →
      let M : ℕ := (L.map (fun x => x.1 ^ x.2.1)).prod
      (∏ p ∈ M.primeFactors,
          ∑ k ∈ Finset.range (M.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤
        (((L.map (fun x => hybridFactor x.2.1 x.2.2)).prod : ℚ) : ℝ) := by
    intro L
    induction L with
    | nil =>
      intro _ _; simp
    | cons hd tl ih =>
      intro hnd hL
      rcases hd with ⟨p, e, qp⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hp_spec := hL (p, e, qp) List.mem_cons_self
      have htl_spec : ∀ x ∈ tl, x.1.Prime ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 < 1 ∧
          (1 : ℚ) ≤ x.2.2 ^ b * (x.1 : ℚ) ^ (b - a) :=
        fun x hx => hL x (List.mem_cons_of_mem _ hx)
      have hp_prime : p.Prime := hp_spec.1
      have he_pos : 0 < e := hp_spec.2.1
      let M_tl : ℕ := (tl.map (fun x => x.1 ^ x.2.1)).prod
      have hMtl_pos : 0 < M_tl := List.prod_pos fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact pow_pos (htl_spec x hx).1.pos _
      have hMtl_ne : M_tl ≠ 0 := ne_of_gt hMtl_pos
      have hp_not_dvd : ¬ p ∣ M_tl := by
        intro hdvd
        have hlist : ∀ (l : List ℕ), p ∣ l.prod → ∃ y ∈ l, p ∣ y := by
          intro l
          induction l with
          | nil => intro h; exact absurd (Nat.eq_one_of_dvd_one h) hp_prime.ne_one
          | cons a l ihl =>
            intro h; rw [List.prod_cons] at h
            rcases hp_prime.dvd_mul.mp h with ha | hl
            · exact ⟨a, List.mem_cons_self, ha⟩
            · rcases ihl hl with ⟨y, hy, hpy⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
        rcases hlist _ hdvd with ⟨y, hy, hpy⟩
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hpx : p = x.1 := (Nat.prime_dvd_prime_iff_eq hp_prime (htl_spec x hx).1).mp
          (hp_prime.dvd_of_dvd_pow hpy)
        exact hnd.1 ⟨x, hx, hpx.symm⟩
      have hM_eq : (((p, e, qp) :: tl).map (fun x => x.1 ^ x.2.1)).prod = p ^ e * M_tl := rfl
      have hpf : (p ^ e * M_tl).primeFactors = insert p M_tl.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero e hp_prime.ne_zero) hMtl_ne,
            Nat.primeFactors_pow p (ne_of_gt he_pos), hp_prime.primeFactors]
        simp
      have hp_not_mem : p ∉ M_tl.primeFactors := fun hmem =>
        hp_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
      have hfac_p : (p ^ e * M_tl).factorization p = e := by
        rw [Nat.factorization_mul (pow_ne_zero e hp_prime.ne_zero) hMtl_ne]
        simp [Nat.factorization_pow, hp_prime.factorization,
          Nat.factorization_eq_zero_of_not_dvd hp_not_dvd]
      have hfac_other : ∀ q ∈ M_tl.primeFactors, (p ^ e * M_tl).factorization q =
        M_tl.factorization q := by
        intro q hq
        have hqp : q ≠ p := fun heq => hp_not_mem (heq ▸ hq)
        rw [Nat.factorization_mul (pow_ne_zero e hp_prime.ne_zero) hMtl_ne, add_apply]
        have hpeq : (p ^ e).factorization q = 0 := by
          rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hp_prime.factorization,
              Finsupp.single_eq_of_ne hqp, mul_zero]
        omega
      -- Head factor inequality: ∑_{k=0}^e (p^(-(1-α)))^k ≤ hybridFactor e qp
      have h1mα : -(1 - α) = -(((b - a : ℕ) : ℝ) / (b : ℝ)) := by
        have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
          exact_mod_cast Nat.cast_sub (le_of_lt hab)
        dsimp only [α]; rw [hba]; field_simp [ne_of_gt hb_real]
      have hqp_le : (p : ℝ) ^ (-(1 - α)) ≤ (qp : ℝ) := by
        rw [h1mα]
        exact hpow_bound p (b - a) qp hp_prime.one_le hp_spec.2.2.1 hp_spec.2.2.2.2
      have hhead_le :
          (∑ k ∈ Finset.range (e + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤ (hybridFactor e qp : ℝ) := by
        have hsum_le :
            (∑ k ∈ Finset.range (e + 1), ((p : ℝ) ^ (-(1 - α))) ^ k) ≤
            (∑ k ∈ Finset.range (e + 1), (qp : ℝ) ^ k) := by
          apply Finset.sum_le_sum; intro k _
          exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg p) _) hqp_le k
        refine le_trans hsum_le ?_
        match e with
        | 0 => simp [hybridFactor]
        | 1 => simp [hybridFactor, Finset.sum_range_succ]
        | 2 => simp [hybridFactor, Finset.sum_range_succ]
        | 3 => simp [hybridFactor, Finset.sum_range_succ]
        | e' + 4 =>
          have hqp_nn : (0 : ℝ) ≤ (qp : ℝ) := by exact_mod_cast hp_spec.2.2.1
          have hqp_lt1 : (qp : ℝ) < 1 := by exact_mod_cast hp_spec.2.2.2.1
          have h1m : 0 < 1 - (qp : ℝ) := by linarith
          have hgeom : (∑ k ∈ Finset.range (e' + 4 + 1), (qp : ℝ) ^ k) * (1 - (qp : ℝ)) =
              1 - (qp : ℝ) ^ (e' + 4 + 1) := by
            have h1 := geom_sum_mul_neg (qp : ℝ) (e' + 4 + 1); linarith
          have hle1 : (∑ k ∈ Finset.range (e' + 4 + 1), (qp : ℝ) ^ k) * (1 - (qp : ℝ)) ≤ 1 := by
            rw [hgeom]; linarith [pow_nonneg hqp_nn (e' + 4 + 1)]
          change (∑ k ∈ Finset.range (e' + 4 + 1), (qp : ℝ) ^ k) ≤ (((1 - qp)⁻¹ : ℚ) : ℝ)
          rw [Rat.cast_inv, Rat.cast_sub, Rat.cast_one, ← one_div, le_div_iff₀ h1m]
          exact hle1
      have hhead_nn : 0 ≤ ∑ k ∈ Finset.range (e + 1), ((p : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.sum_nonneg fun k _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) k
      have htl_nn : 0 ≤ ∏ q ∈ M_tl.primeFactors,
          ∑ k ∈ Finset.range (M_tl.factorization q + 1), ((q : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.prod_nonneg fun q _ => Finset.sum_nonneg fun k _ =>
          pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) k
      have hhyb_nn : (0 : ℝ) ≤ (hybridFactor e qp : ℝ) := le_trans hhead_nn hhead_le
      dsimp only
      rw [hM_eq, hpf, Finset.prod_insert hp_not_mem, hfac_p]
      have hcongr :
          ∏ q ∈ M_tl.primeFactors,
            ∑ k ∈ Finset.range ((p ^ e * M_tl).factorization q + 1), ((q : ℝ) ^ (-(1 - α))) ^ k =
          ∏ q ∈ M_tl.primeFactors,
            ∑ k ∈ Finset.range (M_tl.factorization q + 1), ((q : ℝ) ^ (-(1 - α))) ^ k :=
        Finset.prod_congr rfl fun q hq => by rw [hfac_other q hq]
      rw [hcongr]
      simp only [List.map_cons, List.prod_cons, Rat.cast_mul]
      exact mul_le_mul hhead_le (ih hnd.2 htl_spec) htl_nn hhyb_nn
  have hprod_le := hprod_equiv facs hnodup hfacs
  dsimp only at hprod_le
  rw [← hN_eq] at hprod_le
  have h1 := rankin_divisor_tail_finite hN_ne hP hα0
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
  have hprod_nn : 0 ≤ ∏ p ∈ N.primeFactors,
      ∑ k ∈ Finset.range (N.factorization p + 1), ((p : ℝ) ^ (-(1 - α))) ^ k :=
    Finset.prod_nonneg fun p _ => Finset.sum_nonneg fun k _ =>
      pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) k
  rw [Rat.cast_mul]
  exact le_trans h1 (mul_le_mul hP_le hprod_le hprod_nn hR_nn)

-- ==============================================================================
-- SECTION 3: EXACT DIVISOR-LIST CERTIFICATES (PSL(3,4), SPORADICS, ALL 32 PSL(2,q))
-- ==============================================================================

/-- Exact `phiSum M r` ratio bounds for `M ∈ {2, 3, 4, 5, 6, 8, 12}`. -/
def phiMaxRatio (M : ℕ) : ℕ × ℕ :=
  match M with
  | 2 => (3, 2)
  | 3 => (4, 3)
  | 4 => (7, 4)
  | 5 => (6, 5)
  | 6 => (2, 1)
  | 8 => (15, 8)
  | 12 => (8, 3)
  | _ => (M, 1)

private theorem phiSum_ratio_of_nat (M pn pd : ℕ)
    (h : ∀ r ∈ Finset.Icc 1 M, (∑ t ∈ M.divisors.filter (· ≤ r), t) * pd ≤ pn * r) :
    ∀ r ∈ Finset.Icc 1 M, phiSum M r * (pd : ℚ) ≤ (pn : ℚ) * (r : ℚ) := by
  intro r hr
  unfold phiSum
  rw [← Nat.cast_sum]
  exact_mod_cast h r hr

theorem phiSum_ratio_bound_2 : ∀ r ∈ Finset.Icc 1 2, phiSum 2 r * 2 ≤ 3 * (r : ℚ) :=
  phiSum_ratio_of_nat 2 3 2 (by decide)

theorem phiSum_ratio_bound_3 : ∀ r ∈ Finset.Icc 1 3, phiSum 3 r * 3 ≤ 4 * (r : ℚ) :=
  phiSum_ratio_of_nat 3 4 3 (by decide)

theorem phiSum_ratio_bound_4 : ∀ r ∈ Finset.Icc 1 4, phiSum 4 r * 4 ≤ 7 * (r : ℚ) :=
  phiSum_ratio_of_nat 4 7 4 (by decide)

theorem phiSum_ratio_bound_5 : ∀ r ∈ Finset.Icc 1 5, phiSum 5 r * 5 ≤ 6 * (r : ℚ) :=
  phiSum_ratio_of_nat 5 6 5 (by decide)

theorem phiSum_ratio_bound_6 : ∀ r ∈ Finset.Icc 1 6, phiSum 6 r * 1 ≤ 2 * (r : ℚ) :=
  phiSum_ratio_of_nat 6 2 1 (by decide)

theorem phiSum_ratio_bound_8 : ∀ r ∈ Finset.Icc 1 8, phiSum 8 r * 8 ≤ 15 * (r : ℚ) :=
  phiSum_ratio_of_nat 8 15 8 (by decide)

theorem phiSum_ratio_bound_12 : ∀ r ∈ Finset.Icc 1 12, phiSum 12 r * 3 ≤ 8 * (r : ℚ) :=
  phiSum_ratio_of_nat 12 8 3 (by decide)

/-- Depth-`O(ω(N))` tail divisor sum `∑_{d | N, d ≥ P} N / d` without allocating divisor lists. -/
def sumTailFac (N P : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], d => if P ≤ d then N / d else 0
  | (p, e) :: rest, d =>
    (List.range (e + 1)).foldl (fun acc k => acc + sumTailFac N P rest (d * p ^ k)) 0

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]; omega

private theorem nat_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem nat_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (nat_sum_union_le (t a) (s.biUnion t) f) (Nat.add_le_add_left ih _)

theorem sum_divisors_filter_le_sumTailFac (N P : ℕ) (facs : List (ℕ × ℕ))
    (hprimes : ∀ x ∈ facs, x.1.Prime) :
    ∀ d₁ : ℕ,
      (∑ d ∈ ((facs.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod).divisors.filter (fun d => P ≤ d₁ * d),
        N / (d₁ * d)) ≤ sumTailFac N P facs d₁ := by
  induction facs with
  | nil =>
    intro d₁
    simp only [List.map_nil, List.prod_nil, Nat.divisors_one, sumTailFac]
    by_cases h : P ≤ d₁ <;> simp [h, Finset.filter_singleton]
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    intro d₁
    have hp : p.Prime := hprimes (p, e) List.mem_cons_self
    have htl : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    set M : ℕ := (tl.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod
    have hM_pos : 0 < M := List.prod_pos fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact pow_pos (htl x hx).pos _
    have hsub :
        (p ^ e * M).divisors.filter (fun d => P ≤ d₁ * d) ⊆
        (Finset.range (e + 1)).biUnion (fun k =>
          (M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m)).image (p ^ k * ·)) := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨a, m, ha, hm, rfl⟩ := Nat.dvd_mul.mp hd.1.1
      rcases (Nat.dvd_prime_pow hp).mp ha with ⟨k, hke, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hke),
        Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm, ne_of_gt hM_pos⟩,
          by simpa [mul_assoc] using hd.2⟩, rfl⟩⟩
    calc
      ∑ d ∈ (p ^ e * M).divisors.filter (fun d => P ≤ d₁ * d), N / (d₁ * d)
          ≤ ∑ d ∈ (Finset.range (e + 1)).biUnion (fun k =>
              (M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m)).image (p ^ k * ·)),
                N / (d₁ * d) :=
            Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ k ∈ Finset.range (e + 1),
            ∑ d ∈ (M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m)).image (p ^ k * ·),
              N / (d₁ * d) :=
            nat_sum_biUnion_le _ _ _
      _ ≤ ∑ k ∈ Finset.range (e + 1),
            ∑ m ∈ M.divisors.filter (fun m => P ≤ (d₁ * p ^ k) * m), N / ((d₁ * p ^ k) * m) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left
              (pow_pos hp.pos k) h)]
            refine Finset.sum_le_sum fun m _ => by rw [mul_assoc]
      _ ≤ ∑ k ∈ Finset.range (e + 1), sumTailFac N P tl (d₁ * p ^ k) :=
            Finset.sum_le_sum fun k _ => ih htl (d₁ * p ^ k)
      _ = sumTailFac N P ((p, e) :: tl) d₁ := by
            simp only [sumTailFac, foldl_add_eq_sum, zero_add]
            have hrange : ∀ n (g : ℕ → ℕ), ∑ k ∈ Finset.range n,
              g k = ((List.range n).map g).sum := by
              intro n g
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
                    List.map_singleton, List.sum_singleton, ihn]
            exact hrange (e + 1) _

/-- Master exact divisor-tail certificate theorem using depth-`O(ω(N))` `sumTailFac`. -/
theorem exact_div_tail_cert {N M P phiNum phiDen : ℕ}
    {facs : List (ℕ × ℕ)} {small : List ℕ}
    (hN : 0 < N) (hDen : 0 < phiDen)
    (hfac_eq : N = (facs.map (fun x => x.1 ^ x.2)).prod)
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (hsmall_dvd : ∀ d ∈ small, d ∣ N)
    (hphi : ∀ r ∈ Finset.Icc 1 M, phiSum M r * (phiDen : ℚ) ≤ (phiNum : ℚ) * (r : ℚ))
    (hcheck : ((small.map (N / ·)).sum + sumTailFac N P facs 1) * phiNum < N * phiDen) :
    ∀ r ∈ Finset.Icc 1 M,
      (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum M r < (r : ℚ) := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hDen_pos : (0 : ℚ) < (phiDen : ℚ) := by exact_mod_cast hDen
  have hdvd_union : ∀ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), d ∣ N := by
    intro d hd
    rcases Finset.mem_union.mp hd with hs | ht
    · exact hsmall_dvd d (List.mem_toFinset.mp hs)
    · exact (Nat.mem_divisors.mp (Finset.mem_filter.mp ht).1).1
  have hN_mul_eq :
      (N : ℚ) * (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) =
      ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdk : d ∣ N := hdvd_union d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hN
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
    have hmulq : ((N / d : ℕ) : ℚ) * (d : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdk
    rw [mul_one_div, div_eq_iff hd_ne]; exact hmulq.symm
  have hsum_nat_le :
      (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d) ≤
        (small.map (N / ·)).sum + sumTailFac N P facs 1 := by
    have h1 : (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d) ≤
        (∑ d ∈ small.toFinset, N / d) + (∑ d ∈ N.divisors.filter (P ≤ ·), N / d) :=
      nat_sum_union_le _ _ _
    have h2 : (∑ d ∈ small.toFinset, N / d) ≤ (small.map (N / ·)).sum := by
      have hsubm : small.toFinset.val ≤ (small : Multiset ℕ) := by
        simpa using (List.dedup_sublist small).subperm
      rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := (N / ·)) hsubm) with ⟨rest,
        hrest⟩
      have hLsum : ((small : Multiset ℕ).map (N / ·)).sum = (small.map (N / ·)).sum := by simp
      rw [Finset.sum_eq_multiset_sum, ← hLsum, hrest, Multiset.sum_add]
      exact Nat.le_add_right _ _
    have h3 : (∑ d ∈ N.divisors.filter (P ≤ ·), N / d) ≤ sumTailFac N P facs 1 := by
      have h := sum_divisors_filter_le_sumTailFac N P facs hprimes 1
      simpa [← hfac_eq] using h
    omega
  have hstrict :
      (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * (phiNum : ℚ) <
        (phiDen : ℚ) := by
    have h1 : (N : ℚ) * ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) *
        (phiNum : ℚ)) < (N : ℚ) * (phiDen : ℚ) := by
      rw [← mul_assoc, hN_mul_eq]
      have h2 : ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), N / d : ℕ) : ℚ) * (phiNum : ℚ) ≤
          (((small.map (N / ·)).sum + sumTailFac N P facs 1 : ℕ) : ℚ) * (phiNum : ℚ) := by
        exact_mod_cast Nat.mul_le_mul_right phiNum hsum_nat_le
      have h3 : (((small.map (N / ·)).sum + sumTailFac N P facs 1 : ℕ) : ℚ) * (phiNum : ℚ) <
          (N : ℚ) * (phiDen : ℚ) := by exact_mod_cast hcheck
      linarith
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hNpos)
  intro r hr
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hS_nn : (0 : ℚ) ≤ ∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hmul_den :
      ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum M r) *
        (phiDen : ℚ) < (r : ℚ) * (phiDen : ℚ) := by
    calc
      ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum M r) *
          (phiDen : ℚ)
          = (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) *
              (phiSum M r * (phiDen : ℚ)) := by ring
      _ ≤ (∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) *
            ((phiNum : ℚ) * (r : ℚ)) := mul_le_mul_of_nonneg_left (hphi r hr) hS_nn
      _ = ((∑ d ∈ small.toFinset ∪ N.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * (phiNum : ℚ)) *
            (r : ℚ) := by ring
      _ < (phiDen : ℚ) * (r : ℚ) := mul_lt_mul_of_pos_right hstrict hr_pos
      _ = (r : ℚ) * (phiDen : ℚ) := mul_comm _ _
  exact lt_of_mul_lt_mul_right hmul_den (le_of_lt hDen_pos)

/-- Exact `PSL(3, 4)` certificate (`|PSL(3, 4)| = 20160`, `|Out| = 12`, `Σ · Φ(12) ≤ 311/840 < 1`).
-/
theorem cert_PSL34 :
    ∀ r ∈ Finset.Icc 1 12,
      (∑ d ∈ ([21, 56, 105, 120, 126, 210, 252, 280, 315] : List ℕ).toFinset ∪
        (20160 : ℕ).divisors.filter (336 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 12 r < (r : ℚ) :=
  exact_div_tail_cert (N := 20160) (M := 12) (P := 336) (phiNum := 8) (phiDen := 3)
    (facs := [(2, 6), (3, 2), (5, 1), (7, 1)])
    (small := [21, 56, 105, 120, 126, 210, 252, 280, 315])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_12 (by decide)

/-- Exact `M₁₂` certificate (`|M₁₂| = 95040`, `|Out| = 2`, `Σ · 3/2 ≤ 22247/63360 < 1`). -/
theorem cert_M12 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ ([12, 66] : List ℕ).toFinset ∪ (95040 : ℕ).divisors.filter (132 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) :=
  exact_div_tail_cert (N := 95040) (M := 2) (P := 132) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 6), (3, 3), (5, 1), (11, 1)]) (small := [12, 66])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `M₂₂` certificate (`|M₂₂| = 443520`, `|Out| = 2`, `Σ · 3/2 ≤ 2899/14784 < 1`). -/
theorem cert_M22 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ ([22, 77, 176, 231, 330] : List ℕ).toFinset ∪ (443520 : ℕ).divisors.filter (462 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) :=
  exact_div_tail_cert (N := 443520) (M := 2) (P := 462) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 2), (5, 1), (7, 1), (11, 1)]) (small := [22, 77, 176, 231, 330])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `J₂` certificate (`|J₂| = 604800`, `P = 100`, `|Out| = 2`, `25933/67200 < 1`). -/
theorem cert_J2 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (604800 : ℕ).divisors.filter (100 ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 604800) (M := 2) (P := 100) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 3), (5, 2), (7, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact Tits group `²F₄(2)'` certificate (`|²F₄(2)'| = 17971200`, `P = 1600`, `|Out| = 2`). -/
theorem cert_Tits :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (17971200 : ℕ).divisors.filter (1600 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 17971200) (M := 2) (P := 1600) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 11), (3, 3), (5, 2), (13, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `J₃` certificate (`|J₃| = 50232960`, `P = 6156`, `|Out| = 2`). -/
theorem cert_J3 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (50232960 : ℕ).divisors.filter (6156 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 50232960) (M := 2) (P := 6156) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 5), (5, 1), (17, 1), (19, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `HS` certificate (`|HS| = 44352000`, `P = 100`, `|Out| = 2`). -/
theorem cert_HS :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (44352000 : ℕ).divisors.filter (100 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 44352000) (M := 2) (P := 100) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 9), (3, 2), (5, 3), (7, 1), (11, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact `McL` certificate (`|McL| = 898128000`, `P = 275`, `|Out| = 2`). -/
theorem cert_McL :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (898128000 : ℕ).divisors.filter (275 ≤ ·),
        (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ) := by
  simpa using exact_div_tail_cert (N := 898128000) (M := 2) (P := 275) (phiNum := 3) (phiDen := 2)
    (facs := [(2, 7), (3, 6), (5, 3), (7, 1), (11, 1)]) (small := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) phiSum_ratio_bound_2 (by decide)

/-- Exact certificate table for ALL 32 prime powers `q ∈ [7, 105] \ {9}` (`PSL(2, q)`):
each entry is `(q, p, f, N, M, P, phiNum, phiDen, facs)`. -/
def psl2SmallTable : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=
  [ (7,   7, 1, 168,    2, 7,   3,  2, [(2, 3), (3, 1), (7, 1)]),
    (8,   2, 3, 504,    3, 9,   4,  3, [(2, 3), (3, 2), (7, 1)]),
    (11, 11, 1, 660,    2, 11,  3,  2, [(2, 2), (3, 1), (5, 1), (11, 1)]),
    (13, 13, 1, 1092,   2, 14,  3,  2, [(2, 2), (3, 1), (7, 1), (13, 1)]),
    (16,  2, 4, 4080,   4, 17,  7,  4, [(2, 4), (3, 1), (5, 1), (17, 1)]),
    (17, 17, 1, 2448,   2, 18,  3,  2, [(2, 4), (3, 2), (17, 1)]),
    (19, 19, 1, 3420,   2, 20,  3,  2, [(2, 2), (3, 2), (5, 1), (19, 1)]),
    (23, 23, 1, 6072,   2, 24,  3,  2, [(2, 3), (3, 1), (11, 1), (23, 1)]),
    (25,  5, 2, 7800,   4, 26,  7,  4, [(2, 3), (3, 1), (5, 2), (13, 1)]),
    (27,  3, 3, 9828,   6, 28,  2,  1, [(2, 2), (3, 3), (7, 1), (13, 1)]),
    (29, 29, 1, 12180,  2, 30,  3,  2, [(2, 2), (3, 1), (5, 1), (7, 1), (29, 1)]),
    (31, 31, 1, 14880,  2, 32,  3,  2, [(2, 5), (3, 1), (5, 1), (31, 1)]),
    (32,  2, 5, 32736,  5, 33,  6,  5, [(2, 5), (3, 1), (11, 1), (31, 1)]),
    (37, 37, 1, 25308,  2, 38,  3,  2, [(2, 2), (3, 2), (19, 1), (37, 1)]),
    (41, 41, 1, 34440,  2, 42,  3,  2, [(2, 3), (3, 1), (5, 1), (7, 1), (41, 1)]),
    (43, 43, 1, 39732,  2, 44,  3,  2, [(2, 2), (3, 1), (7, 1), (11, 1), (43, 1)]),
    (47, 47, 1, 51888,  2, 48,  3,  2, [(2, 4), (3, 1), (23, 1), (47, 1)]),
    (49,  7, 2, 58800,  4, 50,  7,  4, [(2, 4), (3, 1), (5, 2), (7, 2)]),
    (53, 53, 1, 74412,  2, 54,  3,  2, [(2, 2), (3, 3), (13, 1), (53, 1)]),
    (59, 59, 1, 102660, 2, 60,  3,  2, [(2, 2), (3, 1), (5, 1), (29, 1), (59, 1)]),
    (61, 61, 1, 113460, 2, 62,  3,  2, [(2, 2), (3, 1), (5, 1), (31, 1), (61, 1)]),
    (64,  2, 6, 262080, 6, 65,  2,  1, [(2, 6), (3, 2), (5, 1), (7, 1), (13, 1)]),
    (67, 67, 1, 150348, 2, 68,  3,  2, [(2, 2), (3, 1), (11, 1), (17, 1), (67, 1)]),
    (71, 71, 1, 178920, 2, 72,  3,  2, [(2, 3), (3, 2), (5, 1), (7, 1), (71, 1)]),
    (73, 73, 1, 194472, 2, 74,  3,  2, [(2, 3), (3, 2), (37, 1), (73, 1)]),
    (79, 79, 1, 246480, 2, 80,  3,  2, [(2, 4), (3, 1), (5, 1), (13, 1), (79, 1)]),
    (81,  3, 4, 265680, 8, 82, 15,  8, [(2, 4), (3, 4), (5, 1), (41, 1)]),
    (83, 83, 1, 285852, 2, 84,  3,  2, [(2, 2), (3, 1), (7, 1), (41, 1), (83, 1)]),
    (89, 89, 1, 352440, 2, 90,  3,  2, [(2, 3), (3, 2), (5, 1), (11, 1), (89, 1)]),
    (97, 97, 1, 456288, 2, 98,  3,  2, [(2, 5), (3, 1), (7, 2), (97, 1)]),
    (101, 101, 1, 515100, 2, 102, 3, 2, [(2, 2), (3, 1), (5, 2), (17, 1), (101, 1)]),
    (103, 103, 1, 546312, 2, 104, 3, 2, [(2, 3), (3, 1), (13, 1), (17, 1), (103, 1)]) ]

/-- Order of `PSL(2, q)`: `q * (q^2 - 1) / gcd(2, q - 1)`. -/
def psl2Order (q : ℕ) : ℕ := q * (q * q - 1) / Nat.gcd 2 (q - 1)

/-- Minimal faithful permutation degree `P(PSL(2, q))` for `q ≥ 7, q ≠ 9`. -/
def psl2MinDeg (q : ℕ) : ℕ := if q = 7 then 7 else if q = 11 then 11 else q + 1

/-- Outer automorphism order `|Out(PSL(2, p^f))| = gcd(2, p^f - 1) * f`. -/
def psl2OutOrder (p f : ℕ) : ℕ := Nat.gcd 2 (p ^ f - 1) * f

/-- **Complete Exact Rational Certificate for ALL 32 prime powers `7 ≤ q ≤ 105, q ≠ 9`:**
For every prime `p` and `f ≥ 1` with `q = p^f ∈ [7, 105] \ {9}`,
`(∑ d ∈ (psl2Order q).divisors.filter (psl2MinDeg q ≤ ·), 1/d) * phiSum (psl2OutOrder p f) r < r`
for all `r ∈ [1, psl2OutOrder p f]`. -/
theorem cert_PSL2_all_small (p f : ℕ) (hp : p.Prime) (hf : 0 < f)
    (hq7 : 7 ≤ p ^ f) (hq105 : p ^ f ≤ 105) (hq9 : p ^ f ≠ 9) :
    ∀ r ∈ Finset.Icc 1 (psl2OutOrder p f),
      (∑ d ∈ (psl2Order (p ^ f)).divisors.filter (psl2MinDeg (p ^ f) ≤ ·), (1 : ℚ) / (d : ℚ)) *
        phiSum (psl2OutOrder p f) r < (r : ℚ) := by
  have hp_le : p ≤ 105 := le_trans (Nat.le_self_pow (ne_of_gt hf) p) hq105
  have hf_le : f ≤ 6 := by
    by_contra hgt; push Not at hgt
    have h2 : 2 ^ 7 ≤ p ^ f := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp.two_le f)
    omega
  -- Check that (p, f) appears in psl2SmallTable (small chunks to stay well under default
  -- maxRecDepth)
  have hmem_table :
      ∃ entry ∈ psl2SmallTable, entry.1 = p ^ f ∧ entry.2.1 = p ∧ entry.2.2.1 = f := by
    have hcheck_f1_1 : ∀ p' ∈ List.range' 7 25, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_f1_2 : ∀ p' ∈ List.range' 32 25, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_f1_3 : ∀ p' ∈ List.range' 57 25, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_f1_4 : ∀ p' ∈ List.range' 82 24, p'.Prime →
        psl2SmallTable.any (fun e => e.1 == p' && e.2.1 == p' && e.2.2.1 == 1) = true := by decide
    have hcheck_fge2 : ∀ p' ∈ ([2, 3, 5, 7] : List ℕ), ∀ f' ∈ ([2, 3, 4, 5, 6] : List ℕ),
        7 ≤ p' ^ f' → p' ^ f' ≤ 105 → p' ^ f' ≠ 9 →
        psl2SmallTable.any (fun e => e.1 == p' ^ f' && e.2.1 == p' && e.2.2.1 == f') = true := by
          decide
    have h1 : psl2SmallTable.any (fun e => e.1 == p ^ f && e.2.1 == p && e.2.2.1 == f) = true := by
      by_cases hf1 : f = 1
      · subst hf1; simp only [pow_one] at hq7 hq105 ⊢
        by_cases h32 : p < 32
        · exact hcheck_f1_1 p (List.mem_range'.mpr ⟨p - 7, by omega, by omega⟩) hp
        · by_cases h57 : p < 57
          · exact hcheck_f1_2 p (List.mem_range'.mpr ⟨p - 32, by omega, by omega⟩) hp
          · by_cases h82 : p < 82
            · exact hcheck_f1_3 p (List.mem_range'.mpr ⟨p - 57, by omega, by omega⟩) hp
            · exact hcheck_f1_4 p (List.mem_range'.mpr ⟨p - 82, by omega, by omega⟩) hp
      · have hf2 : 2 ≤ f := by omega
        have hp10 : p ≤ 10 := by
          by_contra hgt; push Not at hgt
          have h121 : 11 ^ 2 ≤ p ^ f :=
            le_trans (Nat.pow_le_pow_right (by decide) hf2) (Nat.pow_le_pow_left hgt f)
          omega
        have hp_mem : p ∈ ([2, 3, 5, 7] : List ℕ) := by
          have : p ≥ 2 := hp.two_le
          interval_cases p <;> first | decide | exact absurd hp (by decide)
        have hf_mem : f ∈ ([2, 3, 4, 5, 6] : List ℕ) := by interval_cases f <;> decide
        exact hcheck_fge2 p hp_mem f hf_mem hq7 hq105 hq9
    rcases List.any_eq_true.mp h1 with ⟨entry, hentry, hpred⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact ⟨entry, hentry, hpred.1.1, hpred.1.2, hpred.2⟩
  obtain ⟨⟨q, p', f', N, M, P, pn, pd, facs⟩, hentry, hq_eq, hp_eq, hf_eq⟩ := hmem_table
  dsimp only at hq_eq hp_eq hf_eq
  subst hp_eq; subst hf_eq
  -- Verify all 32 table entries satisfy the exact_div_tail_cert invariants (split into 4 chunks of
  -- 8)
  let entryOK (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Prop :=
    let q := e.1; let p := e.2.1; let f := e.2.2.1
    let N := e.2.2.2.1; let M := e.2.2.2.2.1; let P := e.2.2.2.2.2.1
    let pn := e.2.2.2.2.2.2.1; let pd := e.2.2.2.2.2.2.2.1
    let facs := e.2.2.2.2.2.2.2.2
    0 < N ∧ 0 < pd ∧
    N = psl2Order q ∧ P = psl2MinDeg q ∧ M = psl2OutOrder p f ∧
    N = (facs.map (fun x => x.1 ^ x.2)).prod ∧
    (∀ x ∈ facs, x.1.Prime) ∧
    ((M = 2 ∧ pn = 3 ∧ pd = 2) ∨ (M = 3 ∧ pn = 4 ∧ pd = 3) ∨
     (M = 4 ∧ pn = 7 ∧ pd = 4) ∨ (M = 5 ∧ pn = 6 ∧ pd = 5) ∨
     (M = 6 ∧ pn = 2 ∧ pd = 1) ∨ (M = 8 ∧ pn = 15 ∧ pd = 8)) ∧
    ((([] : List ℕ).map (N / ·)).sum + sumTailFac N P facs 1) * pn < N * pd
  have hall_1 : ∀ e ∈ psl2SmallTable.take 8, entryOK e := by decide
  have hall_2 : ∀ e ∈ (psl2SmallTable.drop 8).take 8, entryOK e := by decide
  have hall_3 : ∀ e ∈ (psl2SmallTable.drop 16).take 8, entryOK e := by decide
  have hall_4 : ∀ e ∈ psl2SmallTable.drop 24, entryOK e := by decide
  have hall_ok : ∀ e ∈ psl2SmallTable, entryOK e := by
    intro e he
    have hsplit : psl2SmallTable = psl2SmallTable.take 8 ++ (psl2SmallTable.drop 8).take 8 ++
        (psl2SmallTable.drop 16).take 8 ++ psl2SmallTable.drop 24 := by rfl
    rw [hsplit] at he
    simp only [List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact hall_1 e h
    · exact hall_2 e h
    · exact hall_3 e h
    · exact hall_4 e h
  have hok := hall_ok _ hentry
  dsimp only [entryOK] at hok
  rcases hok with ⟨hN_pos, hpd_pos, hN_ord, hP_deg, hM_out, hfac_eq, hprimes, hphi_case, hcheck⟩
  have hphi : ∀ r ∈ Finset.Icc 1 M, phiSum M r * (pd : ℚ) ≤ (pn : ℚ) * (r : ℚ) := by
    rcases hphi_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact phiSum_ratio_bound_2
    · exact phiSum_ratio_bound_3
    · exact phiSum_ratio_bound_4
    · exact phiSum_ratio_bound_5
    · exact phiSum_ratio_bound_6
    · exact phiSum_ratio_bound_8
  have hcert := exact_div_tail_cert (N := N) (M := M) (P := P) (phiNum := pn) (phiDen := pd)
    (facs := facs) (small := []) hN_pos hpd_pos hfac_eq hprimes (by simp) hphi hcheck
  rw [← hq_eq, ← hN_ord, ← hP_deg, ← hM_out]
  simpa using hcert

-- ==============================================================================
-- SECTION 4: EXACT RATIONAL RANKIN CERTIFICATES (6 HUGE SPORADICS + PSL(11..14,2))
-- ==============================================================================

/-- Helper converting a real tail bound `∑_{d ≥ P} 1/d ≤ B` (with `(extra + B) * 3/2 < 1`)
into the `M = 2` Coset-Fiber inequality for all `r ∈ [1, 2]`. -/
private theorem rankin_to_coset_fiber_M2 {N P : ℕ} {extra B : ℚ}
    (hextra : 0 ≤ extra)
    (htail : (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) ≤ (B : ℝ))
    (hB_lt : (extra + B) * (3 / 2 : ℚ) < 1) :
    ∀ r ∈ Finset.Icc 1 2,
      ((extra : ℝ) + (∑ d ∈ N.divisors.filter (P ≤ ·),
        (1 : ℝ) / (d : ℝ))) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  intro r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hphi_nn : (0 : ℝ) ≤ (phiSum 2 r : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (s := (2 : ℕ).divisors.filter (· ≤
      r)) fun t _ => Nat.cast_nonneg (α := ℚ) t
  have hphi_le : (phiSum 2 r : ℝ) ≤ (3 / 2 : ℝ) * (r : ℝ) := by
    have hq := phiSum_ratio_bound_2 r hr
    have hr' : (phiSum 2 r : ℝ) * 2 ≤ 3 * (r : ℝ) := by exact_mod_cast hq
    linarith
  have htail_nn : (0 : ℝ) ≤ ∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hextra_r : (0 : ℝ) ≤ (extra : ℝ) := by exact_mod_cast hextra
  have hsum_nn : (0 : ℝ) ≤ (extra : ℝ) + (B : ℝ) := by linarith
  have hB_r : ((extra : ℝ) + (B : ℝ)) * (3 / 2 : ℝ) < 1 := by
    have h1 : (((extra + B) * (3 / 2 : ℚ) : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by exact_mod_cast hB_lt
    push_cast at h1; exact h1
  calc
    ((extra : ℝ) + (∑ d ∈ N.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ))) * (phiSum 2 r : ℝ)
        ≤ ((extra : ℝ) + (B : ℝ)) * (phiSum 2 r : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hphi_nn
    _ ≤ ((extra : ℝ) + (B : ℝ)) * ((3 / 2 : ℝ) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hphi_le hsum_nn
    _ = (((extra : ℝ) + (B : ℝ)) * (3 / 2 : ℝ)) * (r : ℝ) := by ring
    _ < 1 * (r : ℝ) := mul_lt_mul_of_pos_right hB_r hr_pos
    _ = (r : ℝ) := one_mul _

/-- Exact `He` certificate (`|He| = 4030387200`, `P = 2058`, `|Out| = 2`, hybrid Rankin `≤ 0.772 <
    1`). -/
theorem cert_He :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (4030387200 : ℕ).divisors.filter (2058 ≤ ·),
        (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 4030387200) (P := 2058)
    (R := 221 / 10000)
    (facs := [(2, 10, (177/250 : ℚ)), (3, 3, (289/500 : ℚ)), (5, 2, (56/125 : ℚ)),
              (7, 3, (189/500 : ℚ)), (17, 1, (243/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0)
    (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `Suz` certificate (`|Suz| = 448345497600`, `P = 1782`, `|Out| = 2`, hybrid Rankin `≤ 0.977
    < 1`). -/
theorem cert_Suz :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (448345497600 : ℕ).divisors.filter (1782 ≤ ·),
        (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 3) (b := 5) (N := 448345497600) (P := 1782)
    (R := 113 / 10000)
    (facs := [(2, 13, (379/500 : ℚ)), (3, 7, (129/200 : ℚ)), (5, 2, (263/500 : ℚ)),
              (7, 1, (23/50 : ℚ)), (11, 1, (48/125 : ℚ)), (13, 1, (359/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0)
    (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `O'N` certificate (`|O'N| = 460815505920`, `P = 122760`, `|Out| = 2`, hybrid Rankin `≤
    0.153 < 1`). -/
theorem cert_ON :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (460815505920 : ℕ).divisors.filter (122760 ≤ ·),
        (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 460815505920) (P := 122760)
    (R := 29 / 10000)
    (facs := [(2, 9, (177/250 : ℚ)), (3, 4, (289/500 : ℚ)), (5, 1, (56/125 : ℚ)),
              (7, 3, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (19, 1, (23/100 : ℚ)),
              (31, 1, (9/50 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0)
    (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `Fi₂₂` certificate (`|Fi₂₂| = 64561751654400`, `P = 3510`, `|Out| = 2`, hybrid Rankin `≤
    0.778 < 1`). -/
theorem cert_Fi22 :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (64561751654400 : ℕ).divisors.filter (3510 ≤ ·),
        (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 64561751654400) (P := 3510)
    (R := 169 / 10000)
    (facs := [(2, 17, (177/250 : ℚ)), (3, 9, (289/500 : ℚ)), (5, 2, (56/125 : ℚ)),
              (7, 1, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (13, 1, (139/500 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0)
    (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `HN` certificate (`|HN| = 273030912000000`, `P = 1140000`, `|Out| = 2`, hybrid Rankin `≤
    0.049 < 1`). -/
theorem cert_HN :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (273030912000000 : ℕ).divisors.filter (1140000 ≤ ·),
        (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2) (N := 273030912000000) (P := 1140000)
    (R := 1 / 1000)
    (facs := [(2, 14, (177/250 : ℚ)), (3, 6, (289/500 : ℚ)), (5, 6, (56/125 : ℚ)),
              (7, 1, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (19, 1, (23/100 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0)
    (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact `Fi₂₄'` certificate (`|Fi₂₄'| = 1255205709190661721292800`, `P = 306936`, `|Out| = 2`,
    hybrid Rankin `≤ 0.179 < 1`). -/
theorem cert_Fi24p :
    ∀ r ∈ Finset.Icc 1 2,
      (∑ d ∈ (1255205709190661721292800 : ℕ).divisors.filter (306936 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 1) (b := 2)
    (N := 1255205709190661721292800) (P := 306936) (R := 19 / 10000)
    (facs := [(2, 21, (177/250 : ℚ)), (3, 16, (289/500 : ℚ)), (5, 2, (56/125 : ℚ)),
              (7, 3, (189/500 : ℚ)), (11, 1, (151/500 : ℚ)), (13, 1, (139/500 : ℚ)),
              (17, 1, (243/1000 : ℚ)), (23, 1, (209/1000 : ℚ)), (29, 1, (93/500 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num)
  simpa using rankin_to_coset_fiber_M2 (extra := 0)
    (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Order of `PSL(n, 2) = GL(n, 2)`: `2^(n(n-1)/2) * ∏_{k=2}^n (2^k - 1)`. -/
def psl2nOrder (n : ℕ) : ℕ :=
  2 ^ (n * (n - 1) / 2) * ((List.range' 2 (n - 1)).map (fun k => 2 ^ k - 1)).prod

/-- Exact Second-Index Jump certificate for `PSL(11, 2)` (`P₁ = 2047`, `P₂ = 698027`, `|Out| = 2`).
-/
theorem cert_PSL_11_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 2047 +
        ∑ d ∈ (psl2nOrder 11).divisors.filter (698027 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 11) (P := 698027) (R := 1 / 5000)
    (facs := [(2, 55, (397/500 : ℚ)), (3, 6, (347/500 : ℚ)), (5, 2, (117/200 : ℚ)),
              (7, 3, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (17, 1, (389/1000 : ℚ)),
              (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)), (73, 1, (6/25 : ℚ)),
              (89, 1, (28/125 : ℚ)), (127, 1, (199/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 /
    2047) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact Second-Index Jump certificate for `PSL(12, 2)` (`P₁ = 4095`, `P₂ = 2794155`, `|Out| = 2`).
-/
theorem cert_PSL_12_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 4095 +
        ∑ d ∈ (psl2nOrder 12).divisors.filter (2794155 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 12) (P := 2794155) (R := 1 / 10000)
    (facs := [(2, 66, (397/500 : ℚ)), (3, 8, (347/500 : ℚ)), (5, 3, (117/200 : ℚ)),
              (7, 4, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (13, 1, (213/500 : ℚ)),
              (17, 1, (389/1000 : ℚ)), (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)),
              (73, 1, (6/25 : ℚ)), (89, 1, (28/125 : ℚ)), (127, 1, (199/1000 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 /
    4095) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact Second-Index Jump certificate for `PSL(13, 2)` (`P₁ = 8191`, `P₂ = 11180715`, `|Out| =
    2`). -/
theorem cert_PSL_13_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 8191 +
        ∑ d ∈ (psl2nOrder 13).divisors.filter (11180715 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 13) (P := 11180715) (R := 1 / 10000)
    (facs := [(2, 78, (397/500 : ℚ)), (3, 8, (347/500 : ℚ)), (5, 3, (117/200 : ℚ)),
              (7, 4, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (13, 1, (213/500 : ℚ)),
              (17, 1, (389/1000 : ℚ)), (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)),
              (73, 1, (6/25 : ℚ)), (89, 1, (28/125 : ℚ)), (127, 1, (199/1000 : ℚ)),
              (8191, 1, (1/20 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        <;>
          exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 /
    8191) (by norm_num) htail (by unfold hybridFactor; norm_num)

/-- Exact Second-Index Jump certificate for `PSL(14, 2)` (`P₁ = 16383`, `P₂ = 44731051`, `|Out| =
    2`). -/
theorem cert_PSL_14_2 :
    ∀ r ∈ Finset.Icc 1 2,
      ((1 : ℝ) / 16383 +
        ∑ d ∈ (psl2nOrder 14).divisors.filter (44731051 ≤ ·), (1 : ℝ) / (d : ℝ)) *
        (phiSum 2 r : ℝ) < (r : ℝ) := by
  have htail := rankin_hybrid_rat_cert (a := 2) (b := 3)
    (N := psl2nOrder 14) (P := 44731051) (R := 1 / 10000)
    (facs := [(2, 91, (397/500 : ℚ)), (3, 9, (347/500 : ℚ)), (5, 3, (117/200 : ℚ)),
              (7, 4, (523/1000 : ℚ)), (11, 1, (9/20 : ℚ)), (13, 1, (213/500 : ℚ)),
              (17, 1, (389/1000 : ℚ)), (23, 1, (44/125 : ℚ)), (31, 2, (319/1000 : ℚ)),
              (43, 1, (143/500 : ℚ)), (73, 1, (6/25 : ℚ)), (89, 1, (28/125 : ℚ)),
              (127, 2, (199/1000 : ℚ)), (8191, 1, (1/20 : ℚ))])
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;>
          exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by unfold psl2nOrder; decide)
  simpa using rankin_to_coset_fiber_M2 (extra := 1 /
    16383) (by norm_num) htail (by unfold hybridFactor; norm_num)

end ExactCertificates

end

end Papers.herzog_schonheim_almost_simple
