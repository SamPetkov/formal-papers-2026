module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join
Classifications and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q",
Hexagon 2612.01054v1 (9 December 2026), https://hexagonmath.org/2612.01054v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/bhunia-good-slopes-lean/tree/2da45f83e8fbb7cee53b56520a127a8d45643c07
-/

public import Papers.bhunia_good_slopes.Part04

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 5)

Part 5 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset Polynomial

lemma polyShift_monic_deg {K : Type*} [Field K] (γ : K) {P : K[X]}
    (hM : P.Monic) : (polyShift γ P).Monic ∧ (polyShift γ P).natDegree = P.natDegree := by
  set d := P.natDegree
  have hsum : polyShift γ P = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * (X + C γ) ^ k := by
    dsimp [polyShift]
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [eval₂_finsetSum]
    refine Finset.sum_congr rfl (fun k _ => by simp [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X])
  rw [hsum, Finset.sum_range_succ]
  have hlead : C (P.coeff d) * (X + C γ) ^ d = (X + C γ) ^ d := by
    have : P.coeff d = 1 := hM.leadingCoeff
    rw [this, C_1, one_mul]
  rw [hlead]
  set Q := ∑ k ∈ Finset.range d, C (P.coeff k) * (X + C γ) ^ k
  have hQ_lt : Q.natDegree < d ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · exact Or.inr hd0
    · left
      calc Q.natDegree ≤ d - 1 := natDegree_sum_le_of_forall_le _ _ (fun k hk => by
            rw [Finset.mem_range] at hk
            calc (C (P.coeff k) * (X + C γ) ^ k).natDegree
                ≤ (C (P.coeff k)).natDegree + ((X + C γ) ^ k).natDegree := natDegree_mul_le
              _ = k := by rw [natDegree_C, zero_add, (monic_X_add_C γ).natDegree_pow,
                natDegree_X_add_C, mul_one]
              _ ≤ d - 1 := by omega)
        _ < d := by omega
  have hMpow : ((X + C γ) ^ d).Monic := (monic_X_add_C γ).pow d
  have hDpow : ((X + C γ) ^ d).natDegree = d := by
    rw [(monic_X_add_C γ).natDegree_pow, natDegree_X_add_C, mul_one]
  rcases hQ_lt with hlt | hd0
  · have hdeg : (Q + (X + C γ) ^ d).natDegree = d := by
      rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by
        omega : Q.natDegree < ((X + C γ) ^ d).natDegree), hDpow]
    refine ⟨?_, hdeg⟩
    rw [Monic, leadingCoeff, hdeg, coeff_add, coeff_eq_zero_of_natDegree_lt hlt, zero_add]
    exact (congr_arg ((X + C γ) ^ d).coeff hDpow.symm).trans hMpow.leadingCoeff
  · simp [Q, hd0]

/-! ## Theorem 3.2: Prime-Field Rédei Direction Theorem -/

/-- Theorem 3.2 (Prime-Field Rédei Direction Theorem):
    For every odd prime `p ≥ 3` and every non-collinear `p`-point subset `S ⊆ (ZMod p)²`,
    `p + 3 ≤ 2 * (determinedDirs S).card` (equivalently `(p + 3) / 2 ≤ (determinedDirs S).card`). -/
theorem redei_direction_theorem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (S : Finset (ZMod p × ZMod p)) (hScard : S.card = p) (hnc : ¬ IsCollinear S) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    p + 3 ≤ 2 * (determinedDirs S).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne p 3 with rfl | hpne3
  · have h3 := three_le_card_determinedDirs hnc
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  by_contra hlt
  push Not at hlt
  have hN_le : 2 * (determinedDirs S).card ≤ p + 1 := by
    obtain ⟨k, hk⟩ := hp_odd; omega
  -- Step 1: Pick an avoided direction and normalize so none ∉ determinedDirs S'
  have hex_avoid : ∃ δ : Option (ZMod p), δ ∉ determinedDirs S := by
    have hcard_lt : (determinedDirs S).card < (Finset.univ : Finset (Option (ZMod p))).card := by
      rw [Finset.card_univ, Fintype.card_option, ZMod.card p]; omega
    obtain ⟨δ, _, hδ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨δ, hδ⟩
  obtain ⟨δ_av, hδ_av⟩ := hex_avoid
  obtain ⟨S', hS'card, hS'nc, hS'dirs, hnone⟩ := normalize_avoid_none hnc hδ_av
  rw [hScard] at hS'card
  rw [← hS'dirs] at hN_le
  set N := (determinedDirs S').card
  have hN3 : 3 ≤ N := three_le_card_determinedDirs hS'nc
  -- Represent S' as the graph of a function f : ZMod p → ZMod p
  have hfst_inj : Set.InjOn Prod.fst (S' : Set (ZMod p × ZMod p)) := by
    intro a ha b hb h1
    by_contra hab
    apply hnone
    rw [mem_determinedDirs]
    exact ⟨a, ha, b, hb, hab, h1⟩
  have hfst_img : S'.image Prod.fst = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn hfst_inj, hS'card, Finset.card_univ, ZMod.card p]
  have hf_ex : ∀ a : ZMod p, ∃ b : ZMod p, (a, b) ∈ S' := by
    intro a
    have ha : a ∈ S'.image Prod.fst := by rw [hfst_img]; exact Finset.mem_univ a
    rcases Finset.mem_image.mp ha with ⟨⟨x, y⟩, hxy, hx⟩
    dsimp only at hx; subst hx
    exact ⟨y, hxy⟩
  choose f hf_mem using hf_ex
  have hS'_eq : S' = Finset.univ.image (fun a : ZMod p => (a, f a)) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro ⟨a, b⟩ hab
      rw [Finset.mem_image]
      refine ⟨a, Finset.mem_univ a, ?_⟩
      exact hfst_inj (hf_mem a) hab rfl
    · rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h),
        Finset.card_univ, ZMod.card p, hS'card]
  let D : Finset (ZMod p) := Finset.univ.filter (fun y => some y ∈ determinedDirs S')
  have hD_card : D.card = N := by
    have himg : D.image some = determinedDirs S' := by
      ext δ
      cases δ with
      | none => simp [hnone]
      | some y => simp [D]
    change D.card = (determinedDirs S').card
    rw [← himg, Finset.card_image_of_injective _ (Option.some_injective _)]
  have hD_iff : ∀ y : ZMod p, y ∉ D ↔ Function.Bijective (fun a : ZMod p => f a - y * a) := by
    intro y
    rw [← Finite.injective_iff_bijective]
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, mem_determinedDirs, DeterminesDir,
      hS'_eq, Finset.mem_image]
    constructor
    · intro h a₁ a₂ heq
      by_contra hne
      apply h
      refine ⟨(a₁, f a₁), ⟨a₁, rfl⟩, (a₂, f a₂), ⟨a₂, rfl⟩, fun h' =>
        hne (congr_arg Prod.fst h'), ?_⟩
      dsimp only
      linear_combination heq
    · rintro hinj ⟨_, ⟨a₁, rfl⟩, _, ⟨a₂, rfl⟩, hne, heq⟩
      dsimp only at heq
      apply hne
      have ha : a₁ = a₂ := hinj (by linear_combination heq)
      rw [ha]
  -- Step 2: Rédei polynomial H(X, Y) ∈ ((ZMod p)[X])[X] and degree bound on G(X, y₀)
  let H : ((ZMod p)[X])[X] := ∏ a : ZMod p, (X + C (C a * X - C (f a)))
  let G : ((ZMod p)[X])[X] := H - (X ^ p - X)
  let evalY : ZMod p → (((ZMod p)[X])[X] →+* (ZMod p)[X]) :=
    fun y₀ => Polynomial.mapRingHom (Polynomial.evalRingHom y₀)
  have hevalY_H : ∀ y₀ : ZMod p, evalY y₀ H = ∏ a : ZMod p, (X - C (f a - y₀ * a)) := by
    intro y₀
    dsimp [evalY, H]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.coe_evalRingHom, eval_sub, eval_mul, eval_C, eval_X]
    rw [show a * y₀ - f a = -(f a - y₀ * a) by ring, map_neg]; ring
  have hevalY_G : ∀ y₀ : ZMod p, evalY y₀ G = evalY y₀ H - (X ^ p - X) := by
    intro y₀
    dsimp [evalY, G]
    simp
  have hH_props := redei_poly_deg_bound f Finset.univ
  dsimp only at hH_props
  rw [Finset.card_univ, ZMod.card p] at hH_props
  have hH_monic : H.Monic := hH_props.1
  have hH_deg : H.natDegree = p := hH_props.2.1
  have hH_cdeg : ∀ k : ℕ, (H.coeff k).natDegree ≤ p - k := hH_props.2.2
  have hG_coeff_zero : ∀ k : ℕ, N < k → G.coeff k = 0 := by
    intro k hk
    by_cases hkp : p ≤ k
    · rcases eq_or_lt_of_le hkp with rfl | hlt'
      · dsimp only [G]
        rw [coeff_sub, coeff_sub, coeff_X_pow_self, coeff_X, ite_eq_right (by
          omega : p ≠ 1), sub_zero]
        have hlc : H.coeff p = 1 :=
          (congr_arg H.coeff hH_deg.symm).trans hH_monic.leadingCoeff
        rw [hlc, sub_self]
      · dsimp only [G]
        rw [coeff_sub, coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < k),
          coeff_X_pow, ite_eq_right (by omega : k ≠ p), coeff_X, ite_eq_right (by omega : k ≠ 1)]
        simp
    · push Not at hkp
      have hGeq : G.coeff k = H.coeff k := by
        dsimp only [G]
        rw [coeff_sub, coeff_sub, coeff_X_pow, ite_eq_right (by omega : k ≠ p),
          coeff_X, ite_eq_right (by omega : k ≠ 1)]
        simp
      have hdeg_lt : (G.coeff k).natDegree < p - N := by
        rw [hGeq]; have := hH_cdeg k; omega
      have hroot : ∀ y ∈ (Finset.univ \ D : Finset (ZMod p)), (G.coeff k).eval y = 0 := by
        intro y hy
        have hyD : y ∉ D := (Finset.mem_sdiff.mp hy).2
        have hbij := (hD_iff y).mp hyD
        have hHy : evalY y H = X ^ p - X := by
          rw [hevalY_H y, ← prod_X_sub_C_eq_X_pow_sub_X p]
          exact Fintype.prod_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ => rfl)
        have hGy : evalY y G = 0 := by rw [hevalY_G, hHy, sub_self]
        have hc0 : (evalY y G).coeff k = 0 := by rw [hGy, coeff_zero]
        simpa [evalY, coeff_map] using hc0
      set U := (Finset.univ : Finset (ZMod p)) \ D
      have hUcard : U.card = p - N := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, ZMod.card p, hD_card]
      let eU : Fin (p - N) ≃ { y : ZMod p // y ∈ U } :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
      have hdvd : (∏ i : Fin (p - N), (X - C (eU i).val)) ∣ G.coeff k := by
        refine prod_X_sub_C_dvd_of_isUnit_sub (p - N) (fun i => (eU i).val) (G.coeff k) ?_
          (fun i => hroot (eU i).val (eU i).property)
        intro i j hij
        exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (eU.injective (Subtype.ext h))))
      have hMprod : (∏ i : Fin (p - N), (X - C (eU i).val)).Monic :=
        monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      have hDprod : (∏ i : Fin (p - N), (X - C (eU i).val)).natDegree = p - N := by
        rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp
      by_contra hne
      obtain ⟨Q, hQ⟩ := hdvd
      have hQne : Q ≠ 0 := fun h0 => hne (by rw [hQ, h0, mul_zero])
      have hle : p - N ≤ (G.coeff k).natDegree := by
        rw [← hDprod, hQ, hMprod.natDegree_mul' hQne]; exact Nat.le_add_right _ _
      omega
  have hGy_deg : ∀ y₀ : ZMod p, (evalY y₀ G).natDegree ≤ N := by
    intro y₀
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have : (evalY y₀ G).coeff k = (G.coeff k).eval y₀ := by simp [evalY, coeff_map]
    rw [this, hG_coeff_zero k hk, eval_zero]
  -- Step 3–6: Analyze EVERY y₀ ∈ D
  set d := (p + 1) / 2
  have hd_eq : 2 * d = p + 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hd3 : 3 ≤ d := by omega
  have hd_lt_p : d < p := by omega
  have h2d_mod : ((2 : ZMod p) * (d : ZMod p)) = 1 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, hd_eq, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
  have hd_ne0 : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
    have hle := Nat.le_of_dvd (by omega : 0 < d) hdvd
    omega
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by omega : 0 < 2) hdvd
    omega
  have hpair_count_y : ∀ y₀ ∈ D,
      N = d ∧
      ∑ c : ZMod p,
        ((Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c)).card) *
        (((Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c)).card) - 1) = p - 1 := by
    intro y₀ hy₀
    set m : ZMod p → ℕ := fun c => (Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c)).card
    set h : (ZMod p)[X] := evalY y₀ H
    set g : (ZMod p)[X] := evalY y₀ G
    have hg_eq : g = h - (X ^ p - X) := hevalY_G y₀
    have hg_deg_le : g.natDegree ≤ N := hGy_deg y₀
    have hm_sum : ∑ c : ZMod p, m c = p := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := fun a : ZMod p => f a - y₀ * a)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, ZMod.card p] at h1
      exact h1.symm
    have hm_lt : ∀ c : ZMod p, m c < p := by
      intro c
      have hle : m c ≤ p := by
        calc m c ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
          _ = p := by simp [ZMod.card p]
      by_contra hge
      have heq : m c = p := by omega
      have hall : ∀ a : ZMod p, f a - y₀ * a = c := by
        have hsub : Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
            rw [Finset.card_univ, ZMod.card p]; exact le_of_eq heq.symm)
        intro a
        have ha : a ∈ Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c) := by
          rw [hsub]; exact Finset.mem_univ a
        exact (Finset.mem_filter.mp ha).2
      apply hS'nc
      rw [isCollinear_iff_onLine]
      refine ⟨some y₀, c, fun pt hpt => ?_⟩
      rw [hS'_eq, Finset.mem_image] at hpt
      rcases hpt with ⟨a, _, rfl⟩
      exact hall a
    have hh_prod : h = ∏ c : ZMod p, (X - C c) ^ m c := by
      rw [show h = ∏ a : ZMod p, (X - C (f a - y₀ * a)) from hevalY_H y₀]
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun a : ZMod p => f a - y₀ * a)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl (fun c _ => ?_)
      have hcon : ∏ a ∈ Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c),
        (X - C (f a - y₀ * a)) =
          ∏ _a ∈ Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c), (X - C c) :=
        Finset.prod_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2])
      rw [hcon, Finset.prod_const]
    have hex_zero : ∃ c₀ : ZMod p, m c₀ = 0 := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective (fun a : ZMod p => f a - y₀ * a) := by
        intro c
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hall c))
        exact ⟨a, (Finset.mem_filter.mp ha).2⟩
      exact (hD_iff y₀).mpr (Finite.surjective_iff_bijective.mp hsurj) hy₀
    have hg_ne0 : g ≠ 0 := by
      obtain ⟨c₀, hc₀⟩ := hex_zero
      intro hg0
      have heval : g.eval c₀ = 0 := by rw [hg0, eval_zero]
      rw [hg_eq, eval_sub, eval_sub, eval_pow, eval_X, zmod_pow_prime c₀, sub_self, sub_zero,
        hh_prod, eval_prod] at heval
      obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.mp heval
      rw [eval_pow, eval_sub, eval_X, eval_C] at hc
      by_cases hm0 : m c = 0
      · rw [hm0, pow_zero] at hc; exact one_ne_zero hc
      · have hceq : c = c₀ := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc)).symm
        rw [hceq, hc₀, pow_zero] at hc; exact one_ne_zero hc
    have hg_deg_pos : 1 ≤ g.natDegree := by
      by_contra h0
      have hg0 : g.natDegree = 0 := by omega
      have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg0
      have hc0_ne : g.coeff 0 ≠ 0 := fun hz => hg_ne0 (by rw [hgC, hz, C_0])
      have hex1 : ∃ c₁ : ZMod p, 1 ≤ m c₁ := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ c : ZMod p, m c = 0 :=
          Finset.sum_eq_zero (fun c _ => by have := hall c; omega)
        omega
      obtain ⟨c₁, hc₁⟩ := hex1
      have heval : g.eval c₁ = 0 := by
        rw [hg_eq, eval_sub, eval_sub, eval_pow, eval_X, zmod_pow_prime c₁, sub_self, sub_zero,
          hh_prod, eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ c₁) ?_
        rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega)]
      rw [hgC, eval_C] at heval
      exact hc0_ne heval
    let A : Finset (ZMod p) := Finset.univ.filter (fun c => 1 ≤ m c)
    set s := A.card
    let h₀ : (ZMod p)[X] := ∏ c ∈ A, (X - C c)
    let h₁ : (ZMod p)[X] := ∏ c ∈ A, (X - C c) ^ (m c - 1)
    have hh₀_monic : h₀.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hh₁_monic : h₁.Monic := monic_prod_of_monic _ _ (fun c _ => (monic_X_sub_C c).pow _)
    have hh₀_deg : h₀.natDegree = s := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp [s]
    have hsum_A : ∑ c ∈ A, m c = p := by
      calc ∑ c ∈ A, m c = ∑ c : ZMod p, m c := by
            refine Finset.sum_subset (Finset.subset_univ A) ?_
            intro c _ hcA
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hcA
            omega
        _ = p := hm_sum
    have hh₁_deg : h₁.natDegree = p - s := by
      rw [natDegree_prod_of_monic _ _ (fun c _ => (monic_X_sub_C c).pow _)]
      have hterms : ∑ c ∈ A, ((X - C c) ^ (m c - 1)).natDegree = ∑ c ∈ A, (m c - 1) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [(monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one]
      rw [hterms]
      have hadd : ∑ c ∈ A, (m c - 1) + s = ∑ c ∈ A, m c := by
        have h1 : ∑ c ∈ A, (m c - 1) + ∑ _c ∈ A, 1 = ∑ c ∈ A, ((m c - 1) + 1) :=
          (Finset.sum_add_distrib).symm
        rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl (fun c hc => ?_)
        have := (Finset.mem_filter.mp hc).2
        omega
      omega
    have hh_eq_prod : h = h₀ * h₁ := by
      have hhA : h = ∏ c ∈ A, (X - C c) ^ m c := by
        rw [hh_prod]
        symm
        refine Finset.prod_subset (Finset.subset_univ A) ?_
        intro c _ hcA
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hcA
        rw [show m c = 0 by omega, pow_zero]
      rw [hhA]
      dsimp [h₀, h₁]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun c hc => ?_)
      have hm1 : 1 ≤ m c := (Finset.mem_filter.mp hc).2
      conv_lhs => rw [← Nat.add_sub_cancel' hm1, add_comm, pow_succ']
    have hh₀_dvd_g : h₀ ∣ g := by
      rw [hg_eq]
      refine dvd_sub ⟨h₁, hh_eq_prod⟩ ?_
      rw [← prod_X_sub_C_eq_X_pow_sub_X p]
      exact Finset.prod_dvd_prod_of_subset A Finset.univ (fun c => X - C c) (Finset.subset_univ A)
    have hs_le : s ≤ g.natDegree := by
      obtain ⟨Q, hQ⟩ := hh₀_dvd_g
      have hQne : Q ≠ 0 := fun h0 => hg_ne0 (by rw [hQ, h0, mul_zero])
      rw [← hh₀_deg, hQ, hh₀_monic.natDegree_mul' hQne]
      exact Nat.le_add_right _ _
    have hderiv_X : polyDeriv (X ^ p - X : (ZMod p)[X]) = -1 := by
      rw [polyDeriv_sub, polyDeriv_X_pow, ZMod.natCast_self, C_0, zero_mul, polyDeriv_X, zero_sub]
    have hderiv_h : polyDeriv h = polyDeriv g - 1 := by
      have hh_add : h = (X ^ p - X) + g := by linear_combination -hg_eq
      rw [hh_add, polyDeriv_add, hderiv_X]
      ring
    have hh₁_dvd_deriv : h₁ ∣ polyDeriv g - 1 := by
      rw [← hderiv_h]
      have hhA : h = ∏ c ∈ A, (X - C c) ^ m c := by
        rw [hh_prod]
        symm
        refine Finset.prod_subset (Finset.subset_univ A) ?_
        intro c _ hcA
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hcA
        rw [show m c = 0 by omega, pow_zero]
      rw [hhA]
      exact prod_sub_one_dvd_polyDeriv A (fun c => X - C c) m
    have hderiv_ne0 : polyDeriv g - 1 ≠ 0 := by
      intro h0
      have hdg : polyDeriv g = 1 := sub_eq_zero.mp h0
      have hg_lin : g = X + C (g.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · have h1 := congr_arg (fun q : (ZMod p)[X] => q.coeff 0) hdg
          rw [coeff_polyDeriv, coeff_one] at h1
          simp at h1
          simp [h1]
        · by_cases hltp : k + 2 < p
          · have h1 := congr_arg (fun q : (ZMod p)[X] => q.coeff (k + 1)) hdg
            rw [coeff_polyDeriv, coeff_one, ite_eq_right (by omega : k + 1 ≠ 0)] at h1
            have hcast : ((k + 2 : ℕ) : ZMod p) ≠ 0 := by
              intro hz
              have hdvd : p ∣ k + 2 := (ZMod.natCast_eq_zero_iff _ _).mp hz
              have := Nat.le_of_dvd (by omega : 0 < k + 2) hdvd
              omega
            have hck : g.coeff (k + 2) = 0 := (mul_eq_zero.mp h1).resolve_right hcast
            rw [hck]
            simp [coeff_X]
          · have hck : g.coeff (k + 2) = 0 :=
              coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k + 2)
            rw [hck]
            simp [coeff_X]
      have hh_eq_pow : h = X ^ p + C (g.coeff 0) := by linear_combination -hg_eq + hg_lin
      have hA_sub : A ⊆ {-g.coeff 0} := by
        intro c hc
        have hm1 : 1 ≤ m c := (Finset.mem_filter.mp hc).2
        have heval : h.eval c = 0 := by
          rw [hh_prod, eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
          rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega)]
        rw [hh_eq_pow, eval_add, eval_pow, eval_X, eval_C, zmod_pow_prime c] at heval
        rw [Finset.mem_singleton]
        exact eq_neg_of_add_eq_zero_left heval
      have hm_full : m (-g.coeff 0) = p := by
        have hle : p ≤ m (-g.coeff 0) := by
          calc p = ∑ c ∈ A, m c := hsum_A.symm
            _ ≤ ∑ c ∈ ({-g.coeff 0} : Finset (ZMod p)), m c := Finset.sum_le_sum_of_subset hA_sub
            _ = m (-g.coeff 0) := Finset.sum_singleton _ _
        have := hm_lt (-g.coeff 0)
        omega
      exact (hm_lt (-g.coeff 0)).ne hm_full
    have hderiv_deg_le : (polyDeriv g - 1).natDegree ≤ g.natDegree - 1 := by
      calc (polyDeriv g - 1).natDegree
          ≤ max (polyDeriv g).natDegree (1 : (ZMod p)[X]).natDegree := natDegree_sub_le _ _
        _ ≤ max (g.natDegree - 1) 0 := max_le_max (natDegree_polyDeriv_le g) (by simp)
        _ = g.natDegree - 1 := max_eq_left (Nat.zero_le _)
    have hps_le : p - s ≤ g.natDegree - 1 := by
      obtain ⟨Q, hQ⟩ := hh₁_dvd_deriv
      have hQne : Q ≠ 0 := fun h0 => hderiv_ne0 (by rw [hQ, h0, mul_zero])
      have h1 : h₁.natDegree ≤ (polyDeriv g - 1).natDegree := by
        rw [hQ, hh₁_monic.natDegree_mul' hQne]; exact Nat.le_add_right _ _
      omega
    have hN_eq : N = d := by omega
    have hg_deg : g.natDegree = d := by omega
    have hs_eq : s = d := by omega
    have hps_eq : p - s = d - 1 := by omega
    -- Step 4: Exact differential identity (h₀^2)' = X^p - X + C lam * h₀
    set α : ZMod p := g.leadingCoeff
    have hα_ne0 : α ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne0
    have hg_eq_h₀ : g = C α * h₀ :=
      poly_eq_C_mul_of_monic_dvd_eq_deg hh₀_monic hh₀_dvd_g hg_ne0 (by omega)
    have hh₀_h₁_eq : h₀ * (h₁ - C α) = X ^ p - X := by
      linear_combination -hh_eq_prod - hg_eq + hg_eq_h₀
    have hderiv_coeff : (polyDeriv g - 1).coeff (d - 1) = α * (d : ZMod p) := by
      rw [coeff_sub, coeff_polyDeriv, coeff_one, ite_eq_right (by omega : d - 1 ≠ 0), sub_zero]
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1]
      dsimp [α]; rw [leadingCoeff, hg_deg]
    have hderiv_deg : (polyDeriv g - 1).natDegree = d - 1 := by
      refine le_antisymm (by omega) ?_
      exact le_natDegree_of_ne_zero (by rw [hderiv_coeff]; exact mul_ne_zero hα_ne0 hd_ne0)
    have hderiv_lc : (polyDeriv g - 1).leadingCoeff = α * (d : ZMod p) := by
      rw [leadingCoeff, hderiv_deg, hderiv_coeff]
    have hderiv_eq_h₁ : C α * polyDeriv h₀ - 1 = C (α * (d : ZMod p)) * h₁ := by
      have h1 := poly_eq_C_mul_of_monic_dvd_eq_deg hh₁_monic hh₁_dvd_deriv hderiv_ne0 (by omega)
      rw [hderiv_lc] at h1
      rw [hg_eq_h₀, polyDeriv_C_mul] at h1
      exact h1
    set lam : ZMod p := α + 2 * α⁻¹
    have hdiff_id : polyDeriv (h₀ ^ 2) = (X ^ p - X) + C lam * h₀ := by
      have hmul : C (2 * α⁻¹) * (C α * polyDeriv h₀ - 1) =
          C (2 * α⁻¹) * (C (α * (d : ZMod p)) * h₁) := congr_arg (C (2 * α⁻¹) * ·) hderiv_eq_h₁
      have h2h₀' : C 2 * polyDeriv h₀ = (h₁ - C α) + C lam := by
        have hL : C (2 * α⁻¹) * (C α * polyDeriv h₀ - 1) = C 2 * polyDeriv h₀ - C (2 * α⁻¹) := by
          rw [mul_sub, ← mul_assoc, ← map_mul, mul_one]
          congr 2
          rw [mul_assoc, inv_mul_cancel₀ hα_ne0, mul_one]
        have hR : C (2 * α⁻¹) * (C (α * (d : ZMod p)) * h₁) = h₁ := by
          rw [← mul_assoc, ← map_mul]
          have hc : 2 * α⁻¹ * (α * (d : ZMod p)) = 1 := by
            calc 2 * α⁻¹ * (α * (d : ZMod p)) = (2 * (d : ZMod p)) * (α⁻¹ * α) := by ring
              _ = 1 * 1 := by rw [h2d_mod, inv_mul_cancel₀ hα_ne0]
              _ = 1 := mul_one 1
          rw [hc, C_1, one_mul]
        rw [hL, hR] at hmul
        have hC_lam : C lam = C α + C (2 * α⁻¹) := map_add C α (2 * α⁻¹)
        linear_combination hmul - hC_lam
      rw [polyDeriv_sq]
      calc C 2 * h₀ * polyDeriv h₀ = h₀ * (C 2 * polyDeriv h₀) := by ring
        _ = h₀ * ((h₁ - C α) + C lam) := by rw [h2h₀']
        _ = h₀ * (h₁ - C α) + C lam * h₀ := by ring
        _ = (X ^ p - X) + C lam * h₀ := by rw [hh₀_h₁_eq]
    -- Step 5: Shift P(X) = h₀(X + γ) so [X^(d-1)] P = 0
    set γ : ZMod p := -(d : ZMod p)⁻¹ * h₀.coeff (d - 1)
    set P : (ZMod p)[X] := polyShift γ h₀
    have hP_diff : polyDeriv (P ^ 2) = (X ^ p - X) + C lam * P := by
      have hcomp_sq : P ^ 2 = polyShift γ (h₀ ^ 2) := (polyShift_pow γ h₀ 2).symm
      rw [hcomp_sq, polyDeriv_polyShift, hdiff_id, polyShift_add, polyShift_sub,
        polyShift_pow, polyShift_mul, polyShift_X, polyShift_C, X_add_C_pow_prime p γ]
      ring
    have hP_md := polyShift_monic_deg γ hh₀_monic
    have hP_monic : P.Monic := hP_md.1
    have hP_deg : P.natDegree = d := by rw [hP_md.2, hh₀_deg, hs_eq]
    have hP_c_sub1 : P.coeff (d - 1) = 0 := by
      have hsum : h₀ = ∑ k ∈ Finset.range (d + 1), C (h₀.coeff k) * X ^ k := by
        conv_lhs => rw [h₀.as_sum_range_C_mul_X_pow, hh₀_deg, hs_eq]
      have hP_sum : P = ∑ k ∈ Finset.range (d + 1), C (h₀.coeff k) * (X + C γ) ^ k := by
        dsimp [P, polyShift]
        conv_lhs => rw [hsum]
        rw [eval₂_finsetSum]
        refine Finset.sum_congr rfl (fun k _ => by simp [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X])
      rw [hP_sum, finsetSum_coeff]
      have hsplit : Finset.range (d + 1) = insert d (insert (d - 1) (Finset.range (d - 1))) := by
        have h1 : Finset.range (d + 1) = insert d (Finset.range d) := Finset.range_add_one
        have h2 : Finset.range d = insert (d - 1) (Finset.range (d - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
          exact Finset.range_add_one
        rw [h1, h2]
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hrest : ∑ k ∈ Finset.range (d - 1),
        (C (h₀.coeff k) * (X + C γ) ^ k).coeff (d - 1) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        refine coeff_eq_zero_of_natDegree_lt ?_
        calc (C (h₀.coeff k) * (X + C γ) ^ k).natDegree
            ≤ (C (h₀.coeff k)).natDegree + ((X + C γ) ^ k).natDegree := natDegree_mul_le
          _ = k := by rw [natDegree_C, zero_add, (monic_X_add_C γ).natDegree_pow,
            natDegree_X_add_C, mul_one]
          _ < d - 1 := hk
      rw [hrest, add_zero]
      have hcd : h₀.coeff d = 1 := by rw [← hs_eq, ← hh₀_deg]; exact hh₀_monic.leadingCoeff
      have hc_d1 : ((X + C γ) ^ (d - 1)).coeff (d - 1) = 1 := by
        have hM := (monic_X_add_C γ).pow (d - 1)
        have hD : ((X + C γ) ^ (d - 1)).natDegree = d - 1 := by
          rw [(monic_X_add_C γ).natDegree_pow, natDegree_X_add_C, mul_one]
        exact (congr_arg ((X + C γ) ^ (d - 1)).coeff hD.symm).trans hM.leadingCoeff
      have hc_d : ((X + C γ) ^ d).coeff (d - 1) = (d : ZMod p) * γ := by
        rw [add_pow, finsetSum_coeff]
        rw [Finset.sum_eq_single (d - 1)]
        · rw [show d - (d - 1) = 1 by omega, pow_one, ← Nat.choose_symm (by omega : d - 1 ≤ d),
            show d - (d - 1) = 1 by omega, Nat.choose_one_right, ← C_eq_natCast, mul_assoc,
            ← map_mul, mul_comm (X ^ (d - 1)), coeff_C_mul, coeff_X_pow_self, mul_one, mul_comm]
        · intro k hk hne
          rw [Finset.mem_range] at hk
          rw [mul_assoc, ← map_pow, ← C_eq_natCast, ← map_mul, mul_comm (X ^ k), coeff_C_mul,
            coeff_X_pow, ite_eq_right hne.symm, mul_zero]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
      rw [coeff_C_mul, hcd, one_mul, hc_d, coeff_C_mul, hc_d1, mul_one]
      dsimp [γ]
      calc (d : ZMod p) * (-(d : ZMod p)⁻¹ * h₀.coeff (d - 1)) + h₀.coeff (d - 1)
          = -((d : ZMod p) * (d : ZMod p)⁻¹) * h₀.coeff (d - 1) + h₀.coeff (d - 1) := by ring
        _ = -1 * h₀.coeff (d - 1) + h₀.coeff (d - 1) := by rw [mul_inv_cancel₀ hd_ne0]
        _ = 0 := by ring
    set R : (ZMod p)[X] := P - X ^ d
    have hP_eq_R : P = X ^ d + R := by dsimp [R]; ring
    have hR_deg_le : R.natDegree ≤ d - 2 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [R]
      rw [coeff_sub]
      by_cases hkd : k = d
      · subst hkd
        have h1 : P.coeff d = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
        rw [h1, coeff_X_pow_self, sub_self]
      · by_cases hkd1 : k = d - 1
        · subst hkd1
          rw [hP_c_sub1, coeff_X_pow, ite_eq_right (by omega), sub_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k),
            coeff_X_pow, ite_eq_right (by omega), sub_zero]
    have hR_eq : polyDeriv (C 2 * X ^ d * R + R ^ 2) = C lam * X ^ d + C lam * R - X := by
      have hsq : P ^ 2 = X ^ (p + 1) + (C 2 * X ^ d * R + R ^ 2) := by
        rw [hP_eq_R, add_sq, ← pow_mul, mul_comm d 2, hd_eq]
        have hC2 : (2 : (ZMod p)[X]) = C 2 := (map_ofNat C 2).symm
        rw [hC2]; ring
      have hderiv_p1 : polyDeriv (X ^ (p + 1) : (ZMod p)[X]) = X ^ p := by
        rw [polyDeriv_X_pow, Nat.add_sub_cancel, Nat.cast_add, ZMod.natCast_self, zero_add,
          Nat.cast_one, C_1, one_mul]
      rw [hsq, polyDeriv_add, hderiv_p1, hP_eq_R] at hP_diff
      linear_combination hP_diff
    have hR_deg1 : R.natDegree ≤ 1 := by
      by_contra hge2
      push Not at hge2
      set r := R.natDegree
      have hr2 : 2 ≤ r := hge2
      have hR_ne0 : R ≠ 0 := fun h0 => by
        have hr0 : r = 0 := by dsimp [r]; rw [h0, natDegree_zero]
        omega
      have hdeg_R2 : (R ^ 2).natDegree < d + r := by
        calc (R ^ 2).natDegree ≤ 2 * r := natDegree_pow_le
          _ < d + r := by omega
      have hcoeff_dr : (C 2 * X ^ d * R + R ^ 2).coeff (d + r) = 2 * R.leadingCoeff := by
        rw [coeff_add, coeff_eq_zero_of_natDegree_lt hdeg_R2, add_zero, mul_assoc, coeff_C_mul,
          add_comm d r, coeff_X_pow_mul, leadingCoeff]
      have hderiv_dr : (polyDeriv (C 2 * X ^ d * R + R ^ 2)).coeff (d + r - 1) =
          2 * R.leadingCoeff * ((d + r : ℕ) : ZMod p) := by
        rw [coeff_polyDeriv, show d + r - 1 + 1 = d + r by omega, hcoeff_dr]
      have hRHS_0 : (C lam * X ^ d + C lam * R - X).coeff (d + r - 1) = 0 := by
        refine coeff_eq_zero_of_natDegree_lt ?_
        calc (C lam * X ^ d + C lam * R - X).natDegree
            ≤ max (C lam * X ^ d + C lam * R).natDegree X.natDegree := natDegree_sub_le _ _
          _ ≤ max (max (C lam * X ^ d).natDegree (C lam * R).natDegree) 1 :=
              max_le_max (natDegree_add_le _ _) natDegree_X_le
          _ ≤ max (max d (d - 2)) 1 := by
              refine max_le_max (max_le_max ?_ ?_) le_rfl
              · calc (C lam * X ^ d).natDegree ≤ (C lam).natDegree + (X ^ d).natDegree :=
                  natDegree_mul_le
                  _ = d := by simp
              · calc (C lam * R).natDegree ≤ (C lam).natDegree + R.natDegree := natDegree_mul_le
                  _ ≤ d - 2 := by simpa using hR_deg_le
          _ < d + r - 1 := by omega
      rw [hR_eq, hRHS_0] at hderiv_dr
      have hdr_ne0 : ((d + r : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ d + r := (ZMod.natCast_eq_zero_iff _ _).mp hz
        have := Nat.le_of_dvd (by omega : 0 < d + r) hdvd
        omega
      have hne0 : 2 * R.leadingCoeff * ((d + r : ℕ) : ZMod p) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h2_ne0 (leadingCoeff_ne_zero.mpr hR_ne0)) hdr_ne0
      exact hne0 hderiv_dr.symm
    set a : ZMod p := R.coeff 1
    set b : ZMod p := R.coeff 0
    have hR_form : R = C a * X + C b := by
      ext k
      rcases k with _ | _ | k
      · simp [b]
      · simp [a]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 2)]
        simp
    have hR_eq' : C (3 * a) * X ^ d + C b * X ^ (d - 1) + C (2 * a ^ 2) * X + C (2 * a * b) =
        C lam * X ^ d + C (lam * a - 1) * X + C (lam * b) := by
      have hLHS : polyDeriv (C 2 * X ^ d * R + R ^ 2) =
          C (3 * a) * X ^ d + C b * X ^ (d - 1) + C (2 * a ^ 2) * X + C (2 * a * b) := by
        rw [hR_form]
        have hexp : C 2 * X ^ d * (C a * X + C b) + (C a * X + C b) ^ 2 =
            C (2 * a) * X ^ (d + 1) + C (2 * b) * X ^ d + C (a ^ 2) * X ^ 2 + C (2 * a * b) * X +
              C (b ^ 2) := by
          simp only [map_mul, map_pow, map_ofNat]; ring
        rw [hexp]
        simp only [polyDeriv_add, polyDeriv_C_mul, polyDeriv_X_pow, polyDeriv_X, polyDeriv_C,
          Nat.add_sub_cancel, mul_one, add_zero]
        have h3 : (2 * a : ZMod p) * ((d + 1 : ℕ) : ZMod p) = 3 * a := by
          push_cast
          calc 2 * a * ((d : ZMod p) + 1) = a * (2 * (d : ZMod p)) + 2 * a := by ring
            _ = a * 1 + 2 * a := by rw [h2d_mod]
            _ = 3 * a := by ring
        have h1 : (2 * b : ZMod p) * (d : ZMod p) = b := by
          calc 2 * b * (d : ZMod p) = b * (2 * (d : ZMod p)) := by ring
            _ = b * 1 := by rw [h2d_mod]
            _ = b := mul_one b
        have hC3 : C (2 * a) * (C ((d + 1 : ℕ) : ZMod p) * X ^ d) = C (3 * a) * X ^ d := by
          rw [← mul_assoc, ← map_mul, h3]
        have hC1 : C (2 * b) * (C (d : ZMod p) * X ^ (d - 1)) = C b * X ^ (d - 1) := by
          rw [← mul_assoc, ← map_mul, h1]
        have hC2a : C (a ^ 2) * (C ((2 : ℕ) : ZMod p) * X ^ (2 - 1)) = C (2 * a ^ 2) * X := by
          rw [← mul_assoc, ← map_mul, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat,
            mul_comm (a ^ 2) 2]
        rw [hC3, hC1, hC2a]
      have hRHS : C lam * X ^ d + C lam * R - X =
          C lam * X ^ d + C (lam * a - 1) * X + C (lam * b) := by
        rw [hR_form, map_sub, map_mul, map_mul, map_one]; ring
      rw [← hLHS, ← hRHS]
      exact hR_eq
    have hb0 : b = 0 := by
      have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff (d - 1)) hR_eq'
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        ite_eq_right (by omega : d - 1 ≠ d), ite_true, ite_eq_right (by omega : d - 1 ≠ 1),
        ite_eq_right (by omega : d - 1 ≠ 0)] at hc
      simpa using hc
    have hlam : lam = 3 * a := by
      have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff d) hR_eq'
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        ite_true, ite_eq_right (by omega : d ≠ d - 1), ite_eq_right (by omega : d ≠ 1),
        ite_eq_right (by omega : d ≠ 0)] at hc
      simpa using hc.symm
    have ha2 : a ^ 2 = 1 := by
      have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff 1) hR_eq'
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        ite_eq_right (by omega : 1 ≠ d), ite_eq_right (by omega : 1 ≠ d - 1), ite_true,
        ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hc
      simp only [mul_zero, zero_add, add_zero, mul_one, hlam] at hc
      linear_combination -hc
    have hP_factor : P = X * (X ^ (d - 1) + C a) := by
      rw [hP_eq_R, hR_form, hb0, C_0, add_zero]
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ]
      ring
    -- Step 6: Factor h₁(X + γ) and dichotomy on α ∈ {a, 2*a}
    have hh₁_comp : polyShift γ h₁ = X ^ (d - 1) + C (α - a) := by
      have h1 : P * (polyShift γ h₁ - C α) = X ^ p - X := by
        have hcomp := congr_arg (polyShift γ) hh₀_h₁_eq
        rw [polyShift_mul, polyShift_sub, polyShift_sub, polyShift_pow, polyShift_X, polyShift_C,
          X_add_C_pow_prime p γ] at hcomp
        linear_combination hcomp
      have h2 : X ^ p - X = P * (X ^ (d - 1) - C a) := by
        rw [hP_factor]
        have hsq : (X ^ (d - 1) + C a) * (X ^ (d - 1) - C a) = X ^ (p - 1) - 1 := by
          have hexp : (d - 1) * 2 = p - 1 := by omega
          calc (X ^ (d - 1) + C a) * (X ^ (d - 1) - C a)
              = (X ^ (d - 1)) ^ 2 - (C a) ^ 2 := by ring
            _ = X ^ ((d - 1) * 2) - C (a ^ 2) := by rw [← pow_mul, ← map_pow]
            _ = X ^ (p - 1) - 1 := by rw [hexp, ha2, C_1]
        rw [mul_assoc, hsq, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have hP_ne0 : P ≠ 0 := hP_monic.ne_zero
      have hcancel : polyShift γ h₁ - C α = X ^ (d - 1) - C a :=
        mul_left_cancel₀ hP_ne0 (h1.trans h2)
      rw [map_sub]
      linear_combination hcancel
    have hα_cases : α = a ∨ α = 2 * a := by
      have hmul : (α - a) * (α - 2 * a) = 0 := by
        have h0 : α * (α + 2 * α⁻¹) = α * (3 * a) := by rw [← hlam]
        have h1 : α ^ 2 + 2 = 3 * a * α := by
          have : α * (2 * α⁻¹) = 2 := by rw [mul_left_comm, mul_inv_cancel₀ hα_ne0, mul_one]
          linear_combination h0 - this
        linear_combination h1 + 2 * ha2
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    rcases hα_cases with hαa | hα2
    · -- α = a: h₁ = (X - C γ)^(d - 1), so m γ = d, killed by Lemma 3.1!
      rw [hαa, sub_self, C_0, add_zero] at hh₁_comp
      have hh₁_eq : h₁ = (X - C γ) ^ (d - 1) := by
        have hcomp := congr_arg (polyShift (-γ)) hh₁_comp
        rw [polyShift_neg_cancel, polyShift_pow, polyShift_X, map_neg, ← sub_eq_add_neg] at hcomp
        exact hcomp
      have hmγ : m γ = d := by
        have hne_c : ∀ c : ZMod p, c ≠ γ → m c ≤ 1 := by
          intro c hc
          by_contra hge2
          push Not at hge2
          have hcA : c ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
          have hdvd_c : (X - C c) ∣ h₁ := by
            have h1 : (X - C c) ^ (m c - 1) ∣ h₁ :=
              Finset.dvd_prod_of_mem (fun x => (X - C x) ^ (m x - 1)) hcA
            exact dvd_trans (dvd_pow_self _ (by omega : m c - 1 ≠ 0)) h1
          have heval : h₁.eval c = 0 := (poly_dvd_iff_isRoot h₁ c).mp hdvd_c
          rw [hh₁_eq, eval_pow, eval_sub, eval_X, eval_C] at heval
          exact hc (sub_eq_zero.mp (eq_zero_of_pow_eq_zero heval))
        have hγA : γ ∈ A := by
          by_contra hnot
          have hdeg0 : h₁.natDegree = 0 := by
            have h1 : h₁ = 1 := Finset.prod_eq_one (fun c hc => by
              have hcne : c ≠ γ := fun h => hnot (h ▸ hc)
              have hle := hne_c c hcne
              have hge := (Finset.mem_filter.mp hc).2
              rw [show m c - 1 = 0 by omega, pow_zero])
            rw [h1, natDegree_one]
          omega
        have hsum_deg : m γ - 1 = d - 1 := by
          have h1 : h₁ = (X - C γ) ^ (m γ - 1) := by
            dsimp [h₁]
            rw [Finset.prod_eq_single γ]
            · intro c hc hcne
              have hle := hne_c c hcne
              have hge := (Finset.mem_filter.mp hc).2
              rw [show m c - 1 = 0 by omega, pow_zero]
            · intro hnot; exact absurd hγA hnot
          have h2 : h₁.natDegree = m γ - 1 := by
            rw [h1, (monic_X_sub_C γ).natDegree_pow, natDegree_X_sub_C, mul_one]
          omega
        have hmγ_ge1 : 1 ≤ m γ := (Finset.mem_filter.mp hγA).2
        omega
      have hline_card : (letI := Classical.decPred (OnLine (some y₀) γ);
          (S'.filter (fun pt => OnLine (some y₀) γ pt)).card) = d := by
        classical
        rw [← hmγ]
        dsimp [m]
        refine Finset.card_bij (fun pt _ => pt.1) ?_ ?_ ?_
        · intro pt hpt
          have h1 := (Finset.mem_filter.mp hpt).1
          have h2 := (Finset.mem_filter.mp hpt).2
          rw [hS'_eq, Finset.mem_image] at h1
          rcases h1 with ⟨x, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        · intro pt₁ hpt₁ pt₂ hpt₂ hfst
          exact hfst_inj (Finset.mem_filter.mp hpt₁).1 (Finset.mem_filter.mp hpt₂).1 hfst
        · intro x hx
          exact ⟨(x, f x), Finset.mem_filter.mpr
            ⟨by rw [hS'_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x),
             (Finset.mem_filter.mp hx).2⟩, rfl⟩
      have hbound := card_determinedDirs_ge_of_line hS'nc (some y₀) γ
      rw [hline_card] at hbound
      change d + 1 ≤ N at hbound
      omega
    · -- α = 2*a: h₁(X + γ) = X^(d-1) + C a is squarefree, so ∀ c, m c ≤ 2!
      rw [hα2, show 2 * a - a = a by ring] at hh₁_comp
      have hm_le2 : ∀ c : ZMod p, m c ≤ 2 := by
        intro c
        by_contra hge3
        push Not at hge3
        have hcA : c ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
        have hsq_dvd : (X - C c) ^ 2 ∣ h₁ :=
          dvd_trans (pow_dvd_pow (X - C c) (by omega : 2 ≤ m c - 1))
            (Finset.dvd_prod_of_mem (fun x => (X - C x) ^ (m x - 1)) hcA)
        have hcomp_dvd : (X - C (c - γ)) ^ 2 ∣ (X ^ (d - 1) + C a) := by
          have hd := polyShift_dvd γ hsq_dvd
          rw [hh₁_comp, polyShift_pow, polyShift_sub, polyShift_X, polyShift_C] at hd
          have hlin : X + C γ - C c = X - C (c - γ) := by rw [map_sub]; ring
          rwa [hlin] at hd
        have hroot1 : (X ^ (d - 1) + C a : (ZMod p)[X]).eval (c - γ) = 0 :=
          (poly_dvd_iff_isRoot _ _).mp (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hcomp_dvd)
        have hroot2 : (polyDeriv (X ^ (d - 1) + C a : (ZMod p)[X])).eval (c - γ) = 0 :=
          (poly_dvd_iff_isRoot _ _).mp (by
            simpa using pow_sub_one_dvd_polyDeriv hcomp_dvd)
        rw [polyDeriv_add, polyDeriv_X_pow, polyDeriv_C, add_zero, eval_mul, eval_C, eval_pow,
          eval_X] at hroot2
        have hd1_ne0 : ((d - 1 : ℕ) : ZMod p) ≠ 0 := by
          intro hz
          have hdvd : p ∣ d - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
          have := Nat.le_of_dvd (by omega : 0 < d - 1) hdvd
          omega
        have hcg0 : c - γ = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hroot2).resolve_left hd1_ne0)
        rw [eval_add, eval_pow, eval_X, eval_C, hcg0, zero_pow (by omega), zero_add] at hroot1
        rw [hroot1] at ha2
        simp at ha2
      refine ⟨hN_eq, ?_⟩
      have hterm : ∀ c : ZMod p, m c * (m c - 1) = 2 * (m c - 1) := by
        intro c
        have hle := hm_le2 c
        interval_cases (m c) <;> rfl
      change ∑ c : ZMod p, m c * (m c - 1) = p - 1
      rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.mul_sum]
      have hsub_sum : ∑ c : ZMod p, (m c - 1) = ∑ c ∈ A, (m c - 1) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ A) ?_
        intro c _ hcA
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hcA
        omega
      rw [hsub_sum]
      have hadd : ∑ c ∈ A, (m c - 1) + s = ∑ c ∈ A, m c := by
        have h1 : ∑ c ∈ A, (m c - 1) + ∑ _c ∈ A, 1 = ∑ c ∈ A, ((m c - 1) + 1) :=
          (Finset.sum_add_distrib).symm
        rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl (fun c hc => ?_)
        have := (Finset.mem_filter.mp hc).2
        omega
      omega
  -- Step 6 (Finale): Double-count ordered pairs (a₁, a₂) ∈ (ZMod p)² with a₁ ≠ a₂
  let offDiag : Finset (ZMod p × ZMod p) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun ab => ab.1 ≠ ab.2)
  have hoff_card : offDiag.card = p * (p - 1) := by
    have hdiag :
      (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p)).filter (fun ab => ab.1 = ab.2) =
        Finset.univ.image (fun a : ZMod p => (a, a)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p))) (p := fun ab => ab.1 = ab.2)
    rw [hdiag, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h),
      Finset.card_product, Finset.card_univ, ZMod.card p] at hadd
    have hmul : p * p - p = p * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hoff_eq : offDiag =
      (Finset.univ ×ˢ Finset.univ : Finset (ZMod p × ZMod p)).filter (fun ab => ¬ ab.1 = ab.2) :=
      rfl
    rw [hoff_eq]
    omega
  let slopeOf : ZMod p × ZMod p → ZMod p := fun ab => (f ab.1 - f ab.2) * (ab.1 - ab.2)⁻¹
  have hmaps : ∀ ab ∈ offDiag, slopeOf ab ∈ D := by
    intro ⟨a₁, a₂⟩ hab
    have hne : a₁ ≠ a₂ := (Finset.mem_filter.mp hab).2
    have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, mem_determinedDirs, DeterminesDir]
    refine ⟨(a₁, f a₁), ?_, (a₂, f a₂), ?_, fun h => hne (congr_arg Prod.fst h), ?_⟩
    · rw [hS'_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a₁)
    · rw [hS'_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a₂)
    · dsimp [slopeOf]
      rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
  have hfibre_y : ∀ y₀ ∈ D,
      (offDiag.filter (fun ab => slopeOf ab = y₀)).card = p - 1 := by
    intro y₀ hy₀
    have hcnt := (hpair_count_y y₀ hy₀).2
    rw [← hcnt]
    have hpart : (offDiag.filter (fun ab => slopeOf ab = y₀)).card =
        ∑ c : ZMod p, ((offDiag.filter (fun ab => slopeOf ab = y₀)).filter
          (fun ab => f ab.1 - y₀ * ab.1 = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun ab : ZMod p × ZMod p => f ab.1 - y₀ * ab.1)
        (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    set F : Finset (ZMod p) := Finset.univ.filter (fun a : ZMod p => f a - y₀ * a = c)
    have heq_set : (offDiag.filter (fun ab => slopeOf ab = y₀)).filter
        (fun ab => f ab.1 - y₀ * ab.1 = c) = (F ×ˢ F).filter (fun ab => ab.1 ≠ ab.2) := by
      ext ⟨a₁, a₂⟩
      simp only [offDiag, F, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hne, hsl⟩, hc1⟩
        have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
        have hdiff : f a₁ - f a₂ = y₀ * (a₁ - a₂) := by
          dsimp [slopeOf] at hsl
          rw [← hsl, mul_assoc, inv_mul_cancel₀ hsub, mul_one]
        exact ⟨⟨hc1, by linear_combination hc1 - hdiff⟩, hne⟩
      · rintro ⟨⟨hc1, hc2⟩, hne⟩
        have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
        have hsl : slopeOf (a₁, a₂) = y₀ := by
          dsimp [slopeOf]
          have hdiff : f a₁ - f a₂ = y₀ * (a₁ - a₂) := by linear_combination hc1 - hc2
          rw [hdiff, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
        exact ⟨⟨hne, hsl⟩, hc1⟩
    rw [heq_set]
    have hdiagF : (F ×ˢ F).filter (fun ab => ab.1 = ab.2) = F.image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
    have hadd := Finset.card_filter_add_card_filter_not
      (s := F ×ˢ F) (p := fun ab : ZMod p × ZMod p => ab.1 = ab.2)
    rw [hdiagF, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h),
      Finset.card_product] at hadd
    have hmul : F.card * F.card - F.card = F.card * (F.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    change ((F ×ˢ F).filter (fun ab => ¬ ab.1 = ab.2)).card = F.card * (F.card - 1)
    omega
  have htotal := Finset.card_eq_sum_card_fiberwise (f := slopeOf) (s := offDiag) (t := D) hmaps
  rw [hoff_card] at htotal
  have hsum_val : ∑ y₀ ∈ D, (offDiag.filter (fun ab => slopeOf ab = y₀)).card = D.card * (p - 1) :=
    by
    rw [Finset.sum_congr rfl (fun y₀ hy₀ => hfibre_y y₀ hy₀), Finset.sum_const, smul_eq_mul]
  rw [hsum_val, hD_card] at htotal
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [hD_card]; omega : 0 < D.card)
  have hNd := (hpair_count_y y₀ hy₀).1
  rw [hNd] at htotal
  have hpd : p = d := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) htotal
  omega

end BhuniaGoodSlopes

/-!
# Part IV: Question 11.2 for ALL `n = 3 * p * q` (`3 < p < q` odd primes, `q ≥ 2 * p - 3`)

Proves:
- Lemma 4.1: General CRT Reduction, Column/Row Projections, and Collinear-Line Intersections
  for `n = m * q` (`m.Coprime q`, `q` prime) — also reused by Part V (`n = 25 * q`)
- Lemma 4.2: General Small-Row Lemma over `ZMod (p₁ * p₂)²` & Corollary 4.2a (`3 * p`)
- Lemma 4.3: Cross-Pigeonhole, Case A Elimination, and Reduction to Case B
- Lemma 4.4: Unified Elimination of Case B (Subcases B3, B2, B1 Cases I & II) for ALL `p ≥ 5`
- Theorem 4.5: Gap Bound for all `n = 3 * p * q` (`3 < p < q` primes, `2 * p - 3 ≤ q`),
  plus explicit corollaries for `n = 105, 165, 231`
-/

namespace BhuniaGoodSlopes

open Finset

/-! ## Lemma 4.1: General CRT Reduction & Fibre Projections for `n = m * q` -/

/-- Explicit CRT equivalence on unit groups `(ZMod (a * b))ˣ ≃ (ZMod a)ˣ × (ZMod b)ˣ`. -/
def unitsCRT {a b : ℕ} (hcop : a.Coprime b) : (ZMod (a * b))ˣ ≃ (ZMod a)ˣ × (ZMod b)ˣ :=
  let e := ZMod.chineseRemainder hcop
  { toFun := fun u =>
      (⟨(e u.val).1, (e u.inv).1,
        by rw [← Prod.fst_mul, ← map_mul, u.val_inv, map_one]; rfl,
        by rw [← Prod.fst_mul, ← map_mul, u.inv_val, map_one]; rfl⟩,
       ⟨(e u.val).2, (e u.inv).2,
        by rw [← Prod.snd_mul, ← map_mul, u.val_inv, map_one]; rfl,
        by rw [← Prod.snd_mul, ← map_mul, u.inv_val, map_one]; rfl⟩)
    invFun := fun uv =>
      ⟨e.symm (uv.1.val, uv.2.val), e.symm (uv.1.inv, uv.2.inv),
       by rw [← map_mul]; simp,
       by rw [← map_mul]; simp⟩
    left_inv := fun u => by
      apply Units.ext
      dsimp only
      exact e.symm_apply_apply u.val
    right_inv := fun uv => by
      apply Prod.ext <;> apply Units.ext <;> simp [e] }

lemma unitsCRT_fst_val {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod (a * b))ˣ) :
    ((unitsCRT hcop u).1 : ZMod a) = (ZMod.chineseRemainder hcop (u : ZMod (a * b))).1 := rfl

lemma unitsCRT_snd_val {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod (a * b))ˣ) :
    ((unitsCRT hcop u).2 : ZMod b) = (ZMod.chineseRemainder hcop (u : ZMod (a * b))).2 := rfl

lemma unitsCRT_symm_val {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod a)ˣ) (v : (ZMod b)ˣ) :
    (((unitsCRT hcop).symm (u, v) : (ZMod (a * b))ˣ) : ZMod (a * b)) =
      (ZMod.chineseRemainder hcop).symm ((u : ZMod a), (v : ZMod b)) := rfl

lemma crt_unitsCRT_symm_val {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod a)ˣ) (v : (ZMod b)ˣ) :
    ZMod.chineseRemainder hcop (((unitsCRT hcop).symm (u, v) : (ZMod (a * b))ˣ) : ZMod (a * b)) =
      ((u : ZMod a), (v : ZMod b)) := by
  rw [unitsCRT_symm_val, RingEquiv.apply_symm_apply]

/-- Missing unit pairs `M ⊆ (ZMod m)ˣ × (ZMod q)ˣ` where `(g₁ + α s, g₂ + γ t)` fails to be
bijective. -/
noncomputable def MissingUnits {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    Finset ((ZMod m)ˣ × (ZMod q)ˣ) := by
  classical
  exact Finset.univ.filter (fun αγ =>
    ¬ Function.Bijective (fun st : ZMod m × ZMod q =>
      (g₁ st + (αγ.1 : ZMod m) * st.1, g₂ st + (αγ.2 : ZMod q) * st.2)))

@[simp]
lemma mem_MissingUnits {m q : ℕ} [NeZero m] [NeZero q]
    {g₁ : ZMod m × ZMod q → ZMod m} {g₂ : ZMod m × ZMod q → ZMod q}
    {αγ : (ZMod m)ˣ × (ZMod q)ˣ} :
    αγ ∈ MissingUnits g₁ g₂ ↔
      ¬ Function.Bijective (fun st : ZMod m × ZMod q =>
        (g₁ st + (αγ.1 : ZMod m) * st.1, g₂ st + (αγ.2 : ZMod q) * st.2)) := by
  classical
  simp [MissingUnits]

/-- Row slice `M_α = {γ ∈ (ZMod q)ˣ | (α, γ) ∈ M}`. -/
noncomputable def missingRow {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (α : (ZMod m)ˣ) : Finset (ZMod q)ˣ := by
  classical
  exact Finset.univ.filter (fun γ => (α, γ) ∈ MissingUnits g₁ g₂)

@[simp]
lemma mem_missingRow {m q : ℕ} [NeZero m] [NeZero q]
    {g₁ : ZMod m × ZMod q → ZMod m} {g₂ : ZMod m × ZMod q → ZMod q}
    {α : (ZMod m)ˣ} {γ : (ZMod q)ˣ} :
    γ ∈ missingRow g₁ g₂ α ↔ (α, γ) ∈ MissingUnits g₁ g₂ := by
  classical
  simp [missingRow]

/-- Column slice `M^γ = {α ∈ (ZMod m)ˣ | (α, γ) ∈ M}`. -/
noncomputable def missingCol {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (γ : (ZMod q)ˣ) : Finset (ZMod m)ˣ := by
  classical
  exact Finset.univ.filter (fun α => (α, γ) ∈ MissingUnits g₁ g₂)

@[simp]
lemma mem_missingCol {m q : ℕ} [NeZero m] [NeZero q]
    {g₁ : ZMod m × ZMod q → ZMod m} {g₂ : ZMod m × ZMod q → ZMod q}
    {α : (ZMod m)ˣ} {γ : (ZMod q)ˣ} :
    α ∈ missingCol g₁ g₂ γ ↔ (α, γ) ∈ MissingUnits g₁ g₂ := by
  classical
  simp [missingCol]

lemma card_MissingUnits_eq_sum_rows {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    (MissingUnits g₁ g₂).card = ∑ α : (ZMod m)ˣ, (missingRow g₁ g₂ α).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, mem_missingRow] at hx ⊢
    rcases hx with ⟨hmem, rfl⟩
    exact hmem
  · intro x hx y hy hxy
    simp only [Finset.mem_filter] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  · intro γ hγ
    refine ⟨(α, γ), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_missingRow] at hγ ⊢
    exact ⟨hγ, trivial⟩

lemma card_MissingUnits_eq_sum_cols {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    (MissingUnits g₁ g₂).card = ∑ γ : (ZMod q)ˣ, (missingCol g₁ g₂ γ).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, mem_missingCol] at hx ⊢
    rcases hx with ⟨hmem, rfl⟩
    exact hmem
  · intro x hx y hy hxy
    simp only [Finset.mem_filter] at hx hy
    exact Prod.ext hxy (hx.2.trans hy.2.symm)
  · intro α hα
    refine ⟨(α, γ), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_missingCol] at hα ⊢
    exact ⟨hα, trivial⟩

/-- Good units `A(P) = {α ∈ (ZMod m)ˣ | (s, y) ↦ y + α * s is injective on P}` for `P ⊆ (ZMod
m)²`. -/
noncomputable def GoodUnitsOfSet {m : ℕ} [NeZero m] (P : Finset (ZMod m × ZMod m)) :
    Finset (ZMod m)ˣ := by
  classical
  exact Finset.univ.filter (fun α : (ZMod m)ˣ =>
    Set.InjOn (fun xy : ZMod m × ZMod m => xy.2 + (α : ZMod m) * xy.1) (P : Set (ZMod m × ZMod m)))

@[simp]
lemma mem_GoodUnitsOfSet {m : ℕ} [NeZero m] {P : Finset (ZMod m × ZMod m)} {α : (ZMod m)ˣ} :
    α ∈ GoodUnitsOfSet P ↔
      Set.InjOn (fun xy : ZMod m × ZMod m =>
        xy.2 + (α : ZMod m) * xy.1) (P : Set (ZMod m × ZMod m)) := by
  classical
  simp [GoodUnitsOfSet]

/-- Column fibre `Ψ_{γ, c} = {(s, t) | g₂(s, t) + γ * t = c}`. -/
def colFibre {m q : ℕ} [NeZero m] [NeZero q]
    (g₂ : ZMod m × ZMod q → ZMod q) (γ : (ZMod q)ˣ) (c : ZMod q) :
    Finset (ZMod m × ZMod q) :=
  Finset.univ.filter (fun st => g₂ st + (γ : ZMod q) * st.2 = c)

/-- Projected column set `P_{γ, c} = {(s, g₁(s, t)) | (s, t) ∈ Ψ_{γ, c}} ⊆ (ZMod m)²`. -/
def colSet {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (γ : (ZMod q)ˣ) (c : ZMod q) : Finset (ZMod m × ZMod m) :=
  (colFibre g₂ γ c).image (fun st => (st.1, g₁ st))

/-- Row fibre `Φ_{α, r} = {(s, t) | g₁(s, t) + α * s = r}`. -/
def rowFibre {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (α : (ZMod m)ˣ) (r : ZMod m) :
    Finset (ZMod m × ZMod q) :=
  Finset.univ.filter (fun st => g₁ st + (α : ZMod m) * st.1 = r)

/-- Projected row set `S_{α, r} = {(t, g₂(s, t)) | (s, t) ∈ Φ_{α, r}} ⊆ (ZMod q)²`. -/
def rowSet {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (α : (ZMod m)ˣ) (r : ZMod m) : Finset (ZMod q × ZMod q) :=
  (rowFibre g₁ α r).image (fun st => (st.2, g₂ st))


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
