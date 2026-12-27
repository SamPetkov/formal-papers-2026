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

public import Papers.bhunia_good_slopes.Part09

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 10)

Part 10 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-- Sum-of-squares averaging identity for shifted frequency vectors over `ZMod 5`. -/
lemma case3B_sum_sq_lhs (Xu : Finset (ZMod 5 × ZMod 5))
    (M : ZMod 5 × ZMod 5 → ZMod 5 → ℕ)
    (hM_sum : ∀ a ∈ Xu, ∑ i : ZMod 5, M a i = 5)
    (hXu_fst_inj : ∀ a ∈ Xu, ∀ b ∈ Xu, a ≠ b → a.1 ≠ b.1) :
    ∑ j : ZMod 5, ∑ i : ZMod 5, (∑ a ∈ Xu, M a (i - j * a.1)) ^ 2 =
      5 * (∑ a ∈ Xu, ∑ x : ZMod 5, M a x ^ 2) + 25 * Xu.card * (Xu.card - 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hexp_sq : ∀ j i : ZMod 5, (∑ a ∈ Xu, M a (i - j * a.1)) ^ 2 =
      (∑ a ∈ Xu, M a (i - j * a.1) ^ 2) +
      ∑ a ∈ Xu, ∑ b ∈ Xu.erase a, M a (i - j * a.1) * M b (i - j * b.1) := by
    intro j i
    rw [sq, Finset.sum_mul]
    have hstep : ∀ a ∈ Xu, M a (i - j * a.1) * (∑ b ∈ Xu, M b (i - j * b.1)) =
        M a (i - j * a.1) ^ 2 + ∑ b ∈ Xu.erase a, M a (i - j * a.1) * M b (i - j * b.1) := by
      intro a ha
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ ha, sq]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  simp_rw [hexp_sq, Finset.sum_add_distrib]
  congr 1
  · calc ∑ j : ZMod 5, ∑ i : ZMod 5, ∑ a ∈ Xu, M a (i - j * a.1) ^ 2
        = ∑ j : ZMod 5, ∑ a ∈ Xu, ∑ i : ZMod 5, M a (i - j * a.1) ^ 2 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ _j : ZMod 5, ∑ a ∈ Xu, ∑ x : ZMod 5, M a x ^ 2 :=
            Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ =>
              Finset.sum_bij (fun i _ => i - j * a.1) (fun _ _ => Finset.mem_univ _)
                (fun x _ y _ h => sub_left_inj.mp h)
                (fun x _ => ⟨x + j * a.1, Finset.mem_univ _, add_sub_cancel_right x _⟩)
                (fun _ _ => rfl)))
      _ = 5 * ∑ a ∈ Xu, ∑ x : ZMod 5, M a x ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  · have hpair_25 : ∀ a ∈ Xu, ∀ b ∈ Xu.erase a,
        ∑ j : ZMod 5, ∑ i : ZMod 5, M a (i - j * a.1) * M b (i - j * b.1) = 25 := by
      intro a ha b hb
      have hba : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hab1 : a.1 ≠ b.1 := hXu_fst_inj a ha b (Finset.mem_of_mem_erase hb) hba
      have hsub0 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab1.symm
      have hbij : ∑ p : ZMod 5 × ZMod 5, M a (p.2 - p.1 * a.1) * M b (p.2 - p.1 * b.1) =
          ∑ xy : ZMod 5 × ZMod 5, M a xy.1 * M b xy.2 := by
        refine Finset.sum_bij (fun p _ => (p.2 - p.1 * a.1, p.2 - p.1 * b.1))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro p₁ _ p₂ _ h
          have h1 := congr_arg Prod.fst h
          have h2 := congr_arg Prod.snd h
          have hjmul : (b.1 - a.1) * (p₁.1 - p₂.1) = 0 := by linear_combination h1 - h2
          have hj : p₁.1 = p₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hjmul).resolve_left hsub0)
          have hi : p₁.2 = p₂.2 := by linear_combination h1 + a.1 * hj
          exact Prod.ext hj hi
        · intro ⟨x, y⟩ _
          set j₀ : ZMod 5 := (x - y) * (b.1 - a.1)⁻¹
          set i₀ : ZMod 5 := x + j₀ * a.1
          refine ⟨(j₀, i₀), Finset.mem_univ _, Prod.ext (by dsimp [i₀]; ring) ?_⟩
          have hjmul : j₀ * (b.1 - a.1) = x - y := by
            dsimp [j₀]; rw [mul_assoc, inv_mul_cancel₀ hsub0, mul_one]
          dsimp [i₀]; linear_combination -hjmul
      rw [← Fintype.sum_prod_type (f :=
        fun p : ZMod 5 × ZMod 5 => M a (p.2 - p.1 * a.1) * M b (p.2 - p.1 * b.1)),
        hbij, Fintype.sum_prod_type,
        ← Finset.sum_mul_sum, hM_sum a ha, hM_sum b (Finset.mem_of_mem_erase hb)]
      norm_num
    calc ∑ j : ZMod 5, ∑ i : ZMod 5, ∑ a ∈ Xu, ∑ b ∈ Xu.erase a,
            M a (i - j * a.1) * M b (i - j * b.1)
        = ∑ j : ZMod 5, ∑ a ∈ Xu, ∑ i : ZMod 5, ∑ b ∈ Xu.erase a,
            M a (i - j * a.1) * M b (i - j * b.1) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a ∈ Xu, ∑ j : ZMod 5, ∑ i : ZMod 5, ∑ b ∈ Xu.erase a,
            M a (i - j * a.1) * M b (i - j * b.1) := Finset.sum_comm
      _ = ∑ a ∈ Xu, ∑ j : ZMod 5, ∑ b ∈ Xu.erase a, ∑ i : ZMod 5,
            M a (i - j * a.1) * M b (i - j * b.1) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ a ∈ Xu, ∑ b ∈ Xu.erase a, ∑ j : ZMod 5, ∑ i : ZMod 5,
            M a (i - j * a.1) * M b (i - j * b.1) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a ∈ Xu, ∑ _b ∈ Xu.erase a, 25 :=
            Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hpair_25 a ha b hb))
      _ = ∑ _a ∈ Xu, (Xu.card - 1) * 25 := Finset.sum_congr rfl (fun a ha => by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha])
      _ = 25 * Xu.card * (Xu.card - 1) := by rw [Finset.sum_const, smul_eq_mul]; ring

/-- Arithmetic contradiction for Case 3B when `q ≥ 7` is prime and `q ≠ 7` (hence `q ≥ 11`). -/
lemma case3B_arith_ge11 {q mu t rem : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (hne7 : q ≠ 7)
    (hmu2 : 2 ≤ mu) (hmu5 : mu ≤ 5) (ht1 : 1 ≤ t) (hle5 : t + rem ≤ 5)
    (hlin : t * q + rem = 5 * mu)
    (hle_rhs : t * q ^ 2 + rem ≤ 25 * mu + 5 * mu * (mu - 1)) : False := by
  have hq11 : 11 ≤ q := by
    have h8 : q ≠ 8 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 8) hq
    have h9 : q ≠ 9 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 9) hq
    have h10 : q ≠ 10 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 10) hq
    omega
  have ht_le2 : t ≤ 2 := by
    by_contra h3
    have h33 : 3 * 11 ≤ t * q := Nat.mul_le_mul (by omega) hq11
    omega
  interval_cases t
  · simp only [one_mul] at hlin hle_rhs
    interval_cases mu <;> nlinarith
  · interval_cases mu <;> nlinarith

/-- Lemma 5.4 (Case 3B): In the setting of Lemma 5.3, if some coset `C_r` and column `γ₀` satisfy
    `C_r ⊆ M^{γ₀}` and `2 * |M_α| < q - 1` for ALL `α ∈ C_r`, we obtain a contradiction. -/
lemma case3B_sum_of_squares {q : ℕ} [NeZero q] (hq : q.Prime) (hq7 : 7 ≤ q)
    (g₁ : ZMod 25 × ZMod q → ZMod 25) (g₂ : ZMod 25 × ZMod q → ZMod q)
    (hMpos : 1 ≤ (MissingUnits g₁ g₂).card)
    (hMle : (MissingUnits g₁ g₂).card ≤ 19)
    (r : (ZMod 5)ˣ) (γ₀ : (ZMod q)ˣ)
    (hCr_sub : z25Coset r ⊆ missingCol g₁ g₂ γ₀)
    (hCr_small : ∀ α ∈ z25Coset r, 2 * (missingRow g₁ g₂ α).card < q - 1) : False := by
  have : Fact q.Prime := ⟨hq⟩
  have h5p : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨h5p⟩
  obtain ⟨_, _, hcol_good, _, _, hfull_cosets⟩ := elim_type2_cols_25q hq hq7 g₁ g₂ hMpos hMle
  obtain ⟨hc1, hc2, hc3⟩ := col_projection g₁ g₂ γ₀ (hcol_good γ₀)
  -- Every α ∈ C_r has every rowSet collinear, so every fibre size of F_α on Ψ_{γ₀, c} lies in {0,
  -- 1, q}!
  have hfib_01q : ∀ (α : (ZMod 25)ˣ), α ∈ z25Coset r → ∀ (c : ZMod q) (z : ZMod 25),
      ((colSet g₁ g₂ γ₀ c).filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card = 0 ∨
      ((colSet g₁ g₂ γ₀ c).filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card = 1 ∨
      ((colSet g₁ g₂ γ₀ c).filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card = q := by
    intro α hα c z
    have hsm := hCr_small α hα
    have hlt_r : (missingRow g₁ g₂ α).card < (Finset.univ : Finset (ZMod q)ˣ).card := by
      rw [Finset.card_univ, card_units_zmod, totient_prime hq]; omega
    obtain ⟨γs, _, hγs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_r
    obtain ⟨hr1, _, _, hr4, _⟩ := row_projection g₁ g₂ α ⟨γs, hγs⟩
    have hcol := (row_collinear_of_small (by omega : 3 ≤ q) g₁ g₂ α hsm).1 z
    rw [← hc3 α z c, hr4 γ₀ z c]
    exact collinear_slope_trichotomy (hr1 z).2.2 hcol (γ₀ : ZMod q) c
  -- Pick c₀ such that P := colSet g₁ g₂ γ₀ c₀ fails for cosetUnit h5p r 0
  have hα0_mem : cosetUnit h5p r 0 ∈ missingCol g₁ g₂ γ₀ :=
    hCr_sub (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  have hex_c₀ : ∃ c₀ : ZMod q, cosetUnit h5p r 0 ∉ GoodUnitsOfSet (colSet g₁ g₂ γ₀ c₀) := by
    by_contra hall; push Not at hall; exact ((hc2 _).mpr hall) hα0_mem
  obtain ⟨c₀, hc₀⟩ := hex_c₀
  set P := colSet g₁ g₂ γ₀ c₀
  have hPcard : P.card = 25 := (hc1 c₀).2.2
  -- Since |M^{γ₀}| ≤ 19 < 20, P has at least one good coset r₀ (via full_coset_rigidity)
  obtain ⟨αg, hαg⟩ := hcol_good γ₀
  set r₀ := (splitUnitPrimeSq h5p αg).1
  have hr₀_zero : cosetMissing h5p P r₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_cosetMissing] at hj
    have hmiss : cosetUnit h5p r₀ j ∈ missingCol g₁ g₂ γ₀ := by
      by_contra hg; exact hj ((hc2 _).mp hg c₀)
    have hsub :=
      hfull_cosets γ₀ r₀ ⟨cosetUnit h5p r₀ j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hmiss⟩
    exact hαg (hsub (mem_z25Coset_iff.mpr rfl))
  obtain ⟨_, hX_card, hX_mult, _⟩ := full_coset_rigidity h5p P hPcard r₀ hr₀_zero
  let X : Finset (ZMod 5 × ZMod 5) :=
    P.image (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1))
  -- Partition X by lines y₀ + r * s₀ = u: some u has m_u = |X_u| ≥ 2
  let Xu (u : ZMod 5) : Finset (ZMod 5 × ZMod 5) :=
    X.filter (fun pt => pt.2 + (r : ZMod 5) * pt.1 = u)
  have hex_u_ge2 : ∃ u : ZMod 5, 2 ≤ (Xu u).card := by
    by_contra hall
    push Not at hall
    -- If every |Xu u| ≤ 1, since ∑ |Xu u| = |X| = 5, every |Xu u| = 1, so every |modPFibre P r u|
    -- = 5!
    have hcard_f : ∀ u : ZMod 5, (modPFibre h5p P r u).card ≤ 5 := by
      intro u
      have hpart : (modPFibre h5p P r u).card = ∑ pt ∈ Xu u, modPMult h5p P pt := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun sy : ZMod 25 × ZMod 25 =>
            ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1))
          (t := Xu u)]
        · refine Finset.sum_congr rfl (fun pt hpt => ?_)
          change ((modPFibre h5p P r u).filter _).card =
            (P.filter (fun sy =>
              ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt)).card
          congr 1; ext sy
          simp only [modPFibre, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hsy, _⟩, hmod⟩; exact ⟨hsy, hmod⟩
          · rintro ⟨hsy, hmod⟩
            refine ⟨⟨hsy, ?_⟩, hmod⟩
            rw [(Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2]
            exact (Finset.mem_filter.mp hpt).2
        · intro sy hsy
          have hsy' := Finset.mem_filter.mp (Finset.mem_coe.mp hsy)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hsy'.1,
            hsy'.2⟩)
      calc (modPFibre h5p P r u).card
          = ∑ pt ∈ Xu u, modPMult h5p P pt := hpart
        _ = ∑ _pt ∈ Xu u, 5 :=
          Finset.sum_congr rfl (fun pt hpt => hX_mult pt (Finset.mem_filter.mp hpt).1)
        _ = (Xu u).card * 5 := by simp
        _ ≤ 5 := by have hle1 := hall u; omega
    -- Yet cosetUnit h5p r 0 is NOT injective on P, so some fibre has size ≥ 2, hence = q ≥ 7 > 5!
    rw [mem_GoodUnitsOfSet] at hc₀
    have hex_pair : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        x.2 + (cosetUnit h5p r 0 : ZMod 25) * x.1 = y.2 + (cosetUnit h5p r 0 : ZMod 25) * y.1 := by
      by_contra h; push Not at h;
        exact hc₀ (fun x hx y hy hxy => by_contra (fun hne => h x hx y hy hne hxy))
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := hex_pair
    set z := x.2 + (cosetUnit h5p r 0 : ZMod 25) * x.1
    set u := (splitPrimeSq 5 h5p z).1
    have hge2 : 2 ≤ (P.filter (fun sy => sy.2 + (cosetUnit h5p r 0 : ZMod 25) * sy.1 = z)).card :=
      by
      have hsub :
        ({x, y} : Finset _) ⊆ P.filter (fun sy =>
        sy.2 + (cosetUnit h5p r 0 : ZMod 25) * sy.1 = z) := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hy, heq.symm⟩
      calc 2 = ({x, y} : Finset _).card := (Finset.card_pair hxy).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hq_eq : (P.filter (fun sy => sy.2 + (cosetUnit h5p r 0 : ZMod 25) * sy.1 = z)).card = q :=
      by
      have htri := hfib_01q (cosetUnit h5p r 0) (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) c₀ z
      change (P.filter (fun sy => sy.2 + (cosetUnit h5p r 0 : ZMod 25) * sy.1 = z)).card = 0 ∨
        (P.filter (fun sy => sy.2 + (cosetUnit h5p r 0 : ZMod 25) * sy.1 = z)).card = 1 ∨
        (P.filter (fun sy => sy.2 + (cosetUnit h5p r 0 : ZMod 25) * sy.1 = z)).card = q at htri
      rcases htri with h0 | h1 | hq'
      · omega
      · omega
      · exact hq'
    have hsub_mod :
      P.filter (fun sy => sy.2 + (cosetUnit h5p r 0 : ZMod 25) * sy.1 = z) ⊆ modPFibre h5p P r u :=
      by
      intro sy hsy
      simp only [Finset.mem_filter] at hsy
      refine Finset.mem_filter.mpr ⟨hsy.1, ?_⟩
      have hsp := congr_arg (fun w => (splitPrimeSq 5 h5p w).1) hsy.2
      rw [splitPrimeSq_add_coset_mul] at hsp
      exact hsp
    have hle5 := (Finset.card_le_card hsub_mod).trans (hcard_f u)
    omega
  obtain ⟨u, hmu_ge2⟩ := hex_u_ge2
  set mu := (Xu u).card
  have hmu_le5 : mu ≤ 5 := by
    calc mu ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 5 := hX_card
  -- Frequency vector M a i for each a ∈ Xu u
  let M (a : ZMod 5 × ZMod 5) (i : ZMod 5) : ℕ :=
    (P.filter (fun sy =>
      ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = a ∧
      (splitPrimeSq 5 h5p sy.2).2 + (r : ZMod 5) * (splitPrimeSq 5 h5p sy.1).2 +
        qCarry 5 (r : ZMod 5) a.1 a.2 = i)).card
  have hM_sum : ∀ a ∈ Xu u, ∑ i : ZMod 5, M a i = 5 := by
    intro a ha
    have hfib_sum := Finset.card_eq_sum_card_fiberwise
      (s := P.filter (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = a))
      (f := fun sy => (splitPrimeSq 5 h5p sy.2).2 + (r : ZMod 5) * (splitPrimeSq 5 h5p sy.1).2 +
        qCarry 5 (r : ZMod 5) a.1 a.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hm5 :
      (P.filter (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = a)).card =
      5 :=
      hX_mult a (Finset.mem_filter.mp ha).1
    rw [hm5] at hfib_sum
    calc ∑ i : ZMod 5, M a i
        = ∑ i : ZMod 5,
          ((P.filter (fun sy =>
          ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = a)).filter
            (fun sy => (splitPrimeSq 5 h5p sy.2).2 + (r : ZMod 5) * (splitPrimeSq 5 h5p sy.1).2 +
              qCarry 5 (r : ZMod 5) a.1 a.2 = i)).card :=
          Finset.sum_congr rfl (fun i _ => by dsimp [M]; congr 1; ext sy; simp [and_assoc])
      _ = 5 := hfib_sum.symm
  -- Fibre size V j i = ∑ a ∈ Xu u, M a (i - j * a.1) ∈ {0, 1, q}
  let V (j i : ZMod 5) : ℕ := ∑ a ∈ Xu u, M a (i - j * a.1)
  have hV_eq_fib : ∀ j i : ZMod 5,
      V j i = (P.filter (fun sy =>
        sy.2 + (cosetUnit h5p r j : ZMod 25) * sy.1 = (splitPrimeSq 5 h5p).symm (u, i))).card := by
    intro j i
    set F := P.filter (fun sy =>
      sy.2 + (cosetUnit h5p r j : ZMod 25) * sy.1 = (splitPrimeSq 5 h5p).symm (u, i))
    have hsymm_ui : (splitPrimeSq 5 h5p) ((splitPrimeSq 5 h5p).symm (u, i)) = (u, i) :=
      (splitPrimeSq 5 h5p).apply_symm_apply (u, i)
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := F) (t := Xu u)
      (f := fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1)) (fun sy hsy => by
        have hsy' := Finset.mem_filter.mp (Finset.mem_coe.mp hsy)
        have hsp := congr_arg (splitPrimeSq 5 h5p) hsy'.2
        rw [splitPrimeSq_add_coset_mul, hsymm_ui] at hsp
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hsy'.1,
          (Prod.mk.inj hsp).1⟩))
    rw [hpart]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a₁, a₂⟩ ha
    dsimp [M, F]; congr 1; ext sy
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hsy, hmod, hhi⟩
      refine ⟨⟨hsy, (splitPrimeSq 5 h5p).injective ?_⟩, hmod⟩
      refine Eq.trans ?_ hsymm_ui.symm
      rw [splitPrimeSq_add_coset_mul]
      have ha1 := (Prod.mk.inj hmod).1
      have ha2 := (Prod.mk.inj hmod).2
      refine Prod.ext (by dsimp only; erw [ha1, ha2]; exact (Finset.mem_filter.mp ha).2) ?_
      dsimp only; erw [ha1, ha2]; linear_combination hhi
    · rintro ⟨⟨hsy, hEq⟩, hmod⟩
      have hsp : (splitPrimeSq 5 h5p) (sy.2 + (cosetUnit h5p r j : ZMod 25) * sy.1) = (u, i) :=
        (congr_arg (splitPrimeSq 5 h5p) hEq).trans hsymm_ui
      rw [splitPrimeSq_add_coset_mul] at hsp
      have h2 := (Prod.mk.inj hsp).2
      have ha1 := (Prod.mk.inj hmod).1
      have ha2 := (Prod.mk.inj hmod).2
      erw [ha1, ha2] at h2
      exact ⟨hsy, hmod, by linear_combination h2⟩
  have hV_01q : ∀ j i : ZMod 5, V j i = 0 ∨ V j i = 1 ∨ V j i = q := fun j i => by
    rw [hV_eq_fib];
      exact hfib_01q (cosetUnit h5p r j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) c₀ _
  have hV_sum : ∀ j : ZMod 5, ∑ i : ZMod 5, V j i = 5 * mu := by
    intro j
    calc ∑ i : ZMod 5, ∑ a ∈ Xu u, M a (i - j * a.1)
        = ∑ a ∈ Xu u, ∑ i : ZMod 5, M a (i - j * a.1) := Finset.sum_comm
      _ = ∑ a ∈ Xu u, ∑ x : ZMod 5, M a x := Finset.sum_congr rfl (fun a _ =>
          Finset.sum_bij (fun i _ => i - j * a.1) (fun _ _ => Finset.mem_univ _)
            (fun x _ y _ h => sub_left_inj.mp h)
            (fun x _ => ⟨x + j * a.1, Finset.mem_univ _, add_sub_cancel_right x _⟩)
            (fun _ _ => rfl))
      _ = ∑ _a ∈ Xu u, 5 := Finset.sum_congr rfl hM_sum
      _ = 5 * mu := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Distinct points in Xu u have distinct first coordinates
  have hXu_fst_inj : ∀ a ∈ Xu u, ∀ b ∈ Xu u, a ≠ b → a.1 ≠ b.1 := by
    intro a ha b hb hab h1
    apply hab
    apply Prod.ext h1
    have hha := (Finset.mem_filter.mp ha).2
    have hhb := (Finset.mem_filter.mp hb).2
    linear_combination hha - hhb - (r : ZMod 5) * h1
  -- Case split: handle (q = 7 ∧ mu = 2) separately via the 4-pairs < 5-shifts pigeonhole, then
  -- Sum-of-Squares for ALL others!
  by_cases h72 : q = 7 ∧ mu = 2
  · rcases h72 with ⟨hq7_eq, hmu2⟩
    obtain ⟨a, b, hab, hXu_eq⟩ := Finset.card_eq_two.mp hmu2
    have haXu : a ∈ Xu u := by rw [hXu_eq]; simp
    have hbXu : b ∈ Xu u := by rw [hXu_eq]; simp
    have hab1 : a.1 ≠ b.1 := hXu_fst_inj a haXu b hbXu hab
    -- For each shift d : ZMod 5, ∃ x : ZMod 5 with M a x + M b (x + d) = 7 (hence M a x ≥ 2 and M
    -- b (x + d) ≥ 2)
    have hshift_hit : ∀ d : ZMod 5, ∃ x : ZMod 5, 2 ≤ M a x ∧ 2 ≤ M b (x + d) := by
      intro d
      set j : ZMod 5 := d * (a.1 - b.1)⁻¹
      have hj_mul : j * (a.1 - b.1) = d := by
        dsimp [j]; rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hab1), mul_one]
      have hex_q : ∃ i : ZMod 5, V j i = 7 := by
        by_contra hall
        push Not at hall
        have hle1 : ∀ i : ZMod 5, V j i ≤ 1 := fun i => by
          rcases hV_01q j i with h0 | h1 | h7
          · omega
          · omega
          · exact absurd (h7.trans hq7_eq) (hall i)
        have hsum_le5 : ∑ i : ZMod 5, V j i ≤ 5 :=
          (Finset.sum_le_sum (fun i _ => hle1 i)).trans (by simp [ZMod.card])
        have hsum10 := hV_sum j
        omega
      obtain ⟨i, hi7⟩ := hex_q
      dsimp [V] at hi7
      rw [hXu_eq, Finset.sum_pair hab] at hi7
      set x := i - j * a.1
      have hxd : i - j * b.1 = x + d := by dsimp [x]; linear_combination hj_mul
      rw [hxd] at hi7
      have ha_le5 : M a x ≤ 5 := by
        calc M a x ≤ ∑ y : ZMod 5, M a y :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
          _ = 5 := hM_sum a haXu
      have hb_le5 : M b (x + d) ≤ 5 := by
        calc M b (x + d) ≤ ∑ y : ZMod 5, M b y :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          _ = 5 := hM_sum b hbXu
      exact ⟨x, by omega, by omega⟩
    -- Yet S₁ = {x | 2 ≤ M a x} and S₂ = {y | 2 ≤ M b y} each have card ≤ 2 ⇒ |S₁ ×ˢ S₂| ≤ 4 < 5!
    let S₁ : Finset (ZMod 5) := Finset.univ.filter (fun x => 2 ≤ M a x)
    let S₂ : Finset (ZMod 5) := Finset.univ.filter (fun y => 2 ≤ M b y)
    have hS1_le2 : S₁.card ≤ 2 := by
      have h2 : 2 * S₁.card ≤ ∑ x : ZMod 5, M a x := by
        calc 2 * S₁.card = ∑ _x ∈ S₁, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ S₁, M a x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
          _ ≤ ∑ x : ZMod 5, M a x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have := hM_sum a haXu; omega
    have hS2_le2 : S₂.card ≤ 2 := by
      have h2 : 2 * S₂.card ≤ ∑ y : ZMod 5, M b y := by
        calc 2 * S₂.card = ∑ _y ∈ S₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ S₂, M b y := Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
          _ ≤ ∑ y : ZMod 5, M b y := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have := hM_sum b hbXu; omega
    have hsurj : (Finset.univ : Finset (ZMod 5)) ⊆ (S₁ ×ˢ S₂).image (fun xy => xy.2 - xy.1) := by
      intro d _
      obtain ⟨x, hx, hxd⟩ := hshift_hit d
      refine Finset.mem_image.mpr ⟨(x, x + d), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxd⟩⟩, ?_⟩
      ring
    have hle4 : 5 ≤ 4 := by
      calc 5 = (Finset.univ : Finset (ZMod 5)).card := by simp [ZMod.card]
        _ ≤ ((S₁ ×ˢ S₂).image (fun xy => xy.2 - xy.1)).card := Finset.card_le_card hsurj
        _ ≤ (S₁ ×ˢ S₂).card := Finset.card_image_le
        _ = S₁.card * S₂.card := Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul hS1_le2 hS2_le2
        _ = 4 := rfl
    omega
  · -- Sum-of-Squares Averaging Identity kills ALL remaining (q, mu)!
    -- LHS: ∑_{j, i} V(j, i)^2 = 5 * ∑_{a ∈ Xu u} ‖M a‖₂² + 25 * mu * (mu - 1)
    have hLHS : ∑ j : ZMod 5, ∑ i : ZMod 5, V j i ^ 2 =
        5 * (∑ a ∈ Xu u, ∑ x : ZMod 5, M a x ^ 2) + 25 * mu * (mu - 1) :=
      case3B_sum_sq_lhs (Xu u) M hM_sum hXu_fst_inj
    -- RHS: for each j, let t_j = #{i | V j i = q}, r_j = #{i | V j i = 1};
    -- then t_j * q + r_j = 5 * mu, t_j ≥ 1, r_j ≤ 5 - t_j, and ∑_i V(j, i)^2 = t_j * q^2 + r_j
    let t_of (j : ZMod 5) : ℕ := (Finset.univ.filter (fun i : ZMod 5 => V j i = q)).card
    let r_of (j : ZMod 5) : ℕ := (Finset.univ.filter (fun i : ZMod 5 => V j i = 1)).card
    have htr_props : ∀ j : ZMod 5,
        t_of j * q + r_of j = 5 * mu ∧
        t_of j + r_of j ≤ 5 ∧
        1 ≤ t_of j ∧
        ∑ i : ZMod 5, V j i ^ 2 = t_of j * q ^ 2 + r_of j := by
      intro j
      let Sq := Finset.univ.filter (fun i : ZMod 5 => V j i = q)
      let S1 := Finset.univ.filter (fun i : ZMod 5 => V j i = 1)
      have hdisj : Disjoint Sq S1 := by
        rw [Finset.disjoint_left]
        intro i hq' h1'
        have := (Finset.mem_filter.mp hq').2
        have := (Finset.mem_filter.mp h1').2
        omega
      have hle5 : t_of j + r_of j ≤ 5 := by
        calc t_of j + r_of j = (Sq ∪ S1).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (ZMod 5)).card := Finset.card_le_univ _
          _ = 5 := by simp [ZMod.card]
      have hsum_lin : t_of j * q + r_of j = 5 * mu := by
        rw [← hV_sum j, ← Finset.sum_subset (Finset.subset_univ (Sq ∪ S1)) (fun i _ hi => by
          rw [Finset.mem_union, not_or] at hi
          rcases hV_01q j i with h0 | h1 | hq'
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi.2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hq'⟩) hi.1),
          Finset.sum_union hdisj]
        have h1 : ∑ i ∈ Sq, V j i = t_of j * q := by
          rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
            smul_eq_mul]
        have h2 : ∑ i ∈ S1, V j i = r_of j := by
          rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
            smul_eq_mul, mul_one]
        rw [h1, h2]
      have hsum_sq : ∑ i : ZMod 5, V j i ^ 2 = t_of j * q ^ 2 + r_of j := by
        rw [← Finset.sum_subset (Finset.subset_univ (Sq ∪ S1)) (fun i _ hi => by
          rw [Finset.mem_union, not_or] at hi
          rcases hV_01q j i with h0 | h1 | hq'
          · rw [h0]; norm_num
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi.2
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hq'⟩) hi.1),
          Finset.sum_union hdisj]
        have h1 : ∑ i ∈ Sq, V j i ^ 2 = t_of j * q ^ 2 := by
          rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
            Finset.sum_const, smul_eq_mul]
        have h2 : ∑ i ∈ S1, V j i ^ 2 = r_of j := by
          have hsq1 : ∀ i ∈ S1, V j i ^ 2 = 1 :=
            fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
          rw [Finset.sum_congr rfl hsq1, Finset.sum_const, smul_eq_mul, mul_one]
        rw [h1, h2]
      have ht_ge1 : 1 ≤ t_of j := by
        by_contra h0
        have ht0 : t_of j = 0 := by omega
        rw [ht0, zero_mul, zero_add] at hsum_lin
        omega
      refine ⟨hsum_lin, hle5, ht_ge1, hsum_sq⟩
    -- Notice t_of j = t_of 0 and r_of j = r_of 0 for all j (since r_of j < 5 < q)
    set t := t_of 0
    set rem := r_of 0
    have htr_const : ∀ j : ZMod 5, t_of j = t ∧ r_of j = rem := by
      intro j
      obtain ⟨hl0, hle0, _, _⟩ := htr_props 0
      obtain ⟨hlj, hlej, _, _⟩ := htr_props j
      have ht : t_of j = t := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (t_of j + 1) * q ≤ t * q := Nat.mul_le_mul_right q (by omega)
          nlinarith
        · have : (t + 1) * q ≤ t_of j * q := Nat.mul_le_mul_right q (by omega)
          nlinarith
      have h0' : t * q + rem = 5 * mu := hl0
      exact ⟨ht, by rw [ht] at hlj; omega⟩
    obtain ⟨hlin, hle5, ht1, _⟩ := htr_props 0
    have hRHS : ∑ j : ZMod 5, ∑ i : ZMod 5, V j i ^ 2 = 5 * (t * q ^ 2 + rem) := by
      calc ∑ j : ZMod 5, ∑ i : ZMod 5, V j i ^ 2
          = ∑ j : ZMod 5, (t_of j * q ^ 2 + r_of j) :=
            Finset.sum_congr rfl (fun j _ => (htr_props j).2.2.2)
        _ = ∑ _j : ZMod 5, (t * q ^ 2 + rem) := Finset.sum_congr rfl (fun j _ => by
              rw [(htr_const j).1, (htr_const j).2])
        _ = 5 * (t * q ^ 2 + rem) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    -- Equate LHS and RHS and cancel factor of 5:
    set Ssq : ℕ := ∑ a ∈ Xu u, ∑ x : ZMod 5, M a x ^ 2
    have hdiamond : Ssq + 5 * mu * (mu - 1) = t * q ^ 2 + rem := by
      have heq : 5 * Ssq + 25 * mu * (mu - 1) = 5 * (t * q ^ 2 + rem) := hLHS.symm.trans hRHS
      have hmul : 5 * (Ssq + 5 * mu * (mu - 1)) = 5 * (t * q ^ 2 + rem) := by
        calc 5 * (Ssq + 5 * mu * (mu - 1))
            = 5 * Ssq + 25 * mu * (mu - 1) := by ring
          _ = 5 * (t * q ^ 2 + rem) := heq
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    -- Upper bound: each ∑_x (M a x)^2 ≤ 25, so LHS ≤ 25 * mu + 5 * mu * (mu - 1)
    have hsum_le25 : Ssq ≤ 25 * mu := by
      calc Ssq
          ≤ ∑ _a ∈ Xu u, 25 := Finset.sum_le_sum (fun a ha => by
              rcases zmod5_sum_sq_dichotomy (M a) (hM_sum a ha) with h25 | h17 <;> omega)
        _ = 25 * mu := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hXu_card_eq : (Xu u).card = mu := rfl
    -- Case split on q = 7 vs q ≥ 11!
    by_cases hq7_eq : q = 7
    · subst hq7_eq
      -- mu ∈ {3, 4, 5} (since mu = 2 was handled above)
      have hmu_ge3 : 3 ≤ mu := by omega
      interval_cases mu
      -- mu = 3: 7*t + rem = 15, t + rem ≤ 5 ⇒ t = 2, rem = 1 ⇒ ∑ ‖M a‖₂² = 69, impossible since
      -- each ∈ {25} ∪ [0, 17]!
      · have ht2 : t = 2 := by omega
        have hrem1 : rem = 1 := by omega
        rw [ht2, hrem1] at hdiamond
        have hsum69 : ∑ a ∈ Xu u, ∑ x : ZMod 5, M a x ^ 2 = 69 := by
          change Ssq = 69; omega
        have hall25 : ∀ a ∈ Xu u, ∑ x : ZMod 5, M a x ^ 2 = 25 := by
          intro a ha
          rcases zmod5_sum_sq_dichotomy (M a) (hM_sum a ha) with h25 | h17
          · exact h25
          · exfalso
            have hrest : ∑ b ∈ (Xu u).erase a, ∑ x : ZMod 5, M b x ^ 2 ≤ 50 := by
              calc ∑ b ∈ (Xu u).erase a, ∑ x : ZMod 5, M b x ^ 2
                  ≤ ∑ _b ∈ (Xu u).erase a, 25 := Finset.sum_le_sum (fun b hb => by
                      rcases zmod5_sum_sq_dichotomy (M b) (hM_sum b (Finset.mem_of_mem_erase hb))
                        with h | h <;> omega)
                _ = ((Xu u).erase a).card * 25 := by rw [Finset.sum_const, smul_eq_mul]
                _ = 50 := by rw [Finset.card_erase_of_mem ha, hXu_card_eq]
            rw [← Finset.add_sum_erase _ _ ha] at hsum69
            omega
        have h75 : ∑ a ∈ Xu u, ∑ x : ZMod 5, M a x ^ 2 = 75 := by
          rw [Finset.sum_congr rfl hall25, Finset.sum_const, smul_eq_mul, hXu_card_eq]
        omega
      · -- mu = 4: 7*t + rem = 20, t + rem ≤ 5 — impossible!
        omega
      · -- mu = 5: 7*t + rem = 25, t + rem ≤ 5 — impossible!
        omega
    · exact case3B_arith_ge11 hq hq7 hq7_eq hmu_ge2 hmu_le5 ht1 hle5 hlin
        (by rw [← hdiamond]; exact Nat.add_le_add_right hsum_le25 _)

/-! ## Lemma 5.5: Case 3A Elimination at `n = 175 = 25 * 7` (`M = C_r ×ˢ B`, `|B| = 3`) -/

/-! ### Sublemma 5.5a: `F_7²` 3-Avoided-Directions Lemma (141-node Pure Kernel `decide`) -/

/-- Auxiliary definition `allZ7`. -/
def allZ7 : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]
/-- Auxiliary definition `nonTrivM7`. -/
def nonTrivM7 : List (ZMod 7) := [2, 3, 4, 5, 6]

/-- Auxiliary definition `checkLeaf7`. -/
def checkLeaf7 (vals : List (ZMod 7)) : Bool :=
  let h : ZMod 7 → ZMod 7 := fun x => vals.getD x.val 0
  let a := h 1
  allZ7.all (fun x => decide (h x = a * x)) ||
  nonTrivM7.all (fun m =>
    let cnt (c : ZMod 7) : Nat := allZ7.countP (fun x => decide (h x + m * x = c))
    allZ7.all (fun c => let k := cnt c; k == 0 || k == 1 || k == 2 || k == 4) &&
    (allZ7.any (fun c => cnt c == 4) || allZ7.countP (fun c => cnt c == 2) == 3))

/-- Auxiliary definition `searchF7`. -/
def searchF7 : List (ZMod 7) → List (ZMod 7) → List (ZMod 7) → Bool
  | [], revYs, _ => checkLeaf7 revYs.reverse
  | x :: xs, revYs, revSs =>
    allZ7.all (fun y =>
      let s := y + x
      if revYs.elem y || revSs.elem s then true
      else searchF7 xs (y :: revYs) (s :: revSs))

/-- Pure kernel `decide` over the 141-node backtracking tree of `F_7` permutations avoiding `{∞,
0, -1}`. -/
lemma searchF7_ok : searchF7 [1, 2, 3, 4, 5, 6] [0] [0] = true := by
  decide

lemma mem_allZ7 (x : ZMod 7) : x ∈ allZ7 := by
  revert x; decide

lemma nodup_allZ7 : allZ7.Nodup := by
  decide

lemma countP_allZ7_eq_card (p : ZMod 7 → Bool) :
    allZ7.countP p = (Finset.univ.filter (fun x : ZMod 7 => p x = true)).card := by
  have hlen : allZ7.countP p = (allZ7.filter p).length := List.countP_eq_length_filter
  rw [hlen]
  have hnd : (allZ7.filter p).Nodup := nodup_allZ7.filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [List.mem_toFinset, mem_allZ7]

lemma list_elem_eq_false_of_not_mem {α : Type*} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (h : a ∉ l) : l.elem a = false := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.elem_cons]
    cases hbeq : (a == hd) with
    | true => exact absurd ((beq_iff_eq.mp hbeq) ▸ List.mem_cons_self ..) h
    | false => exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

lemma searchF7_sound (h : ZMod 7 → ZMod 7)
    (hinj1 : Function.Injective h)
    (hinj2 : Function.Injective (fun x => h x + x)) :
    ∀ (rem done : List (ZMod 7)),
      (done.reverse ++ rem).Nodup →
      searchF7 rem (done.map h) (done.map (fun z => h z + z)) = true →
      checkLeaf7 ((done.reverse ++ rem).map h) = true := by
  intro rem
  induction rem with
  | nil =>
    intro done _ hok
    simpa [searchF7, List.map_reverse] using hok
  | cons x xs ih =>
    intro done hnd hok
    simp only [searchF7, List.all_eq_true] at hok
    have hstep := hok (h x) (mem_allZ7 (h x))
    have hx_not_done : x ∉ done := by
      intro hmem
      have h1 : x ∈ done.reverse := List.mem_reverse.mpr hmem
      rw [List.nodup_append] at hnd
      exact hnd.2.2 x h1 x (List.mem_cons_self ..) rfl
    have he1 : (done.map h).elem (h x) = false := by
      apply list_elem_eq_false_of_not_mem
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨z, hz, hzx⟩ := hmem
      exact hx_not_done (hinj1 hzx ▸ hz)
    have he2 : (done.map (fun z => h z + z)).elem (h x + x) = false := by
      apply list_elem_eq_false_of_not_mem
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨z, hz, hzx⟩ := hmem
      exact hx_not_done (hinj2 hzx ▸ hz)
    rw [he1, he2] at hstep
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep
    have heq_list : (x :: done).reverse ++ xs = done.reverse ++ x :: xs := by
      simp [List.reverse_cons, List.append_assoc]
    have hnext := ih (x :: done) (heq_list ▸ hnd) hstep
    rwa [heq_list] at hnext

/-- Normalized `F_7` 3-avoided-directions characterization via `searchF7_ok`. -/
lemma f7_normalized_profile (h : ZMod 7 → ZMod 7)
    (h0 : h 0 = 0)
    (hinj1 : Function.Injective h)
    (hinj2 : Function.Injective (fun x => h x + x)) :
    (∃ a : ZMod 7, ∀ x : ZMod 7, h x = a * x) ∨
    (∀ m : ZMod 7, m ≠ 0 → m ≠ 1 →
      (∀ c : ZMod 7,
        let k := (Finset.univ.filter (fun x : ZMod 7 => h x + m * x = c)).card
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4) ∧
      ((∃ c : ZMod 7, (Finset.univ.filter (fun x : ZMod 7 => h x + m * x = c)).card = 4) ∨
       (Finset.univ.filter (fun c : ZMod 7 =>
         (Finset.univ.filter (fun x : ZMod 7 => h x + m * x = c)).card = 2)).card = 3)) := by
  have hleaf : checkLeaf7 (allZ7.map h) = true := by
    have h1 := searchF7_sound h hinj1 hinj2 [1, 2, 3, 4, 5, 6] [0] nodup_allZ7
    have hm1 : ([0] : List (ZMod 7)).map h = [0] := by simp [h0]
    have hm2 : ([0] : List (ZMod 7)).map (fun z => h z + z) = [0] := by simp [h0]
    rw [hm1, hm2] at h1
    exact h1 searchF7_ok
  have hgetD : ∀ x : ZMod 7, (allZ7.map h).getD x.val 0 = h x := by
    intro x
    fin_cases x <;> rfl
  dsimp only [checkLeaf7] at hleaf
  rw [Bool.or_eq_true] at hleaf
  rcases hleaf with hlin | hnonlin
  · left
    refine ⟨(allZ7.map h).getD (1 : ZMod 7).val 0, fun x => ?_⟩
    rw [List.all_eq_true] at hlin
    have hx := hlin x (mem_allZ7 x)
    rw [decide_eq_true_eq, hgetD x] at hx
    exact hx
  · right
    intro m hm0 hm1
    have hm_mem : m ∈ nonTrivM7 := by
      revert m hm0 hm1; decide
    rw [List.all_eq_true] at hnonlin
    have hbm := hnonlin m hm_mem
    rw [Bool.and_eq_true] at hbm
    have hcnt_eq : ∀ c : ZMod 7,
        allZ7.countP (fun x => decide ((allZ7.map h).getD x.val 0 + m * x = c)) =
        (Finset.univ.filter (fun x : ZMod 7 => h x + m * x = c)).card := by
      intro c
      rw [countP_allZ7_eq_card]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => by
        simp only [decide_eq_true_eq, hgetD x])
    constructor
    · intro c
      have h1 := List.all_eq_true.mp hbm.1 c (mem_allZ7 c)
      rw [hcnt_eq c] at h1
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h1
    · rw [Bool.or_eq_true] at hbm
      rcases hbm.2 with h4 | h3
      · left
        rw [List.any_eq_true] at h4
        obtain ⟨c, _, hc⟩ := h4
        rw [beq_iff_eq, hcnt_eq c] at hc
        exact ⟨c, hc⟩
      · right
        rw [beq_iff_eq, countP_allZ7_eq_card] at h3
        rw [← h3]
        congr 1
        apply Finset.filter_congr
        intro c _
        simp only [beq_iff_eq, hcnt_eq c]

/-- Direction vector `(0, 1)` for `none` (`∞`) and `(1, d)` for `some d` in `(ZMod 7)²`. -/
def dirVec7 : Option (ZMod 7) → ZMod 7 × ZMod 7
  | none => (0, 1)
  | some d => (1, d)

/-- 2×2 determinant on `(ZMod 7)²`. -/
def det7 (u v : ZMod 7 × ZMod 7) : ZMod 7 := u.1 * v.2 - u.2 * v.1

lemma det7_dirVec_ne_zero {δ₁ δ₂ : Option (ZMod 7)} (hne : δ₁ ≠ δ₂) :
    det7 (dirVec7 δ₁) (dirVec7 δ₂) ≠ 0 := by
  cases δ₁ with
  | none =>
    cases δ₂ with
    | none => exact absurd rfl hne
    | some d₂ => simp only [det7, dirVec7, zero_mul, mul_one, zero_sub]; decide
  | some d₁ =>
    cases δ₂ with
    | none => simp only [det7, dirVec7, mul_zero, mul_one, sub_zero]; decide
    | some d₂ =>
      simp only [det7, dirVec7, one_mul, mul_one]
      exact sub_ne_zero.mpr (fun h => hne (congr_arg some h.symm))

lemma det7_eq_iff_dir {δ : Option (ZMod 7)} (a b : ZMod 7 × ZMod 7) :
    det7 (dirVec7 δ) a = det7 (dirVec7 δ) b ↔
      match δ with
      | none => a.1 = b.1
      | some d => a.2 - b.2 = d * (a.1 - b.1) := by
  cases δ with
  | none =>
    simp only [det7, dirVec7, zero_mul, one_mul, zero_sub, neg_inj]
  | some d =>
    simp only [det7, dirVec7, one_mul]
    constructor <;> intro h <;> linear_combination h

/-- Sublemma 5.5a (`F_7²` 3-Avoided-Directions Lemma):
    Let `S ⊆ (ZMod 7)²` be a 7-point set avoiding 3 distinct directions `δ₁, δ₂, δ₃`.
    Then for every remaining finite direction `some (-γ)` (`γ : (ZMod 7)ˣ`, `some (-γ) ∉ {δ₁, δ₂,
    δ₃}`):
    - If `S` is collinear, every fibre size `|{p ∈ S | p.2 + γ * p.1 = c}|` lies in `{0, 1, 7}`;
    - If `S` is non-collinear, every fibre size lies in `{0, 1, 2, 4}`, AND either some fibre
      has size `4` OR **exactly 3** fibres have size `2`. -/
lemma f7_three_avoided_dirs (S : Finset (ZMod 7 × ZMod 7)) (hScard : S.card = 7)
    {δ₁ δ₂ δ₃ : Option (ZMod 7)} (h12 : δ₁ ≠ δ₂) (h13 : δ₁ ≠ δ₃) (h23 : δ₂ ≠ δ₃)
    (hav1 : δ₁ ∉ determinedDirs S) (hav2 : δ₂ ∉ determinedDirs S) (hav3 : δ₃ ∉ determinedDirs S)
    (γ : ZMod 7) (hγ1 : some (-γ) ≠ δ₁) (hγ2 : some (-γ) ≠ δ₂) (hγ3 : some (-γ) ≠ δ₃) :
    ¬ IsCollinear S →
    (∀ c : ZMod 7,
      let k := (S.filter (fun p => p.2 + γ * p.1 = c)).card
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4) ∧
    ((∃ c : ZMod 7, (S.filter (fun p => p.2 + γ * p.1 = c)).card = 4) ∨
     (Finset.univ.filter (fun c : ZMod 7 =>
       (S.filter (fun p => p.2 + γ * p.1 = c)).card = 2)).card = 3) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hnc
  -- Construct explicit GL₂(F₇) map M sending (δ₁, δ₂, δ₃) ↦ (none, some 0, some (-1))
  set v₁ := dirVec7 δ₁
  set v₂ := dirVec7 δ₂
  set v₃ := dirVec7 δ₃
  set D : ZMod 7 := det7 v₁ v₂
  have hD0 : D ≠ 0 := det7_dirVec_ne_zero h12
  set c₁ : ZMod 7 := det7 v₃ v₂ * D⁻¹
  set c₂ : ZMod 7 := det7 v₁ v₃ * D⁻¹
  have hc1_ne0 : c₁ ≠ 0 := mul_ne_zero (det7_dirVec_ne_zero h23.symm) (inv_ne_zero hD0)
  have hc2_ne0 : c₂ ≠ 0 := mul_ne_zero (det7_dirVec_ne_zero h13) (inv_ne_zero hD0)
  have hD0' : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0 := hD0
  have hv3_1 : c₁ * v₁.1 + c₂ * v₂.1 = v₃.1 := by
    dsimp [c₁, c₂, D, det7]
    have hmul : (v₃.1 * v₂.2 - v₃.2 * v₂.1) * v₁.1 + (v₁.1 * v₃.2 - v₁.2 * v₃.1) * v₂.1 =
        v₃.1 * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by ring
    calc (v₃.1 * v₂.2 - v₃.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₁.1 +
          (v₁.1 * v₃.2 - v₁.2 * v₃.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₂.1
        = ((v₃.1 * v₂.2 - v₃.2 * v₂.1) * v₁.1 + (v₁.1 * v₃.2 - v₁.2 * v₃.1) * v₂.1) *
            (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ := by ring
      _ = v₃.1 * ((v₁.1 * v₂.2 - v₁.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹) := by rw [hmul]; ring
      _ = v₃.1 := by rw [mul_inv_cancel₀ hD0', mul_one]
  have hv3_2 : c₁ * v₁.2 + c₂ * v₂.2 = v₃.2 := by
    dsimp [c₁, c₂, D, det7]
    have hmul : (v₃.1 * v₂.2 - v₃.2 * v₂.1) * v₁.2 + (v₁.1 * v₃.2 - v₁.2 * v₃.1) * v₂.2 =
        v₃.2 * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by ring
    calc (v₃.1 * v₂.2 - v₃.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₁.2 +
          (v₁.1 * v₃.2 - v₁.2 * v₃.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₂.2
        = ((v₃.1 * v₂.2 - v₃.2 * v₂.1) * v₁.2 + (v₁.1 * v₃.2 - v₁.2 * v₃.1) * v₂.2) *
            (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ := by ring
      _ = v₃.2 * ((v₁.1 * v₂.2 - v₁.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹) := by rw [hmul]; ring
      _ = v₃.2 := by rw [mul_inv_cancel₀ hD0', mul_one]
  -- Explicit linear bijection M : (ZMod 7)² → (ZMod 7)² with M (c₂ • v₂) = (1, 0), M (-c₁ • v₁) =
  -- (0, 1)
  -- Namely M(p) = (det7 v₁ p * (c₂ * D)⁻¹, det7 v₂ p * (c₁ * D)⁻¹)!
  -- Check: M(v₁) = (0, -D * (c₁*D)⁻¹) = (0, -c₁⁻¹) (vertical!)
  -- Check: M(v₂) = (D * (c₂*D)⁻¹, 0) = (c₂⁻¹, 0) (horizontal!)
  -- Check: M(v₃) = (c₂*D * (c₂*D)⁻¹, -c₁*D * (c₁*D)⁻¹) = (1, -1) (slope -1!)
  let M : ZMod 7 × ZMod 7 → ZMod 7 × ZMod 7 := fun p =>
    (det7 v₁ p * (c₂ * D)⁻¹, det7 v₂ p * (c₁ * D)⁻¹)
  have hc1D : c₁ * D ≠ 0 := mul_ne_zero hc1_ne0 hD0
  have hc2D : c₂ * D ≠ 0 := mul_ne_zero hc2_ne0 hD0
  have hM_inj : Function.Injective M := by
    intro a b hab
    have h1 : det7 v₁ a = det7 v₁ b :=
      mul_right_cancel₀ (inv_ne_zero hc2D) (congr_arg Prod.fst hab)
    have h2 : det7 v₂ a = det7 v₂ b :=
      mul_right_cancel₀ (inv_ne_zero hc1D) (congr_arg Prod.snd hab)
    -- Cramer's rule from det7 v₁ (a - b) = 0 and det7 v₂ (a - b) = 0:
    have hdx : D * (a.1 - b.1) = 0 := by
      dsimp [D, det7] at h1 h2 ⊢; linear_combination v₂.1 * h1 - v₁.1 * h2
    have hdy : D * (a.2 - b.2) = 0 := by
      dsimp [D, det7] at h1 h2 ⊢; linear_combination v₂.2 * h1 - v₁.2 * h2
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left hD0))
      (sub_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_left hD0))
  -- Translate a point p₀ ∈ S so (0, 0) ∈ S'
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T : ZMod 7 × ZMod 7 → ZMod 7 × ZMod 7 := fun p =>
    ((M p).1 - (M p₀).1, (M p).2 - (M p₀).2)
  have hT_inj : Function.Injective T := by
    intro a b hab
    exact hM_inj (Prod.ext (sub_left_inj.mp (congr_arg Prod.fst hab))
      (sub_left_inj.mp (congr_arg Prod.snd hab)))
  let S' : Finset (ZMod 7 × ZMod 7) := S.image T
  have hS'_card : S'.card = 7 := by rw [Finset.card_image_of_injective _ hT_inj, hScard]
  have h0_mem : (0, 0) ∈ S' := by
    refine Finset.mem_image.mpr ⟨p₀, hp₀, ?_⟩
    simp [T]
  -- Key linear identity: for ANY a, b : ZMod 7 × ZMod 7:
  -- (T a).1 = (T b).1 ↔ det7 v₁ a = det7 v₁ b
  -- (T a).2 = (T b).2 ↔ det7 v₂ a = det7 v₂ b
  -- (T a).2 + (T a).1 = (T b).2 + (T b).1 ↔ det7 v₃ a = det7 v₃ b
  have hT_v1 : ∀ a b, (T a).1 = (T b).1 ↔ det7 v₁ a = det7 v₁ b := by
    intro a b
    simp only [T, M, sub_left_inj]
    exact ⟨mul_right_cancel₀ (inv_ne_zero hc2D), fun h => by rw [h]⟩
  have hT_v2 : ∀ a b, (T a).2 = (T b).2 ↔ det7 v₂ a = det7 v₂ b := by
    intro a b
    simp only [T, M, sub_left_inj]
    exact ⟨mul_right_cancel₀ (inv_ne_zero hc1D), fun h => by rw [h]⟩
  have hT_v3 : ∀ a b, (T a).2 + (T a).1 = (T b).2 + (T b).1 ↔ det7 v₃ a = det7 v₃ b := by
    intro a b
    have hlin : ∀ p : ZMod 7 × ZMod 7,
        (M p).2 + (M p).1 = det7 v₃ p * (c₁ * c₂ * D)⁻¹ := by
      intro p
      have hdet3 : det7 v₃ p = c₁ * det7 v₁ p + c₂ * det7 v₂ p := by
        dsimp [det7]; rw [← hv3_1, ← hv3_2]; ring
      rw [hdet3]
      dsimp [M]
      have h1 : c₁ * det7 v₁ p * (c₁ * c₂ * D)⁻¹ = det7 v₁ p * (c₂ * D)⁻¹ := by
        rw [show c₁ * c₂ * D = c₁ * (c₂ * D) by ring, mul_inv]
        calc c₁ * det7 v₁ p * (c₁⁻¹ * (c₂ * D)⁻¹)
            = (c₁ * c₁⁻¹) * (det7 v₁ p * (c₂ * D)⁻¹) := by ring
          _ = det7 v₁ p * (c₂ * D)⁻¹ := by rw [mul_inv_cancel₀ hc1_ne0, one_mul]
      have h2 : c₂ * det7 v₂ p * (c₁ * c₂ * D)⁻¹ = det7 v₂ p * (c₁ * D)⁻¹ := by
        rw [show c₁ * c₂ * D = c₂ * (c₁ * D) by ring, mul_inv]
        calc c₂ * det7 v₂ p * (c₂⁻¹ * (c₁ * D)⁻¹)
            = (c₂ * c₂⁻¹) * (det7 v₂ p * (c₁ * D)⁻¹) := by ring
          _ = det7 v₂ p * (c₁ * D)⁻¹ := by rw [mul_inv_cancel₀ hc2_ne0, one_mul]
      rw [add_mul, h1, h2, add_comm]
    have hc12D : c₁ * c₂ * D ≠ 0 := mul_ne_zero (mul_ne_zero hc1_ne0 hc2_ne0) hD0
    have hdiff : (T a).2 + (T a).1 = (T b).2 + (T b).1 ↔ (M a).2 + (M a).1 = (M b).2 + (M b).1 := by
      dsimp [T]; constructor <;> intro h <;> linear_combination h
    rw [hdiff, hlin a, hlin b]
    exact ⟨mul_right_cancel₀ (inv_ne_zero hc12D), fun h => by rw [h]⟩
  -- Since S avoids δ₁, δ₂, δ₃, S' is the graph of h : ZMod 7 → ZMod 7 with h 0 = 0, h inj, h x +
  -- x inj!
  have hav_det : ∀ {δ : Option (ZMod 7)}, δ ∉ determinedDirs S →
      ∀ a ∈ S, ∀ b ∈ S, det7 (dirVec7 δ) a = det7 (dirVec7 δ) b → a = b := by
    intro δ hav a ha b hb hdet
    by_contra hne
    apply hav
    rw [mem_determinedDirs]
    rw [det7_eq_iff_dir] at hdet
    cases δ with
    | none => exact ⟨a, ha, b, hb, hne, hdet⟩
    | some d => exact ⟨a, ha, b, hb, hne, hdet⟩
  have hfst_inj : Set.InjOn Prod.fst (S' : Set (ZMod 7 × ZMod 7)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    have hab : a = b := hav_det hav1 a ha b hb ((hT_v1 a b).mp hxy)
    rw [hab]
  have hfst_img : S'.image Prod.fst = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injOn hfst_inj, hS'_card, Finset.card_univ, ZMod.card])
  have hex_y : ∀ x : ZMod 7, ∃ y : ZMod 7, (x, y) ∈ S' := by
    intro x
    have hx : x ∈ S'.image Prod.fst := by rw [hfst_img]; exact Finset.mem_univ _
    rw [Finset.mem_image] at hx
    obtain ⟨⟨a, b⟩, hab, h1⟩ := hx
    exact ⟨b, h1 ▸ hab⟩
  choose h hh using hex_y
  have hS'_eq : S' = Finset.univ.image (fun x : ZMod 7 => (x, h x)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      have heq : p = (p.1, h p.1) := hfst_inj hp (hh p.1) rfl
      rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [Finset.card_image_of_injective _ (fun a b h' => congr_arg Prod.fst h'),
        Finset.card_univ, ZMod.card, hS'_card]
  have hh0 : h 0 = 0 := congr_arg Prod.snd (hfst_inj (hh 0) h0_mem rfl)
  have hhinj1 : Function.Injective h := by
    intro x y hxy
    have hx : (x, h x) ∈ S' := hh x
    have hy : (y, h y) ∈ S' := hh y
    rw [Finset.mem_image] at hx hy
    obtain ⟨a, ha, hTa⟩ := hx; obtain ⟨b, hb, hTb⟩ := hy
    have h2 : (T a).2 = (T b).2 := by rw [hTa, hTb]; exact hxy
    have hab : a = b := hav_det hav2 a ha b hb ((hT_v2 a b).mp h2)
    have h1 : (T a).1 = (T b).1 := by rw [hab]
    rw [hTa, hTb] at h1
    exact h1
  have hhinj2 : Function.Injective (fun x : ZMod 7 => h x + x) := by
    intro x y hxy
    have hx : (x, h x) ∈ S' := hh x
    have hy : (y, h y) ∈ S' := hh y
    rw [Finset.mem_image] at hx hy
    obtain ⟨a, ha, hTa⟩ := hx; obtain ⟨b, hb, hTb⟩ := hy
    have h3 : (T a).2 + (T a).1 = (T b).2 + (T b).1 := by rw [hTa, hTb]; exact hxy
    have hab : a = b := hav_det hav3 a ha b hb ((hT_v3 a b).mp h3)
    have h1 : (T a).1 = (T b).1 := by rw [hab]
    rw [hTa, hTb] at h1
    exact h1
  -- Apply f7_normalized_profile! First rule out the affine branch (contradicts ¬ IsCollinear S)
  rcases f7_normalized_profile h hh0 hhinj1 hhinj2 with ⟨sl, hsl⟩ | hprof
  · exfalso
    -- h x = sl * x means (M p).2 - sl * (M p).1 is constant on S, i.e., α * p.1 + β * p.2 is
    -- constant on S!
    have hlin_S : ∀ p ∈ S, (M p).2 - sl * (M p).1 = (M p₀).2 - sl * (M p₀).1 := by
      intro p hp
      have hm : T p ∈ S' := Finset.mem_image_of_mem _ hp
      rw [hS'_eq, Finset.mem_image] at hm
      obtain ⟨x, _, hTx⟩ := hm
      have h1 : (T p).1 = x := (congr_arg Prod.fst hTx).symm
      have h2 : (T p).2 = sl * x := (congr_arg Prod.snd hTx).symm.trans (hsl x)
      dsimp [T] at h1 h2
      linear_combination h2 - sl * h1
    -- Expand (M p).2 - sl * (M p).1 = A * p.2 + B * p.1 with (A, B) ≠ (0, 0)
    set A : ZMod 7 := v₂.1 * (c₁ * D)⁻¹ - sl * (v₁.1 * (c₂ * D)⁻¹)
    set B : ZMod 7 := -(v₂.2 * (c₁ * D)⁻¹) + sl * (v₁.2 * (c₂ * D)⁻¹)
    have hAB_eq : ∀ p : ZMod 7 × ZMod 7, (M p).2 - sl * (M p).1 = A * p.2 + B * p.1 := by
      intro p; dsimp [M, det7, A, B]; ring
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra h0
      push Not at h0
      rcases h0 with ⟨hA, hB⟩
      -- Then M(p).2 = sl * M(p).1 for ALL p ∈ (ZMod 7)², contradicting injectivity of M!
      have hall0 : ∀ p : ZMod 7 × ZMod 7, (M p).2 = sl * (M p).1 := by
        intro p; have := hAB_eq p; rw [hA, hB] at this; linear_combination this
      -- Wait: M maps (ZMod 7)² bijectively onto (ZMod 7)², so some p has M p = (0, 1)!
      have hsurj : Function.Surjective M := Finite.injective_iff_surjective.mp hM_inj
      obtain ⟨p, hp⟩ := hsurj (0, 1)
      have := hall0 p
      rw [hp] at this
      simp at this
    apply hnc
    by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := hAB_ne.resolve_left (not_not.mpr hA0)
      left
      refine ⟨((M p₀).2 - sl * (M p₀).1) * B⁻¹, fun p hp => ?_⟩
      have h1 := hlin_S p hp
      rw [hAB_eq, hA0, zero_mul, zero_add] at h1
      rw [← h1, mul_comm B p.1, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
    · right
      refine ⟨-B * A⁻¹, ((M p₀).2 - sl * (M p₀).1) * A⁻¹, fun p hp => ?_⟩
      have h1 := hlin_S p hp
      rw [hAB_eq] at h1
      have hmul : A * p.2 = ((M p₀).2 - sl * (M p₀).1) - B * p.1 := by linear_combination h1
      calc p.2 = A⁻¹ * (A * p.2) := by rw [← mul_assoc, inv_mul_cancel₀ hA0, one_mul]
        _ = A⁻¹ * (((M p₀).2 - sl * (M p₀).1) - B * p.1) := by rw [hmul]
        _ = -B * A⁻¹ * p.1 + ((M p₀).2 - sl * (M p₀).1) * A⁻¹ := by ring
  -- Non-collinear branch: express p.2 + γ * p.1 = det7 (dirVec7 (some (-γ))) p as a linear
  -- combination of (T p).2 + m * (T p).1!
  · set vγ := dirVec7 (some (-γ))
    set d₁ : ZMod 7 := det7 vγ v₂ * D⁻¹
    set d₂ : ZMod 7 := det7 v₁ vγ * D⁻¹
    have hd1_ne0 : d₁ ≠ 0 := mul_ne_zero (det7_dirVec_ne_zero hγ2) (inv_ne_zero hD0)
    have hd2_ne0 : d₂ ≠ 0 := mul_ne_zero (det7_dirVec_ne_zero hγ1.symm) (inv_ne_zero hD0)
    have hvγ_1 : d₁ * v₁.1 + d₂ * v₂.1 = vγ.1 := by
      dsimp [d₁, d₂, D, det7]
      have hmul : (vγ.1 * v₂.2 - vγ.2 * v₂.1) * v₁.1 + (v₁.1 * vγ.2 - v₁.2 * vγ.1) * v₂.1 =
          vγ.1 * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by ring
      calc (vγ.1 * v₂.2 - vγ.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₁.1 +
            (v₁.1 * vγ.2 - v₁.2 * vγ.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₂.1
          = ((vγ.1 * v₂.2 - vγ.2 * v₂.1) * v₁.1 + (v₁.1 * vγ.2 - v₁.2 * vγ.1) * v₂.1) *
              (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ := by ring
        _ = vγ.1 * ((v₁.1 * v₂.2 - v₁.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹) := by
          rw [hmul]; ring
        _ = vγ.1 := by rw [mul_inv_cancel₀ hD0', mul_one]
    have hvγ_2 : d₁ * v₁.2 + d₂ * v₂.2 = vγ.2 := by
      dsimp [d₁, d₂, D, det7]
      have hmul : (vγ.1 * v₂.2 - vγ.2 * v₂.1) * v₁.2 + (v₁.1 * vγ.2 - v₁.2 * vγ.1) * v₂.2 =
          vγ.2 * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by ring
      calc (vγ.1 * v₂.2 - vγ.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₁.2 +
            (v₁.1 * vγ.2 - v₁.2 * vγ.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ * v₂.2
          = ((vγ.1 * v₂.2 - vγ.2 * v₂.1) * v₁.2 + (v₁.1 * vγ.2 - v₁.2 * vγ.1) * v₂.2) *
              (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹ := by ring
        _ = vγ.2 * ((v₁.1 * v₂.2 - v₁.2 * v₂.1) * (v₁.1 * v₂.2 - v₁.2 * v₂.1)⁻¹) := by
          rw [hmul]; ring
        _ = vγ.2 := by rw [mul_inv_cancel₀ hD0', mul_one]
    -- det7 vγ p = d₁ * det7 v₁ p + d₂ * det7 v₂ p = (d₂ * c₁ * D) * ((M p).2 + m * (M p).1)
    set α_sc : ZMod 7 := d₂ * c₁ * D
    have hα_ne0 : α_sc ≠ 0 := mul_ne_zero (mul_ne_zero hd2_ne0 hc1_ne0) hD0
    set m : ZMod 7 := (d₁ * c₂) * (d₂ * c₁)⁻¹
    have hm0 : m ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd1_ne0 hc2_ne0) (inv_ne_zero (mul_ne_zero hd2_ne0 hc1_ne0))
    have hm1 : m ≠ 1 := by
      intro hm1
      -- m = 1 ⇒ d₁ * c₂ = d₂ * c₁ ⇒ det7 vγ v₃ = 0, contradicting hγ3!
      have heq_dc : d₁ * c₂ = d₂ * c₁ := by
        have := congr_arg (fun z => z * (d₂ * c₁)) hm1
        dsimp [m] at this
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd2_ne0 hc1_ne0), mul_one, one_mul] at this
        exact this
      have hdet0 : det7 vγ v₃ = 0 := by
        dsimp [det7]
        rw [← hvγ_1, ← hvγ_2, ← hv3_1, ← hv3_2]
        have hfact : (d₁ * v₁.1 + d₂ * v₂.1) * (c₁ * v₁.2 + c₂ * v₂.2) -
            (d₁ * v₁.2 + d₂ * v₂.2) * (c₁ * v₁.1 + c₂ * v₂.1) =
            (d₁ * c₂ - d₂ * c₁) * (v₁.1 * v₂.2 - v₁.2 * v₂.1) := by ring
        rw [hfact, heq_dc, sub_self, zero_mul]
      exact det7_dirVec_ne_zero hγ3 hdet0
    -- Explicit affine bijection φ : ZMod 7 → ZMod 7 linking fibres of p.2 + γ * p.1 on S to
    -- fibres of h x + m * x!
    set β_sc : ZMod 7 := α_sc * ((M p₀).2 + m * (M p₀).1)
    let φ : ZMod 7 → ZMod 7 := fun c => (c - β_sc) * α_sc⁻¹
    have hφ_bij : Function.Bijective φ := by
      rw [← Finite.injective_iff_bijective]
      intro a b hab
      exact sub_left_inj.mp (mul_right_cancel₀ (inv_ne_zero hα_ne0) hab)
    have hfib_transfer : ∀ c : ZMod 7,
        (S.filter (fun p => p.2 + γ * p.1 = c)).card =
        (Finset.univ.filter (fun x : ZMod 7 => h x + m * x = φ c)).card := by
      intro c
      have hlin_p : ∀ p : ZMod 7 × ZMod 7,
          p.2 + γ * p.1 = α_sc * ((T p).2 + m * (T p).1) + β_sc := by
        intro p
        have hdetγ : p.2 + γ * p.1 = det7 vγ p := by
          dsimp [vγ, det7, dirVec7]; ring
        have hdet_exp : det7 vγ p = d₁ * det7 v₁ p + d₂ * det7 v₂ p := by
          dsimp [det7]; rw [← hvγ_1, ← hvγ_2]; ring
        have hm_mul : α_sc * m = d₁ * c₂ * D := by
          dsimp [α_sc, m]
          calc d₂ * c₁ * D * (d₁ * c₂ * (d₂ * c₁)⁻¹)
              = ((d₂ * c₁) * (d₂ * c₁)⁻¹) * (d₁ * c₂ * D) := by ring
            _ = d₁ * c₂ * D := by rw [mul_inv_cancel₀ (mul_ne_zero hd2_ne0 hc1_ne0), one_mul]
        have h1 : d₁ * det7 v₁ p = α_sc * m * (M p).1 := by
          rw [hm_mul]; dsimp [M]
          calc d₁ * det7 v₁ p
              = d₁ * det7 v₁ p * ((c₂ * D) * (c₂ * D)⁻¹) := by
                rw [mul_inv_cancel₀ hc2D, mul_one]
            _ = d₁ * c₂ * D * (det7 v₁ p * (c₂ * D)⁻¹) := by ring
        have h2 : d₂ * det7 v₂ p = α_sc * (M p).2 := by
          dsimp [α_sc, M]
          calc d₂ * det7 v₂ p
              = d₂ * det7 v₂ p * ((c₁ * D) * (c₁ * D)⁻¹) := by
                rw [mul_inv_cancel₀ hc1D, mul_one]
            _ = d₂ * c₁ * D * (det7 v₂ p * (c₁ * D)⁻¹) := by ring
        rw [hdetγ, hdet_exp, h1, h2]
        dsimp [T, β_sc]; ring
      refine Finset.card_bij (fun p _ => (T p).1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hm' : T p ∈ S' := Finset.mem_image_of_mem _ hp.1
        have hTp2 : (T p).2 = h (T p).1 := congr_arg Prod.snd (hfst_inj hm' (hh (T p).1) rfl)
        have hval := hlin_p p
        rw [hp.2, hTp2] at hval
        dsimp [φ]
        have hsub : c - β_sc = α_sc * (h (T p).1 + m * (T p).1) := by linear_combination hval
        rw [hsub]
        calc h (T p).1 + m * (T p).1
            = (h (T p).1 + m * (T p).1) * (α_sc * α_sc⁻¹) := by rw [mul_inv_cancel₀ hα_ne0, mul_one]
          _ = α_sc * (h (T p).1 + m * (T p).1) * α_sc⁻¹ := by ring
      · intro a ha b hb h1
        have hTa : T a ∈ S' := Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
        have hTb : T b ∈ S' := Finset.mem_image_of_mem _ (Finset.mem_filter.mp hb).1
        exact hT_inj (hfst_inj hTa hTb h1)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hmem : (x, h x) ∈ S' := hh x
        rw [Finset.mem_image] at hmem
        obtain ⟨p, hp, hTp⟩ := hmem
        refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, congr_arg Prod.fst hTp⟩
        rw [hlin_p p, congr_arg Prod.fst hTp, congr_arg Prod.snd hTp, hx]
        dsimp [φ]
        rw [mul_comm α_sc, mul_assoc, inv_mul_cancel₀ hα_ne0, mul_one]
        ring
    obtain ⟨h4_or_all, h4_or_3⟩ := hprof m hm0 hm1
    constructor
    · intro c; rw [hfib_transfer c]; exact h4_or_all (φ c)
    · rcases h4_or_3 with ⟨c', hc'⟩ | h3
      · left
        obtain ⟨c, rfl⟩ := hφ_bij.2 c'
        exact ⟨c, by rw [hfib_transfer c]; exact hc'⟩
      · right
        rw [← h3]
        refine Finset.card_bij (fun c _ => φ c) ?_ (fun a _ b _ h => hφ_bij.1 h) ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          rwa [← hfib_transfer c]
        · intro c' hc'
          obtain ⟨c, rfl⟩ := hφ_bij.2 c'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
          exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfib_transfer c]; exact hc'⟩,
            rfl⟩


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
