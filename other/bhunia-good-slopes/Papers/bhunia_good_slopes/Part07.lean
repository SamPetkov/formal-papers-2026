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

public import Papers.bhunia_good_slopes.Part06

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 7)

Part 7 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-- Sublemma 4.3b: For `n = 3 * p * q` (`5 ≤ p < q`, `2 * p - 3 ≤ q`) and `1 ≤ |M| ≤ 2 * p - 3`,
    Case A is impossible and we are forced into Case B:
    `q = 2 * p - 3`, `M = {α₁, α₂} ×ˢ B` with `α₁ ≠ α₂` and `B.card = p - 2`. -/
lemma reduce_to_caseB_3pq {p q : ℕ} [NeZero (3 * p)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hlt : p < q) (hqge : 2 * p - 3 ≤ q)
    (g₁ : ZMod (3 * p) × ZMod q → ZMod (3 * p)) (g₂ : ZMod (3 * p) × ZMod q → ZMod q)
    (hMpos : 1 ≤ (MissingUnits g₁ g₂).card)
    (hMle : (MissingUnits g₁ g₂).card ≤ 2 * p - 3) :
    q = 2 * p - 3 ∧
    ∃ (α₁ α₂ : (ZMod (3 * p))ˣ) (B : Finset (ZMod q)ˣ),
      α₁ ≠ α₂ ∧ B.card = p - 2 ∧
      MissingUnits g₁ g₂ = ({α₁, α₂} : Finset (ZMod (3 * p))ˣ) ×ˢ B := by
  have h3p : Nat.Prime 3 := by decide
  have hcop3p : Nat.Coprime 3 p := (Nat.coprime_primes h3p hp).mpr (by omega)
  have htot3p : totient (3 * p) = 2 * (p - 1) := by
    rw [totient_mul hcop3p, totient_prime h3p, totient_prime hp]
  -- Every column has a good row since |M| ≤ 2p - 3 < 2(p - 1) = φ(3p)
  have hcol_has_good : ∀ γ : (ZMod q)ˣ, ∃ α₀ : (ZMod (3 * p))ˣ, α₀ ∉ missingCol g₁ g₂ γ := by
    intro γ
    have hlt_col : (missingCol g₁ g₂ γ).card < (Finset.univ : Finset (ZMod (3 * p))ˣ).card := by
      rw [Finset.card_univ, card_units_zmod, htot3p]
      have hle_M : (missingCol g₁ g₂ γ).card ≤ (MissingUnits g₁ g₂).card := by
        rw [card_MissingUnits_eq_sum_cols]
        exact Finset.single_le_sum (f := fun γ' => (missingCol g₁ g₂ γ').card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ)
      omega
    obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_col
    exact ⟨α₀, hα₀⟩
  -- Every nonempty column has ≥ 2 missing units (by col_projection + Cor 4.2a(1))
  have hcol_ge2 : ∀ γ : (ZMod q)ˣ, (missingCol g₁ g₂ γ).Nonempty → 2 ≤ (missingCol g₁ g₂ γ).card :=
    by
    intro γ ⟨α, hα⟩
    obtain ⟨h1, h2, _⟩ := col_projection g₁ g₂ γ (hcol_has_good γ)
    have hex_c : ∃ c : ZMod q, α ∉ GoodUnitsOfSet (colSet g₁ g₂ γ c) := by
      by_contra hall
      push Not at hall
      exact ((h2 α).mpr hall) hα
    obtain ⟨c, hc⟩ := hex_c
    have hne_univ : GoodUnitsOfSet (colSet g₁ g₂ γ c) ≠ Finset.univ := by
      intro hu; rw [hu] at hc; exact hc (Finset.mem_univ _)
    have hge2 := z3p_card_missing_ge_two hp hp5 (colSet g₁ g₂ γ c) (h1 c).2.2 hne_univ
    have hsub : Finset.univ \ GoodUnitsOfSet (colSet g₁ g₂ γ c) ⊆ missingCol g₁ g₂ γ := by
      intro β hβ
      by_contra hgood
      exact (Finset.mem_sdiff.mp hβ).2 ((h2 β).mp hgood c)
    exact hge2.trans (Finset.card_le_card hsub)
  let B : Finset (ZMod q)ˣ := Finset.univ.filter (fun γ => (missingCol g₁ g₂ γ).Nonempty)
  have hsum_B : (MissingUnits g₁ g₂).card = ∑ γ ∈ B, (missingCol g₁ g₂ γ).card := by
    rw [card_MissingUnits_eq_sum_cols]
    symm
    refine Finset.sum_subset (Finset.subset_univ B) (fun γ _ hγ => ?_)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_nonempty_iff_eq_empty] at hγ
    rw [hγ, Finset.card_empty]
  have hB_pos : 1 ≤ B.card := by
    by_contra h0
    have hemp : B = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hsum_B
    omega
  have hB_le : B.card ≤ p - 2 := by
    have h2B : 2 * B.card ≤ (MissingUnits g₁ g₂).card := by
      rw [hsum_B]
      calc 2 * B.card = ∑ _γ ∈ B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ γ ∈ B, (missingCol g₁ g₂ γ).card :=
            Finset.sum_le_sum (fun γ hγ => hcol_ge2 γ (Finset.mem_filter.mp hγ).2)
    omega
  have hrow_sub_B : ∀ α : (ZMod (3 * p))ˣ, missingRow g₁ g₂ α ⊆ B := by
    intro α γ hγ
    rw [mem_missingRow] at hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨α, mem_missingCol.mpr hγ⟩⟩
  have hrow_le_B : ∀ α : (ZMod (3 * p))ˣ, (missingRow g₁ g₂ α).card ≤ B.card :=
    fun α => Finset.card_le_card (hrow_sub_B α)
  -- Case A: B.card = 1 is impossible
  have hB_ne_one : B.card ≠ 1 := by
    intro hB1
    obtain ⟨γ₀, hB_eq⟩ := Finset.card_eq_one.mp hB1
    have hγ₀_mem : γ₀ ∈ B := by rw [hB_eq]; simp
    obtain ⟨α₀, hα₀⟩ := (Finset.mem_filter.mp hγ₀_mem).2
    obtain ⟨αs, hαs⟩ := hcol_has_good γ₀
    have hrow_eq_one : ∀ α ∈ missingCol g₁ g₂ γ₀, (missingRow g₁ g₂ α).card = 1 := by
      intro α hα
      have hsub : missingRow g₁ g₂ α ⊆ {γ₀} := by rw [← hB_eq]; exact hrow_sub_B α
      have hmem : γ₀ ∈ missingRow g₁ g₂ α := mem_missingRow.mpr (mem_missingCol.mp hα)
      have heq : missingRow g₁ g₂ α = {γ₀} :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨γ₀, hmem⟩)
      rw [heq, Finset.card_singleton]
    have hq7 : 7 ≤ q := by omega
    have hcp1 := cross_pigeonhole_3pq hp hq hp5 hlt hcop3p g₁ g₂ α₀ γ₀
      (mem_missingRow.mpr (mem_missingCol.mp hα₀)) (by rw [hrow_eq_one α₀ hα₀]; omega)
    set α' := (unitsCRT hcop3p).symm ((unitsCRT hcop3p αs).1, (unitsCRT hcop3p α₀).2)
    have hα'_mem : α' ∈ missingCol g₁ g₂ γ₀ := hcp1.1 (unitsCRT hcop3p αs).1
    have hcp2 := cross_pigeonhole_3pq hp hq hp5 hlt hcop3p g₁ g₂ α' γ₀
      (mem_missingRow.mpr (mem_missingCol.mp hα'_mem)) (by rw [hrow_eq_one α' hα'_mem]; omega)
    have hαs_mem : αs ∈ missingCol g₁ g₂ γ₀ := by
      have := hcp2.2.1 (unitsCRT hcop3p αs).2
      simpa [α'] using this
    exact hαs hαs_mem
  have hB_ge2 : 2 ≤ B.card := by omega
  -- If 2 * B.card < q - 1, every column in B has ≥ p elements, forcing 2 * p ≤ |M| ≤ 2p - 3
  have hnot_small_B : ¬ (2 * B.card < q - 1) := by
    intro hsm
    have hcol_ge_p : ∀ γ ∈ B, p ≤ (missingCol g₁ g₂ γ).card := by
      intro γ hγ
      obtain ⟨α, hα⟩ := (Finset.mem_filter.mp hγ).2
      have hα_sm : 2 * (missingRow g₁ g₂ α).card < q - 1 := by
        have := hrow_le_B α; omega
      exact (cross_pigeonhole_3pq hp hq hp5 hlt hcop3p g₁ g₂ α γ
        (mem_missingRow.mpr (mem_missingCol.mp hα)) hα_sm).2.2
    have hMp : B.card * p ≤ (MissingUnits g₁ g₂).card := by
      rw [hsum_B]
      calc B.card * p = ∑ _γ ∈ B, p := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ B, (missingCol g₁ g₂ γ).card := Finset.sum_le_sum hcol_ge_p
    have h2p : 2 * p ≤ B.card * p := Nat.mul_le_mul_right p hB_ge2
    omega
  -- Therefore q = 2p - 3 and B.card = p - 2
  have hq_eq : q = 2 * p - 3 := by omega
  have hB_eq : B.card = p - 2 := by omega
  -- Every nonempty row must meet ALL of B (otherwise its column has ≥ p, giving |M| ≥ 3p - 6 > 2p
  -- - 3)
  let A : Finset (ZMod (3 * p))ˣ := Finset.univ.filter (fun α => (missingRow g₁ g₂ α).Nonempty)
  have hrow_full : ∀ α ∈ A, missingRow g₁ g₂ α = B := by
    intro α hα
    obtain ⟨γ₀, hγ₀⟩ := (Finset.mem_filter.mp hα).2
    by_contra hne
    have hlt_row : (missingRow g₁ g₂ α).card < B.card := by
      have hle := hrow_le_B α
      by_contra hge
      exact hne (Finset.eq_of_subset_of_card_le (hrow_sub_B α) (by omega))
    have hsm : 2 * (missingRow g₁ g₂ α).card < q - 1 := by omega
    have hγ₀_ge_p := (cross_pigeonhole_3pq hp hq hp5 hlt hcop3p g₁ g₂ α γ₀ hγ₀ hsm).2.2
    have hγ₀_B : γ₀ ∈ B := hrow_sub_B α hγ₀
    have hsum_split : (MissingUnits g₁ g₂).card =
        (missingCol g₁ g₂ γ₀).card + ∑ γ ∈ B.erase γ₀, (missingCol g₁ g₂ γ).card := by
      rw [hsum_B, ← Finset.add_sum_erase _ _ hγ₀_B]
    have hrest : 2 * (B.card - 1) ≤ ∑ γ ∈ B.erase γ₀, (missingCol g₁ g₂ γ).card := by
      calc 2 * (B.card - 1) = 2 * (B.erase γ₀).card := by rw [Finset.card_erase_of_mem hγ₀_B]
        _ = ∑ _γ ∈ B.erase γ₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ γ ∈ B.erase γ₀, (missingCol g₁ g₂ γ).card :=
            Finset.sum_le_sum (fun γ hγ =>
              hcol_ge2 γ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hγ)).2)
    omega
  -- Hence MissingUnits = A ×ˢ B
  have hprod : MissingUnits g₁ g₂ = A ×ˢ B := by
    ext ⟨α, γ⟩
    simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hα : (missingRow g₁ g₂ α).Nonempty := ⟨γ, mem_missingRow.mpr h⟩
      exact ⟨hα, hrow_sub_B α (mem_missingRow.mpr h)⟩
    · rintro ⟨hα, hγ⟩
      have hαA : α ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
      rw [← hrow_full α hαA] at hγ
      exact mem_missingRow.mp hγ
  -- Compute A.card = 2
  have hA_card : A.card = 2 := by
    have hcard_prod : (MissingUnits g₁ g₂).card = A.card * B.card := by
      rw [hprod, Finset.card_product]
    have hA_ge2 : 2 ≤ A.card := by
      obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hcol_eq : missingCol g₁ g₂ γ₀ = A := by
        ext α
        rw [mem_missingCol, hprod, Finset.mem_product]
        exact ⟨And.left, fun h => ⟨h, hγ₀⟩⟩
      rw [← hcol_eq]
      exact hcol_ge2 γ₀ (Finset.mem_filter.mp hγ₀).2
    have hA_lt3 : A.card < 3 := by
      by_contra h3
      have h3p : 3 * (p - 2) ≤ A.card * B.card := by
        rw [hB_eq]; exact Nat.mul_le_mul_right (p - 2) (by omega)
      omega
    omega
  obtain ⟨α₁, α₂, hne, hA_eq⟩ := Finset.card_eq_two.mp hA_card
  exact ⟨hq_eq, α₁, α₂, B, hne, hB_eq, by rw [hprod, hA_eq]⟩

/-! ## Lemma 4.4: Unified Elimination of Case B (`q = 2 * p - 3`, `M = {α₁, α₂} ×ˢ B`) -/

/-- Helper: every bijection of `ZMod 3` is affine `x ↦ ε * x + c` for some `ε : (ZMod 3)ˣ`, `c :
ZMod 3`. -/
lemma perm_zmod3_affine (π : ZMod 3 → ZMod 3) (hbij : Function.Bijective π) :
    ∃ (ε : (ZMod 3)ˣ) (c : ZMod 3), ∀ x : ZMod 3, π x = (ε : ZMod 3) * x + c := by
  set c := π 0
  set d := π 1 - π 0
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (1 : ZMod 3) ≠ 0) (hbij.1 h))
  have hd_cases : d = 1 ∨ d = 2 := (zmod3_cases d).resolve_left hd0
  rcases hd_cases with hd1 | hd2
  · refine ⟨1, c, ?_⟩
    have h1 : π 1 = 1 + c := by linear_combination hd1
    have h2 : π 2 = 2 + c := by
      have hne0 : π 2 - c ≠ 0 :=
        sub_ne_zero.mpr (fun h => (by decide : (2 : ZMod 3) ≠ 0) (hbij.1 h))
      have hne1 : π 2 - c ≠ 1 := by
        intro h
        have : π 2 = π 1 := by linear_combination h - h1
        exact (by decide : (2 : ZMod 3) ≠ 1) (hbij.1 this)
      have hw2 : π 2 - c = 2 := ((zmod3_cases (π 2 - c)).resolve_left hne0).resolve_left hne1
      linear_combination hw2
    intro x
    fin_cases x
    · change π 0 = 1 * 0 + c; simp [c]
    · change π 1 = 1 * 1 + c; linear_combination h1
    · change π 2 = 1 * 2 + c; linear_combination h2
  · refine ⟨⟨2, 2, by decide, by decide⟩, c, ?_⟩
    have h1 : π 1 = 2 + c := by linear_combination hd2
    have h2 : π 2 = 1 + c := by
      have hne0 : π 2 - c ≠ 0 :=
        sub_ne_zero.mpr (fun h => (by decide : (2 : ZMod 3) ≠ 0) (hbij.1 h))
      have hne2 : π 2 - c ≠ 2 := by
        intro h
        have : π 2 = π 1 := by linear_combination h - h1
        exact (by decide : (2 : ZMod 3) ≠ 1) (hbij.1 this)
      have hw1 : π 2 - c = 1 := ((zmod3_cases (π 2 - c)).resolve_left hne0).resolve_right hne2
      linear_combination hw1
    intro x
    fin_cases x
    · change π 0 = 2 * 0 + c; simp [c]
    · change π 1 = 2 * 1 + c; linear_combination h1
    · change π 2 = 2 * 2 + c
      rw [h2, show (2 : ZMod 3) * 2 = 1 by decide]

/-- Helper: in `ZMod p` (`p ≥ 5` prime), three pairwise distinct elements `d₀, d₁, d₂` have
    differences `d_j - d_i` (`i ≠ j`) that cannot all lie inside a 2-element set `{w₁, w₂}`. -/
lemma three_distinct_diffs_gt_two {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {d₀ d₁ d₂ w₁ w₂ : ZMod p}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂)
    (hmem : ∀ x y : ZMod p, (x = d₀ ∨ x = d₁ ∨ x = d₂) → (y = d₀ ∨ y = d₁ ∨ y = d₂) →
      x ≠ y → y - x = w₁ ∨ y - x = w₂) : False := by
  set u := d₁ - d₀
  set v := d₂ - d₁
  have hu0 : u ≠ 0 := sub_ne_zero.mpr h01.symm
  have hv0 : v ≠ 0 := sub_ne_zero.mpr h12.symm
  have huv0 : u + v ≠ 0 := by
    have : u + v = d₂ - d₀ := by dsimp [u, v]; ring
    rw [this]; exact sub_ne_zero.mpr h02.symm
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h3ne0 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hu_ne_neg : u ≠ -u := by
    intro h
    have : (2 : ZMod p) * u = 0 := by linear_combination h
    exact hu0 ((mul_eq_zero.mp this).resolve_left h2ne0)
  have hu_mem : u = w₁ ∨ u = w₂ := hmem d₀ d₁ (Or.inl rfl) (Or.inr (Or.inl rfl)) h01
  have hnu_mem : -u = w₁ ∨ -u = w₂ := by
    have := hmem d₁ d₀ (Or.inr (Or.inl rfl)) (Or.inl rfl) h01.symm
    have heq : d₀ - d₁ = -u := by dsimp [u]; ring
    rwa [heq] at this
  have hv_mem : v = w₁ ∨ v = w₂ := hmem d₁ d₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h12
  have huv_mem : u + v = w₁ ∨ u + v = w₂ := by
    have := hmem d₀ d₂ (Or.inl rfl) (Or.inr (Or.inr rfl)) h02
    have heq : d₂ - d₀ = u + v := by dsimp [u, v]; ring
    rwa [heq] at this
  have hset : ∀ x : ZMod p, (x = w₁ ∨ x = w₂) → (x = u ∨ x = -u) := by
    intro x hx
    rcases hu_mem with rfl | rfl <;> rcases hnu_mem with hnu | hnu
    · exact absurd hnu.symm hu_ne_neg
    · rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hnu.symm
    · rcases hx with rfl | rfl
      · exact Or.inr hnu.symm
      · exact Or.inl rfl
    · exact absurd hnu.symm hu_ne_neg
  rcases hset v hv_mem with hv_u | hv_nu
  · rcases hset (u + v) huv_mem with h1 | h2
    · have : v = 0 := by linear_combination h1
      exact hv0 this
    · have : (3 : ZMod p) * u = 0 := by linear_combination h2 - hv_u
      exact hu0 ((mul_eq_zero.mp this).resolve_left h3ne0)
  · exact huv0 (by linear_combination hv_nu)

/-- Step 3 Helper (No Orbit-1 Function Lemma on `ZMod (3 * p)`):
    For prime `p ≥ 5`, no function `h : ZMod (3 * p) → ZMod (3 * p)` has graph `P` missing
    EXACTLY two units `α₁, α₂` that share their mod-3 coordinate `a₀` (and differ mod `p`). -/
lemma no_orbit1_function_z3p {p : ℕ} [NeZero (3 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop3p : Nat.Coprime 3 p)
    (h : ZMod (3 * p) → ZMod (3 * p))
    {a₀ : (ZMod 3)ˣ} {a₁ₚ a₂ₚ : (ZMod p)ˣ} (hne : a₁ₚ ≠ a₂ₚ) :
    let P : Finset (ZMod (3 * p) × ZMod (3 * p)) := Finset.univ.image (fun s => (s, h s))
    Finset.univ \ GoodUnitsOfSet P ≠
      {(unitsCRT hcop3p).symm (a₀, a₁ₚ), (unitsCRT hcop3p).symm (a₀, a₂ₚ)} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let e := ZMod.chineseRemainder hcop3p
  intro P hmiss
  let h₃ : ZMod 3 × ZMod p → ZMod 3 := fun s => (e (h (e.symm s))).1
  let hₚ : ZMod 3 × ZMod p → ZMod p := fun s => (e (h (e.symm s))).2
  -- Bijectivity equivalence in CRT coordinates
  have hgood_iff : ∀ (c₃ : (ZMod 3)ˣ) (cₚ : (ZMod p)ˣ),
      (unitsCRT hcop3p).symm (c₃, cₚ) ∈ GoodUnitsOfSet P ↔
      Function.Bijective (fun s : ZMod 3 × ZMod p =>
        (h₃ s + (c₃ : ZMod 3) * s.1, hₚ s + (cₚ : ZMod p) * s.2)) := by
    intro c₃ cₚ
    rw [mem_GoodUnitsOfSet, ← Finite.injective_iff_bijective]
    have hcrt : ∀ s : ZMod 3 × ZMod p,
        e (h (e.symm s) +
          (((unitsCRT hcop3p).symm (c₃, cₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * e.symm s) =
          (h₃ s + (c₃ : ZMod 3) * s.1, hₚ s + (cₚ : ZMod p) * s.2) := by
      intro s
      rw [map_add, map_mul, crt_unitsCRT_symm_val, e.apply_symm_apply]
      rfl
    constructor
    · intro hinj x y hxy
      have hx : (e.symm x, h (e.symm x)) ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hy : (e.symm y, h (e.symm y)) ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have heq : h (e.symm x) +
        (((unitsCRT hcop3p).symm (c₃, cₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * e.symm x =
          h (e.symm y) +
            (((unitsCRT hcop3p).symm (c₃, cₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * e.symm y := by
        apply e.injective
        rw [hcrt, hcrt]
        exact hxy
      exact e.symm.injective (congr_arg Prod.fst (hinj hx hy heq))
    · intro hinj a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      have hxy : e x = e y := by
        apply hinj
        have hx := hcrt (e x)
        have hy := hcrt (e y)
        simp only [RingEquiv.symm_apply_apply] at hx hy
        dsimp only
        rw [← hx, ← hy]
        exact congr_arg e hab
      have : x = y := e.injective hxy
      rw [this]
  set b₀ : (ZMod 3)ˣ := -a₀
  have hb₀_ne : b₀ ≠ a₀ := (zmod3_unit_ne_neg a₀).symm
  have hrow_b₀_good : ∀ u : (ZMod p)ˣ,
      Function.Bijective (fun s : ZMod 3 × ZMod p =>
        (h₃ s + (b₀ : ZMod 3) * s.1, hₚ s + (u : ZMod p) * s.2)) := by
    intro u
    rw [← hgood_iff]
    by_contra hnot
    have hmem : (unitsCRT hcop3p).symm (b₀, u) ∈ Finset.univ \ GoodUnitsOfSet P :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hmiss, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hb₀_ne (congr_arg Prod.fst ((unitsCRT hcop3p).symm.injective h1))
    · exact hb₀_ne (congr_arg Prod.fst ((unitsCRT hcop3p).symm.injective h2))
  have hrow_a₀_good : ∀ u : (ZMod p)ˣ, u ≠ a₁ₚ → u ≠ a₂ₚ →
      Function.Bijective (fun s : ZMod 3 × ZMod p =>
        (h₃ s + (a₀ : ZMod 3) * s.1, hₚ s + (u : ZMod p) * s.2)) := by
    intro u h1 h2
    rw [← hgood_iff]
    by_contra hnot
    have hmem : (unitsCRT hcop3p).symm (a₀, u) ∈ Finset.univ \ GoodUnitsOfSet P :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    rw [hmiss, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with heq | heq
    · exact h1 (congr_arg Prod.snd ((unitsCRT hcop3p).symm.injective heq))
    · exact h2 (congr_arg Prod.snd ((unitsCRT hcop3p).symm.injective heq))
  -- Step 1: Every fibre R_r = {s | h₃ s + b₀ s.1 = r} is horizontal (hₚ = d_r) and s₁ ↦ u(s₁, s₂)
  -- is bijective
  let ufun : ZMod 3 × ZMod p → ZMod 3 := fun s => h₃ s + (b₀ : ZMod 3) * s.1
  let R : ZMod 3 → Finset (ZMod 3 × ZMod p) := fun r => Finset.univ.filter (fun s => ufun s = r)
  have hR_card : ∀ r : ZMod 3, (R r).card = p := by
    intro r
    have h1 := hrow_b₀_good 1
    calc (R r).card = (Finset.univ : Finset (ZMod p)).card := by
          refine Finset.card_bij (fun s _ => hₚ s + (1 : (ZMod p)ˣ) * s.2)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro x hx y hy hxy
            exact h1.1
              (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
          · intro v _
            obtain ⟨s, hs⟩ := h1.2 (r, v)
            exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_arg Prod.fst hs⟩,
              congr_arg Prod.snd hs⟩
      _ = p := by simp [ZMod.card]
  have hR_horiz : ∀ r : ZMod 3, ∃ d : ZMod p, ∀ s ∈ R r, hₚ s = d := by
    intro r
    let S : Finset (ZMod p × ZMod p) := (R r).image (fun s => (s.2, hₚ s))
    have hinj : Set.InjOn (fun s : ZMod 3 × ZMod p => (s.2, hₚ s)) (R r : Set _) := by
      intro x hx y hy hxy
      have h1 := hrow_b₀_good 1
      dsimp only at hxy
      have hfst : x.2 = y.2 := (Prod.mk.inj hxy).1
      have hsnd : hₚ x = hₚ y := (Prod.mk.inj hxy).2
      exact h1.1 (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        (by dsimp only; rw [hfst, hsnd]))
    have hS_inj : ∀ w : ZMod p, w ≠ 0 →
      Set.InjOn (fun pt : ZMod p × ZMod p => pt.2 + w * pt.1) S := by
      intro w hw a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      set wu : (ZMod p)ˣ := Units.mk0 w hw
      have hbi := hrow_b₀_good wu
      have hxy : x = y :=
        hbi.1 (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hab)
      rw [hxy]
    rcases coord_lemma S hS_inj with ⟨t₀, ht₀⟩ | ⟨d, hd⟩
    · exfalso
      have hsub : R r ⊆ (Finset.univ : Finset (ZMod 3)) ×ˢ {t₀} := by
        intro s hs
        rw [Finset.mem_product, Finset.mem_singleton]
        exact ⟨Finset.mem_univ _, ht₀ (s.2, hₚ s) (Finset.mem_image_of_mem _ hs)⟩
      have hle := Finset.card_le_card hsub
      rw [hR_card r, Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_singleton,
        mul_one] at hle
      omega
    · exact ⟨d, fun s hs => hd (s.2, hₚ s) (Finset.mem_image_of_mem _ hs)⟩
  choose d hd using hR_horiz
  have hhp_eq_d : ∀ s : ZMod 3 × ZMod p, hₚ s = d (ufun s) :=
    fun s => hd (ufun s) s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  -- For every s₂ : ZMod p, s₁ ↦ ufun (s₁, s₂) is bijective on ZMod 3
  have hpi_bij : ∀ s₂ : ZMod p, Function.Bijective (fun s₁ : ZMod 3 => ufun (s₁, s₂)) := by
    intro s₂
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    dsimp only at hxy
    have h1 := hrow_b₀_good 1
    have hp_eq : hₚ (x, s₂) = hₚ (y, s₂) := by rw [hhp_eq_d, hhp_eq_d, hxy]
    have hpair : (x, s₂) = (y, s₂) := h1.1 (Prod.ext hxy (by dsimp only; rw [hp_eq]))
    exact congr_arg Prod.fst hpair
  -- Step 2: Every π_{s₂} is affine: ufun (s₁, s₂) = ε s₂ * s₁ + c s₂
  have hpi_aff : ∀ s₂ : ZMod p, ∃ (ε : (ZMod 3)ˣ) (c : ZMod 3),
      ∀ s₁ : ZMod 3, ufun (s₁, s₂) = (ε : ZMod 3) * s₁ + c :=
    fun s₂ => perm_zmod3_affine _ (hpi_bij s₂)
  choose eps c_aff haff using hpi_aff
  have ha₀_rel : ∀ s : ZMod 3 × ZMod p,
      h₃ s + (a₀ : ZMod 3) * s.1 = ((eps s.2 : ZMod 3) - (a₀ : ZMod 3)) * s.1 + c_aff s.2 := by
    intro ⟨s₁, s₂⟩
    have h1 := haff s₂ s₁
    dsimp [ufun] at h1
    have hba : (a₀ : ZMod 3) - (b₀ : ZMod 3) = -(a₀ : ZMod 3) := by
      have hb : (b₀ : ZMod 3) = -(a₀ : ZMod 3) := rfl
      have h3z : (3 : ZMod 3) * (a₀ : ZMod 3) = 0 := by
        rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
      linear_combination h3z - hb
    linear_combination h1 + s₁ * hba
  -- Step 3: K_z and L partition ZMod p; |Q_z| = p = 3 * |K_z| + |L|
  let K : ZMod 3 → Finset (ZMod p) :=
    fun z => Finset.univ.filter (fun s₂ => eps s₂ = a₀ ∧ c_aff s₂ = z)
  let L : Finset (ZMod p) := Finset.univ.filter (fun s₂ => eps s₂ = b₀)
  let Q : ZMod 3 → Finset (ZMod 3 × ZMod p) :=
    fun z => Finset.univ.filter (fun s => h₃ s + (a₀ : ZMod 3) * s.1 = z)
  have heps_dich : ∀ s₂ : ZMod p, eps s₂ = a₀ ∨ eps s₂ = b₀ := by
    intro s₂
    have hu : ∀ u v : (ZMod 3)ˣ, u = v ∨ u = -v := by
      intro u v
      have hu' : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 :=
        (zmod3_cases (u : ZMod 3)).resolve_left u.ne_zero
      have hv' : (v : ZMod 3) = 1 ∨ (v : ZMod 3) = 2 :=
        (zmod3_cases (v : ZMod 3)).resolve_left v.ne_zero
      rcases hu' with h1 | h1 <;> rcases hv' with h2 | h2
      · left; apply Units.ext; rw [h1, h2]
      · right; apply Units.ext; simp only [h1, h2, Units.val_neg]; decide
      · right; apply Units.ext; simp only [h1, h2, Units.val_neg]; decide
      · left; apply Units.ext; rw [h1, h2]
    exact hu (eps s₂) a₀
  -- Pick two distinct good units b₁ ≠ b₂ in Row a₀ (since p - 1 ≥ 4, removing {a₁ₚ, a₂ₚ} leaves ≥
  -- 2)
  have hex_good2 : ∃ b₁ b₂ : (ZMod p)ˣ, b₁ ≠ b₂ ∧
      b₁ ≠ a₁ₚ ∧ b₁ ≠ a₂ₚ ∧ b₂ ≠ a₁ₚ ∧ b₂ ≠ a₂ₚ := by
    let G : Finset (ZMod p)ˣ := Finset.univ \ {a₁ₚ, a₂ₚ}
    have hG_card : 2 ≤ G.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_units_zmod,
        totient_prime hp, Finset.card_pair hne]
      omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
    simp only [G, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hb₁ hb₂
    exact ⟨b₁, b₂, hb12, hb₁.1, hb₁.2, hb₂.1, hb₂.2⟩
  obtain ⟨b₁, b₂, hb12, hb1_1, hb1_2, hb2_1, hb2_2⟩ := hex_good2
  have hQ_card : ∀ z : ZMod 3, (Q z).card = p := by
    intro z
    have hbi := hrow_a₀_good b₁ hb1_1 hb1_2
    calc (Q z).card
        = (Finset.univ : Finset (ZMod p)).card := by
            refine Finset.card_bij (fun s _ => hₚ s + (b₁ : ZMod p) * s.2)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro x hx y hy hxy
              exact hbi.1
                (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
            · intro v _
              obtain ⟨s, hs⟩ := hbi.2 (z, v)
              exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_arg Prod.fst hs⟩,
                congr_arg Prod.snd hs⟩
      _ = p := by simp [ZMod.card]
  -- For s₂ ∈ L, unique s₁ with (s₁, s₂) ∈ Q z
  have hL_unique : ∀ (z : ZMod 3) (s₂ : ZMod p), s₂ ∈ L →
      ∃! s₁ : ZMod 3, (s₁, s₂) ∈ Q z := by
    intro z s₂ hs₂
    have heps : eps s₂ = b₀ := (Finset.mem_filter.mp hs₂).2
    have hdiff : (b₀ : ZMod 3) - (a₀ : ZMod 3) = (a₀ : ZMod 3) := by
      have hb : (b₀ : ZMod 3) = -(a₀ : ZMod 3) := rfl
      have h3z : (3 : ZMod 3) * (a₀ : ZMod 3) = 0 := by
        rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
      linear_combination hb - h3z
    refine ⟨(a₀⁻¹ : (ZMod 3)ˣ) * (z - c_aff s₂), ?_, ?_⟩
    · simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ha₀_rel, heps, hdiff]
      have hinv : (a₀ : ZMod 3) * ((a₀⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by
        exact_mod_cast Units.mul_inv a₀
      calc (a₀ : ZMod 3) * (((a₀⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (z - c_aff s₂)) + c_aff s₂
          = ((a₀ : ZMod 3) * ((a₀⁻¹ : (ZMod 3)ˣ) : ZMod 3)) * (z - c_aff s₂) + c_aff s₂ := by ring
        _ = 1 * (z - c_aff s₂) + c_aff s₂ := by rw [hinv]
        _ = z := by ring
    · intro s₁ hs₁
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁
      rw [ha₀_rel, heps, hdiff] at hs₁
      have hinv : ((a₀⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (a₀ : ZMod 3) = 1 := by
        exact_mod_cast Units.inv_mul a₀
      calc s₁ = 1 * s₁ := (one_mul _).symm
        _ = (((a₀⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (a₀ : ZMod 3)) * s₁ := by rw [hinv]
        _ = ((a₀⁻¹ : (ZMod 3)ˣ) : ZMod 3) * ((a₀ : ZMod 3) * s₁) := by ring
        _ = ((a₀⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (z - c_aff s₂) := by congr 1; linear_combination hs₁
  -- Decompose Q z into (univ ×ˢ K z) ⊔ (Q z ∩ (univ ×ˢ L))
  have hQ_decomp : ∀ z : ZMod 3,
      Q z = ((Finset.univ : Finset (ZMod 3)) ×ˢ K z) ∪ (Q z).filter (fun s => s.2 ∈ L) := by
    intro z
    ext ⟨s₁, s₂⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Q, K, L]
    constructor
    · intro hval
      rcases heps_dich s₂ with he | he
      · left
        rw [ha₀_rel, he, sub_self, zero_mul, zero_add] at hval
        exact ⟨he, hval⟩
      · right
        exact ⟨hval, he⟩
    · rintro (⟨he, hc⟩ | ⟨hval, _⟩)
      · rw [ha₀_rel, he, sub_self, zero_mul, zero_add, hc]
      · exact hval
  have hQ_disj : ∀ z : ZMod 3,
      Disjoint ((Finset.univ : Finset (ZMod 3)) ×ˢ K z) ((Q z).filter (fun s => s.2 ∈ L)) := by
    intro z
    rw [Finset.disjoint_left]
    intro ⟨s₁, s₂⟩ h1 h2
    have ha : eps s₂ = a₀ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2.1
    have hb : eps s₂ = b₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2
    exact hb₀_ne (hb.symm.trans ha)
  have hQL_card : ∀ z : ZMod 3, ((Q z).filter (fun s => s.2 ∈ L)).card = L.card := by
    intro z
    refine Finset.card_bij (fun s _ => s.2)
      (fun s hs => (Finset.mem_filter.mp hs).2) ?_ ?_
    · intro x hx y hy h2
      rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      dsimp only at h2
      subst h2
      have hxQ := (Finset.mem_filter.mp hx).1
      have hyQ := (Finset.mem_filter.mp hy).1
      have hxL := (Finset.mem_filter.mp hx).2
      obtain ⟨s₁, _, huniq⟩ := hL_unique z x₂ hxL
      have h1x : x₁ = s₁ := huniq x₁ hxQ
      have h1y : y₁ = s₁ := huniq y₁ hyQ
      exact Prod.ext (h1x.trans h1y.symm) rfl
    · intro s₂ hs₂
      obtain ⟨s₁, hs₁, _⟩ := hL_unique z s₂ hs₂
      exact ⟨(s₁, s₂), Finset.mem_filter.mpr ⟨hs₁, hs₂⟩, rfl⟩
  have hK_eq_card : ∀ z : ZMod 3, 3 * (K z).card + L.card = p := by
    intro z
    have h1 := hQ_card z
    rw [hQ_decomp z, Finset.card_union_of_disjoint (hQ_disj z), Finset.card_product,
      Finset.card_univ, ZMod.card, hQL_card z] at h1
    exact h1
  -- Case split on (K 0).card: 0, 1, or ≥ 2
  rcases Nat.eq_zero_or_pos (K 0).card with hK0 | hKpos
  -- Subcase m = 0: L = univ, so every Qbar z avoids none and p-3 nonzero slopes ⇒ horizontal ⇒
  -- extremal!
  · have hL_card : L.card = p := by have := hK_eq_card 0; omega
    have hL_univ : L = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [hL_card, Finset.card_univ, ZMod.card])
    have hKz_empty : ∀ z : ZMod 3, K z = ∅ := by
      intro z
      have := hK_eq_card z
      exact Finset.card_eq_zero.mp (by omega)
    have hQ_snd_inj : ∀ z : ZMod 3, Set.InjOn Prod.snd (Q z : Set (ZMod 3 × ZMod p)) := by
      intro z x hx y hy hxy
      rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      dsimp only at hxy
      subst hxy
      have hxL : x₂ ∈ L := by rw [hL_univ]; exact Finset.mem_univ _
      obtain ⟨s₁, _, huniq⟩ := hL_unique z x₂ hxL
      have h1x := huniq x₁ hx
      have h1y := huniq y₁ hy
      exact Prod.ext (h1x.trans h1y.symm) rfl
    -- For every z, Qbar z is horizontal (hₚ constant on Q z)
    have hhp_const_Q : ∀ z : ZMod 3, ∃ c₀ : ZMod p, ∀ s ∈ Q z, hₚ s = c₀ := by
      intro z
      let Qbar : Finset (ZMod p × ZMod p) := (Q z).image (fun s => (s.2, hₚ s))
      have hinj : Set.InjOn (fun s : ZMod 3 × ZMod p => (s.2, hₚ s)) (Q z : Set _) :=
        fun x hx y hy hxy => hQ_snd_inj z hx hy (congr_arg Prod.fst hxy)
      have hQbar_card : Qbar.card = p := by rw [Finset.card_image_of_injOn hinj, hQ_card z]
      have hnone : none ∉ determinedDirs Qbar := by
        rw [mem_determinedDirs]
        rintro ⟨a, ha, b, hb, hab, h1⟩
        rw [Finset.mem_image] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        exact hab (by rw [hQ_snd_inj z hx hy h1])
      have hav_good : ∀ u : (ZMod p)ˣ, u ≠ a₁ₚ → u ≠ a₂ₚ →
        some (-(u : ZMod p)) ∉ determinedDirs Qbar := by
        intro u h1 h2 hmem
        rw [mem_determinedDirs] at hmem
        obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
        rw [Finset.mem_image] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        have hbi := hrow_a₀_good u h1 h2
        have heq2 : hₚ x + (u : ZMod p) * x.2 = hₚ y + (u : ZMod p) * y.2 := by
          dsimp only at hslope; linear_combination hslope
        have hxy : x = y :=
          hbi.1 (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) heq2)
        exact hab (by rw [hxy])
      -- Count avoided directions ≥ 1 + (p - 3) = p - 2
      let goodU : Finset (ZMod p)ˣ := Finset.univ \ {a₁ₚ, a₂ₚ}
      let avoided : Finset (Option (ZMod p)) :=
        insert none (goodU.image (fun u : (ZMod p)ˣ => some (-(u : ZMod p))))
      have hinj_av : Function.Injective (fun u : (ZMod p)ˣ => some (-(u : ZMod p))) := by
        intro x y h; injection h with h'; exact Units.ext (neg_inj.mp h')
      have hav_card : avoided.card = p - 2 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj_av,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_units_zmod,
          totient_prime hp, Finset.card_pair hne]
        omega
      have hdisj : Disjoint (determinedDirs Qbar) avoided := by
        rw [Finset.disjoint_left]
        intro δ hδ hav
        simp only [avoided, Finset.mem_insert, Finset.mem_image, goodU, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_singleton, not_or] at hav
        rcases hav with rfl | ⟨u, ⟨hu1, hu2⟩, rfl⟩
        · exact hnone hδ
        · exact hav_good u hu1 hu2 hδ
      have hdir_le : (determinedDirs Qbar).card ≤ 3 := by
        have hunion : (determinedDirs Qbar ∪ avoided).card ≤ p + 1 := by
          calc (determinedDirs Qbar ∪ avoided).card
              ≤ (Finset.univ : Finset (Option (ZMod p))).card := Finset.card_le_univ _
            _ = p + 1 := by rw [Finset.card_univ, Fintype.card_option, ZMod.card]
        rw [Finset.card_union_of_disjoint hdisj, hav_card] at hunion
        omega
      have hcol : IsCollinear Qbar := by
        by_contra hnc
        have hred := redei_direction_theorem hp (by omega) Qbar hQbar_card hnc
        omega
      classical
      obtain ⟨δ, c₀, hQbar_eq⟩ := eq_line_of_collinear_card hQbar_card hcol
      cases δ with
      | none =>
        exfalso
        have h2 : (c₀, (0 : ZMod p)) ∈ Qbar ∧ (c₀, (1 : ZMod p)) ∈ Qbar := by
          rw [hQbar_eq]; simp [OnLine]
        exact hnone (mem_determinedDirs.mpr ⟨(c₀, 0), h2.1, (c₀, 1), h2.2, by simp, rfl⟩)
      | some sl =>
        by_cases hsl : sl = 0
        · subst hsl
          refine ⟨c₀, fun s hs => ?_⟩
          have hmem : (s.2, hₚ s) ∈ Qbar := Finset.mem_image_of_mem _ hs
          rw [hQbar_eq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hmem
          linear_combination hmem
        · exfalso
          -- If sl ≠ 0, Qbar hits all p distinct y-values, contradicting hₚ s ∈ {d 0, d 1, d 2}
          have hy_sub : (Finset.univ : Finset (ZMod p)) ⊆ Finset.univ.image d := by
            intro y _
            set x : ZMod p := (y - c₀) * sl⁻¹
            have hmem : (x, y) ∈ Qbar := by
              rw [hQbar_eq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine]
              have hmul : sl * x = y - c₀ := by
                dsimp [x]; rw [mul_comm sl, mul_assoc, inv_mul_cancel₀ hsl, mul_one]
              linear_combination -hmul
            rw [Finset.mem_image] at hmem
            obtain ⟨s, _, hs⟩ := hmem
            have hy_eq : hₚ s = y := congr_arg Prod.snd hs
            rw [← hy_eq, hhp_eq_d]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hle := Finset.card_le_card hy_sub
          have h3 : (Finset.univ.image d).card ≤ 3 :=
            (Finset.card_image_le).trans (by rw [Finset.card_univ, ZMod.card])
          rw [Finset.card_univ, ZMod.card] at hle
          omega
    -- Then (a₀, a₁ₚ) IS good, contradicting hmiss!
    have hgood1 : (unitsCRT hcop3p).symm (a₀, a₁ₚ) ∈ GoodUnitsOfSet P := by
      rw [hgood_iff, ← Finite.injective_iff_bijective]
      intro x y hxy
      have h1 : h₃ x + (a₀ : ZMod 3) * x.1 = h₃ y + (a₀ : ZMod 3) * y.1 := congr_arg Prod.fst hxy
      have h2 : hₚ x + (a₁ₚ : ZMod p) * x.2 = hₚ y + (a₁ₚ : ZMod p) * y.2 := congr_arg Prod.snd hxy
      set z := h₃ x + (a₀ : ZMod 3) * x.1
      have hxQ : x ∈ Q z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hyQ : y ∈ Q z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩
      obtain ⟨c₀, hc₀⟩ := hhp_const_Q z
      rw [hc₀ x hxQ, hc₀ y hyQ] at h2
      have hs2 : x.2 = y.2 := mul_left_cancel₀ a₁ₚ.ne_zero (add_left_cancel h2)
      exact hQ_snd_inj z hxQ hyQ hs2
    have hnot1 : (unitsCRT hcop3p).symm (a₀, a₁ₚ) ∉ GoodUnitsOfSet P := by
      have : (unitsCRT hcop3p).symm (a₀, a₁ₚ) ∈ Finset.univ \ GoodUnitsOfSet P := by
        rw [hmiss]; simp
      exact (Finset.mem_sdiff.mp this).2
    exact hnot1 hgood1
  · -- Subcase m ≥ 1: split m = 1 vs m ≥ 2
    by_cases hK1 : (K 0).card = 1
    · -- Subcase m = 1: sum of s.2 over Q 0 and Q 1 both = 0 ⇒ 3*(x₀ - x₁) = 0 ⇒ x₀ = x₁!
      have hK1_card : (K 1).card = 1 := by
        have h0 := hK_eq_card 0; have h1 := hK_eq_card 1; omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hK1
      obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hK1_card
      have hsum_zero : ∀ z : ZMod 3, ∑ s ∈ Q z, s.2 = 0 := by
        intro z
        have hsum_bi : ∀ u : (ZMod p)ˣ, u ≠ a₁ₚ → u ≠ a₂ₚ →
            ∑ s ∈ Q z, (hₚ s + (u : ZMod p) * s.2) = ∑ w : ZMod p, w := by
          intro u hu1 hu2
          have hbi := hrow_a₀_good u hu1 hu2
          refine Finset.sum_bij (fun s _ => hₚ s + (u : ZMod p) * s.2)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro x hx y hy hxy
            exact hbi.1
              (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
          · intro w _
            obtain ⟨s, hs⟩ := hbi.2 (z, w)
            exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_arg Prod.fst hs⟩,
              congr_arg Prod.snd hs⟩
        have hs1 := hsum_bi b₁ hb1_1 hb1_2
        have hs2 := hsum_bi b₂ hb2_1 hb2_2
        have hdiff : ((b₁ : ZMod p) - (b₂ : ZMod p)) * ∑ s ∈ Q z, s.2 = 0 := by
          have heq := hs1.trans hs2.symm
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum] at heq
          linear_combination heq
        have hbne : (b₁ : ZMod p) - (b₂ : ZMod p) ≠ 0 :=
          sub_ne_zero.mpr (fun h => hb12 (Units.ext h))
        exact (mul_eq_zero.mp hdiff).resolve_left hbne
      have hsum_decomp : ∀ z : ZMod 3,
          ∑ s ∈ Q z, s.2 = 3 * ∑ x ∈ K z, x + ∑ x ∈ L, x := by
        intro z
        rw [hQ_decomp z, Finset.sum_union (hQ_disj z)]
        congr 1
        · rw [Finset.sum_product]
          simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
        · refine Finset.sum_bij (fun s _ => s.2)
            (fun s hs => (Finset.mem_filter.mp hs).2) ?_ ?_ (fun _ _ => rfl)
          · intro x hx y hy h2
            rcases x with ⟨x₁, x₂⟩
            rcases y with ⟨y₁, y₂⟩
            dsimp only at h2
            subst h2
            have hxQ := (Finset.mem_filter.mp hx).1
            have hyQ := (Finset.mem_filter.mp hy).1
            obtain ⟨s₁, _, huniq⟩ := hL_unique z x₂ (Finset.mem_filter.mp hx).2
            exact Prod.ext ((huniq x₁ hxQ).trans (huniq y₁ hyQ).symm) rfl
          · intro s₂ hs₂
            obtain ⟨s₁, hs₁, _⟩ := hL_unique z s₂ hs₂
            exact ⟨(s₁, s₂), Finset.mem_filter.mpr ⟨hs₁, hs₂⟩, rfl⟩
      have h0 := hsum_zero 0
      have h1 := hsum_zero 1
      rw [hsum_decomp 0, hx₀, Finset.sum_singleton] at h0
      rw [hsum_decomp 1, hx₁, Finset.sum_singleton] at h1
      have h3x : (3 : ZMod p) * (x₀ - x₁) = 0 := by linear_combination h0 - h1
      have h3ne0 : (3 : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hx01 : x₀ = x₁ := sub_eq_zero.mp ((mul_eq_zero.mp h3x).resolve_left h3ne0)
      have hmem0 : x₀ ∈ K 0 := by rw [hx₀]; simp
      have hmem1 : x₀ ∈ K 1 := by rw [hx01, hx₁]; simp
      have hc0 := (Finset.mem_filter.mp hmem0).2.2
      have hc1 := (Finset.mem_filter.mp hmem1).2.2
      exact (by decide : (0 : ZMod 3) ≠ 1) (hc0.symm.trans hc1)
    -- Subcase m ≥ 2: pick x₁ ≠ x₂ ∈ K 0; d 0, d 1, d 2 pairwise distinct, differences in size-2
    -- set!
    · obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K 0).card)
      have hx_in_Q : ∀ (s₁ : ZMod 3) (x : ZMod p), x ∈ K 0 → (s₁, x) ∈ Q 0 := by
        intro s₁ x hx
        rw [hQ_decomp 0]
        exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩)
      have hd_inj : Function.Injective d := by
        intro i j hij
        obtain ⟨s₁, hs₁⟩ := (hpi_bij x₁).2 i
        obtain ⟨s₂, hs₂⟩ := (hpi_bij x₁).2 j
        dsimp only at hs₁ hs₂
        have hbi := hrow_a₀_good b₁ hb1_1 hb1_2
        have hQ1 := hx_in_Q s₁ x₁ hx₁
        have hQ2 := hx_in_Q s₂ x₁ hx₁
        have hhp12 : hₚ (s₁, x₁) = hₚ (s₂, x₁) := by rw [hhp_eq_d, hhp_eq_d, hs₁, hs₂, hij]
        have hpair : (s₁, x₁) = (s₂, x₁) := hbi.1 (Prod.ext
          ((Finset.mem_filter.mp hQ1).2.trans (Finset.mem_filter.mp hQ2).2.symm) (by
            dsimp only; rw [hhp12]))
        have hs12 : s₁ = s₂ := congr_arg Prod.fst hpair
        rw [← hs₁, ← hs₂, hs12]
      have h01 : d 0 ≠ d 1 := fun h => (by decide : (0 : ZMod 3) ≠ 1) (hd_inj h)
      have h02 : d 0 ≠ d 2 := fun h => (by decide : (0 : ZMod 3) ≠ 2) (hd_inj h)
      have h12 : d 1 ≠ d 2 := fun h => (by decide : (1 : ZMod 3) ≠ 2) (hd_inj h)
      set Δ : ZMod p := x₂ - x₁
      have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr hx12.symm
      apply three_distinct_diffs_gt_two hp5 h01 h02 h12
        (w₁ := -((a₁ₚ : ZMod p) * Δ)) (w₂ := -((a₂ₚ : ZMod p) * Δ))
      intro y₁ y₂ hy₁ hy₂ hne_y
      have hval_ex : ∀ y : ZMod p, (y = d 0 ∨ y = d 1 ∨ y = d 2) → ∃ r : ZMod 3, d r = y := by
        rintro y (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨r₁, rfl⟩ := hval_ex y₁ hy₁
      obtain ⟨r₂, rfl⟩ := hval_ex y₂ hy₂
      obtain ⟨s₁, hs₁⟩ := (hpi_bij x₁).2 r₁
      obtain ⟨s₂, hs₂⟩ := (hpi_bij x₂).2 r₂
      dsimp only at hs₁ hs₂
      set β_val : ZMod p := -(d r₂ - d r₁) * Δ⁻¹
      have hβ0 : β_val ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne_y.symm)) (inv_ne_zero hΔ0)
      set β : (ZMod p)ˣ := Units.mk0 β_val hβ0
      have hβ_bad : ¬ Function.Bijective (fun s : ZMod 3 × ZMod p =>
          (h₃ s + (a₀ : ZMod 3) * s.1, hₚ s + (β : ZMod p) * s.2)) := by
        intro hbi
        have hQ1 := hx_in_Q s₁ x₁ hx₁
        have hQ2 := hx_in_Q s₂ x₂ hx₂
        have heq2 : hₚ (s₁, x₁) + (β : ZMod p) * x₁ = hₚ (s₂, x₂) + (β : ZMod p) * x₂ := by
          rw [hhp_eq_d, hhp_eq_d, hs₁, hs₂]
          change d r₁ + β_val * x₁ = d r₂ + β_val * x₂
          have hmul : β_val * Δ = -(d r₂ - d r₁) := by
            dsimp [β_val]
            rw [mul_assoc, inv_mul_cancel₀ hΔ0, mul_one]
          linear_combination -hmul
        have hpair : (s₁, x₁) = (s₂, x₂) := hbi.1 (Prod.ext
          ((Finset.mem_filter.mp hQ1).2.trans (Finset.mem_filter.mp hQ2).2.symm) heq2)
        exact hx12 (congr_arg Prod.snd hpair)
      have hβ_mem : β = a₁ₚ ∨ β = a₂ₚ := by
        by_contra hneither
        push Not at hneither
        exact hβ_bad (hrow_a₀_good β hneither.1 hneither.2)
      have hmul : -(d r₂ - d r₁) = (β : ZMod p) * Δ := by
        change -(d r₂ - d r₁) = β_val * Δ
        dsimp [β_val]
        rw [mul_assoc, inv_mul_cancel₀ hΔ0, mul_one]
      rcases hβ_mem with rfl | rfl
      · left; linear_combination -hmul
      · right; linear_combination -hmul

/-- Helper: universal `ℕ` inequality `4 * n ≤ n * (n - 1) + 6` (equivalent to `(n - 2)(n - 3) ≥
0`). -/
lemma four_mul_le_mul_pred_add_six (n : ℕ) : 4 * n ≤ n * (n - 1) + 6 := by
  rcases n with _ | _ | _ | _ | n
  · omega
  · omega
  · omega
  · omega
  · simp only [Nat.add_sub_cancel]
    nlinarith


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
