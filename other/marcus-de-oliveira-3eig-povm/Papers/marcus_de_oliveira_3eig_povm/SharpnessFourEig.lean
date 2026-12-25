module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Complete 3 x 3 Three-Outcome POVM Minor Polytope, All (r_1, r_2, r_3) x (N
- 3, 1, 1, 1)
Complex Normal Marcus-de Oliveira Conjecture, and Universal m-Way Projection-DPP Dominance",
Hexagon 2612.01995v1 (2026), https://hexagonmath.org/2612.01995v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-de-oliveira-3eig-povm-lean/tree/567b8a38ae443b364d07a65a067eb681b2d32572
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under
Papers.marcus_de_oliveira_3eig_povm,
removed set_option directives, and split large modules to satisfy the 1,500-line file limit.
-/

public import Papers.marcus_de_oliveira_3eig_povm.ExteriorAlgebra

/-!
# Theorem 2: Exact 3-vs-4 distinct-eigenvalue sharpness obstruction

Proves `U4_no_eig_indep_weights` and `sharpness_four_distinct_eigenvalues`, showing that four or
more distinct colors admit an explicit rational orthogonal obstruction to eigenvalue-independent
Marcus–de Oliveira weights.
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace DPPAndSharpness

/-! ### Section 3: Theorem 2 — Exact 3-vs-4 Distinct-Eigenvalue Sharpness (`O(4, ℚ)`) -/

section Theorem2

/-- Explicit rational orthogonal matrix `U4 ∈ O(4, ℚ)` with denominator `14`. -/
def U4 : Matrix (Fin 4) (Fin 4) ℂ :=
  ((14 : ℂ)⁻¹) • !![7, -1, 11, -5; -7, -7, 7, 7; -7, 11, 5, -1; -7, -5, -1, -11]

lemma U4_unitary : U4 * U4ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [U4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, map_ofNat]
     norm_num)

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, pow_two,
    show (-1 : ℂ) ^ 3 = -1 by norm_num, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private def U4r : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 7 / 14 | 0, 1 => -1 / 14 | 0, 2 => 11 / 14 | 0, 3 => -5 / 14
  | 1, 0 => -7 / 14 | 1, 1 => -7 / 14 | 1, 2 => 7 / 14 | 1, 3 => 7 / 14
  | 2, 0 => -7 / 14 | 2, 1 => 11 / 14 | 2, 2 => 5 / 14 | 2, 3 => -1 / 14
  | 3, 0 => -7 / 14 | 3, 1 => -5 / 14 | 3, 2 => -1 / 14 | 3, 3 => -11 / 14

private lemma U4_eq_ofReal (i j : Fin 4) : U4 i j = (U4r i j : ℂ) := by
  fin_cases i <;> fin_cases j <;> (simp [U4, U4r]; ring)

private lemma eval_diag_add_conj (lam mu : Fin 4 → ℝ) (i j : Fin 4) :
    (Matrix.diagonal (fun a => (lam a : ℂ)) +
      U4 * Matrix.diagonal (fun a => (mu a : ℂ)) * U4ᴴ) i j =
      (((if i.val = j.val then lam i else 0) +
        ∑ k : Fin 4, U4r i k * mu k * U4r j k : ℝ) : ℂ) := by
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : ∀ k : Fin 4,
      (∑ x : Fin 4, U4 i x * (if x = k then (mu x : ℂ) else 0)) * star (U4 j k) =
      ((U4r i k * mu k * U4r j k : ℝ) : ℂ) := fun k => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U4_eq_ofReal,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  simp only [h1, ← Complex.ofReal_sum, Complex.ofReal_add]
  congr 1; by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

private lemma U4_farkas_perm_nonneg (σ : Equiv.Perm (Fin 4)) :
    let l1 : Fin 4 → ℝ := fun | 0 => 0 | _ => 1
    let m1 : Fin 4 → ℝ := fun | 1 => 1 | _ => 0
    let l2 : Fin 4 → ℝ := fun | 2 => 0 | _ => 1
    let m2 : Fin 4 → ℝ := fun | 3 => 1 | _ => 0
    let l3 : Fin 4 → ℝ := fun | 0 => 0 | 1 => 0 | _ => 1
    let m3 : Fin 4 → ℝ := fun | 0 => 1 | 3 => 1 | _ => 0
    let l4 : Fin 4 → ℝ := fun | 0 => 0 | 3 => 0 | _ => 1
    let m4 : Fin 4 → ℝ := fun | 0 => 1 | 1 => 1 | _ => 0
    0 ≤ ((∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
         (∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ)))).re := by
  intro l1 m1 l2 m2 l3 m3 l4 m4
  have hcast : ∀ (l m : Fin 4 → ℝ),
      ∏ i : Fin 4, ((l i : ℂ) + (m (σ i) : ℂ)) =
        ((∏ i : Fin 4, (l i + m (σ i)) : ℝ) : ℂ) := fun l m => by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ => (Complex.ofReal_add _ _).symm
  rw [hcast, hcast, hcast, hcast, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.ofReal_re]
  have hp1 : ∏ i : Fin 4, (l1 i + m1 (σ i)) = if σ 0 = 1 then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m1 x = if x = 1 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l1, hm, zero_add]
    by_cases h0 : σ 0 = 1
    · have h1 : σ 1 ≠ 1 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
      have h2 : σ 2 ≠ 1 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
      have h3 : σ 3 ≠ 1 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
      rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; norm_num
    · rw [ite_eq_right h0]; ring
  have hp2 : ∏ i : Fin 4, (l2 i + m2 (σ i)) = if σ 2 = 3 then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m2 x = if x = 3 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l2, hm, zero_add]
    by_cases h2 : σ 2 = 3
    · have h0 : σ 0 ≠ 3 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h1 : σ 1 ≠ 3 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h3 : σ 3 ≠ 3 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      rw [ite_eq_left h2, ite_eq_right h0, ite_eq_right h1, ite_eq_right h3]; norm_num
    · rw [ite_eq_right h2]; ring
  have hp3 : ∏ i : Fin 4, (l3 i + m3 (σ i)) =
      if (σ 0 = 0 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 3) then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m3 x = if x = 0 ∨ x = 3 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l3, hm, zero_add]
    by_cases h01 : (σ 0 = 0 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 3)
    · rcases h01 with ⟨h0, h1⟩
      have h01ne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      have h2 : ¬ (σ 2 = 0 ∨ σ 2 = 3) := by
        have h20 : σ 2 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h21 : σ 2 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        all_goals first
          | exact h01ne (h0.trans h1.symm)
          | exact h20 (h.trans h0.symm)
          | exact h21 (h.trans h1.symm)
      have h3 : ¬ (σ 3 = 0 ∨ σ 3 = 3) := by
        have h30 : σ 3 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h31 : σ 3 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        all_goals first
          | exact h01ne (h0.trans h1.symm)
          | exact h30 (h.trans h0.symm)
          | exact h31 (h.trans h1.symm)
      rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
        ite_eq_left ⟨h0, h1⟩]; norm_num
    · rw [ite_eq_right h01]
      by_cases h0 : σ 0 = 0 ∨ σ 0 = 3
      · have h1 : ¬ (σ 1 = 0 ∨ σ 1 = 3) := fun h => h01 ⟨h0, h⟩
        rw [ite_eq_left h0, ite_eq_right h1]; ring
      · rw [ite_eq_right h0]; ring
  have hp4 : ∏ i : Fin 4, (l4 i + m4 (σ i)) =
      if (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 3 = 0 ∨ σ 3 = 1) then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m4 x = if x = 0 ∨ x = 1 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l4, hm, zero_add]
    by_cases h03 : (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 3 = 0 ∨ σ 3 = 1)
    · rcases h03 with ⟨h0, h3⟩
      have h03ne : σ 0 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
      have h1 : ¬ (σ 1 = 0 ∨ σ 1 = 1) := by
        have h10 : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h13 : σ 1 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3
        all_goals first
          | exact h03ne (h0.trans h3.symm)
          | exact h10 (h.trans h0.symm)
          | exact h13 (h.trans h3.symm)
      have h2 : ¬ (σ 2 = 0 ∨ σ 2 = 1) := by
        have h20 : σ 2 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h23 : σ 2 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3
        all_goals first
          | exact h03ne (h0.trans h3.symm)
          | exact h20 (h.trans h0.symm)
          | exact h23 (h.trans h3.symm)
      rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
        ite_eq_left ⟨h0, h3⟩]; norm_num
    · rw [ite_eq_right h03]
      by_cases h0 : σ 0 = 0 ∨ σ 0 = 1
      · have h3 : ¬ (σ 3 = 0 ∨ σ 3 = 1) := fun h => h03 ⟨h0, h⟩
        rw [ite_eq_left h0, ite_eq_right h3]; ring
      · rw [ite_eq_right h0]; ring
  rw [hp1, hp2, hp3, hp4]
  by_cases h4c : (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 3 = 0 ∨ σ 3 = 1)
  · rw [ite_eq_left h4c]
    rcases h4c with ⟨h0, h3⟩
    rcases h0 with h0 | h0
    · have h3_1 : σ 3 = 1 :=
        h3.resolve_left (fun h => absurd (σ.injective (h0.trans h.symm)) (by decide))
      have hinv3 : σ.symm 3 = 1 ∨ σ.symm 3 = 2 := by
        have hne0 : σ.symm 3 ≠ 0 := fun h => by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, h0] at this
          exact absurd this (by decide)
        have hne3 : σ.symm 3 ≠ 3 := fun h => by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, h3_1] at this
          exact absurd this (by decide)
        generalize σ.symm 3 = k at hne0 hne3
        fin_cases k
        · exact absurd rfl hne0
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne3
      rcases hinv3 with hi1 | hi2
      · have h1_3 : σ 1 = 3 := by rw [← hi1, Equiv.apply_symm_apply]
        have hc3 : (σ 0 = 0 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 3) := ⟨Or.inl h0, Or.inr h1_3⟩
        rw [ite_eq_left hc3]
        split_ifs <;> norm_num
      · have h2_3 : σ 2 = 3 := by rw [← hi2, Equiv.apply_symm_apply]
        rw [ite_eq_left h2_3]
        split_ifs <;> norm_num
    · rw [ite_eq_left h0]
      split_ifs <;> norm_num
  · rw [ite_eq_right h4c]
    split_ifs <;> norm_num

/-- The 4-term `{+1, +1, +1, -1}` `{0, 1}` Farkas witness proves NO eigenvalue-independent
nonnegative permutation weights exist on `S₄` for `U4`! -/
theorem U4_no_eig_indep_weights :
    ¬ ∃ W : Equiv.Perm (Fin 4) → ℝ,
      (∀ σ, 0 ≤ W σ) ∧
      ∀ (lam mu : Fin 4 → ℂ),
        (Matrix.diagonal lam + U4 * Matrix.diagonal mu * U4ᴴ).det =
          ∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, (lam i + mu (σ i)) := by
  rintro ⟨W, hW_nn, hW_eq⟩
  let l1 : Fin 4 → ℝ := fun | 0 => 0 | _ => 1
  let m1 : Fin 4 → ℝ := fun | 1 => 1 | _ => 0
  let l2 : Fin 4 → ℝ := fun | 2 => 0 | _ => 1
  let m2 : Fin 4 → ℝ := fun | 3 => 1 | _ => 0
  let l3 : Fin 4 → ℝ := fun | 0 => 0 | 1 => 0 | _ => 1
  let m3 : Fin 4 → ℝ := fun | 0 => 1 | 3 => 1 | _ => 0
  let l4 : Fin 4 → ℝ := fun | 0 => 0 | 3 => 0 | _ => 1
  let m4 : Fin 4 → ℝ := fun | 0 => 1 | 1 => 1 | _ => 0
  have hd1 : (Matrix.diagonal (fun i => (l1 i : ℂ)) +
      U4 * Matrix.diagonal (fun i => (m1 i : ℂ)) * U4ᴴ).det = (1 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l1, m1,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hd2 : (Matrix.diagonal (fun i => (l2 i : ℂ)) +
      U4 * Matrix.diagonal (fun i => (m2 i : ℂ)) * U4ᴴ).det = (1 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l2, m2,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hd3 : (Matrix.diagonal (fun i => (l3 i : ℂ)) +
      U4 * Matrix.diagonal (fun i => (m3 i : ℂ)) * U4ᴴ).det = (1 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l3, m3,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hd4 : (Matrix.diagonal (fun i => (l4 i : ℂ)) +
      U4 * Matrix.diagonal (fun i => (m4 i : ℂ)) * U4ᴴ).det = (9 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l4, m4,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hcomb : ((-3 / 98 : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) *
        ((∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
         (∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ)))) := by
    have h1 := hW_eq (fun i => (l1 i : ℂ)) (fun i => (m1 i : ℂ)); rw [hd1] at h1
    have h2 := hW_eq (fun i => (l2 i : ℂ)) (fun i => (m2 i : ℂ)); rw [hd2] at h2
    have h3 := hW_eq (fun i => (l3 i : ℂ)) (fun i => (m3 i : ℂ)); rw [hd3] at h3
    have h4 := hW_eq (fun i => (l4 i : ℂ)) (fun i => (m4 i : ℂ)); rw [hd4] at h4
    have hsum : (1 / 196 : ℂ) + 1 / 196 + 1 / 196 - 9 / 196 = ((-3 / 98 : ℝ) : ℂ) := by
      push_cast; norm_num
    have hlin : (1 / 196 : ℂ) + 1 / 196 + 1 / 196 - 9 / 196 =
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ))) := by
      linear_combination h1 + h2 + h3 - h4
    rw [← hsum, hlin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hre := congrArg Complex.re hcomb
  rw [Complex.ofReal_re, POVM3.re_sum] at hre
  have hrhs_nn : 0 ≤ ∑ σ : Equiv.Perm (Fin 4),
      ((W σ : ℂ) * ((∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
       (∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
       (∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
       (∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ))))).re := by
    refine Finset.sum_nonneg fun σ _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hW_nn σ) (U4_farkas_perm_nonneg σ)
  linarith

/-- **Exact Degree-`n` Monomial Isolation:**
For any `j : Fin n`, evaluating `∏ i, (lam (color i) + mu (σ i))` at
`lam a = if a = color j then 0 else 1` and `mu k = if k = j then 0 else 1` is strictly positive
iff `color (σ⁻¹ j) ≠ color j`, matching the exact degree-`n` monomial `λ_{color(j)} ∏_{k ≠ j} μ_k`.
-/
lemma degree_n_monomial_isolation {n s : ℕ} (color : Fin n → Fin s) (j : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    let lam : Fin s → ℂ := fun a => if a = color j then 0 else 1
    let mu : Fin n → ℂ := fun k => if k = j then 0 else 1
    (∏ i : Fin n, (lam (color i) + mu (σ i))).re ≥ 0 ∧
    (0 < (∏ i : Fin n, (lam (color i) + mu (σ i))).re ↔ color (σ.symm j) ≠ color j) := by
  intro lam mu
  let valR : Fin n → ℝ := fun i => (if color i = color j then 0 else 1) + (if σ i = j then 0 else 1)
  have hcast : ∏ i : Fin n, (lam (color i) + mu (σ i)) = ((∏ i : Fin n, valR i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => by
      dsimp only [lam, mu, valR]
      by_cases h1 : color i = color j <;> by_cases h2 : σ i = j <;> simp [h1, h2]
  rw [hcast, Complex.ofReal_re]
  have hnn : ∀ i : Fin n, 0 ≤ valR i := fun i => by
    dsimp only [valR]; by_cases h1 : color i = color j <;> by_cases h2 : σ i = j <;> simp [h1, h2]
  refine ⟨Finset.prod_nonneg fun i _ => hnn i, ?_⟩
  constructor
  · intro hpos heq
    have hzero : valR (σ.symm j) = 0 := by simp [valR, heq]
    have hp0 : ∏ i : Fin n, valR i = 0 := Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) hzero
    linarith
  · intro hne
    refine Finset.prod_pos fun i _ => ?_
    dsimp only [valR]
    by_cases hσ : σ i = j
    · have hi : i = σ.symm j := by rw [← hσ, Equiv.symm_apply_apply]
      rw [hi]; simp [hne]
    · by_cases h1 : color i = color j <;> simp [h1, hσ]

/-- Embed `U4` on `range idx` and the identity outside `range idx`. -/
private lemma exists_embedU4 {n : ℕ} (idx : Fin 4 ↪ Fin n) :
    let R4 : Finset (Fin n) := Finset.univ.image idx
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U * Uᴴ = 1 ∧
      (∀ a b : Fin 4, U (idx a) (idx b) = U4 a b) ∧
      (∀ i j : Fin n, (i ∉ R4 ∨ j ∉ R4) → U i j = if i = j then 1 else 0) := by
  classical
  intro R4
  let U : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if hi : i ∈ R4 then
      if hj : j ∈ R4 then
        U4 (Classical.choose (Finset.mem_image.mp hi)) (Classical.choose (Finset.mem_image.mp hj))
      else 0
    else
      if i = j then 1 else 0
  have hU_on4 : ∀ a b : Fin 4, U (idx a) (idx b) = U4 a b := by
    intro a b
    have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hb : idx b ∈ R4 := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    simp only [U, ha, hb, ↓reduceDIte]
    have hca : Classical.choose (Finset.mem_image.mp ha) = a :=
      idx.injective (Classical.choose_spec (Finset.mem_image.mp ha)).2
    have hcb : Classical.choose (Finset.mem_image.mp hb) = b :=
      idx.injective (Classical.choose_spec (Finset.mem_image.mp hb)).2
    rw [hca, hcb]
  have hU_off : ∀ i j : Fin n, (i ∉ R4 ∨ j ∉ R4) → U i j = if i = j then 1 else 0 := by
    intro i j h
    rcases h with hi | hj
    · simp [U, hi]
    · by_cases hi : i ∈ R4
      · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
        simp [U, hi, hj, hne]
      · simp [U, hi]
  have hU_unit : U * Uᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hi : i ∈ R4
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      by_cases hj : j ∈ R4
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
        have hsub : ∑ k : Fin n, U (idx a) k * star (U (idx b) k) =
            ∑ k ∈ R4, U (idx a) k * star (U (idx b) k) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          rw [hU_off (idx a) k (Or.inr hk),
            ite_eq_right (fun h : idx a = k => hk (h ▸ hi)), zero_mul]
        rw [hsub, Finset.sum_image (fun _ _ _ _ h => idx.injective h)]
        have hterm : ∀ t : Fin 4, U (idx a) (idx t) * star (U (idx b) (idx t)) =
            U4 a t * U4ᴴ t b := fun t => by rw [hU_on4, hU_on4]; rfl
        simp_rw [hterm]
        have h1 := congrFun (congrFun U4_unitary a) b
        simpa [Matrix.mul_apply, Matrix.one_apply, idx.injective.eq_iff] using h1
      · have hne : idx a ≠ j := fun h => hj (h ▸ hi)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ R4
        · rw [hU_off j k (Or.inl hj),
            ite_eq_right (fun h : j = k => hj (h ▸ hk)), star_zero, mul_zero]
        · rw [hU_off (idx a) k (Or.inr hk),
            ite_eq_right (fun h : idx a = k => hk (h ▸ hi)), zero_mul]
    · have hterm : ∀ k : Fin n, U i k * star (U j k) = if k = i then star (U j i) else 0 :=
        fun k => by
          rw [hU_off i k (Or.inl hi)]
          by_cases hki : k = i
          · subst hki; simp
          · simp [hki, Ne.symm hki]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hU_off j i (Or.inr hi)]
      by_cases hij : i = j <;> simp [hij, eq_comm]
  exact ⟨U, hU_unit, hU_on4, hU_off⟩

/-- Any permutation preserving color outside `R4` induces a unique matching of the 4 colors
on `R4`. -/
private lemma sharpness_good_perm_card {n s : ℕ} (color : Fin n → Fin s)
    (cEmb : Fin 4 ↪ Fin s) (idx : Fin 4 ↪ Fin n) (hidx_col : ∀ a : Fin 4, color (idx a) = cEmb a)
    (σ : Equiv.Perm (Fin n))
    (hgood : ∀ j : Fin n, j ∉ Finset.univ.image idx → color (σ.symm j) = color j)
    (a : Fin 4) :
    ∃! b : Fin 4, color (σ.symm (idx b)) = cEmb a := by
  classical
  let R4 : Finset (Fin n) := Finset.univ.image idx
  set Sa := Finset.univ.filter fun i : Fin n => color i = cEmb a
  have hbij : (Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).card = Sa.card := by
    refine Finset.card_bij (fun j _ => σ.symm j) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro i hi
      exact ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩
  have hsplit1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a) (p := fun j => j ∈ R4)
  have hsplit2 := Finset.card_filter_add_card_filter_not (s := Sa) (p := fun j => j ∈ R4)
  have houtside :
      ((Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter fun j => j ∉ R4) =
      Sa.filter fun j => j ∉ R4 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sa]
    constructor
    · rintro ⟨h1, h2⟩; rw [hgood j h2] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [hgood j h2]; exact ⟨h1, h2⟩
  have hSaR4 : (Sa.filter fun j => j ∈ R4) = {idx a} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sa, Finset.mem_singleton]
    constructor
    · rintro ⟨hcol, hR⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hR
      rw [hidx_col b] at hcol
      rw [cEmb.injective hcol]
    · rintro rfl; exact ⟨hidx_col a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  have hcard1 :
      ((Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter
        fun j => j ∈ R4).card = 1 := by
    rw [houtside] at hsplit1
    rw [hSaR4, Finset.card_singleton] at hsplit2
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
  have hj₀_mem :
      j₀ ∈ (Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter
        (fun j => j ∈ R4) := by
    rw [hj₀]; exact Finset.mem_singleton_self j₀
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₀_mem).2
  refine ⟨b, (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀_mem).1).2, fun b' hb' => ?_⟩
  have hmem' :
      idx b' ∈ (Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter
        (fun j => j ∈ R4) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩,
      Finset.mem_image.mpr ⟨b', Finset.mem_univ b', rfl⟩⟩
  rw [hj₀, Finset.mem_singleton] at hmem'
  exact idx.injective hmem'

/-- Block determinant reduction for `U = U4 ⊕ I_{n-4}` with unit-sum entries outside `R4`. -/
private lemma sharpness_block_det {n s : ℕ} (color : Fin n → Fin s)
    (cEmb : Fin 4 ↪ Fin s) (idx : Fin 4 ↪ Fin n) (hidx_col : ∀ a : Fin 4, color (idx a) = cEmb a)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hU_on4 : ∀ a b : Fin 4, U (idx a) (idx b) = U4 a b)
    (hU_off : ∀ i j : Fin n, (i ∉ Finset.univ.image idx ∨ j ∉ Finset.univ.image idx) →
      U i j = if i = j then 1 else 0)
    (x y : Fin 4 → ℂ) (lam : Fin s → ℂ) (mu : Fin n → ℂ)
    (hlam_c : ∀ a : Fin 4, lam (cEmb a) = x a)
    (hmu_b : ∀ b : Fin 4, mu (idx b) = y b)
    (hmu_out : ∀ j : Fin n, j ∉ Finset.univ.image idx → mu j = 1 - lam (color j)) :
    (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ).det =
      (Matrix.diagonal x + U4 * Matrix.diagonal y * U4ᴴ).det := by
  classical
  let R4 : Finset (Fin n) := Finset.univ.image idx
  let eR : Fin 4 ⊕ {j : Fin n // j ∉ R4} ≃ Fin n :=
    { toFun := Sum.elim idx Subtype.val
      invFun := fun j => if hj : j ∈ R4 then Sum.inl (Classical.choose (Finset.mem_image.mp hj))
                         else Sum.inr ⟨j, hj⟩
      left_inv := fun z => by cases z with
        | inl a =>
          have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
          simp only [Sum.elim_inl, ha, ↓reduceDIte]
          congr 1; exact idx.injective (Classical.choose_spec (Finset.mem_image.mp ha)).2
        | inr j => simp [j.property]
      right_inv := fun j => by
        by_cases hj : j ∈ R4
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]
          exact (Classical.choose_spec (Finset.mem_image.mp hj)).2
        · simp [hj] }
  rw [← Matrix.det_reindex_self eR.symm]
  have hblk : Matrix.reindex eR.symm eR.symm
      (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ) =
      Matrix.fromBlocks (Matrix.diagonal x + U4 * Matrix.diagonal y * U4ᴴ) 0 0 1 := by
    ext p q
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        have hidx_a : color (idx a) = cEmb a := hidx_col a
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
          Equiv.coe_fn_mk, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
          Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          idx.injective.eq_iff, hidx_a, hlam_c]
        congr 1
        have hsub : ∀ k : Fin n,
            (∑ t : Fin n, U (idx a) t * if t = k then mu t else 0) * star (U (idx b) k) =
            if k ∈ R4 then U (idx a) k * mu k * star (U (idx b) k) else 0 := fun k => by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hk : k ∈ R4
          · simp [hk]
          · have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
            rw [hU_off (idx a) k (Or.inr hk),
              ite_eq_right (fun h : idx a = k => hk (h ▸ ha))]; simp [hk]
        rw [Finset.sum_congr rfl (fun k _ => hsub k), ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun k : Fin n => k ∈ R4) = R4 := by ext k; simp
        rw [hf, Finset.sum_image (fun _ _ _ _ h => idx.injective h)]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [hU_on4, hmu_b, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      | inr j =>
        have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        have hne : idx a ≠ j.val := fun h => j.property (h ▸ ha)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
          Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, hne, ↓reduceIte, zero_add]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ R4
        · rw [hU_off j.val k (Or.inl j.property),
            ite_eq_right (fun h : j.val = k => j.property (h ▸ hk)), star_zero, mul_zero]
        · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hU_off (idx a) k (Or.inr hk),
            ite_eq_right (fun h : idx a = k => hk (h ▸ ha)), zero_mul, zero_mul]
    | inr i =>
      cases q with
      | inl b =>
        have hb : idx b ∈ R4 := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
        have hne : i.val ≠ idx b := fun h => i.property (h ▸ hb)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
          Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, hne, ↓reduceIte, zero_add]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hU_off i.val k (Or.inl i.property)]
        by_cases hik : i.val = k
        · subst hik
          rw [hU_off (idx b) i.val (Or.inr i.property), ite_eq_right hne.symm, star_zero, mul_zero]
        · simp [hik]
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
          Equiv.coe_fn_mk, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hterm : ∀ k : Fin n,
            (∑ t : Fin n, U i.val t * if t = k then mu t else 0) * star (U j.val k) =
            if k = i.val then mu i.val * (if j.val = i.val then 1 else 0) else 0 := fun k => by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            hU_off i.val k (Or.inl i.property)]
          by_cases hki : k = i.val
          · subst hki; simp [hU_off j.val i.val (Or.inl j.property)]
          · simp [hki, Ne.symm hki]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hmu_out i.val i.property]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
          simp [hij, hne, Ne.symm hne]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **Theorem 2 (Exact 3-vs-4 Distinct-Eigenvalue Sharpness Theorem):**
For EVERY `n ≥ 4`, EVERY `s ≥ 4`, and EVERY color assignment `color : Fin n → Fin s` achieving
at least 4 distinct colors (i.e. arbitrary multiplicity partition `(r₁, ..., r_s)` with at least
4 positive parts), there EXISTS a unitary matrix `U_n ∈ U(n)` (`U_n = U4 ⊕ I_{n-4}`) that admits
**NO** eigenvalue-independent nonnegative permutation weights `W : Equiv.Perm (Fin n) → ℝ`
(`W ≥ 0`) reproducing `det(diag(lam ∘ color) + U_n diag(mu) U_nᴴ)` identically in `(lam, mu)`. -/
theorem sharpness_four_distinct_eigenvalues {n s : ℕ} (color : Fin n → Fin s)
    (h4 : 4 ≤ (Finset.univ.image color).card) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U * Uᴴ = 1 ∧
      ¬ ∃ W : Equiv.Perm (Fin n) → ℝ,
        (∀ σ, 0 ≤ W σ) ∧
        ∀ (lam : Fin s → ℂ) (mu : Fin n → ℂ),
          (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ).det =
            ∑ σ : Equiv.Perm (Fin n), (W σ : ℂ) * ∏ i : Fin n, (lam (color i) + mu (σ i)) := by
  classical
  set Img := Finset.univ.image color
  let cEmb : Fin 4 ↪ Fin s :=
    ⟨fun a => (Img.orderIsoOfFin rfl (Fin.castLE h4 a)).val,
     fun a₁ a₂ h => by
       have h1 := (Img.orderIsoOfFin rfl).injective (Subtype.ext h)
       exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h1)⟩
  have hc_mem : ∀ a : Fin 4, ∃ i : Fin n, color i = cEmb a := fun a => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Img.orderIsoOfFin rfl (Fin.castLE h4 a)).property
    exact ⟨i, hi⟩
  let idxFun : Fin 4 → Fin n := fun a => Classical.choose (hc_mem a)
  have hidx_col : ∀ a : Fin 4, color (idxFun a) = cEmb a :=
    fun a => Classical.choose_spec (hc_mem a)
  have hidx_inj : Function.Injective idxFun := fun a₁ a₂ h =>
    cEmb.injective (by rw [← hidx_col a₁, ← hidx_col a₂, h])
  let idx : Fin 4 ↪ Fin n := ⟨idxFun, hidx_inj⟩
  let R4 : Finset (Fin n) := Finset.univ.image idx
  obtain ⟨U, hU_unit, hU_on4, hU_off⟩ := exists_embedU4 idx
  refine ⟨U, hU_unit, ?_⟩
  rintro ⟨W, hW_nn, hW_eq⟩
  have hW_fix_color : ∀ σ : Equiv.Perm (Fin n), ∀ j : Fin n, j ∉ R4 →
      color (σ.symm j) ≠ color j → W σ = 0 := by
    intro σ j hj hne
    let lam : Fin s → ℂ := fun a => if a = color j then 0 else 1
    let mu : Fin n → ℂ := fun k => if k = j then 0 else 1
    have hrow0 : ∀ l : Fin n,
        (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ) j l = 0 := by
      intro l
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      have hUterm : ∀ x : Fin n,
          (∑ y : Fin n, U j y * if y = x then mu y else 0) * star (U l x) =
          if x = j then mu j * star (U l j) else 0 := fun x => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hU_off j x (Or.inl hj)]
        by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxj, Ne.symm hxj]
      simp only [hUterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hjl : j = l <;> simp [hjl, lam, mu]
    have hdet0 : (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero j hrow0
    have hspec := congrArg Complex.re (hW_eq lam mu)
    rw [hdet0, Complex.zero_re, POVM3.re_sum] at hspec
    have hterm_nn : ∀ τ : Equiv.Perm (Fin n),
        0 ≤ ((W τ : ℂ) * ∏ i : Fin n, (lam (color i) + mu (τ i))).re := fun τ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hW_nn τ) (degree_n_monomial_isolation color j τ).1
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hterm_nn τ).mp
      hspec.symm σ (Finset.mem_univ σ)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
    have hpos : 0 < (∏ i : Fin n, (lam (color i) + mu (σ i))).re :=
      (degree_n_monomial_isolation color j σ).2.mpr hne
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)
  let isGood (σ : Equiv.Perm (Fin n)) : Prop := ∀ j : Fin n, j ∉ R4 → color (σ.symm j) = color j
  have hgood_card : ∀ σ : Equiv.Perm (Fin n), isGood σ → ∀ a : Fin 4,
      ∃! b : Fin 4, color (σ.symm (idx b)) = cEmb a :=
    fun σ hgood a => sharpness_good_perm_card color cEmb idx hidx_col σ hgood a
  let perm4Of (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin 4) :=
    if hg : isGood σ then
      let f : Fin 4 → Fin 4 := fun a => Classical.choose (hgood_card σ hg a)
      have hf_inj : Function.Injective f := fun a₁ a₂ heq => by
        have h1 : color (σ.symm (idx (f a₁))) = cEmb a₁ :=
          (Classical.choose_spec (hgood_card σ hg a₁)).1
        have h2 : color (σ.symm (idx (f a₂))) = cEmb a₂ :=
          (Classical.choose_spec (hgood_card σ hg a₂)).1
        exact cEmb.injective (by rw [← h1, ← h2, heq])
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    else 1
  let W4 : Equiv.Perm (Fin 4) → ℝ := fun τ =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => perm4Of σ = τ), W σ
  apply U4_no_eig_indep_weights
  refine ⟨W4, fun τ => Finset.sum_nonneg fun σ _ => hW_nn σ, fun x y => ?_⟩
  let lam : Fin s → ℂ := fun c =>
    if h : ∃ a : Fin 4, cEmb a = c then x (Classical.choose h) else 0
  let mu : Fin n → ℂ := fun j =>
    if h : ∃ b : Fin 4, idx b = j then y (Classical.choose h) else 1 - lam (color j)
  have hlam_c : ∀ a : Fin 4, lam (cEmb a) = x a := fun a => by
    have hex : ∃ t : Fin 4, cEmb t = cEmb a := ⟨a, rfl⟩
    simp only [lam, hex, ↓reduceDIte]
    congr 1; exact cEmb.injective (Classical.choose_spec hex)
  have hmu_b : ∀ b : Fin 4, mu (idx b) = y b := fun b => by
    have hex : ∃ t : Fin 4, idx t = idx b := ⟨b, rfl⟩
    simp only [mu, hex, ↓reduceDIte]
    congr 1; exact idx.injective (Classical.choose_spec hex)
  have hmu_out : ∀ j : Fin n, j ∉ R4 → mu j = 1 - lam (color j) := fun j hj => by
    have hnex : ¬ ∃ b : Fin 4, idx b = j :=
      fun ⟨b, hb⟩ => hj (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
    simp [mu, hnex]
  have hlhs := sharpness_block_det color cEmb idx hidx_col U hU_on4 hU_off x y lam mu
    hlam_c hmu_b hmu_out
  rw [← hlhs, hW_eq lam mu]
  have hfib :
      ∑ τ : Equiv.Perm (Fin 4), (W4 τ : ℂ) * ∏ a : Fin 4, (x a + y (τ a)) =
      ∑ σ : Equiv.Perm (Fin n), (W σ : ℂ) * ∏ a : Fin 4, (x a + y (perm4Of σ a)) := by
    have h1 : ∀ τ : Equiv.Perm (Fin 4),
        (W4 τ : ℂ) * ∏ a : Fin 4, (x a + y (τ a)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => perm4Of σ = τ),
          (W σ : ℂ) * ∏ a : Fin 4, (x a + y (perm4Of σ a)) := fun τ => by
      dsimp only [W4]; rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (g := perm4Of) (fun _ _ => Finset.mem_univ _) _
  rw [hfib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hg : isGood σ
  · congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => σ i ∈ R4)]
    have hout :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => σ i ∉ R4), (lam (color i) + mu (σ i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hnot : σ i ∉ R4 := (Finset.mem_filter.mp hi).2
      have hcol : color i = color (σ i) := by have := hg (σ i) hnot; simpa using this
      rw [hmu_out (σ i) hnot, ← hcol]; ring
    rw [hout, mul_one]
    symm
    refine Finset.prod_bij (fun a _ => σ.symm (idx (perm4Of σ a))) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.apply_symm_apply]
        exact Finset.mem_image.mpr ⟨perm4Of σ a, Finset.mem_univ _, rfl⟩⟩
    · intro a₁ _ a₂ _ h
      exact (perm4Of σ).injective (idx.injective (σ.symm.injective h))
    · intro i hi
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
      refine ⟨(perm4Of σ).symm b, Finset.mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply, hb, Equiv.symm_apply_apply]
    · intro a _
      have hcol : color (σ.symm (idx (perm4Of σ a))) = cEmb a := by
        have hdef : perm4Of σ a = Classical.choose (hgood_card σ hg a) := by simp [perm4Of, hg]
        rw [hdef]
        exact (Classical.choose_spec (hgood_card σ hg a)).1
      rw [hcol, Equiv.apply_symm_apply, hlam_c, hmu_b]
  · have hW0 : W σ = 0 := by
      dsimp only [isGood] at hg; push Not at hg
      obtain ⟨j, hj, hne⟩ := hg
      exact hW_fix_color σ j hj hne
    simp [hW0]

end Theorem2


end DPPAndSharpness

end
end

end Papers.marcus_de_oliveira_3eig_povm
