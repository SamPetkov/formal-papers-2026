module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with
Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet's Conjecture",
Hexagon 2612.01991v1 (2026), https://hexagonmath.org/2612.01991v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-diagonal-kge3-lean/tree/b23dd4302dca7913a5a98f9a54d991d943fde064
-/

public import Papers.marcus_diagonal_kge3.Pillar2ContractionPart1

/-!
# Pillar 2: Sharp k = 3, k = 2, and Generalized Holder Inequalities
-/

namespace Papers.marcus_diagonal_kge3

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Finset

namespace MarcusDiagonal


/-! ### Section 4: Sharp `k = 3` Contraction-Permanent Bound -/

/-- Explicit 1-row Laplace formula for `3 × 3` permanents. -/
lemma perm_fin3_eq (B : Matrix (Fin 3) (Fin 3) ℂ) :
    B.permanent =
      B 0 0 * (B 1 1 * B 2 2 + B 1 2 * B 2 1) +
      B 0 1 * (B 1 0 * B 2 2 + B 1 2 * B 2 0) +
      B 0 2 * (B 1 0 * B 2 1 + B 1 1 * B 2 0) := by
  rw [permanent_eq_sum_row]
  have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
       Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2} := by
    decide
  rw [hS3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- Sharp `k = 3` row-norm product bound (holds for ALL `3 × 3` complex matrices `B`!):
    `‖per(B)‖^2 ≤ (4 / 3) * ∏_l ‖B[l, :]‖_2^2`. -/
theorem pillar2_sharp_k3_sq (B : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖B.permanent‖ ^ 2 ≤ (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) := by
  rw [perm_fin3_eq]
  let u : Fin 3 → ℂ := fun j => B 0 j
  let w : Fin 3 → ℂ := ![
    B 1 1 * B 2 2 + B 1 2 * B 2 1,
    B 1 0 * B 2 2 + B 1 2 * B 2 0,
    B 1 0 * B 2 1 + B 1 1 * B 2 0]
  have hsum : B 0 0 * (B 1 1 * B 2 2 + B 1 2 * B 2 1) +
      B 0 1 * (B 1 0 * B 2 2 + B 1 2 * B 2 0) +
      B 0 2 * (B 1 0 * B 2 1 + B 1 1 * B 2 0) =
      ∑ j : Fin 3, u j * w j := by
    simp [Fin.sum_univ_three, u, w]
  rw [hsum]
  have hcs := complex_cauchy_schwarz_finset Finset.univ u w
  have hu : ∑ j : Fin 3, ‖u j‖ ^ 2 = rowNormSq B 0 := rfl
  have hw : ∑ j : Fin 3, ‖w j‖ ^ 2 =
      ∑ p ∈ pairs2 3, ‖B 1 p.1 * B 2 p.2 + B 1 p.2 * B 2 p.1‖ ^ 2 := by
    have hp3 : pairs2 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hp3]
    simp [Fin.sum_univ_three, w]
    ring
  have h2r := two_row_sum_le (k := 3) (by omega) (fun j => B 1 j) (fun j => B 2 j)
  have hconst : (2 - 2 / ((3 : ℕ) : ℝ)) = (4 / 3 : ℝ) := by norm_num
  rw [hconst] at h2r
  rw [hu, hw] at hcs
  have hr0 : 0 ≤ rowNormSq B 0 := rowNormSq_nonneg B 0
  calc ‖∑ j : Fin 3, u j * w j‖ ^ 2
      ≤ rowNormSq B 0 * ∑ p ∈ pairs2 3, ‖B 1 p.1 * B 2 p.2 + B 1 p.2 * B 2 p.1‖ ^ 2 := hcs
    _ ≤ rowNormSq B 0 * ((4 / 3 : ℝ) * rowNormSq B 1 * rowNormSq B 2) :=
        mul_le_mul_of_nonneg_left h2r hr0
    _ = (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) := by
      simp [Fin.prod_univ_three]; ring

/-- **Pillar 2 (Sharp `k = 3` Contraction-Permanent Bound):**
    For every `3 × 3` complex contraction `B`,
    `γ_3^* * ‖per(B)‖ ≤ (∏_l ‖B[l, :]‖_2^2)^{1/3}` with `γ_3^* = (3 / 4)^{1/3}`. -/
theorem pillar2_sharp_k3_contraction {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : IsContraction B) :
    gamma3Sharp * ‖B.permanent‖ ≤ (∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ) := by
  have h1 : ‖B.permanent‖ ≤ 1 := norm_perm_le_one_of_isContraction hB
  have h2 : ‖B.permanent‖ ^ 2 ≤ (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) :=
    pillar2_sharp_k3_sq B
  have h3 : ‖B.permanent‖ ^ 3 ≤ (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) := by
    have hnn : 0 ≤ ‖B.permanent‖ := norm_nonneg _
    have hsq_nn : 0 ≤ ‖B.permanent‖ ^ 2 := sq_nonneg _
    nlinarith
  have hprod_nn : 0 ≤ ∏ l : Fin 3, rowNormSq B l :=
    Finset.prod_nonneg fun l _ => rowNormSq_nonneg B l
  have hpow : (gamma3Sharp * ‖B.permanent‖) ^ 3 ≤
      ((∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [mul_pow]
    have hg3 : gamma3Sharp ^ 3 = (3 / 4 : ℝ) := by
      unfold gamma3Sharp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hp3 : ((∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ)) ^ 3 =
        ∏ l : Fin 3, rowNormSq B l := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn]
      norm_num
    rw [hg3, hp3]
    linarith
  by_contra hlt
  push Not at hlt
  have hnn : 0 ≤ (∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ) := by positivity
  have := pow_lt_pow_left₀ hlt hnn (by norm_num : 3 ≠ 0)
  linarith

/-! ### Section 5: `k = 2` Cauchy–Schwarz & Exact `4 × 4` Two-Block Bound -/

lemma perm_fin2_eq (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B.permanent = B 0 0 * B 1 1 + B 0 1 * B 1 0 := by
  rw [permanent_eq_sum_row]
  have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hS2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [Fin.prod_univ_two, Equiv.swap_apply_def]

/-- **Pillar 2 (`k = 2` Cauchy–Schwarz Bound):**
    For every `2 × 2` complex matrix `B`,
    `‖per(B)‖ ≤ (‖B[0, :]‖_2^2 * ‖B[1, :]‖_2^2)^{1/2}`. -/
theorem pillar2_k2_cauchy_schwarz (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖B.permanent‖ ≤ (∏ l : Fin 2, rowNormSq B l) ^ (1 / 2 : ℝ) := by
  rw [perm_fin2_eq]
  have hcs := complex_cauchy_schwarz_finset (Finset.univ : Finset (Fin 2))
    ![B 0 0, B 0 1] ![B 1 1, B 1 0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcs
  have hprod : ∏ l : Fin 2, rowNormSq B l =
      (‖B 0 0‖ ^ 2 + ‖B 0 1‖ ^ 2) * (‖B 1 1‖ ^ 2 + ‖B 1 0‖ ^ 2) := by
    simp only [Fin.prod_univ_two, rowNormSq, Fin.sum_univ_two]
    ring
  rw [hprod, ← Real.sqrt_eq_rpow]
  have hnn : 0 ≤ (‖B 0 0‖ ^ 2 + ‖B 0 1‖ ^ 2) * (‖B 1 1‖ ^ 2 + ‖B 1 0‖ ^ 2) := by positivity
  rw [Real.le_sqrt (norm_nonneg _) hnn]
  exact hcs

/-- Unified Pillar 2 row-norm contraction bound for all `k ≥ 2`. -/
theorem pillar2_unified_bound {k : ℕ} (hk : 2 ≤ k) {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) :
    gammaStar k * ‖B.permanent‖ ≤ (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ)) := by
  unfold gammaStar
  split_ifs with h2 h3
  · subst h2
    simpa [one_mul] using pillar2_k2_cauchy_schwarz B
  · subst h3
    exact pillar2_sharp_k3_contraction hB
  · exact pillar2_gamma_k_bound hk hB

/-- The `4 × 4` block Hermitian matrix `[[I_2, B], [Bᴴ, I_2]]` for `B : Matrix (Fin 2) (Fin 2) ℂ`.
-/
def twoBlockMatrix (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    let pi := (finProdFinEquiv (m := 2) (n := 2)).symm i
    let pj := (finProdFinEquiv (m := 2) (n := 2)).symm j
    if pi.1 = 0 ∧ pj.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) pi.2 pj.2
    else if pi.1 = 0 ∧ pj.1 = 1 then B pi.2 pj.2
    else if pi.1 = 1 ∧ pj.1 = 0 then Bᴴ pi.2 pj.2
    else (1 : Matrix (Fin 2) (Fin 2) ℂ) pi.2 pj.2

/-- Exact algebraic identity `per([[I_2, B], [Bᴴ, I_2]]) = 1 + ‖B‖_F^2 + ‖per(B)‖^2`. -/
theorem twoBlockMatrix_permanent_eq (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoBlockMatrix B).permanent =
      ((1 + (∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2) + ‖B.permanent‖ ^ 2 : ℝ) : ℂ) := by
  -- Expand along the first two rows via `laplace_two_row` at `(l₁, l₂) = (0, 1)`
  have hlap := laplace_two_row (twoBlockMatrix B) (show (0 : Fin 4) < 1 by decide)
  rw [hlap]
  have hp4 : pairs2 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [hp4]
  -- Evaluate entries of `twoBlockMatrix B`
  have hM : ∀ (a b : Fin 2) (u v : Fin 2),
      twoBlockMatrix B (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) =
        if a = 0 ∧ b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) u v
        else if a = 0 ∧ b = 1 then B u v
        else if a = 1 ∧ b = 0 then Bᴴ u v
        else (1 : Matrix (Fin 2) (Fin 2) ℂ) u v := by
    intro a b u v
    dsimp only [twoBlockMatrix]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  -- Helper: evaluate `minorPerm2 M 0 1 j₁ j₂` directly via the remaining two columns
  have hminor_eval : ∀ (j₁ j₂ c₁ c₂ : Fin 4), j₁ ≠ j₂ → c₁ ≠ c₂ →
      ((Finset.univ.erase j₁).erase j₂ : Finset (Fin 4)) = {c₁, c₂} →
      minorPerm2 (twoBlockMatrix B) 0 1 j₁ j₂ =
        twoBlockMatrix B 2 c₁ * twoBlockMatrix B 3 c₂ +
        twoBlockMatrix B 2 c₂ * twoBlockMatrix B 3 c₁ := by
    intro j₁ j₂ c₁ c₂ hj hc hJset
    have hI : ((Finset.univ.erase (0 : Fin 4)).erase 1).card = 4 - 2 :=
      card_erase_erase_eq (by decide)
    have hJ : ((Finset.univ.erase j₁).erase j₂).card = 4 - 2 :=
      card_erase_erase_eq hj
    simp only [minorPerm2, hI, hJ, and_self, ↓reduceDIte]
    have hIset : ((Finset.univ.erase (0 : Fin 4)).erase 1) = ({2, 3} : Finset (Fin 4)) := by
      decide
    let eI₂ : Fin 2 ≃ ((Finset.univ.erase (0 : Fin 4)).erase 1) :=
      { toFun := fun i => ⟨if i = 0 then 2 else 3, by rw [hIset]; split_ifs <;> simp⟩
        invFun := fun x => if x.val = 2 then 0 else 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ => by
          rw [hIset] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> rfl }
    let eJ₂ : Fin 2 ≃ ((Finset.univ.erase j₁).erase j₂) :=
      { toFun := fun i => ⟨if i = 0 then c₁ else c₂, by rw [hJset]; split_ifs <;> simp⟩
        invFun := fun x => if x.val = c₁ then 0 else 1
        left_inv := fun i => by fin_cases i <;> simp [hc.symm]
        right_inv := fun ⟨x, hx⟩ => by
          rw [hJset] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [hc.symm] }
    rw [perm_submatrix_equiv_eq (twoBlockMatrix B) _ eI₂ _ eJ₂, perm_fin2_eq]
    simp [eI₂, eJ₂]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_false, or_self, not_false_eq_true,
    and_self, and_true]
  rw [hminor_eval 0 1 2 3 (by decide) (by decide) (by decide),
      hminor_eval 0 2 1 3 (by decide) (by decide) (by decide),
      hminor_eval 0 3 1 2 (by decide) (by decide) (by decide),
      hminor_eval 1 2 0 3 (by decide) (by decide) (by decide),
      hminor_eval 1 3 0 2 (by decide) (by decide) (by decide),
      hminor_eval 2 3 0 1 (by decide) (by decide) (by decide)]
  -- Substitute the explicit entries of `twoBlockMatrix B`
  have hf00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := by decide
  have hf01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := by decide
  have hf10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := by decide
  have hf11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide
  have e00 : twoBlockMatrix B 0 0 = 1 := by simpa [hf00] using hM 0 0 0 0
  have e01 : twoBlockMatrix B 0 1 = 0 := by simpa [hf00, hf01] using hM 0 0 0 1
  have e02 : twoBlockMatrix B 0 2 = B 0 0 := by simpa [hf00, hf10] using hM 0 1 0 0
  have e03 : twoBlockMatrix B 0 3 = B 0 1 := by simpa [hf00, hf11] using hM 0 1 0 1
  have e10 : twoBlockMatrix B 1 0 = 0 := by simpa [hf01, hf00] using hM 0 0 1 0
  have e11 : twoBlockMatrix B 1 1 = 1 := by simpa [hf01] using hM 0 0 1 1
  have e12 : twoBlockMatrix B 1 2 = B 1 0 := by simpa [hf01, hf10] using hM 0 1 1 0
  have e13 : twoBlockMatrix B 1 3 = B 1 1 := by simpa [hf01, hf11] using hM 0 1 1 1
  have e20 : twoBlockMatrix B 2 0 = star (B 0 0) := by
    simpa [hf10, hf00, Matrix.conjTranspose_apply] using hM 1 0 0 0
  have e21 : twoBlockMatrix B 2 1 = star (B 1 0) := by
    simpa [hf10, hf01, Matrix.conjTranspose_apply] using hM 1 0 0 1
  have e22 : twoBlockMatrix B 2 2 = 1 := by simpa [hf10] using hM 1 1 0 0
  have e23 : twoBlockMatrix B 2 3 = 0 := by simpa [hf10, hf11] using hM 1 1 0 1
  have e30 : twoBlockMatrix B 3 0 = star (B 0 1) := by
    simpa [hf11, hf00, Matrix.conjTranspose_apply] using hM 1 0 1 0
  have e31 : twoBlockMatrix B 3 1 = star (B 1 1) := by
    simpa [hf11, hf01, Matrix.conjTranspose_apply] using hM 1 0 1 1
  have e32 : twoBlockMatrix B 3 2 = 0 := by simpa [hf11, hf10] using hM 1 1 1 0
  have e33 : twoBlockMatrix B 3 3 = 1 := by simpa [hf11] using hM 1 1 1 1
  rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  rw [perm_fin2_eq]
  simp only [Fin.sum_univ_two]
  have hsq : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  push_cast
  rw [hsq (B 0 0), hsq (B 0 1), hsq (B 1 0), hsq (B 1 1), hsq (B 0 0 * B 1 1 + B 0 1 * B 1 0)]
  simp only [star_add, star_mul']
  ring

/-- **Pillar 2 (`k = 2` Two-Block Permanent Inequality):**
    For every `2 × 2` complex matrix `B`,
    `(twoBlockMatrix B).permanent.im = 0` and `(1 + ‖per(B)‖)^2 ≤ (twoBlockMatrix B).permanent.re`.
-/
theorem pillar2_k2_two_block_perm (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoBlockMatrix B).permanent.im = 0 ∧
      (1 + ‖B.permanent‖) ^ 2 ≤ (twoBlockMatrix B).permanent.re := by
  rw [twoBlockMatrix_permanent_eq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hfrob : 2 * ‖B.permanent‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2 := by
    rw [perm_fin2_eq]
    simp only [Fin.sum_univ_two]
    have htri : ‖B 0 0 * B 1 1 + B 0 1 * B 1 0‖ ≤ ‖B 0 0‖ * ‖B 1 1‖ + ‖B 0 1‖ * ‖B 1 0‖ := by
      calc ‖B 0 0 * B 1 1 + B 0 1 * B 1 0‖
            ≤ ‖B 0 0 * B 1 1‖ + ‖B 0 1 * B 1 0‖ := norm_add_le _ _
        _ = ‖B 0 0‖ * ‖B 1 1‖ + ‖B 0 1‖ * ‖B 1 0‖ := by
          rw [norm_mul, norm_mul]
    have h1 : 2 * (‖B 0 0‖ * ‖B 1 1‖) ≤ ‖B 0 0‖ ^ 2 + ‖B 1 1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖B 0 0‖ - ‖B 1 1‖)]
    have h2 : 2 * (‖B 0 1‖ * ‖B 1 0‖) ≤ ‖B 0 1‖ ^ 2 + ‖B 1 0‖ ^ 2 := by
      nlinarith [sq_nonneg (‖B 0 1‖ - ‖B 1 0‖)]
    linarith
  nlinarith

/-! ### Section 6: Generalized Hölder Inequality for Geometric Means of Finite Sums -/

/-- For `k ≥ 1` and nonnegative `f : ι → Fin k → ℝ`,
    `∑ b ∈ S, (∏ l, f b l)^{1/k} ≤ (∏ l, ∑ b ∈ S, f b l)^{1/k}`. -/
theorem holder_geomMean_sum {ι : Type*} {k : ℕ} (hk : 1 ≤ k) (S : Finset ι)
    (f : ι → Fin k → ℝ) (hf : ∀ b ∈ S, ∀ l : Fin k, 0 ≤ f b l) :
    ∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) ≤
      (∏ l : Fin k, ∑ b ∈ S, f b l) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let T : Fin k → ℝ := fun l => ∑ b ∈ S, f b l
  have hT_nn : ∀ l, 0 ≤ T l := fun l => Finset.sum_nonneg fun b hb => hf b hb l
  by_cases hzero : ∃ l₀ : Fin k, T l₀ = 0
  · rcases hzero with ⟨l₀, hl₀⟩
    have hbl₀ : ∀ b ∈ S, f b l₀ = 0 := fun b hb =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b' hb' => hf b' hb' l₀)).mp hl₀ b hb
    have hlhs : ∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (hbl₀ b hb),
        Real.zero_rpow (by positivity)]
    have hrhs : (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀) hl₀, Real.zero_rpow (by positivity)]
    rw [hlhs, hrhs]
  · push Not at hzero
    have hT_pos : ∀ l, 0 < T l := fun l => lt_of_le_of_ne (hT_nn l) (Ne.symm (hzero l))
    have hP_pos : 0 < ∏ l : Fin k, T l := Finset.prod_pos fun l _ => hT_pos l
    have hPr_pos : 0 < (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hP_pos _
    have hterm : ∀ b ∈ S,
        (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) / (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) ≤
          ∑ l : Fin k, (k : ℝ)⁻¹ * (f b l / T l) := by
      intro b hb
      have hdiv : (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) / (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) =
          ∏ l : Fin k, (f b l / T l) ^ (k : ℝ)⁻¹ := by
        have hprod_rpow : ∀ (t : Finset (Fin k)) (g : Fin k → ℝ) (y : ℝ),
            (∀ l ∈ t, 0 ≤ g l) → (∏ l ∈ t, g l) ^ y = ∏ l ∈ t, g l ^ y := by
          intro t g y hg
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (hg a (Finset.mem_insert_self a t))
                (Finset.prod_nonneg fun l hl => hg l (Finset.mem_insert_of_mem hl)),
              ih (fun l hl => hg l (Finset.mem_insert_of_mem hl))]
        rw [← Real.div_rpow (Finset.prod_nonneg fun l _ => hf b hb l) (le_of_lt hP_pos),
          ← Finset.prod_div_distrib, hprod_rpow _ _ _ (fun l _ => div_nonneg (hf b hb l)
            (le_of_lt (hT_pos l))), one_div]
      rw [hdiv]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (k : ℝ)⁻¹)
        (fun l => f b l / T l) (fun _ _ => by positivity)
        (by simp [Finset.sum_const, hk_pos.ne'])
        (fun l _ => div_nonneg (hf b hb l) (le_of_lt (hT_pos l)))
    have hsum_le : (∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ))) /
        (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) / (∏ l : Fin k, T l) ^ (1 / (k : ℝ))
          ≤ ∑ b ∈ S, ∑ l : Fin k, (k : ℝ)⁻¹ * (f b l / T l) := Finset.sum_le_sum hterm
        _ = ∑ l : Fin k, (k : ℝ)⁻¹ * ((∑ b ∈ S, f b l) / T l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum, Finset.sum_div]
        _ = ∑ l : Fin k, (k : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [div_self (hT_pos l).ne', mul_one]
        _ = 1 := by simp [Finset.sum_const, hk_pos.ne']
    rwa [div_le_one hPr_pos] at hsum_le

end MarcusDiagonal

end

end Papers.marcus_diagonal_kge3
