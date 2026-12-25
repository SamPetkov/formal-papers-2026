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

public import Papers.marcus_de_oliveira_3eig_povm.FM94Certificate
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrix algebra toolbox and `3 × 3` POVM perturbation definitions

Mixed discriminants, Hermitian PSD/PosDef identities, `3 × 3` Schur complements and `LDLᴴ`
decompositions, `3 × 3` POVM definitions, strict perturbation, and continuity transfer.
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace POVM3


/-! ### Section 1: `2 × 2` & `3 × 3` Mixed Discriminants and Hermitian PosDef Toolbox -/

section MatrixAlgebra

/-- Extract the `2 × 2` principal submatrix on indices `(i, j)`. -/
def sub2 (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M i i, M i j; M j i, M j j]

/-- Explicit `2 × 2` determinant. -/
def det2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Explicit `2 × 2` adjugate matrix. -/
def adj2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

/-- Explicit `2 × 2` mixed discriminant `[X Y] = tr(adj(X) Y)`. -/
def m2 (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1

/-- Rank-1 outer product `u u*` in `M₂(ℂ)`. -/
def outer2 (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => u i * star (u j)

/-- Rank-1 outer product `u u*` in `M₃(ℂ)`. -/
def outer3 (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => u i * star (u j)

/-- `2 × 2` wedge/determinant of two vectors `u, v : Fin 2 → ℂ`. -/
def det2vec (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

/-- `3 × 3` mixed discriminant `[X² Y] = d/dt|_{t=0} det(X + t Y)` (polynomial). -/
def m21 (X Y : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  Y 0 0 * (X 1 1 * X 2 2 - X 1 2 * X 2 1) - Y 0 1 * (X 1 0 * X 2 2 - X 1 2 * X 2 0) +
  Y 0 2 * (X 1 0 * X 2 1 - X 1 1 * X 2 0) +
  X 0 0 * (Y 1 1 * X 2 2 + X 1 1 * Y 2 2 - Y 1 2 * X 2 1 - X 1 2 * Y 2 1) -
  X 0 1 * (Y 1 0 * X 2 2 + X 1 0 * Y 2 2 - Y 1 2 * X 2 0 - X 1 2 * Y 2 0) +
  X 0 2 * (Y 1 0 * X 2 1 + X 1 0 * Y 2 1 - Y 1 1 * X 2 0 - X 1 1 * Y 2 0)

/-- `3 × 3` mixed discriminant `[X Y Z]` via inclusion-exclusion. -/
def m111 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (X + Y + Z).det - (X + Y).det - (X + Z).det - (Y + Z).det + X.det + Y.det + Z.det

/-- Functional `Ψ⁽⁰⁾(X) = X₀₀ - det(X₀₁) - det(X₀₂) + det(X)`. -/
def Psi0 (X : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  X 0 0 - det2 (sub2 X 0 1) - det2 (sub2 X 0 2) + X.det

/-- Functional `Ψ⁽²⁾(X) = X₂₂ - det(X₀₂) - det(X₁₂) + det(X)`. -/
def Psi2 (X : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  X 2 2 - det2 (sub2 X 0 2) - det2 (sub2 X 1 2) + X.det

lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

lemma sum_fin20 {M : Type*} [AddCommMonoid M] (f : Fin 20 → M) :
    ∑ i : Fin 20, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
      f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ +
      f ⟨10, by decide⟩ + f ⟨11, by decide⟩ + f ⟨12, by decide⟩ +
      f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
      f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ +
      f ⟨19, by decide⟩ := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

lemma det2_eq_det (M : Matrix (Fin 2) (Fin 2) ℂ) : det2 M = M.det := by
  rw [Matrix.det_fin_two]; rfl

lemma sub2_eq_submatrix (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    sub2 M i j = M.submatrix ![i, j] ![i, j] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

lemma sub2_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (i j : Fin 3) :
    (sub2 M i j).PosSemidef := by
  rw [sub2_eq_submatrix]; exact hM.submatrix ![i, j]

lemma sub2_posDef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosDef) {i j : Fin 3} (hij : i ≠ j) :
    (sub2 M i j).PosDef := by
  rw [sub2_eq_submatrix, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · exact hM.isHermitian.submatrix ![i, j]
  · let y : Fin 3 → ℂ := fun k => (if k = i then x 0 else 0) + (if k = j then x 1 else 0)
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      funext a
      fin_cases a
      · have h0 := congrFun hy0 i
        simpa [y, hij] using h0
      · have h1 := congrFun hy0 j
        simpa [y, hij.symm] using h1
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hy
    have heq : star x ⬝ᵥ (M.submatrix ![i, j] ![i, j]).mulVec x = star y ⬝ᵥ M.mulVec y := by
      have hmul : ∀ a : Fin 3, (M.mulVec y) a = M a i * x 0 + M a j * x 1 := by
        intro a
        simp only [Matrix.mulVec, dotProduct, y, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdot : star y ⬝ᵥ M.mulVec y =
          star (x 0) * (M.mulVec y i) + star (x 1) * (M.mulVec y j) := by
        simp only [dotProduct, Pi.star_apply, y, star_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ j) h
      rw [hdot, hmul i, hmul j]
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [heq]; exact hpos

lemma herm_diag_im_zero {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (i : Fin n) :
    (M i i).im = 0 := by
  have h := congrFun (congrFun hM i) i
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

lemma herm_diag_ofReal {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (i : Fin n) :
    ((M i i).re : ℂ) = M i i := by
  apply Complex.ext <;> simp [herm_diag_im_zero hM i]

lemma herm_off_conj {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (i j : Fin n) :
    star (M i j) = M j i := by
  have h := congrFun (congrFun hM j) i
  simpa [Matrix.conjTranspose_apply] using h

lemma herm_quad_im_zero {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (x : Fin n → ℂ) :
    (star x ⬝ᵥ M.mulVec x).im = 0 := by
  have hstar : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [herm_off_conj hM i j]
    ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm_quad_ofReal {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (x : Fin n → ℂ) :
    ((star x ⬝ᵥ M.mulVec x).re : ℂ) = star x ⬝ᵥ M.mulVec x := by
  apply Complex.ext <;> simp [herm_quad_im_zero hM x]

lemma posSemidef_quad_re_nonneg {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (x : Fin n → ℂ) : 0 ≤ (star x ⬝ᵥ M.mulVec x).re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x
  exact (Complex.le_def.mp h).1

lemma posDef_quad_re_pos {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef)
    {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ M.mulVec x).re := by
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx
  exact (Complex.lt_def.mp h).1

lemma posSemidef_diag_re_nonneg {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (i : Fin n) : 0 ≤ (M i i).re := by
  let e : Fin n → ℂ := fun k => if k = i then 1 else 0
  have h := posSemidef_quad_re_nonneg hM e
  have heq : star e ⬝ᵥ M.mulVec e = M i i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [heq] at h

lemma posDef_diag_re_pos {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef)
    (i : Fin n) : 0 < (M i i).re := by
  let e : Fin n → ℂ := fun k => if k = i then 1 else 0
  have hne : e ≠ 0 := by intro h0; have := congrFun h0 i; simp [e] at this
  have h := posDef_quad_re_pos hM hne
  have heq : star e ⬝ᵥ M.mulVec e = M i i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [heq] at h

lemma posSemidef_iff_herm_quad_re {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : Fin n → ℂ, 0 ≤ (star x ⬝ᵥ M.mulVec x).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hq⟩; exact ⟨hH, fun x => (Complex.le_def.mp (hq x)).1⟩
  · rintro ⟨hH, hq⟩
    refine ⟨hH, fun x => Complex.le_def.mpr ⟨hq x, ?_⟩⟩
    simp [herm_quad_im_zero hH x]

lemma posDef_iff_herm_quad_re {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} :
    M.PosDef ↔ M.IsHermitian ∧ ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ M.mulVec x).re := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hq⟩; exact ⟨hH, fun x hx => (Complex.lt_def.mp (hq hx)).1⟩
  · rintro ⟨hH, hq⟩
    refine ⟨hH, fun x hx => Complex.lt_def.mpr ⟨hq x hx, ?_⟩⟩
    simp [herm_quad_im_zero hH x]

lemma psd_add {n : Nat} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A + B).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (posSemidef_quad_re_nonneg hA x) (posSemidef_quad_re_nonneg hB x)

lemma pd_add_psd {n : Nat} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_pos_of_pos_of_nonneg (posDef_quad_re_pos hA hx) (posSemidef_quad_re_nonneg hB x)

lemma psd_smul_real {n : Nat} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hij := herm_off_conj hA.isHermitian j i
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hij, mul_comm]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (posSemidef_quad_re_nonneg hA x)

lemma outer2_posSemidef (u : Fin 2 → ℂ) : (outer2 u).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, outer2, mul_comm]
  · have hq : star x ⬝ᵥ (outer2 u).mulVec x = star (star u ⬝ᵥ x) * (star u ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, outer2, Fin.sum_univ_two, Pi.star_apply, star_add,
        star_mul', star_star]
      ring
    rw [hq, Complex.star_def, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_nonneg (star u ⬝ᵥ x)

lemma outer3_posSemidef (u : Fin 3 → ℂ) : (outer3 u).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, outer3, mul_comm]
  · have hq : star x ⬝ᵥ (outer3 u).mulVec x = star (star u ⬝ᵥ x) * (star u ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, outer3, Fin.sum_univ_three, Pi.star_apply, star_add,
        star_mul', star_star]
      ring
    rw [hq, Complex.star_def, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_nonneg (star u ⬝ᵥ x)

lemma herm2_det2_im_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    (det2 M).im = 0 := by
  have hstar : star (det2 M) = det2 M := by
    simp only [det2, star_sub, star_mul']
    rw [herm_off_conj hM 0 0, herm_off_conj hM 1 1, herm_off_conj hM 0 1, herm_off_conj hM 1 0]
    ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm2_det2_ofReal {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    ((det2 M).re : ℂ) = det2 M := by
  apply Complex.ext <;> simp [herm2_det2_im_zero hM]

lemma herm2_m2_im_zero {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (m2 X Y).im = 0 := by
  have hstar : star (m2 X Y) = m2 X Y := by
    simp only [m2, star_sub, star_add, star_mul']
    rw [herm_off_conj hX 0 0, herm_off_conj hX 1 1, herm_off_conj hX 0 1, herm_off_conj hX 1 0,
        herm_off_conj hY 0 0, herm_off_conj hY 1 1, herm_off_conj hY 0 1, herm_off_conj hY 1 0]
    ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm2_m2_ofReal {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((m2 X Y).re : ℂ) = m2 X Y := by
  apply Complex.ext <;> simp [herm2_m2_im_zero hX hY]

lemma herm3_det_im_zero {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian) :
    M.det.im = 0 := by
  have hstar : star M.det = M.det := by
    rw [← Matrix.det_conjTranspose, hM.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm3_det_ofReal {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian) :
    ((M.det).re : ℂ) = M.det := by
  apply Complex.ext <;> simp [herm3_det_im_zero hM]

lemma herm3_m21_im_zero {X Y : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (m21 X Y).im = 0 := by
  have h2 : (2 : ℂ) * m21 X Y = (X + Y).det - (X - Y).det - 2 * Y.det := by
    simp only [m21, Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply]
    ring
  have hadd : (X + Y).IsHermitian := hX.add hY
  have hsub : (X - Y).IsHermitian := hX.sub hY
  have him := congrArg Complex.im h2
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    Complex.sub_im, herm3_det_im_zero hadd, herm3_det_im_zero hsub, herm3_det_im_zero hY] at him
  linarith

lemma herm3_m21_ofReal {X Y : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((m21 X Y).re : ℂ) = m21 X Y := by
  apply Complex.ext <;> simp [herm3_m21_im_zero hX hY]

/-- Completing-the-square identity for a `2 × 2` Hermitian `H` and `x : Fin 2 → ℂ`. -/
lemma herm2_complete_square {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) (x : Fin 2 → ℂ) :
    (H 0 0).re * (star x ⬝ᵥ H.mulVec x).re =
      Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) + (det2 H).re * Complex.normSq (x 1) := by
  have hC : ((H 0 0).re : ℂ) * ((star x ⬝ᵥ H.mulVec x).re : ℂ) =
      (Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) : ℂ) +
        ((det2 H).re : ℂ) * (Complex.normSq (x 1) : ℂ) := by
    rw [herm_diag_ofReal hH 0, herm_quad_ofReal hH x, herm2_det2_ofReal hH]
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, det2,
      Complex.star_def, map_add, map_mul]
    have h00 : (starRingEnd ℂ) (H 0 0) = H 0 0 := herm_off_conj hH 0 0
    have h01 : (starRingEnd ℂ) (H 0 1) = H 1 0 := herm_off_conj hH 0 1
    rw [h00, h01]
    ring
  exact Complex.ofReal_injective (by push_cast; exact hC)

lemma posDef2_det2_pos {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) : 0 < (det2 H).re := by
  have h00 : 0 < (H 0 0).re := posDef_diag_re_pos hH 0
  let x : Fin 2 → ℂ := ![-H 0 1, H 0 0]
  have hx1 : x 1 = H 0 0 := rfl
  have hx : x ≠ 0 := by
    intro h0
    have h1 : H 0 0 = 0 := by rw [← hx1, h0]; rfl
    rw [h1] at h00; simp at h00
  have hq : 0 < (star x ⬝ᵥ H.mulVec x).re := posDef_quad_re_pos hH hx
  have hcs := herm2_complete_square hH.isHermitian x
  have hzero : H 0 0 * x 0 + H 0 1 * x 1 = 0 := by
    change H 0 0 * (-H 0 1) + H 0 1 * H 0 0 = 0; ring
  rw [hzero, map_zero, zero_add, hx1] at hcs
  have hn1 : 0 < Complex.normSq (H 0 0) :=
    Complex.normSq_pos.mpr fun h0 => by rw [h0] at h00; simp at h00
  nlinarith

lemma posSemidef2_det2_nonneg {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef) :
    0 ≤ (det2 H).re := by
  by_cases h00 : (H 0 0).re = 0
  · have hH00 : H 0 0 = 0 := by
      rw [← herm_diag_ofReal hH.isHermitian 0, h00]; simp
    have h01 : H 0 1 = 0 := by
      by_contra hne
      have h01_ns : 0 < Complex.normSq (H 0 1) := Complex.normSq_pos.mpr hne
      let t : ℝ := ((H 1 1).re + 1) / (2 * Complex.normSq (H 0 1)) + 1
      let y : Fin 2 → ℂ := ![-((t : ℂ) * H 0 1), 1]
      have hqy : 0 ≤ (star y ⬝ᵥ H.mulVec y).re := posSemidef_quad_re_nonneg hH y
      have hval : (star y ⬝ᵥ H.mulVec y).re = (H 1 1).re - 2 * t * Complex.normSq (H 0 1) := by
        have hC : ((star y ⬝ᵥ H.mulVec y).re : ℂ) =
            ((H 1 1).re : ℂ) - 2 * (t : ℂ) * (Complex.normSq (H 0 1) : ℂ) := by
          rw [herm_quad_ofReal hH.isHermitian y,
            herm_diag_ofReal hH.isHermitian 1, ← Complex.mul_conj]
          have h10 : H 1 0 = (starRingEnd ℂ) (H 0 1) := (herm_off_conj hH.isHermitian 0 1).symm
          have hy0 : y 0 = -((t : ℂ) * H 0 1) := rfl
          have hy1 : y 1 = 1 := rfl
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hy0, hy1,
            hH00, h10, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, map_one]
          ring
        exact Complex.ofReal_injective (by push_cast; exact hC)
      rw [hval] at hqy
      have h2t : 2 * t * Complex.normSq (H 0 1) = (H 1 1).re + 1 + 2 * Complex.normSq (H 0 1) := by
        dsimp only [t]; field_simp [ne_of_gt h01_ns]
      linarith
    have h10 : H 1 0 = 0 := by rw [← herm_off_conj hH.isHermitian 0 1, h01, star_zero]
    simp [det2, hH00, h01, h10]
  · have hpos : 0 < (H 0 0).re := lt_of_le_of_ne (posSemidef_diag_re_nonneg hH 0) (Ne.symm h00)
    let x : Fin 2 → ℂ := ![-H 0 1, H 0 0]
    have hx1 : x 1 = H 0 0 := rfl
    have hq : 0 ≤ (star x ⬝ᵥ H.mulVec x).re := posSemidef_quad_re_nonneg hH x
    have hcs := herm2_complete_square hH.isHermitian x
    have hzero : H 0 0 * x 0 + H 0 1 * x 1 = 0 := by
      change H 0 0 * (-H 0 1) + H 0 1 * H 0 0 = 0; ring
    rw [hzero, map_zero, zero_add, hx1] at hcs
    have hn1 : 0 < Complex.normSq (H 0 0) :=
      Complex.normSq_pos.mpr fun h0 => h00 (by rw [h0]; simp)
    nlinarith

lemma posDef2_of_herm_pos {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    (h00 : 0 < (H 0 0).re) (hdet : 0 < (det2 H).re) : H.PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨hH, fun x hx => ?_⟩
  have hcs := herm2_complete_square hH x
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0; apply hx; funext i; fin_cases i
      · exact h0
      · exact hx1
    have hH00_ne : H 0 0 ≠ 0 := fun h0 => by rw [h0] at h00; simp at h00
    have hns : 0 < Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) := by
      rw [hx1, mul_zero, add_zero]
      exact Complex.normSq_pos.mpr (mul_ne_zero hH00_ne hx0)
    have hnn : 0 ≤ (det2 H).re * Complex.normSq (x 1) :=
      mul_nonneg (le_of_lt hdet) (Complex.normSq_nonneg _)
    nlinarith
  · have hns1 : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr hx1
    have hnn : 0 ≤ Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) := Complex.normSq_nonneg _
    nlinarith

lemma adj2_isHermitian {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    (adj2 H).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, adj2, herm_off_conj hH]

lemma adj2_det2 (H : Matrix (Fin 2) (Fin 2) ℂ) : det2 (adj2 H) = det2 H := by
  simp [det2, adj2]; ring

lemma adj2_posDef {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) : (adj2 H).PosDef :=
  posDef2_of_herm_pos (adj2_isHermitian hH.isHermitian)
    (by simpa [adj2] using posDef_diag_re_pos hH 1)
    (by rw [adj2_det2]; exact posDef2_det2_pos hH)

lemma adj2_posSemidef {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef) : (adj2 H).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨adj2_isHermitian hH.isHermitian, fun x => ?_⟩
  let y : Fin 2 → ℂ := ![-star (x 1), star (x 0)]
  have heq : star x ⬝ᵥ (adj2 H).mulVec x = star y ⬝ᵥ H.mulVec y := by
    simp only [dotProduct, Matrix.mulVec, adj2, Fin.sum_univ_two, y, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply,
      star_neg, star_star]
    ring
  rw [heq]; exact posSemidef_quad_re_nonneg hH y

/-- Exact `ring` identity proving `m2 A B ≥ 0` for `2 × 2` PSD matrices without eigenvalues. -/
lemma m2_nonneg {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (m2 A B).re := by
  by_cases h00 : (A 0 0).re = 0
  · have hA00 : A 0 0 = 0 := by rw [← herm_diag_ofReal hA.isHermitian 0, h00]; simp
    have hdetA : 0 ≤ (det2 A).re := posSemidef2_det2_nonneg hA
    have hA01 : A 0 1 = 0 := by
      have hre : (det2 A).re = -Complex.normSq (A 0 1) := by
        have hC : ((det2 A).re : ℂ) = -(Complex.normSq (A 0 1) : ℂ) := by
          rw [herm2_det2_ofReal hA.isHermitian, ← Complex.mul_conj]
          simp only [det2, hA00, zero_mul, zero_sub]
          rw [← herm_off_conj hA.isHermitian 0 1, Complex.star_def]
        exact Complex.ofReal_injective (by push_cast; exact hC)
      rw [hre] at hdetA
      exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))
    have hA10 : A 1 0 = 0 := by rw [← herm_off_conj hA.isHermitian 0 1, hA01, star_zero]
    have hm : (m2 A B).re = (A 1 1).re * (B 0 0).re := by
      have hC : ((m2 A B).re : ℂ) = ((A 1 1).re : ℂ) * ((B 0 0).re : ℂ) := by
        rw [herm2_m2_ofReal hA.isHermitian hB.isHermitian, herm_diag_ofReal hA.isHermitian 1,
            herm_diag_ofReal hB.isHermitian 0]
        simp [m2, hA00, hA01, hA10]
      exact Complex.ofReal_injective (by push_cast; exact hC)
    rw [hm]
    exact mul_nonneg (posSemidef_diag_re_nonneg hA 1) (posSemidef_diag_re_nonneg hB 0)
  · have hpos : 0 < (A 0 0).re := lt_of_le_of_ne (posSemidef_diag_re_nonneg hA 0) (Ne.symm h00)
    let u : Fin 2 → ℂ := ![-A 0 1, A 0 0]
    have hid : (A 0 0).re * (m2 A B).re = (det2 A).re * (B 0 0).re + (star u ⬝ᵥ B.mulVec u).re := by
      have hC : ((A 0 0).re : ℂ) * ((m2 A B).re : ℂ) =
          ((det2 A).re : ℂ) * ((B 0 0).re : ℂ) + ((star u ⬝ᵥ B.mulVec u).re : ℂ) := by
        rw [herm_diag_ofReal hA.isHermitian 0, herm2_m2_ofReal hA.isHermitian hB.isHermitian,
            herm2_det2_ofReal hA.isHermitian, herm_diag_ofReal hB.isHermitian 0,
            herm_quad_ofReal hB.isHermitian u]
        simp only [m2, det2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg]
        rw [herm_off_conj hA.isHermitian 0 1, herm_off_conj hA.isHermitian 0 0]
        ring
      exact Complex.ofReal_injective (by push_cast; exact hC)
    have h1 : 0 ≤ (det2 A).re * (B 0 0).re :=
      mul_nonneg (posSemidef2_det2_nonneg hA) (posSemidef_diag_re_nonneg hB 0)
    have h2 : 0 ≤ (star u ⬝ᵥ B.mulVec u).re := posSemidef_quad_re_nonneg hB u
    nlinarith

lemma det2_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    det2 (X + Y) = det2 X + m2 X Y + det2 Y := by
  simp [det2, m2]; ring

lemma det2_sub_outer2 (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    det2 (M - outer2 u) = det2 M - star u ⬝ᵥ (adj2 M).mulVec u := by
  simp only [det2, outer2, adj2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

lemma m2_outer2 (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    m2 M (outer2 u) = star u ⬝ᵥ (adj2 M).mulVec u := by
  simp only [m2, outer2, adj2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma det2_add_ge {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (det2 A).re ≤ (det2 (A + B)).re := by
  rw [det2_add, Complex.add_re, Complex.add_re]
  linarith [m2_nonneg hA hB, posSemidef2_det2_nonneg hB]

lemma det2_le_of_sub_posSemidef {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : (det2 A).re ≤ (det2 B).re := by
  have h := det2_add_ge hA hBA
  simpa [add_sub_cancel] using h

/-- Cauchy–Schwarz for any `2 × 2` Hermitian PSD matrix `H`. -/
lemma cauchy_schwarz_herm2 {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef) (a b : Fin 2 → ℂ) :
    ((star a ⬝ᵥ H.mulVec b).re) ^ 2 ≤ (star a ⬝ᵥ H.mulVec a).re * (star b ⬝ᵥ H.mulVec b).re := by
  set α := (star a ⬝ᵥ H.mulVec a).re
  set β := (star b ⬝ᵥ H.mulVec b).re
  set γ := (star a ⬝ᵥ H.mulVec b).re
  have hα : 0 ≤ α := posSemidef_quad_re_nonneg hH a
  have hβ : 0 ≤ β := posSemidef_quad_re_nonneg hH b
  have hquad : ∀ t : ℝ, 0 ≤ α * t ^ 2 + 2 * γ * t + β := by
    intro t
    have hq := posSemidef_quad_re_nonneg hH ((t : ℂ) • a + b)
    have hsym : star (star a ⬝ᵥ H.mulVec b) = star b ⬝ᵥ H.mulVec a := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul',
        star_star, herm_off_conj hH.isHermitian]
      ring
    have hexp : (star ((t : ℂ) • a + b) ⬝ᵥ H.mulVec ((t : ℂ) • a + b)).re =
        α * t ^ 2 + 2 * γ * t + β := by
      have hC : star ((t : ℂ) • a + b) ⬝ᵥ H.mulVec ((t : ℂ) • a + b) =
          ((t : ℂ) * (t : ℂ)) * (star a ⬝ᵥ H.mulVec a) +
          (t : ℂ) * ((star a ⬝ᵥ H.mulVec b) + star (star a ⬝ᵥ H.mulVec b)) +
          (star b ⬝ᵥ H.mulVec b) := by
        rw [hsym]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
          Pi.star_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hC, ← herm_quad_ofReal hH.isHermitian a, ← herm_quad_ofReal hH.isHermitian b]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re]
      ring
    rwa [hexp] at hq
  by_cases hα0 : α = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * γ * t + β := fun t => by
      have := hquad t; rw [hα0] at this; linarith
    have hγ0 : γ = 0 := by
      by_contra hne
      have h1 := hlin (-(β + 1) / (2 * γ))
      have hmul : 2 * γ * (-(β + 1) / (2 * γ)) = -(β + 1) := by field_simp [hne]
      linarith
    rw [hα0, hγ0]; norm_num
  · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hmin := hquad (-γ / α)
    have hcalc : α * (-γ / α) ^ 2 + 2 * γ * (-γ / α) + β = (α * β - γ ^ 2) / α := by
      field_simp [ne_of_gt hαp]; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-! ### Critic's Three Exact `2 × 2` Identities (Zero `sqrt`, Zero `CFC`, Zero `inv_le_inv`!) -/

/-- **Critic Identity #1 (for Orbits #5 & #9):** `tr(adj(B) A) B - det(B) A = B adj(A) B`. -/
lemma critic_id1 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (m2 B A) • B - (det2 B) • A = B * adj2 A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m2, det2, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Critic Identity #1b (adjugate form for Orbit #9):**
`m2(B, A) adj(B) - adj(B) A adj(B) = det(B) adj(A)`. -/
lemma critic_id1_adj (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (m2 B A) • adj2 B - adj2 B * A * adj2 B = (det2 B) • adj2 A := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp only [m2, det2, adj2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)

/-- **Critic Identity #2 (for Orbit #10 Step 3 — avoids `M^{1/2}` and ONB `{u₁, u₂}`):**
`(v₁* M v₁) (p* adj(M) q) = det(M) (p* v₁)(v₁* q) + conj(det(M v₁, p)) det(M v₁, q)`. -/
lemma critic_id2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (v₁ p q : Fin 2 → ℂ) :
    (star v₁ ⬝ᵥ M.mulVec v₁) * (star p ⬝ᵥ (adj2 M).mulVec q) =
      det2 M * (star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ q) +
        star (det2vec (M.mulVec v₁) p) * det2vec (M.mulVec v₁) q := by
  simp only [dotProduct, Matrix.mulVec, adj2, det2, det2vec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    star_sub, star_add, star_mul']
  rw [herm_off_conj hM 0 0, herm_off_conj hM 1 1, herm_off_conj hM 0 1, herm_off_conj hM 1 0]
  ring

/-- **Critic Identity #3 (for Orbit #10 Step 4 — avoids `Matrix.PosDef.inv_le_inv`):**
For `NB = M + SA`, `v₁ = adj(NB) e₀`, `vS = adj(SA) e₀`:
`v₁* M v₁ - det(M) (NB)₁₁ = det(M) (SA)₁₁ + vS* M vS`. -/
lemma critic_id3 {M SA : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (hSA : SA.IsHermitian) :
    let NB := M + SA
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    let vS : Fin 2 → ℂ := (adj2 SA).mulVec ![1, 0]
    star v₁ ⬝ᵥ M.mulVec v₁ - det2 M * NB 1 1 = det2 M * SA 1 1 + star vS ⬝ᵥ M.mulVec vS := by
  intro NB v₁ vS
  have hM11 : star (M 1 1) = M 1 1 := herm_off_conj hM 1 1
  have hM10 : star (M 1 0) = M 0 1 := herm_off_conj hM 1 0
  have hS11 : star (SA 1 1) = SA 1 1 := herm_off_conj hSA 1 1
  have hS10 : star (SA 1 0) = SA 0 1 := herm_off_conj hSA 1 0
  simp only [NB, v₁, vS, dotProduct, Matrix.mulVec, adj2, det2, Fin.sum_univ_two, Pi.star_apply,
    Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, star_add, star_neg,
    hM11, hM10, hS11, hS10]
  ring

/-! ### `3 × 3` Schur Complements and `LDLᴴ` Rank-1 Decomposition -/

/-- `1 × 1` Schur complement of `H : M₃(ℂ)` at index `0` (yields a `2 × 2` matrix on `{1, 2}`). -/
def schur0 (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sub2 H 1 2 - (H 0 0)⁻¹ • outer2 ![H 1 0, H 2 0]

/-- `1 × 1` Schur complement of `H : M₃(ℂ)` at index `2` (yields a `2 × 2` matrix on `{0, 1}`). -/
def schur2 (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sub2 H 0 1 - (H 2 2)⁻¹ • outer2 ![H 0 2, H 1 2]

lemma schur0_isHermitian {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    (schur0 H).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schur0, sub2, outer2, Matrix.conjTranspose_apply, herm_off_conj hH, mul_comm]

lemma schur2_isHermitian {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    (schur2 H).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schur2, sub2, outer2, Matrix.conjTranspose_apply, herm_off_conj hH, mul_comm]

lemma schur0_posDef {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosDef) : (schur0 H).PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨schur0_isHermitian hH.isHermitian, fun x hx => ?_⟩
  have h00_ne : H 0 0 ≠ 0 := fun h0 => by
    have := posDef_diag_re_pos hH 0; rw [h0] at this; simp at this
  let u : Fin 2 → ℂ := ![H 1 0, H 2 0]
  let y : Fin 3 → ℂ := ![-(H 0 0)⁻¹ * (star u ⬝ᵥ x), x 0, x 1]
  have hy : y ≠ 0 := by
    intro hy0; apply hx; funext i; fin_cases i
    · simpa [y] using congrFun hy0 1
    · simpa [y] using congrFun hy0 2
  have heq : star x ⬝ᵥ (schur0 H).mulVec x = star y ⬝ᵥ H.mulVec y := by
    have h00 : star (H 0 0) = H 0 0 := herm_off_conj hH.isHermitian 0 0
    have h10 : star (H 1 0) = H 0 1 := herm_off_conj hH.isHermitian 1 0
    have h20 : star (H 2 0) = H 0 2 := herm_off_conj hH.isHermitian 2 0
    simp only [schur0, sub2, outer2, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Fin.sum_univ_three,
      y, u, Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_fin_one,
      star_neg, star_mul', star_add, star_inv₀, h00, h10, h20]
    field_simp [h00_ne]
    ring
  rw [heq]; exact posDef_quad_re_pos hH hy

lemma schur2_posDef {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosDef) : (schur2 H).PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨schur2_isHermitian hH.isHermitian, fun x hx => ?_⟩
  have h22_ne : H 2 2 ≠ 0 := fun h0 => by
    have := posDef_diag_re_pos hH 2; rw [h0] at this; simp at this
  let u : Fin 2 → ℂ := ![H 0 2, H 1 2]
  let y : Fin 3 → ℂ := ![x 0, x 1, -(H 2 2)⁻¹ * (star u ⬝ᵥ x)]
  have hy : y ≠ 0 := by
    intro hy0; apply hx; funext i; fin_cases i
    · simpa [y] using congrFun hy0 0
    · simpa [y] using congrFun hy0 1
  have heq : star x ⬝ᵥ (schur2 H).mulVec x = star y ⬝ᵥ H.mulVec y := by
    have h22 : star (H 2 2) = H 2 2 := herm_off_conj hH.isHermitian 2 2
    have h02 : star (H 0 2) = H 2 0 := herm_off_conj hH.isHermitian 0 2
    have h12 : star (H 1 2) = H 2 1 := herm_off_conj hH.isHermitian 1 2
    simp only [schur2, sub2, outer2, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Fin.sum_univ_three,
      y, u, Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_fin_one,
      star_neg, star_mul', star_add, star_inv₀, h22, h02, h12]
    field_simp [h22_ne]
    ring
  rw [heq]; exact posDef_quad_re_pos hH hy

lemma det3_eq_schur0 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h00 : H 0 0 ≠ 0) :
    H.det = H 0 0 * det2 (schur0 H) := by
  have h10 : star (H 1 0) = H 0 1 := herm_off_conj hH 1 0
  have h20 : star (H 2 0) = H 0 2 := herm_off_conj hH 2 0
  simp only [Matrix.det_fin_three, det2, schur0, sub2, outer2, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h10, h20]
  field_simp [h00]
  ring

lemma det3_eq_schur2 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h22 : H 2 2 ≠ 0) :
    H.det = H 2 2 * det2 (schur2 H) := by
  have h02 : star (H 0 2) = H 2 0 := herm_off_conj hH 0 2
  have h12 : star (H 1 2) = H 2 1 := herm_off_conj hH 1 2
  simp only [Matrix.det_fin_three, det2, schur2, sub2, outer2, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h02, h12]
  field_simp [h22]
  ring

lemma Psi0_eq_schur0 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h00 : H 0 0 ≠ 0) :
    Psi0 H = H 0 0 * det2 (1 - schur0 H) := by
  have h10 : star (H 1 0) = H 0 1 := herm_off_conj hH 1 0
  have h20 : star (H 2 0) = H 0 2 := herm_off_conj hH 2 0
  simp only [Psi0, det2, schur0, sub2, outer2, Matrix.det_fin_three, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, h20]
  norm_num
  field_simp [h00]
  ring

lemma Psi2_eq_schur2 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h22 : H 2 2 ≠ 0) :
    Psi2 H = H 2 2 * det2 (1 - schur2 H) := by
  have h02 : star (H 0 2) = H 2 0 := herm_off_conj hH 0 2
  have h12 : star (H 1 2) = H 2 1 := herm_off_conj hH 1 2
  simp only [Psi2, det2, schur2, sub2, outer2, Matrix.det_fin_three, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h02, h12]
  norm_num
  field_simp [h22]
  ring

/-- Explicit 3-term `LDLᴴ` rank-1 decomposition of any `3 × 3` PosDef matrix. -/
lemma posDef3_ldl {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosDef) :
    ∃ (d : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℂ),
      (∀ k, 0 < d k) ∧ H = ∑ k : Fin 3, (d k : ℂ) • outer3 (u k) := by
  have h00_pos : 0 < (H 0 0).re := posDef_diag_re_pos hH 0
  have h00_ne : H 0 0 ≠ 0 := fun h0 => by rw [h0] at h00_pos; simp at h00_pos
  set S := schur0 H
  have hS : S.PosDef := schur0_posDef hH
  have hs00_pos : 0 < (S 0 0).re := posDef_diag_re_pos hS 0
  have hs00_ne : S 0 0 ≠ 0 := fun h0 => by rw [h0] at hs00_pos; simp at hs00_pos
  have hdetS_pos : 0 < (det2 S).re := posDef2_det2_pos hS
  let d : Fin 3 → ℝ := ![(H 0 0).re⁻¹, (S 0 0).re⁻¹, (det2 S).re / (S 0 0).re]
  let u : Fin 3 → Fin 3 → ℂ :=
    ![![H 0 0, H 1 0, H 2 0], ![0, S 0 0, S 1 0], ![0, 0, 1]]
  refine ⟨d, u, ?_, ?_⟩
  · intro k; fin_cases k
    · exact inv_pos.mpr h00_pos
    · exact inv_pos.mpr hs00_pos
    · exact div_pos hdetS_pos hs00_pos
  · have hH00 : ((H 0 0).re : ℂ) = H 0 0 := herm_diag_ofReal hH.isHermitian 0
    have hS00 : ((S 0 0).re : ℂ) = S 0 0 := herm_diag_ofReal hS.isHermitian 0
    have hdetS : ((det2 S).re : ℂ) = det2 S := herm2_det2_ofReal hS.isHermitian
    have h00s : star (H 0 0) = H 0 0 := herm_off_conj hH.isHermitian 0 0
    have h10s : star (H 1 0) = H 0 1 := herm_off_conj hH.isHermitian 1 0
    have h20s : star (H 2 0) = H 0 2 := herm_off_conj hH.isHermitian 2 0
    have hS00s : star (S 0 0) = S 0 0 := herm_off_conj hS.isHermitian 0 0
    have hS10s : star (S 1 0) = S 0 1 := herm_off_conj hS.isHermitian 1 0
    have hS_00 : S 0 0 = H 1 1 - (H 0 0)⁻¹ * (H 1 0 * H 0 1) := by
      simp [S, schur0, sub2, outer2, h10s]
    have hS_01 : S 0 1 = H 1 2 - (H 0 0)⁻¹ * (H 1 0 * H 0 2) := by
      simp [S, schur0, sub2, outer2, h20s]
    have hS_10 : S 1 0 = H 2 1 - (H 0 0)⁻¹ * (H 2 0 * H 0 1) := by
      simp [S, schur0, sub2, outer2, h10s]
    have hS_11 : S 1 1 = H 2 2 - (H 0 0)⁻¹ * (H 2 0 * H 0 2) := by
      simp [S, schur0, sub2, outer2, h20s]
    have hd0 : (d 0 : ℂ) = (H 0 0)⁻¹ := by simp [d, hH00]
    have hd1 : (d 1 : ℂ) = (S 0 0)⁻¹ := by simp [d, hS00]
    have hd2 : (d 2 : ℂ) = det2 S / S 0 0 := by simp [d, hS00, hdetS]
    ext i j
    rw [Fin.sum_univ_three]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outer3, hd0, hd1, hd2]
    fin_cases i <;> fin_cases j
    · change H 0 0 = (H 0 0)⁻¹ * (H 0 0 * star (H 0 0)) +
        (S 0 0)⁻¹ * (0 * star 0) + det2 S / S 0 0 * (0 * star 0)
      rw [h00s, star_zero]; field_simp [h00_ne]; ring
    · change H 0 1 = (H 0 0)⁻¹ * (H 0 0 * star (H 1 0)) +
        (S 0 0)⁻¹ * (0 * star (S 0 0)) + det2 S / S 0 0 * (0 * star 0)
      rw [h10s]; field_simp [h00_ne]; ring
    · change H 0 2 = (H 0 0)⁻¹ * (H 0 0 * star (H 2 0)) +
        (S 0 0)⁻¹ * (0 * star (S 1 0)) + det2 S / S 0 0 * (0 * star 1)
      rw [h20s]; field_simp [h00_ne]; ring
    · change H 1 0 = (H 0 0)⁻¹ * (H 1 0 * star (H 0 0)) +
        (S 0 0)⁻¹ * (S 0 0 * star 0) + det2 S / S 0 0 * (0 * star 0)
      rw [h00s, star_zero]; field_simp [h00_ne]; ring
    · change H 1 1 = (H 0 0)⁻¹ * (H 1 0 * star (H 1 0)) +
        (S 0 0)⁻¹ * (S 0 0 * star (S 0 0)) + det2 S / S 0 0 * (0 * star 0)
      rw [h10s, hS00s, hS_00]; field_simp [h00_ne, hs00_ne]; ring
    · change H 1 2 = (H 0 0)⁻¹ * (H 1 0 * star (H 2 0)) +
        (S 0 0)⁻¹ * (S 0 0 * star (S 1 0)) + det2 S / S 0 0 * (0 * star 1)
      rw [h20s, hS10s, hS_01]; field_simp [h00_ne, hs00_ne]; ring
    · change H 2 0 = (H 0 0)⁻¹ * (H 2 0 * star (H 0 0)) +
        (S 0 0)⁻¹ * (S 1 0 * star 0) + det2 S / S 0 0 * (1 * star 0)
      rw [h00s, star_zero]; field_simp [h00_ne]; ring
    · change H 2 1 = (H 0 0)⁻¹ * (H 2 0 * star (H 1 0)) +
        (S 0 0)⁻¹ * (S 1 0 * star (S 0 0)) + det2 S / S 0 0 * (1 * star 0)
      rw [h10s, hS00s, star_zero, hS_10]; field_simp [h00_ne, hs00_ne]; ring
    · change H 2 2 = (H 0 0)⁻¹ * (H 2 0 * star (H 2 0)) +
        (S 0 0)⁻¹ * (S 1 0 * star (S 1 0)) + det2 S / S 0 0 * (1 * star 1)
      rw [h20s, hS10s, star_one, mul_one, mul_one, det2]
      have hmid : (S 0 0)⁻¹ * (S 1 0 * S 0 1) +
          (S 0 0 * S 1 1 - S 0 1 * S 1 0) / S 0 0 = S 1 1 := by
        field_simp [hs00_ne]; ring
      rw [add_assoc, hmid, hS_11]
      field_simp [h00_ne]; ring

lemma m21_add_right (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    m21 X (Y₁ + Y₂) = m21 X Y₁ + m21 X Y₂ := by
  simp only [m21, Matrix.add_apply]; ring

lemma m21_smul_right (X Y : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) :
    m21 X (c • Y) = c * m21 X Y := by
  simp only [m21, Matrix.smul_apply, smul_eq_mul]; ring

lemma m21_sum3_outer3 (d0 d1 d2 : ℂ) (u0 u1 u2 w : Fin 3 → ℂ) :
    m21 (d0 • outer3 u0 + d1 • outer3 u1 + d2 • outer3 u2) (outer3 w) =
      (d0 * d1) * ((Matrix.of ![u0, u1, w]).det * star (Matrix.of ![u0, u1, w]).det) +
      (d0 * d2) * ((Matrix.of ![u0, u2, w]).det * star (Matrix.of ![u0, u2, w]).det) +
      (d1 * d2) * ((Matrix.of ![u1, u2, w]).det * star (Matrix.of ![u1, u2, w]).det) := by
  simp only [m21, outer3, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, star_sub, star_add, star_mul']
  ring

lemma m21_outer3_nonneg {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.PosDef) (w : Fin 3 → ℂ) :
    0 ≤ (m21 X (outer3 w)).re := by
  obtain ⟨d, u, hd, hX_eq⟩ := posDef3_ldl hX
  rw [hX_eq, Fin.sum_univ_three, m21_sum3_outer3]
  have hns : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [hns, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have h01 : 0 ≤ d 0 * d 1 * Complex.normSq (Matrix.of ![u 0, u 1, w]).det :=
    mul_nonneg (mul_nonneg (le_of_lt (hd 0)) (le_of_lt (hd 1))) (Complex.normSq_nonneg _)
  have h02 : 0 ≤ d 0 * d 2 * Complex.normSq (Matrix.of ![u 0, u 2, w]).det :=
    mul_nonneg (mul_nonneg (le_of_lt (hd 0)) (le_of_lt (hd 2))) (Complex.normSq_nonneg _)
  have h12 : 0 ≤ d 1 * d 2 * Complex.normSq (Matrix.of ![u 1, u 2, w]).det :=
    mul_nonneg (mul_nonneg (le_of_lt (hd 1)) (le_of_lt (hd 2))) (Complex.normSq_nonneg _)
  linarith

lemma m21_posDef_nonneg {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ (m21 A B).re := by
  obtain ⟨d, u, hd, hB_eq⟩ := posDef3_ldl hB
  rw [hB_eq, Fin.sum_univ_three, m21_add_right, m21_add_right,
      m21_smul_right, m21_smul_right, m21_smul_right]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h0 : 0 ≤ d 0 * (m21 A (outer3 (u 0))).re :=
    mul_nonneg (le_of_lt (hd 0)) (m21_outer3_nonneg hA (u 0))
  have h1 : 0 ≤ d 1 * (m21 A (outer3 (u 1))).re :=
    mul_nonneg (le_of_lt (hd 1)) (m21_outer3_nonneg hA (u 1))
  have h2 : 0 ≤ d 2 * (m21 A (outer3 (u 2))).re :=
    mul_nonneg (le_of_lt (hd 2)) (m21_outer3_nonneg hA (u 2))
  linarith

lemma m111_outer3 (u v w : Fin 3 → ℂ) :
    m111 (outer3 u) (outer3 v) (outer3 w) =
      (Complex.normSq (Matrix.of ![u, v, w]).det : ℂ) := by
  rw [← Complex.mul_conj, ← Complex.star_def]
  simp only [m111, outer3, Matrix.det_fin_three, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, star_sub, star_add, star_mul']
  ring

lemma m111_add_left (X₁ X₂ Y Z : Matrix (Fin 3) (Fin 3) ℂ) :
    m111 (X₁ + X₂) Y Z = m111 X₁ Y Z + m111 X₂ Y Z := by
  simp only [m111, Matrix.det_fin_three, Matrix.add_apply]; ring

lemma m111_smul_left (c : ℂ) (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) :
    m111 (c • X) Y Z = c * m111 X Y Z := by
  simp only [m111, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma m111_comm_12 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) : m111 X Y Z = m111 Y X Z := by
  simp only [m111, add_comm X Y, add_right_comm]
  ring

lemma m111_comm_23 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) : m111 X Y Z = m111 X Z Y := by
  have h1 : X + Y + Z = X + Z + Y := by abel
  have h2 : Y + Z = Z + Y := add_comm Y Z
  simp only [m111, h1, h2]
  ring

lemma m111_posDef_nonneg {A B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) : 0 ≤ (m111 A B C).re := by
  obtain ⟨da, ua, hda, hA_eq⟩ := posDef3_ldl hA
  obtain ⟨db, ub, hdb, hB_eq⟩ := posDef3_ldl hB
  obtain ⟨dc, uc, hdc, hC_eq⟩ := posDef3_ldl hC
  have hlin_sum : ∀ (f : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (Y Z : Matrix (Fin 3) (Fin 3) ℂ),
      m111 (∑ i : Fin 3, f i) Y Z = ∑ i : Fin 3, m111 (f i) Y Z := by
    intro f Y Z
    simp only [Fin.sum_univ_three, m111_add_left]
  rw [hA_eq, hlin_sum, re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [m111_smul_left, m111_comm_12, hB_eq, hlin_sum, Finset.mul_sum, re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [m111_smul_left, m111_comm_12, m111_comm_23, m111_comm_12, hC_eq, hlin_sum,
      Finset.mul_sum, Finset.mul_sum, re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [m111_smul_left, m111_outer3]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (le_of_lt (hda i))
    (mul_nonneg (le_of_lt (hdb j)) (mul_nonneg (le_of_lt (hdc k)) (Complex.normSq_nonneg _)))

end MatrixAlgebra

/-! ### Section 2: `3 × 3` POVM Definitions, Strict Perturbation, and Continuity Transfer -/

/-- A `3 × 3` complex 3-outcome POVM: three Hermitian PSD matrices summing to `I₃`. -/
def IsPOVM3 (A B C : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A + B + C = 1

/-- A strictly positive definite `3 × 3` complex 3-outcome POVM. -/
def IsStrictPOVM3 (A B C : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.PosDef ∧ B.PosDef ∧ C.PosDef ∧ A + B + C = 1

/-- Strict interior perturbation `M_t = (1 - t) M + (t / 3) I₃`. -/
def perturbMat (M : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 - t : ℝ) : ℂ) • M + ((t / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

lemma perturbMat_posDef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : (perturbMat M t).PosDef := by
  rw [posDef_iff_herm_quad_re]
  have h1t : (0 : ℝ) ≤ 1 - t := by linarith
  have ht3 : (0 : ℝ) < t / 3 := by linarith
  have hH : (perturbMat M t).IsHermitian := by
    ext i j
    have hij := herm_off_conj hM.isHermitian j i
    simp only [perturbMat, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hij]
    by_cases h : i = j <;> simp [h, Ne.symm]
  refine ⟨hH, fun x hx => ?_⟩
  have hq : star x ⬝ᵥ (perturbMat M t).mulVec x =
      ((1 - t : ℝ) : ℂ) * (star x ⬝ᵥ M.mulVec x) + ((t / 3 : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
    simp only [perturbMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hMnn : 0 ≤ (star x ⬝ᵥ M.mulVec x).re := posSemidef_quad_re_nonneg hM x
  have hxpos : 0 < (star x ⬝ᵥ x).re := by
    have hsum : (star x ⬝ᵥ x).re = ∑ i : Fin 3, Complex.normSq (x i) := by
      rw [dotProduct, re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm, Complex.mul_conj]
    rw [hsum]
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, x i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
  nlinarith

lemma perturbPOVM_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsStrictPOVM3 (perturbMat A t) (perturbMat B t) (perturbMat C t) := by
  rcases h with ⟨hA, hB, hC, hsum⟩
  refine ⟨perturbMat_posDef hA ht0 ht1, perturbMat_posDef hB ht0 ht1,
          perturbMat_posDef hC ht0 ht1, ?_⟩
  ext i j
  have hs := congrFun (congrFun hsum i) j
  simp only [perturbMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hs ⊢
  push_cast
  linear_combination (1 - (t : ℂ)) * hs

lemma perturbMat_zero (M : Matrix (Fin 3) (Fin 3) ℂ) : perturbMat M 0 = M := by
  ext i j; simp [perturbMat]

lemma nonneg_of_strict_tendsto {F : ℝ → ℝ} (hcont : Continuous F)
    (hpos : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ F t) : 0 ≤ F 0 := by
  have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hFtend : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 2))) Filter.atTop (nhds (F 0)) :=
    (hcont.tendsto 0).comp htend
  refine ge_of_tendsto hFtend (Filter.Eventually.of_forall fun n => ?_)
  apply hpos
  · positivity
  · rw [div_lt_one (by positivity)]; linarith


end POVM3

end
end

end Papers.marcus_de_oliveira_3eig_povm
