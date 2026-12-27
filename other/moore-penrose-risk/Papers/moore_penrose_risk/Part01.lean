module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples to Uniform Frobenius Risk Dominance for Transformed Moore–Penrose
Precision Estimators",
Hexagon 2612.01043v1 (29 November 2026), https://hexagonmath.org/2612.01043v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/moore-penrose-risk-lean/tree/727f8fcbe16e44420c6b38fd366ce337e7b43aed
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# Counterexamples to Uniform Frobenius Risk Dominance for Transformed Moore–Penrose Precision
Estimators (Part 1)

Part 1 of 4 of the Lean 4 formalization of Hexagon `2612.01043v1`.
-/

namespace Papers.moore_penrose_risk

@[expose] public section

namespace SolveAll.MoorePenroseUniformRiskDominance

open scoped BigOperators Matrix ENNReal NNReal
open Matrix Filter Topology

/-- Auxiliary definition `instTopologicalSpaceMatrix`. -/
scoped instance instTopologicalSpaceMatrix {p : ℕ} :
    TopologicalSpace (Matrix (Fin p) (Fin p) ℝ) :=
  Pi.topologicalSpace

scoped instance instContinuousAddMatrix {p : ℕ} :
    ContinuousAdd (Matrix (Fin p) (Fin p) ℝ) :=
  Pi.continuousAdd

scoped instance instContinuousSMulMatrix {p : ℕ} :
    ContinuousSMul ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  ⟨continuous_pi fun i => continuous_pi fun j =>
    continuous_fst.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))⟩

scoped instance instT2SpaceMatrix {p : ℕ} :
    T2Space (Matrix (Fin p) (Fin p) ℝ) :=
  Pi.t2Space

/-! ### Section 1: Frobenius Norm, Positive-Definite Square Root, Moore-Penrose Pseudoinverse, and
Sample Covariance -/

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i, ∑ j, (A i j)^2`. -/
def frobSq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, (A i j) ^ 2

lemma frobSq_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp]
lemma frobSq_zero {p : ℕ} : frobSq (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  simp [frobSq]

lemma frobSq_eq_trace_transpose_mul {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frobSq A = (Aᵀ * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

lemma frobSq_smul {p : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    frobSq (c • A) = c ^ 2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma frobSq_diagonal {p : ℕ} (d : Fin p → ℝ) :
    frobSq (Matrix.diagonal d) = ∑ i : Fin p, (d i) ^ 2 := by
  simp only [frobSq, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma frobSq_smul_one {p : ℕ} (s : ℝ) :
    frobSq (s • (1 : Matrix (Fin p) (Fin p) ℝ)) = (p : ℝ) * s ^ 2 := by
  have h : s • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ : Fin p => s) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, frobSq_diagonal]
  simp

lemma sum_diag_sq_le_frobSq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ∑ i : Fin p, (A i i) ^ 2 ≤ frobSq A := by
  unfold frobSq
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)

/-- Symmetric positive semidefinite real square matrix. -/
def IsPosSemidef {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Aᵀ = A ∧ ∀ x : Fin p → ℝ, 0 ≤ dotProduct x (A *ᵥ x)

/-- Symmetric positive definite real square matrix. -/
def IsPosDef {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Aᵀ = A ∧ ∀ x : Fin p → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x)

lemma IsPosDef.isPosSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsPosDef A) :
    IsPosSemidef A :=
  ⟨hA.1, fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hA.2 x hx).le⟩

lemma IsPosSemidef.add_isPosDef {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsPosSemidef A) (hB : IsPosDef B) : IsPosDef (A + B) := by
  refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1], fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.2 x) (hB.2 x hx)

lemma IsPosSemidef.add {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsPosSemidef A) (hB : IsPosSemidef B) : IsPosSemidef (A + B) := by
  refine ⟨by rw [Matrix.transpose_add, hA.1, hB.1], fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hA.2 x) (hB.2 x)

lemma IsPosSemidef.smul {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} {c : ℝ}
    (hA : IsPosSemidef A) (hc : 0 ≤ c) : IsPosSemidef (c • A) := by
  refine ⟨by rw [Matrix.transpose_smul, hA.1], fun x => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA.2 x)

lemma isPosSemidef_transpose_mul_self {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    IsPosSemidef (Aᵀ * A) := by
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma isPosSemidef_vecMulVec_self {p : ℕ} (u : Fin p → ℝ) :
    IsPosSemidef (Matrix.vecMulVec u u) := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hcalc : dotProduct x (Matrix.vecMulVec u u *ᵥ x) = (dotProduct u x) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      calc ∑ i : Fin p, x i * ∑ j : Fin p, u i * u j * x j
          = ∑ i : Fin p, (u i * x i) * ∑ j : Fin p, u j * x j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin p, u i * x i) * (∑ j : Fin p, u j * x j) := (Finset.sum_mul _ _ _).symm
    rw [hcalc]
    exact sq_nonneg _

lemma isPosSemidef_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin p) (Fin p) ℝ)
    (hf : ∀ i ∈ s, IsPosSemidef (f i)) : IsPosSemidef (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨by simp, fun x => by simp⟩
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPosSemidef_diagonal {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsPosSemidef (Matrix.diagonal d) := by
  refine ⟨Matrix.diagonal_transpose d, fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun i _ => ?_
  have : x i * (d i * x i) = d i * (x i) ^ 2 := by ring
  rw [this]
  exact mul_nonneg (hd i) (sq_nonneg _)

lemma isPosDef_diagonal {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 < d i) :
    IsPosDef (Matrix.diagonal d) := by
  refine ⟨Matrix.diagonal_transpose d, fun x hx => ?_⟩
  have hex : ∃ i : Fin p, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have : x i * (d i * x i) = d i * (x i) ^ 2 := by ring
    rw [this]; exact mul_nonneg (hd i).le (sq_nonneg _)
  · have : x i₀ * (d i₀ * x i₀) = d i₀ * (x i₀) ^ 2 := by ring
    rw [this]; exact mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)

lemma isPosDef_smul_one {p : ℕ} {s : ℝ} (hs : 0 < s) :
    IsPosDef (s • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  have hdiag : s • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ : Fin p => s) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag]
  exact isPosDef_diagonal fun _ => hs

lemma IsPosDef.isUnit_det {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsPosDef A) :
    IsUnit A.det := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := hA.2 v hne
    have hAv : A *ᵥ v = 0 := hv
    rw [hAv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hbij : Function.Bijective (Matrix.mulVecLin A) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
  let B : Matrix (Fin p) (Fin p) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hBA : B * A = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change Matrix.mulVecLin (B * A) v = Matrix.mulVecLin 1 v
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix',
      Matrix.mulVecLin_one, LinearMap.id_apply]
    exact e.symm_apply_apply v
  have hdet : B.det * A.det = 1 := by
    rw [← Matrix.det_mul, hBA, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)

lemma IsPosDef.isUnit {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsPosDef A) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit_det

/-- Standard Euclidean norm squared `‖v‖₂^2 = v ⬝ᵥ v` on `Fin p → ℝ`. -/
def vecSq {p : ℕ} (v : Fin p → ℝ) : ℝ := dotProduct v v

lemma vecSq_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecSq v := by
  unfold vecSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma vecSq_eq_zero_iff {p : ℕ} {v : Fin p → ℝ} : vecSq v = 0 ↔ v = 0 := by
  unfold vecSq dotProduct
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))]
  constructor
  · intro h; ext i
    exact mul_self_eq_zero.mp (h i (Finset.mem_univ i))
  · rintro rfl i _; simp

lemma vecSq_pos_of_ne_zero {p : ℕ} {v : Fin p → ℝ} (hv : v ≠ 0) : 0 < vecSq v :=
  lt_of_le_of_ne (vecSq_nonneg v) (Ne.symm (mt vecSq_eq_zero_iff.mp hv))

lemma dotProduct_sq_le_vecSq_mul {p : ℕ} (u v : Fin p → ℝ) :
    (dotProduct u v) ^ 2 ≤ vecSq u * vecSq v := by
  by_cases hv : vecSq v = 0
  · have hv0 : v = 0 := vecSq_eq_zero_iff.mp hv
    simp [hv0, vecSq]
  · have hv_pos : 0 < vecSq v := lt_of_le_of_ne (vecSq_nonneg v) (Ne.symm hv)
    set t : ℝ := dotProduct u v / vecSq v
    have hq : 0 ≤ vecSq (u - t • v) := vecSq_nonneg _
    have hexp : vecSq (u - t • v) = vecSq u - (dotProduct u v) ^ 2 / vecSq v := by
      have hvv : dotProduct v v = vecSq v := rfl
      have huu : dotProduct u u = vecSq u := rfl
      unfold vecSq
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v u, hvv, huu]
      dsimp only [t]
      field_simp [hv]
      ring
    rw [hexp, sub_nonneg, div_le_iff₀ hv_pos] at hq
    exact hq

/-- Auxiliary definition `vecNorm`. -/
noncomputable def vecNorm {p : ℕ} (v : Fin p → ℝ) : ℝ := Real.sqrt (vecSq v)

lemma vecNorm_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

lemma vecNorm_sq {p : ℕ} (v : Fin p → ℝ) : (vecNorm v) ^ 2 = vecSq v :=
  Real.sq_sqrt (vecSq_nonneg v)

lemma abs_dotProduct_le_vecNorm_mul {p : ℕ} (u v : Fin p → ℝ) :
    |dotProduct u v| ≤ vecNorm u * vecNorm v := by
  have h1 : |dotProduct u v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
    exact dotProduct_sq_le_vecSq_mul u v
  nlinarith [abs_nonneg (dotProduct u v), vecNorm_nonneg u, vecNorm_nonneg v,
    mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)]

lemma vecNorm_add_le {p : ℕ} (u v : Fin p → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecSq (u + v) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    have h1 : vecSq (u + v) = vecSq u + 2 * dotProduct u v + vecSq v := by
      unfold vecSq
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
      ring
    have h2 : dotProduct u v ≤ vecNorm u * vecNorm v :=
      le_trans (le_abs_self _) (abs_dotProduct_le_vecNorm_mul u v)
    rw [h1, add_sq, vecNorm_sq, vecNorm_sq]
    linarith
  have hnonneg : 0 ≤ vecNorm u + vecNorm v := add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  rw [vecNorm, ← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

lemma vecNorm_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    vecNorm (c • v) = |c| * vecNorm v := by
  unfold vecNorm vecSq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma abs_apply_le_vecNorm {p : ℕ} (v : Fin p → ℝ) (i : Fin p) :
    |v i| ≤ vecNorm v := by
  have h1 : (v i) ^ 2 ≤ vecSq v := by
    unfold vecSq dotProduct
    have := Finset.single_le_sum (f := fun j : Fin p => v j * v j)
      (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    simpa [sq] using this
  rw [← Real.sqrt_sq_eq_abs, vecNorm]
  exact Real.sqrt_le_sqrt h1

lemma vecNorm_single {p : ℕ} (j : Fin p) : vecNorm (Pi.single j (1 : ℝ)) = 1 := by
  unfold vecNorm vecSq dotProduct
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

lemma abs_matrix_entry_le_opNorm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) {r : ℝ}
    (hA : ∀ v, vecNorm (A *ᵥ v) ≤ r * vecNorm v) (i j : Fin p) :
    |A i j| ≤ r := by
  have hcol : (A *ᵥ Pi.single j (1 : ℝ)) i = A i j := by
    simp
  calc |A i j| = |(A *ᵥ Pi.single j (1 : ℝ)) i| := by rw [hcol]
    _ ≤ vecNorm (A *ᵥ Pi.single j (1 : ℝ)) := abs_apply_le_vecNorm _ i
    _ ≤ r * vecNorm (Pi.single j (1 : ℝ)) := hA _
    _ = r := by rw [vecNorm_single, mul_one]

/-- PSD Cauchy-Schwarz inequality: `(u ⬝ᵥ A *ᵥ w)^2 ≤ (u ⬝ᵥ A *ᵥ u) * (w ⬝ᵥ A *ᵥ w)`. -/
lemma posSemidef_cauchy_schwarz {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsPosSemidef A) (u w : Fin p → ℝ) :
    (dotProduct u (A *ᵥ w)) ^ 2 ≤ dotProduct u (A *ᵥ u) * dotProduct w (A *ᵥ w) := by
  have hsym : ∀ x y : Fin p → ℝ, dotProduct x (A *ᵥ y) = dotProduct y (A *ᵥ x) := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.1, dotProduct_comm]
  by_cases hw : dotProduct w (A *ᵥ w) = 0
  · have hzero : dotProduct u (A *ᵥ w) = 0 := by
      by_contra hne
      set t : ℝ := -(dotProduct u (A *ᵥ u) + 1) / (2 * dotProduct u (A *ᵥ w))
      have hq := hA.2 (u + t • w)
      have hexp : dotProduct (u + t • w) (A *ᵥ (u + t • w)) =
          dotProduct u (A *ᵥ u) + 2 * t * dotProduct u (A *ᵥ w) + t ^ 2 * dotProduct w (A *ᵥ w) :=
            by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym w u]
        ring
      rw [hexp, hw, mul_zero, add_zero] at hq
      have hcalc : 2 * t * dotProduct u (A *ᵥ w) = -(dotProduct u (A *ᵥ u) + 1) := by
        dsimp only [t]
        field_simp [hne]
      linarith
    simp [hw, hzero]
  · have hw_pos : 0 < dotProduct w (A *ᵥ w) := lt_of_le_of_ne (hA.2 w) (Ne.symm hw)
    set t : ℝ := dotProduct u (A *ᵥ w) / dotProduct w (A *ᵥ w)
    have hq := hA.2 (u - t • w)
    have hexp : dotProduct (u - t • w) (A *ᵥ (u - t • w)) =
        dotProduct u (A *ᵥ u) - (dotProduct u (A *ᵥ w)) ^ 2 / dotProduct w (A *ᵥ w) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym w u]
      dsimp only [t]
      field_simp [hw]
      ring
    rw [hexp, sub_nonneg, div_le_iff₀ hw_pos] at hq
    exact hq

/-- If `0 ⪯ A ⪯ r I` with `r ≥ 0`, then `‖A v‖₂ ≤ r ‖v‖₂` for all `v`. -/
lemma opNorm_le_of_posSemidef_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} {r : ℝ}
    (hr : 0 ≤
      r) (hA : IsPosSemidef A) (hAr : IsPosSemidef (r • (1 : Matrix (Fin p) (Fin p) ℝ) - A)) :
    ∀ v : Fin p → ℝ, vecNorm (A *ᵥ v) ≤ r * vecNorm v := by
  intro v
  have hle : ∀ x : Fin p → ℝ, dotProduct x (A *ᵥ x) ≤ r * vecSq x := fun x => by
    have h := hAr.2 x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
    exact h
  have hcs := posSemidef_cauchy_schwarz hA (A *ᵥ v) v
  have h1 : dotProduct (A *ᵥ v) (A *ᵥ (A *ᵥ v)) ≤ r * vecSq (A *ᵥ v) := hle (A *ᵥ v)
  have h2 : dotProduct v (A *ᵥ v) ≤ r * vecSq v := hle v
  have h3 : 0 ≤ dotProduct v (A *ᵥ v) := hA.2 v
  have h4 : (vecSq (A *ᵥ v)) ^ 2 ≤ (r * vecSq (A *ᵥ v)) * (r * vecSq v) := by
    calc (vecSq (A *ᵥ v)) ^ 2
        = (dotProduct (A *ᵥ v) (A *ᵥ v)) ^ 2 := rfl
      _ ≤ dotProduct (A *ᵥ v) (A *ᵥ (A *ᵥ v)) * dotProduct v (A *ᵥ v) := hcs
      _ ≤ (r * vecSq (A *ᵥ v)) * (r * vecSq v) :=
          mul_le_mul h1 h2 h3 (mul_nonneg hr (vecSq_nonneg _))
  have hsq : vecSq (A *ᵥ v) ≤ (r * vecNorm v) ^ 2 := by
    rw [mul_pow, vecNorm_sq]
    by_cases h0 : vecSq (A *ᵥ v) = 0
    · rw [h0]; exact mul_nonneg (sq_nonneg r) (vecSq_nonneg v)
    · have hpos : 0 < vecSq (A *ᵥ v) := lt_of_le_of_ne (vecSq_nonneg _) (Ne.symm h0)
      nlinarith
  have hnonneg : 0 ≤ r * vecNorm v := mul_nonneg hr (vecNorm_nonneg v)
  rw [vecNorm, ← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

/-- Global uniqueness of the positive-definite matrix square root (purely algebraic trace proof:
`tr((B₁ - B₂) (B₂ (B₁ - B₂) + (B₁ - B₂) B₁)) = 0`). -/
theorem posDef_sqrt_unique_aux {p : ℕ} {Sig B₁ B₂ : Matrix (Fin p) (Fin p) ℝ}
    (hB₁ : IsPosDef B₁) (hB₂ : IsPosDef B₂) (h1 : B₁ * B₁ = Sig) (h2 : B₂ * B₂ = Sig) :
    B₁ = B₂ := by
  set X : Matrix (Fin p) (Fin p) ℝ := B₁ - B₂
  have hX_symm : Xᵀ = X := by
    simp [X, Matrix.transpose_sub, hB₁.1, hB₂.1]
  have hsylv : B₂ * X + X * B₁ = 0 := by
    dsimp only [X]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    abel
  have htr0 : (X * (B₂ * X) + X * (X * B₁)).trace = 0 := by
    rw [← Matrix.mul_add, hsylv, Matrix.mul_zero, Matrix.trace_zero]
  have htr1 : (X * (X * B₁)).trace = (Xᵀ * B₁ * X).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (X * X) B₁, ← Matrix.mul_assoc, hX_symm,
      Matrix.trace_mul_comm (B₁ * X) X, Matrix.mul_assoc]
  have htr2 : (X * (B₂ * X)).trace = (Xᵀ * B₂ * X).trace := by
    rw [hX_symm, Matrix.mul_assoc]
  rw [Matrix.trace_add, htr1, htr2] at htr0
  have hcol_trace : ∀ (B : Matrix (Fin p) (Fin p) ℝ),
      (Xᵀ * B * X).trace = ∑ j : Fin p,
        dotProduct (X *ᵥ Pi.single j (1 : ℝ)) (B *ᵥ (X *ᵥ Pi.single j (1 : ℝ))) := by
    intro B
    have hcol : ∀ (j : Fin p), X *ᵥ Pi.single j (1 : ℝ) = fun k => X k j := fun j =>
      funext fun k => by simp
    simp_rw [hcol]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hcol_trace B₂, hcol_trace B₁] at htr0
  have hnonneg1 : 0 ≤ ∑ j : Fin p,
    dotProduct (X *ᵥ Pi.single j (1 : ℝ)) (B₁ *ᵥ (X *ᵥ Pi.single j (1 : ℝ))) :=
    Finset.sum_nonneg fun j _ => hB₁.isPosSemidef.2 _
  have hnonneg2 : 0 ≤ ∑ j : Fin p,
    dotProduct (X *ᵥ Pi.single j (1 : ℝ)) (B₂ *ᵥ (X *ᵥ Pi.single j (1 : ℝ))) :=
    Finset.sum_nonneg fun j _ => hB₂.isPosSemidef.2 _
  have hsum1 : ∑ j : Fin p,
    dotProduct (X *ᵥ Pi.single j (1 : ℝ)) (B₁ *ᵥ (X *ᵥ Pi.single j (1 : ℝ))) = 0 := by
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hB₁.isPosSemidef.2 _)] at hsum1
  have hX0 : X = 0 := by
    ext i j
    have hj : X *ᵥ Pi.single j (1 : ℝ) = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct (X *ᵥ Pi.single j (1 : ℝ)) (B₁ *ᵥ (X *ᵥ Pi.single j (1 : ℝ))) :=
        hB₁.2 _ hne
      linarith [hsum1 j (Finset.mem_univ j)]
    have := congrFun hj i
    simpa [Matrix.mulVec_single_one] using this
  exact sub_eq_zero.mp hX0

/-- Continuity of matrix multiplication, transpose, determinant, and adjugate on `Matrix (Fin p)
(Fin p) ℝ`. -/
lemma continuous_matrix_mul {p : ℕ} :
    Continuous (fun P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ => P.1 * P.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum _ fun k _ => ?_
  exact (((continuous_apply_apply i k).comp continuous_fst).mul
    ((continuous_apply_apply k j).comp continuous_snd))

lemma continuous_matrix_transpose {p : ℕ} :
    Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => Aᵀ) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)

lemma continuous_matrix_det {p : ℕ} :
    Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A.det) := by
  simp only [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => ?_
  refine Continuous.smul continuous_const (continuous_finsetProd _ fun i _ => ?_)
  exact (continuous_apply i).comp (continuous_apply (σ i))

lemma continuous_matrix_adjugate {p : ℕ} :
    Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A.adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => ?_
  refine Continuous.smul continuous_const (continuous_finsetProd _ fun k _ => ?_)
  by_cases hkj : σ k = j
  · simpa [Matrix.updateRow_apply, hkj] using continuous_const
  · simp only [Matrix.updateRow_apply, hkj, ↓reduceIte]
    exact (continuous_apply k).comp (continuous_apply (σ k))

/-- Existence of a symmetric positive-definite matrix square root via contractive iteration
`Y₀ = 0`, `Y_{k+1} = (1/2) • (E + Y_k^2)` for `E = I - t⁻¹ Sig`. -/
lemma exists_posDef_sqrt {p : ℕ} {Sig : Matrix (Fin p) (Fin p) ℝ} (hSig : IsPosDef Sig) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ, IsPosDef B ∧ B * B = Sig := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨0, ?_, by ext i; exact Fin.elim0 i⟩
    refine ⟨by ext i; exact Fin.elim0 i, fun x hx => ?_⟩
    exact (hx (by ext i; exact Fin.elim0 i)).elim
  have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
  -- Step 1: Upper bound `vᵀ Sig v ≤ t ‖v‖₂^2` with `t = 1 + frobSq Sig > 0`.
  set t : ℝ := 1 + frobSq Sig
  have ht_pos : 0 < t := by linarith [frobSq_nonneg Sig]
  have hupper : ∀ v : Fin p → ℝ, dotProduct v (Sig *ᵥ v) ≤ t * vecSq v := by
    intro v
    have hcs1 : (dotProduct v (Sig *ᵥ v)) ^ 2 ≤ vecSq v * vecSq (Sig *ᵥ v) :=
      dotProduct_sq_le_vecSq_mul v (Sig *ᵥ v)
    have hrow : vecSq (Sig *ᵥ v) ≤ frobSq Sig * vecSq v := by
      unfold vecSq dotProduct frobSq
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ i : Fin p, (∑ j : Fin p, Sig i j * v j) * (∑ j : Fin p, Sig i j * v j)
          = ∑ i : Fin p, (dotProduct (Sig i) v) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by simp [dotProduct, sq]
        _ ≤ ∑ i : Fin p, vecSq (Sig i) * vecSq v :=
              Finset.sum_le_sum fun i _ => dotProduct_sq_le_vecSq_mul (Sig i) v
        _ = (∑ i : Fin p, ∑ j : Fin p, (Sig i j) ^ 2) * vecSq v := by
              rw [← Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => by simp [vecSq, dotProduct, sq]
    have hsq : (dotProduct v (Sig *ᵥ v)) ^ 2 ≤ frobSq Sig * (vecSq v) ^ 2 := by
      calc (dotProduct v (Sig *ᵥ v)) ^ 2
          ≤ vecSq v * vecSq (Sig *ᵥ v) := hcs1
        _ ≤ vecSq v * (frobSq Sig * vecSq v) := mul_le_mul_of_nonneg_left hrow (vecSq_nonneg v)
        _ = frobSq Sig * (vecSq v) ^ 2 := by ring
    have hnonneg_frob : 0 ≤ frobSq Sig := frobSq_nonneg Sig
    have hnonneg_v : 0 ≤ vecSq v := vecSq_nonneg v
    have hle_t : frobSq Sig ≤ t ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t * vecSq v - dotProduct v (Sig *ᵥ v)),
      mul_nonneg ht_pos.le hnonneg_v]
  -- Step 2: Uniform positive lower bound `η ‖v‖₂^2 ≤ vᵀ Sig v` via compactness of the Euclidean
  -- unit sphere.
  let S : Set (Fin p → ℝ) := {v | vecSq v = 1}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (vecSq (p := p)) := by
      unfold vecSq dotProduct
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    exact isClosed_eq hcont continuous_const
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin p => Set.Icc (-1 : ℝ) 1) := by
    intro v hv i _
    have h1 : |v i| ≤ 1 := by
      calc |v i| ≤ vecNorm v := abs_apply_le_vecNorm v i
        _ = Real.sqrt 1 := by rw [vecNorm, hv]
        _ = 1 := Real.sqrt_one
    exact abs_le.mp h1
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hp⟩ (1 : ℝ), ?_⟩
    change vecSq (Pi.single ⟨0, Nat.pos_of_ne_zero hp⟩ (1 : ℝ)) = 1
    rw [← vecNorm_sq, vecNorm_single, one_pow]
  have hquad_cont : Continuous (fun v : Fin p → ℝ => dotProduct v (Sig *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j))
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hquad_cont.continuousOn
  set η : ℝ := dotProduct v₀ (Sig *ᵥ v₀)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; have : vecSq v₀ = 1 := hv₀S; rw [h0] at this; simp [vecSq] at this
  have hη_pos : 0 < η := hSig.2 v₀ hv₀_ne
  have hlower : ∀ v : Fin p → ℝ, η * vecSq v ≤ dotProduct v (Sig *ᵥ v) := by
    intro v
    by_cases hv : v = 0
    · simp [hv, vecSq]
    · set c : ℝ := (vecNorm v)⁻¹
      have hvn : 0 < vecNorm v := Real.sqrt_pos.mpr (vecSq_pos_of_ne_zero hv)
      have hcv : c • v ∈ S := by
        change vecSq (c • v) = 1
        rw [← vecNorm_sq, vecNorm_smul, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne',
          one_pow]
      have hmin : η ≤ dotProduct (c • v) (Sig *ᵥ (c • v)) := hv₀_min hcv
      have hscale : dotProduct (c • v) (Sig *ᵥ (c • v)) = c ^ 2 * dotProduct v (Sig *ᵥ v) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale] at hmin
      have hc2 : c ^ 2 = (vecSq v)⁻¹ := by
        dsimp only [c]; rw [inv_pow, vecNorm_sq]
      rw [hc2] at hmin
      have hvp : 0 < vecSq v := vecSq_pos_of_ne_zero hv
      calc η * vecSq v
          ≤ (vecSq v)⁻¹ * dotProduct v (Sig *ᵥ v) * vecSq v :=
            mul_le_mul_of_nonneg_right hmin hvp.le
        _ = dotProduct v (Sig *ᵥ v) := by field_simp [hvp.ne']
  have hη_le_t : η ≤ t := by
    have := hupper v₀
    have h1 : vecSq v₀ = 1 := hv₀S
    rw [h1, mul_one] at this
    exact this
  -- Step 3: Set `E = 1 - t⁻¹ • Sig`, verify `0 ⪯ E ⪯ r • 1` with `r = 1 - η / t ∈ [0, 1)`.
  set E : Matrix (Fin p) (Fin p) ℝ := 1 - t⁻¹ • Sig
  set r : ℝ := 1 - η / t
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    have : η / t ≤ 1 := (div_le_one ht_pos).mpr hη_le_t
    linarith
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    have : 0 < η / t := div_pos hη_pos ht_pos
    linarith
  have hE_symm : Eᵀ = E := by
    simp [E, Matrix.transpose_sub, Matrix.transpose_smul, hSig.1]
  have hE_psd : IsPosSemidef E := by
    refine ⟨hE_symm, fun v => ?_⟩
    simp only [E, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hv := hupper v
    calc t⁻¹ * dotProduct v (Sig *ᵥ v)
        ≤ t⁻¹ * (t * vecSq v) := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ht_pos.le)
      _ = vecSq v := by field_simp [ht_pos.ne']
  have hEr_psd : IsPosSemidef (r • (1 : Matrix (Fin p) (Fin p) ℝ) - E) := by
    refine ⟨by simp [Matrix.transpose_sub, Matrix.transpose_smul, hE_symm], fun v => ?_⟩
    simp only [E, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hl := hlower v
    have hcalc : r * vecSq v - (vecSq v - t⁻¹ * dotProduct v (Sig *ᵥ v)) =
        t⁻¹ * (dotProduct v (Sig *ᵥ v) - η * vecSq v) := by
      dsimp only [r]
      field_simp [ht_pos.ne']
      ring
    change 0 ≤ r * vecSq v - (vecSq v - t⁻¹ * dotProduct v (Sig *ᵥ v))
    rw [hcalc]
    exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr hl)
  have hE_op : ∀ v : Fin p → ℝ, vecNorm (E *ᵥ v) ≤ r * vecNorm v :=
    opNorm_le_of_posSemidef_le hr_nonneg hE_psd hEr_psd
  -- Step 4: Contractive iteration `Y 0 = 0`, `Y (k + 1) = (1/2) • (E + Y k * Y k)`.
  let Y : ℕ → Matrix (Fin p) (Fin p) ℝ :=
    Nat.rec 0 (fun _ Yk => ((2 : ℝ)⁻¹) • (E + Yk * Yk))
  set ρ : ℝ := 1 - Real.sqrt (1 - r)
  have h1mr_pos : 0 < 1 - r := by linarith
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp only [ρ]
    have hsq : Real.sqrt (1 - r) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_one] at hsq
    linarith
  have hρ_lt_one : ρ < 1 := by
    dsimp only [ρ]
    linarith [Real.sqrt_pos.mpr h1mr_pos]
  have hρ_eq : (2 : ℝ)⁻¹ * (r + ρ ^ 2) = ρ := by
    have hsq : (Real.sqrt (1 - r)) ^ 2 = 1 - r := Real.sq_sqrt h1mr_pos.le
    dsimp only [ρ]
    nlinarith
  have hY_symm : ∀ k, (Y k)ᵀ = Y k := by
    intro k
    induction k with
    | zero => simp [Y]
    | succ k ih =>
      change (((2 : ℝ)⁻¹) • (E + Y k * Y k))ᵀ = ((2 : ℝ)⁻¹) • (E + Y k * Y k)
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, hE_symm, ih]
  have hY_op : ∀ k v, vecNorm (Y k *ᵥ v) ≤ ρ * vecNorm v := by
    intro k
    induction k with
    | zero =>
      intro v
      simpa [Y, vecNorm, vecSq] using mul_nonneg hρ_nonneg (vecNorm_nonneg v)
    | succ k ih =>
      intro v
      change vecNorm ((((2 : ℝ)⁻¹) • (E + Y k * Y k)) *ᵥ v) ≤ ρ * vecNorm v
      rw [Matrix.smul_mulVec, vecNorm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      calc (2 : ℝ)⁻¹ * vecNorm (E *ᵥ v + Y k *ᵥ (Y k *ᵥ v))
          ≤ (2 : ℝ)⁻¹ * (vecNorm (E *ᵥ v) + vecNorm (Y k *ᵥ (Y k *ᵥ v))) :=
            mul_le_mul_of_nonneg_left (vecNorm_add_le _ _) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ * (r * vecNorm v + ρ * (ρ * vecNorm v)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (hE_op v) ?_) (by positivity)
            exact le_trans (ih (Y k *ᵥ v)) (mul_le_mul_of_nonneg_left (ih v) hρ_nonneg)
        _ = (2 : ℝ)⁻¹ * (r + ρ ^ 2) * vecNorm v := by ring
        _ = ρ * vecNorm v := by rw [hρ_eq]
  have hY_diff_op : ∀ k v, vecNorm ((Y (k + 1) - Y k) *ᵥ v) ≤ (r / 2) * ρ ^ k * vecNorm v := by
    intro k
    induction k with
    | zero =>
      intro v
      have h0 : Y (0 + 1) - Y 0 = ((2 : ℝ)⁻¹) • E := by simp [Y]
      rw [h0, Matrix.smul_mulVec, vecNorm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
      have := hE_op v
      simp only [pow_zero, mul_one]
      linarith
    | succ k ih =>
      intro v
      have hstep : Y (k + 2) - Y (k + 1) =
          ((2 : ℝ)⁻¹) • (Y (k + 1) * (Y (k + 1) - Y k) + (Y (k + 1) - Y k) * Y k) := by
        change ((2 : ℝ)⁻¹) • (E + Y (k + 1) * Y (k + 1)) - ((2 : ℝ)⁻¹) • (E + Y k * Y k) = _
        rw [← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        abel
      rw [hstep, Matrix.smul_mulVec, vecNorm_smul, abs_of_nonneg (by
        positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : vecNorm (Y (k + 1) *ᵥ ((Y (k + 1) - Y k) *ᵥ v)) ≤
          ρ * ((r / 2) * ρ ^ k * vecNorm v) :=
        le_trans (hY_op (k + 1) _) (mul_le_mul_of_nonneg_left (ih v) hρ_nonneg)
      have h2 : vecNorm ((Y (k + 1) - Y k) *ᵥ (Y k *ᵥ v)) ≤
          (r / 2) * ρ ^ k * (ρ * vecNorm v) :=
        le_trans (ih (Y k *ᵥ v))
          (mul_le_mul_of_nonneg_left (hY_op k v) (by positivity))
      calc (2 : ℝ)⁻¹ * vecNorm (Y (k + 1) *ᵥ ((Y (k + 1) - Y k) *ᵥ v) +
              (Y (k + 1) - Y k) *ᵥ (Y k *ᵥ v))
          ≤ (2 : ℝ)⁻¹ * (vecNorm (Y (k + 1) *ᵥ ((Y (k + 1) - Y k) *ᵥ v)) +
              vecNorm ((Y (k + 1) - Y k) *ᵥ (Y k *ᵥ v))) :=
            mul_le_mul_of_nonneg_left (vecNorm_add_le _ _) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ * (ρ * ((r / 2) * ρ ^ k * vecNorm v) +
              (r / 2) * ρ ^ k * (ρ * vecNorm v)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
        _ = (r / 2) * ρ ^ (k + 1) * vecNorm v := by rw [pow_succ]; ring
  -- Step 5: Entrywise Cauchy convergence of `Y k` to a matrix `Yinf`.
  have hY_cauchy : ∀ i j : Fin p, CauchySeq (fun k => Y k i j) := by
    intro i j
    refine cauchySeq_of_le_geometric ρ (r / 2) hρ_lt_one fun k => ?_
    rw [Real.dist_eq, abs_sub_comm]
    simpa [Matrix.sub_apply] using abs_matrix_entry_le_opNorm (Y (k + 1) - Y k) (hY_diff_op k) i j
  have hY_conv : ∀ i j : Fin p, ∃ y : ℝ, Tendsto (fun k => Y k i j) atTop (nhds y) :=
    fun i j => cauchySeq_tendsto_of_complete (hY_cauchy i j)
  choose Ylim hYlim_entry using hY_conv
  let Yinf : Matrix (Fin p) (Fin p) ℝ := Matrix.of Ylim
  have hYlim : Tendsto Y atTop (nhds Yinf) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hYlim_entry i j
  -- Step 6: Pass symmetry, operator norm bound, and fixed-point equation to the limit.
  have hYinf_symm : Yinfᵀ = Yinf := by
    have h1 : Tendsto (fun k => (Y k)ᵀ) atTop (nhds Yinfᵀ) :=
      continuous_matrix_transpose.continuousAt.tendsto.comp hYlim
    have h2 : Tendsto (fun k => (Y k)ᵀ) atTop (nhds Yinf) := by
      simpa only [hY_symm] using hYlim
    exact tendsto_nhds_unique h1 h2
  have hYinf_eq : Yinf = ((2 : ℝ)⁻¹) • (E + Yinf * Yinf) := by
    have h1 : Tendsto (fun k => Y (k + 1)) atTop (nhds Yinf) :=
      hYlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => ((2 : ℝ)⁻¹) • (E + Y k * Y k)) atTop
        (nhds (((2 : ℝ)⁻¹) • (E + Yinf * Yinf))) := by
      have hmul : Tendsto (fun k => Y k * Y k) atTop (nhds (Yinf * Yinf)) :=
        continuous_matrix_mul.continuousAt.tendsto.comp (hYlim.prodMk_nhds hYlim)
      exact (continuous_const_smul (2 : ℝ)⁻¹).continuousAt.tendsto.comp
        ((continuous_const.add continuous_id).continuousAt.tendsto.comp hmul)
    exact tendsto_nhds_unique h1 h2
  have hYinf_op : ∀ v : Fin p → ℝ, vecNorm (Yinf *ᵥ v) ≤ ρ * vecNorm v := by
    intro v
    have hmulv : Tendsto (fun k => Y k *ᵥ v) atTop (nhds (Yinf *ᵥ v)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun j _ => (hYlim_entry i j).mul_const (v j)
    have hnorm : Tendsto (fun k => vecNorm (Y k *ᵥ v)) atTop (nhds (vecNorm (Yinf *ᵥ v))) := by
      unfold vecNorm vecSq dotProduct
      refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
      exact tendsto_finsetSum _ fun i _ =>
        ((tendsto_pi_nhds.mp hmulv i).mul (tendsto_pi_nhds.mp hmulv i))
    exact le_of_tendsto hnorm (Eventually.of_forall fun k => hY_op k v)
  -- Step 7: `B = √t • (1 - Yinf)` is symmetric positive definite and satisfies `B * B = Sig`.
  set B : Matrix (Fin p) (Fin p) ℝ := Real.sqrt t • (1 - Yinf)
  have hB_symm : Bᵀ = B := by
    simp [B, Matrix.transpose_smul, Matrix.transpose_sub, hYinf_symm]
  have hB_pd : IsPosDef B := by
    refine ⟨hB_symm, fun v hv => ?_⟩
    simp only [B, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_sub, smul_eq_mul]
    have h1 : dotProduct v (Yinf *ᵥ v) ≤ ρ * vecSq v := by
      calc dotProduct v (Yinf *ᵥ v)
          ≤ |dotProduct v (Yinf *ᵥ v)| := le_abs_self _
        _ ≤ vecNorm v * vecNorm (Yinf *ᵥ v) := abs_dotProduct_le_vecNorm_mul v (Yinf *ᵥ v)
        _ ≤ vecNorm v * (ρ * vecNorm v) := mul_le_mul_of_nonneg_left (hYinf_op v) (vecNorm_nonneg v)
        _ = ρ * (vecNorm v) ^ 2 := by ring
        _ = ρ * vecSq v := by rw [vecNorm_sq]
    have hvp : 0 < vecSq v := vecSq_pos_of_ne_zero hv
    have hpos : 0 < vecSq v - dotProduct v (Yinf *ᵥ v) := by nlinarith
    exact mul_pos (Real.sqrt_pos.mpr ht_pos) hpos
  have hBB : B * B = Sig := by
    have hS2 : (1 - Yinf) * (1 - Yinf) = 1 - E := by
      have h2Y : (2 : ℝ) • Yinf = E + Yinf * Yinf := by
        have := congrArg (fun M => (2 : ℝ) • M) hYinf_eq
        simpa [smul_smul] using this
      calc (1 - Yinf) * (1 - Yinf)
          = 1 - Yinf - Yinf + Yinf * Yinf := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
              abel
        _ = 1 - (2 : ℝ) • Yinf + Yinf * Yinf := by
              have htwo : (2 : ℝ) • Yinf = Yinf + Yinf := two_smul ℝ Yinf
              rw [htwo]; abel
        _ = 1 - (E + Yinf * Yinf) + Yinf * Yinf := by rw [h2Y]
        _ = 1 - E := by abel
    calc B * B
        = (Real.sqrt t * Real.sqrt t) • ((1 - Yinf) * (1 - Yinf)) := by
            dsimp only [B]; rw [smul_mul_smul_comm]
      _ = t • (1 - E) := by rw [Real.mul_self_sqrt ht_pos.le, hS2]
      _ = t • (t⁻¹ • Sig) := by simp [E]
      _ = Sig := by rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  exact ⟨B, hB_pd, hBB⟩

/-- Exact existence and uniqueness of the positive-definite matrix square root. -/
theorem existsUnique_posDef_sqrt {p : ℕ} {Sig : Matrix (Fin p) (Fin p) ℝ} (hSig : IsPosDef Sig) :
    ∃! B : Matrix (Fin p) (Fin p) ℝ, IsPosDef B ∧ B * B = Sig := by
  obtain ⟨B, hB, hBB⟩ := exists_posDef_sqrt hSig
  exact ⟨B, ⟨hB, hBB⟩, fun B' ⟨hB', hB'B'⟩ => posDef_sqrt_unique_aux hB' hB hB'B' hBB⟩

/-- Choice-independent symmetric positive-definite matrix square root `Sig^{1/2}`. -/
noncomputable def posDefSqrt {p : ℕ} (Sig : Matrix (Fin p) (Fin p) ℝ) (hSig : IsPosDef Sig) :
    Matrix (Fin p) (Fin p) ℝ :=
  (existsUnique_posDef_sqrt hSig).choose

lemma posDefSqrt_posDef {p : ℕ} {Sig : Matrix (Fin p) (Fin p) ℝ} (hSig : IsPosDef Sig) :
    IsPosDef (posDefSqrt Sig hSig) :=
  (existsUnique_posDef_sqrt hSig).choose_spec.1.1

lemma posDefSqrt_mul_self {p : ℕ} {Sig : Matrix (Fin p) (Fin p) ℝ} (hSig : IsPosDef Sig) :
    posDefSqrt Sig hSig * posDefSqrt Sig hSig = Sig :=
  (existsUnique_posDef_sqrt hSig).choose_spec.1.2

theorem posDefSqrt_unique {p : ℕ} {Sig B : Matrix (Fin p) (Fin p) ℝ}
    (hSig : IsPosDef Sig) (hB : IsPosDef B) (hBB : B * B = Sig) :
    B = posDefSqrt Sig hSig :=
  (existsUnique_posDef_sqrt hSig).choose_spec.2 B ⟨hB, hBB⟩

lemma posDefSqrt_diagonal {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (hD : IsPosDef (Matrix.diagonal d)) :
    posDefSqrt (Matrix.diagonal d) hD = Matrix.diagonal (fun i => Real.sqrt (d i)) := by
  symm
  refine posDefSqrt_unique hD (isPosDef_diagonal fun i => Real.sqrt_pos.mpr (hd i)) ?_
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact Real.mul_self_sqrt (hd i).le

lemma posDefSqrt_smul_one {p : ℕ} {s : ℝ} (hs : 0 < s)
    (hS : IsPosDef (s • (1 : Matrix (Fin p) (Fin p) ℝ))) :
    posDefSqrt (s • (1 : Matrix (Fin p) (Fin p) ℝ)) hS =
      Real.sqrt s • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  symm
  refine posDefSqrt_unique hS (isPosDef_smul_one (Real.sqrt_pos.mpr hs)) ?_
  rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hs.le]

/-! #### Exact Moore-Penrose Pseudoinverse: Existence, Uniqueness, Involution, and Tikhonov Limit -/

/-- The four defining Penrose axioms for the Moore-Penrose pseudoinverse of a real square matrix. -/
def IsMoorePenrose {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B)ᵀ = A * B ∧ (B * A)ᵀ = B * A

/-- Global uniqueness of the Moore-Penrose pseudoinverse. -/
theorem isMoorePenrose_unique {p : ℕ} {A B₁ B₂ : Matrix (Fin p) (Fin p) ℝ}
    (h₁ : IsMoorePenrose A B₁) (h₂ : IsMoorePenrose A B₂) : B₁ = B₂ := by
  rcases h₁ with ⟨h1a, h1b, h1c, h1d⟩
  rcases h₂ with ⟨h2a, h2b, h2c, h2d⟩
  have hleft : B₁ = B₁ * A * B₂ := by
    calc B₁ = B₁ * A * B₁ := h1b.symm
      _ = B₁ * (A * B₁) := by rw [Matrix.mul_assoc]
      _ = B₁ * (A * B₁)ᵀ := by rw [h1c]
      _ = B₁ * B₁ᵀ * Aᵀ := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B₁ * B₁ᵀ * (A * B₂ * A)ᵀ := by rw [h2a]
      _ = B₁ * B₁ᵀ * (Aᵀ * (A * B₂)ᵀ) := by rw [Matrix.transpose_mul]
      _ = B₁ * (B₁ᵀ * Aᵀ) * (A * B₂) := by rw [h2c]; simp only [Matrix.mul_assoc]
      _ = B₁ * (A * B₁)ᵀ * (A * B₂) := by rw [Matrix.transpose_mul]
      _ = B₁ * (A * B₁) * (A * B₂) := by rw [h1c]
      _ = (B₁ * A * B₁) * A * B₂ := by simp only [Matrix.mul_assoc]
      _ = B₁ * A * B₂ := by rw [h1b]
  have hright : B₁ * A * B₂ = B₂ := by
    calc B₁ * A * B₂ = (B₁ * A)ᵀ * B₂ := by rw [h1d]
      _ = Aᵀ * B₁ᵀ * B₂ := by rw [Matrix.transpose_mul]
      _ = (A * B₂ * A)ᵀ * B₁ᵀ * B₂ := by rw [h2a]
      _ = (A * (B₂ * A))ᵀ * B₁ᵀ * B₂ := by rw [Matrix.mul_assoc A B₂ A]
      _ = (B₂ * A)ᵀ * Aᵀ * B₁ᵀ * B₂ := by rw [Matrix.transpose_mul]
      _ = B₂ * A * (Aᵀ * B₁ᵀ) * B₂ := by rw [h2d]; simp only [Matrix.mul_assoc]
      _ = B₂ * A * (B₁ * A)ᵀ * B₂ := by rw [Matrix.transpose_mul]
      _ = B₂ * A * (B₁ * A) * B₂ := by rw [h1d]
      _ = B₂ * (A * B₁ * A) * B₂ := by simp only [Matrix.mul_assoc]
      _ = B₂ * A * B₂ := by rw [h1a]
      _ = B₂ := h2b
  exact hleft.trans hright

/-- Orthogonal complement of a subspace `W ⊆ (Fin p → ℝ)` under the standard dot product. -/
def dotOrtho {p : ℕ} (W : Submodule ℝ (Fin p → ℝ)) : Submodule ℝ (Fin p → ℝ) where
  carrier := {v | ∀ w ∈ W, dotProduct v w = 0}
  add_mem' {u v} hu hv w hw := by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := zero_dotProduct w
  smul_mem' c {v} hv w hw := by rw [smul_dotProduct, hv w hw, smul_zero]

lemma isCompl_dotOrtho {p : ℕ} (W : Submodule ℝ (Fin p → ℝ)) :
    IsCompl W (dotOrtho W) := by
  have hdisj : Disjoint W (dotOrtho W) := by
    rw [Submodule.disjoint_def]
    intro x hxW hxO
    exact vecSq_eq_zero_iff.mp (hxO x hxW)
  -- Use a finite basis `b` of `W` to define `Φ : (Fin p → ℝ) →ₗ[ℝ] (Fin (finrank ℝ W) → ℝ)`.
  let b := Module.finBasis ℝ W
  let Φ : (Fin p → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    { toFun := fun v i => dotProduct v (b i).val
      map_add' := fun v₁ v₂ => by ext i; exact add_dotProduct v₁ v₂ (b i).val
      map_smul' := fun c v => by ext i; simp [smul_dotProduct] }
  have hker : LinearMap.ker Φ = dotOrtho W := by
    ext v
    simp only [LinearMap.mem_ker, dotOrtho, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hv w hw
      have hrep : (⟨w, hw⟩ : W) = ∑ i, b.repr ⟨w, hw⟩ i • b i := (b.sum_repr ⟨w, hw⟩).symm
      have hw_eq : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i).val := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val hrep
      rw [hw_eq, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have hvi : dotProduct v (b i).val = 0 := congrFun hv i
      rw [hvi, mul_zero]
    · intro hv
      ext i
      exact hv (b i).val (b i).property
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrle : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ W := by
    calc Module.finrank ℝ (LinearMap.range Φ)
        ≤ Module.finrank ℝ (Fin (Module.finrank ℝ W) → ℝ) := Submodule.finrank_le _
      _ = Module.finrank ℝ W := Module.finrank_fin_fun ℝ
  have hsum_ge : Module.finrank ℝ (Fin p → ℝ) ≤
      Module.finrank ℝ W + Module.finrank ℝ (dotOrtho W) := by
    rw [← hker]; omega
  have hsup_eq : W ⊔ dotOrtho W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hinf : Module.finrank ℝ ↥(W ⊓ dotOrtho W) = 0 := by
      rw [hdisj.eq_bot]; exact finrank_bot ℝ (Fin p → ℝ)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (dotOrtho W)
    have hle : Module.finrank ℝ ↥(W ⊔ dotOrtho W) ≤ Module.finrank ℝ (Fin p → ℝ) :=
      Submodule.finrank_le _
    omega
  exact ⟨hdisj, codisjoint_iff.mpr hsup_eq⟩

/-- Existence of the Moore-Penrose pseudoinverse for every real square matrix `A`, constructed via
orthogonal complements of `ker A` and `range A`. -/
lemma exists_isMoorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ, IsMoorePenrose A B := by
  let L : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) := Matrix.mulVecLin A
  let K : Submodule ℝ (Fin p → ℝ) := LinearMap.ker L
  let Kperp : Submodule ℝ (Fin p → ℝ) := dotOrtho K
  let R : Submodule ℝ (Fin p → ℝ) := LinearMap.range L
  let Rperp : Submodule ℝ (Fin p → ℝ) := dotOrtho R
  have hK : IsCompl K Kperp := isCompl_dotOrtho K
  have hR : IsCompl R Rperp := isCompl_dotOrtho R
  let Lrest : Kperp →ₗ[ℝ] R :=
    { toFun := fun x => ⟨L x.val, ⟨x.val, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add L x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul L c x.val) }
  have hLrest_inj : Function.Injective Lrest := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hLx : L x.val = 0 := congrArg Subtype.val hx
    have hxK : x.val ∈ K := hLx
    have h0 : x.val = 0 := by
      have : x.val ∈ K ⊓ Kperp := ⟨hxK, x.property⟩
      rwa [hK.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext h0
  have hLrest_surj : Function.Surjective Lrest := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    have hx : x ∈ K ⊔ Kperp := by rw [hK.sup_eq_top]; trivial
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change L w = L (k + w)
    have hLk : L k = 0 := hk
    rw [map_add, hLk, zero_add]
  let e : Kperp ≃ₗ[ℝ] R := LinearEquiv.ofBijective Lrest ⟨hLrest_inj, hLrest_surj⟩
  let projR : (Fin p → ℝ) →ₗ[ℝ] R := Submodule.projectionOnto R Rperp hR
  let M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) := (Kperp.subtype.comp e.symm.toLinearMap).comp projR
  let B : Matrix (Fin p) (Fin p) ℝ := LinearMap.toMatrix' M
  have hBM : ∀ y, B *ᵥ y = M y := fun y =>
    congrArg (fun f : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) => f y) (LinearMap.mulVecLin_toMatrix' M)
  have hL_eq : ∀ x, L x = A *ᵥ x := fun _ => rfl
  have hprojR_mem : ∀ (r : R), projR r.val = r := Submodule.projectionOnto_apply_left hR
  have hprojR_perp : ∀ u ∈ Rperp, projR u = 0 := fun u hu =>
    Submodule.projectionOnto_apply_right hR ⟨u, hu⟩
  have hLM : ∀ y : Fin p → ℝ, L (M y) = (projR y).val := fun y => by
    change (Lrest (e.symm (projR y))).val = (projR y).val
    have := e.apply_symm_apply (projR y)
    exact congrArg Subtype.val this
  let projKperp : (Fin p → ℝ) →ₗ[ℝ] Kperp := Submodule.projectionOnto Kperp K hK.symm
  have hML : ∀ x : Fin p → ℝ, M (L x) = (projKperp x).val := fun x => by
    have hx : x ∈ K ⊔ Kperp := by rw [hK.sup_eq_top]; trivial
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    have hLk : L k = 0 := hk
    have h1 : projKperp (k + w) = ⟨w, hw⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_right hK.symm ⟨k, hk⟩, zero_add,
        Submodule.projectionOnto_apply_left hK.symm ⟨w, hw⟩]
    rw [h1, map_add, hLk, zero_add]
    change (e.symm (projR (e ⟨w, hw⟩).val)).val = w
    rw [hprojR_mem (e ⟨w, hw⟩), e.symm_apply_apply]
  have hsymm_of_dot : ∀ (C : Matrix (Fin p) (Fin p) ℝ),
      (∀ x y : Fin p → ℝ, dotProduct x (C *ᵥ y) = dotProduct (C *ᵥ x) y) → Cᵀ = C := by
    intro C hC
    ext i j
    have := hC (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
    simpa [Matrix.transpose_apply, Matrix.mulVec_single_one, dotProduct_single,
      single_dotProduct] using this
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · apply Matrix.mulVec_injective
    ext x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBM, ← hL_eq, ← hL_eq, hLM,
      hprojR_mem ⟨L x, ⟨x, rfl⟩⟩]
  · apply Matrix.mulVec_injective
    funext y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBM, hBM, ← hL_eq, hLM]
    simp only [M, LinearMap.comp_apply, hprojR_mem]
  · refine hsymm_of_dot (A * B) fun x y => ?_
    have hx : x ∈ R ⊔ Rperp := by rw [hR.sup_eq_top]; trivial
    have hy : y ∈ R ⊔ Rperp := by rw [hR.sup_eq_top]; trivial
    obtain ⟨rx, hrx, ux, hux, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨ry, hry, uy, huy, rfl⟩ := Submodule.mem_sup.mp hy
    have hAB : ∀ (r : Fin p → ℝ) (hr : r ∈ R) (u : Fin p → ℝ) (hu : u ∈ Rperp),
        (A * B) *ᵥ (r + u) = r := fun r hr u hu => by
      rw [← Matrix.mulVec_mulVec, hBM, ← hL_eq, hLM, map_add, hprojR_mem ⟨r, hr⟩,
        hprojR_perp u hu, add_zero]
    rw [hAB rx hrx ux hux, hAB ry hry uy huy, add_dotProduct, dotProduct_add,
      hux ry hry, dotProduct_comm rx uy, huy rx hrx, add_zero]
  · refine hsymm_of_dot (B * A) fun x y => ?_
    have hx : x ∈ K ⊔ Kperp := by rw [hK.sup_eq_top]; trivial
    have hy : y ∈ K ⊔ Kperp := by rw [hK.sup_eq_top]; trivial
    obtain ⟨kx, hkx, wx, hwx, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨ky, hky, wy, hwy, rfl⟩ := Submodule.mem_sup.mp hy
    have hBA : ∀ (k : Fin p → ℝ) (hk : k ∈ K) (w : Fin p → ℝ) (hw : w ∈ Kperp),
        (B * A) *ᵥ (k + w) = w := fun k hk w hw => by
      rw [← Matrix.mulVec_mulVec, ← hL_eq, hBM, hML, map_add,
        Submodule.projectionOnto_apply_right hK.symm ⟨k, hk⟩, zero_add,
        Submodule.projectionOnto_apply_left hK.symm ⟨w, hw⟩]
    rw [hBA kx hkx wx hwx, hBA ky hky wy hwy, add_dotProduct, dotProduct_add,
      dotProduct_comm kx wy, hwy kx hkx, hwx ky hky, zero_add]

theorem existsUnique_isMoorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ∃! B : Matrix (Fin p) (Fin p) ℝ, IsMoorePenrose A B := by
  obtain ⟨B, hB⟩ := exists_isMoorePenrose A
  exact ⟨B, hB, fun B' hB' => isMoorePenrose_unique hB' hB⟩

/-- Choice-independent exact Moore-Penrose pseudoinverse on all real `p × p` matrices. -/
noncomputable def moorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (existsUnique_isMoorePenrose A).choose

theorem isMoorePenrose_moorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    IsMoorePenrose A (moorePenrose A) :=
  (existsUnique_isMoorePenrose A).choose_spec.1

lemma moorePenrose_eq_of_isMoorePenrose {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (h : IsMoorePenrose A B) : moorePenrose A = B :=
  isMoorePenrose_unique (isMoorePenrose_moorePenrose A) h

/-- Exact involution identity `(A†)† = A` for every real square matrix `A`. -/
theorem moorePenrose_moorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    moorePenrose (moorePenrose A) = A := by
  rcases isMoorePenrose_moorePenrose A with ⟨h1, h2, h3, h4⟩
  exact moorePenrose_eq_of_isMoorePenrose ⟨h2, h1, h4, h3⟩

/-- For any invertible real matrix, `moorePenrose A = A⁻¹`. -/
theorem moorePenrose_eq_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    moorePenrose A = A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine moorePenrose_eq_of_isMoorePenrose ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
  · rw [Matrix.mul_nonsing_inv A hdet, Matrix.transpose_one]
  · rw [Matrix.nonsing_inv_mul A hdet, Matrix.transpose_one]


end SolveAll.MoorePenroseUniformRiskDominance

end

end Papers.moore_penrose_risk
