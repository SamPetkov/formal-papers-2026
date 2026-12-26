module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker
Manifolds",
Hexagon 2612.01057v1 (30 November 2026), https://hexagonmath.org/2612.01057v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
1)

Part 1 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology

namespace SolveAll.TuckerManifoldIntrinsicCRLB

/-! ## Section 0: Elementary Finite-Dimensional Euclidean Algebra & Rank Helpers -/

section EuclideanFinite

variable {ι : Type*} [Fintype ι]

lemma sum_mul_sq_le_sq_mul_sq_finset {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) :=
          fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  linarith

lemma dotProduct_self_nonneg (x : ι → ℝ) : 0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dotProduct_self_eq_zero_iff (x : ι → ℝ) : dotProduct x x = 0 ↔ x = 0 := by
  simp only [dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)]
  constructor
  · intro h; ext i; exact mul_self_eq_zero.mp (h i (Finset.mem_univ _))
  · rintro rfl i _; simp

/-- Elementary Gram–Schmidt orthonormalization for linearly independent families in `ι → ℝ`. -/
lemma exists_orthonormal_span_eq :
    ∀ {k : ℕ} (v : Fin k → (ι → ℝ)), LinearIndependent ℝ v →
      ∃ e : Fin k → (ι → ℝ),
        (∀ i j, dotProduct (e i) (e j) = if i = j then 1 else 0) ∧
        Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range v)
  | 0, v, _ => by
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      simp [Set.range_eq_empty]
  | k + 1, v, hv => by
      have hv_init : LinearIndependent ℝ (v ∘ Fin.castSucc) :=
        hv.comp Fin.castSucc (Fin.castSucc_injective k)
      obtain ⟨e', he'_orth, he'_span⟩ := exists_orthonormal_span_eq (v ∘ Fin.castSucc) hv_init
      let vLast := v (Fin.last k)
      let proj : ι → ℝ := ∑ j : Fin k, dotProduct vLast (e' j) • e' j
      let w : ι → ℝ := vLast - proj
      have hproj_mem : proj ∈ Submodule.span ℝ (Set.range e') :=
        Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hvLast_eq : vLast = proj := sub_eq_zero.mp hw0
        have hvLast_mem : vLast ∈ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc)) := by
          rw [← he'_span, hvLast_eq]; exact hproj_mem
        have hmem_image : v (Fin.last k) ∈
            Submodule.span ℝ (v '' (Set.univ \ {Fin.last k})) := by
          refine Submodule.span_mono ?_ hvLast_mem
          rintro x ⟨j, rfl⟩
          exact ⟨Fin.castSucc j, ⟨Set.mem_univ _, Fin.castSucc_ne_last j⟩, rfl⟩
        exact hv.notMem_span_image (by simp : Fin.last k ∉ Set.univ \ {Fin.last k}) hmem_image
      have hw_dot_pos : 0 < dotProduct w w :=
        lt_of_le_of_ne (dotProduct_self_nonneg w)
          (Ne.symm (mt (dotProduct_self_eq_zero_iff w).mp hw_ne))
      have hw_orth : ∀ j : Fin k, dotProduct w (e' j) = 0 := by
        intro j
        simp only [w, proj, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        have hsum : ∑ i : Fin k, dotProduct vLast (e' i) * dotProduct (e' i) (e' j) =
            dotProduct vLast (e' j) := by
          rw [Finset.sum_eq_single j]
          · simp [he'_orth j j]
          · intro i _ hij; simp [he'_orth i j, hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        linarith
      let s := Real.sqrt (dotProduct w w)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_dot_pos
      let eLast : ι → ℝ := s⁻¹ • w
      let e : Fin (k + 1) → (ι → ℝ) := Fin.snoc e' eLast
      have he_orth : ∀ i j : Fin (k + 1), dotProduct (e i) (e j) = if i = j then 1 else 0 := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [e, Fin.snoc_last, ↓reduceIte, eLast, smul_dotProduct, dotProduct_smul,
              smul_eq_mul]
            have hsq : s * s = dotProduct w w := Real.mul_self_sqrt hw_dot_pos.le
            have : s⁻¹ * (s⁻¹ * dotProduct w w) = (s * s)⁻¹ * dotProduct w w := by ring
            rw [this, hsq, inv_mul_cancel₀ hw_dot_pos.ne']
          · simp only [e, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm,
              ↓reduceIte, eLast, smul_dotProduct, smul_eq_mul, hw_orth j', mul_zero]
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [e, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last i', ↓reduceIte,
              eLast, dotProduct_smul, smul_eq_mul, dotProduct_comm (e' i') w, hw_orth i', mul_zero]
          · simp only [e, Fin.snoc_castSucc, Fin.castSucc_inj]
            exact he'_orth i' j'
      have he_span : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range v) := by
        have hrange_e : Set.range e = insert eLast (Set.range e') := by
          ext x; constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inl (by simp [e])) (fun j => Or.inr ⟨j, by simp [e]⟩) i
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨Fin.last k, by simp [e]⟩
            · exact ⟨Fin.castSucc j, by simp [e]⟩
        have hrange_v : Set.range v = insert vLast (Set.range (v ∘ Fin.castSucc)) := by
          ext x; constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨Fin.last k, rfl⟩
            · exact ⟨Fin.castSucc j, rfl⟩
        rw [hrange_e, hrange_v, Submodule.span_insert, Submodule.span_insert, he'_span]
        refine le_antisymm ?_ ?_
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have hvLast_in : vLast ∈ (ℝ ∙ vLast) ⊔ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc)) :=
            Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
          have hproj_in : proj ∈ (ℝ ∙ vLast) ⊔ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc)) :=
            Submodule.mem_sup_right (he'_span ▸ hproj_mem)
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvLast_in hproj_in)
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have hw_eq : w = s • eLast := by
            simp [eLast, smul_smul, mul_inv_cancel₀ hs_pos.ne']
          have hvLast_eq : vLast = s • eLast + proj := by
            rw [← hw_eq]; simp [w]
          rw [hvLast_eq]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
            (Submodule.mem_sup_right (he'_span ▸ hproj_mem))
      exact ⟨e, he_orth, he_span⟩

/-- Every submodule `S ≤ (ι → ℝ)` admits an orthonormal basis indexed by `Fin (finrank ℝ S)`. -/
lemma exists_orthonormalBasis_submodule (S : Submodule ℝ (ι → ℝ)) :
    ∃ e : Fin (Module.finrank ℝ S) → (ι → ℝ),
      (∀ i, e i ∈ S) ∧
      (∀ i j, dotProduct (e i) (e j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range e) = S := by
  let b := Module.finBasis ℝ S
  let v : Fin (Module.finrank ℝ S) → (ι → ℝ) := fun i => (b i : ι → ℝ)
  have hv_lin : LinearIndependent ℝ v := by
    have h := b.linearIndependent
    exact h.map' S.subtype S.ker_subtype
  obtain ⟨e, he_orth, he_span⟩ := exists_orthonormal_span_eq v hv_lin
  have hv_span : Submodule.span ℝ (Set.range v) = S := by
    have h1 : Submodule.span ℝ (Set.range (fun i => (b i : ι → ℝ))) =
        (Submodule.span ℝ (Set.range b)).map S.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [show v = fun i => (b i : ι → ℝ) from rfl, h1, b.span_eq, Submodule.map_top, S.range_subtype]
  rw [hv_span] at he_span
  refine ⟨e, fun i => he_span ▸ Submodule.subset_span ⟨i, rfl⟩, he_orth, he_span⟩

/-- Existence of unique orthogonal projection onto any submodule `S ≤ (ι → ℝ)`. -/
lemma exists_unique_orthProj (S : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) :
    ∃! y : ι → ℝ, y ∈ S ∧ ∀ z ∈ S, dotProduct (x - y) z = 0 := by
  obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule S
  let y : ι → ℝ := ∑ i, dotProduct x (e i) • e i
  have hy_mem : y ∈ S := Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (he_mem i)
  have hy_orth_e : ∀ j, dotProduct (x - y) (e j) = 0 := by
    intro j
    simp only [y, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have hsum : ∑ i, dotProduct x (e i) * dotProduct (e i) (e j) = dotProduct x (e j) := by
      rw [Finset.sum_eq_single j]
      · simp [he_orth j j]
      · intro i _ hij; simp [he_orth i j, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    linarith
  have hy_orth : ∀ z ∈ S, dotProduct (x - y) z = 0 := by
    intro z hz
    rw [← he_span] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩; exact hy_orth_e j
    · simp
    · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [dotProduct_smul, ha, smul_zero]
  refine ⟨y, ⟨hy_mem, hy_orth⟩, ?_⟩
  rintro y' ⟨hy'_mem, hy'_orth⟩
  have hdiff_mem : y' - y ∈ S := S.sub_mem hy'_mem hy_mem
  have h0 : dotProduct (y' - y) (y' - y) = 0 := by
    have h1 := hy_orth (y' - y) hdiff_mem
    have h2 := hy'_orth (y' - y) hdiff_mem
    have hsub : (x - y) - (x - y') = y' - y := by abel
    calc dotProduct (y' - y) (y' - y)
        = dotProduct ((x - y) - (x - y')) (y' - y) := by rw [hsub]
      _ = dotProduct (x - y) (y' - y) - dotProduct (x - y') (y' - y) := sub_dotProduct _ _ _
      _ = 0 := by rw [h1, h2, sub_self]
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp h0)

end EuclideanFinite

/-- Every submodule of `ι → ℝ` is closed (via explicit continuous orthogonal projection). -/
lemma submodule_isClosed_pi {ι : Type*} [Finite ι] (S : Submodule ℝ (ι → ℝ)) :
    IsClosed (S : Set (ι → ℝ)) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule S
  let P : (ι → ℝ) → (ι → ℝ) := fun x => ∑ i, dotProduct x (e i) • e i
  have hP_cont : Continuous P := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const).smul
      continuous_const
  have hEq : (S : Set (ι → ℝ)) = { x | x = P x } := by
    ext x
    constructor
    · intro hx
      have huniq := exists_unique_orthProj S x
      have hPx_mem : P x ∈ S := Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (he_mem i)
      have hPx_orth : ∀ z ∈ S, dotProduct (x - P x) z = 0 := by
        intro z hz
        rw [← he_span] at hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨j, rfl⟩
          simp only [P, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
          have hsum : ∑ i, dotProduct x (e i) * dotProduct (e i) (e j) = dotProduct x (e j) := by
            rw [Finset.sum_eq_single j]
            · simp [he_orth j j]
            · intro i _ hij; simp [he_orth i j, hij]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          linarith
        · simp
        · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
        · intro c a _ ha; rw [dotProduct_smul, ha, smul_zero]
      have hx_orth : ∀ z ∈ S, dotProduct (x - x) z = 0 := fun z _ => by simp
      have h1 := huniq.choose_spec.2 x ⟨hx, hx_orth⟩
      have h2 := huniq.choose_spec.2 (P x) ⟨hPx_mem, hPx_orth⟩
      exact h1.trans h2.symm
    · intro hx
      rw [Set.mem_ofPred_eq] at hx
      rw [SetLike.mem_coe, hx]
      exact Submodule.sum_mem S fun i _ => Submodule.smul_mem S _ (he_mem i)
  rw [hEq]
  exact isClosed_eq continuous_id hP_cont

section EuclideanFinite

/-- Elementary matrix rank: `finrank ℝ (range A.mulVecLin)`. -/
noncomputable def matRank {α β : Type*} [Fintype β] (A : Matrix α β ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range A.mulVecLin)

lemma matRank_mul_le_left {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    matRank (A * B) ≤ matRank A := by
  simp only [matRank]
  have hrange : LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  exact Submodule.finrank_mono hrange

lemma matRank_mul_le_right {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    matRank (A * B) ≤ matRank B := by
  simp only [matRank]
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

end EuclideanFinite

/-! ## Section 1: Tensor Space, Mode Unfolding, Tucker Manifold, and Tucker Decomposition -/

section TensorBasics

variable {m : ℕ} {d : Fin m → ℕ}

/-- Multi-index set `[d₁] × ⋯ × [dₘ]`. -/
abbrev TensorIdx (d : Fin m → ℕ) := ∀ j : Fin m, Fin (d j)

/-- Ambient tensor space `ℝ^{d₁ × ⋯ × dₘ}`. -/
abbrev Tensor (d : Fin m → ℕ) := TensorIdx d → ℝ

/-- Total number of tensor entries `d* := ∏ j, d j`. -/
def dStar (d : Fin m → ℕ) : ℕ := ∏ j : Fin m, d j

lemma card_tensorIdx (d : Fin m → ℕ) : Fintype.card (TensorIdx d) = dStar d := by
  simp [TensorIdx, dStar, Fintype.card_pi]

lemma dStar_pos (hd : ∀ j : Fin m, 1 ≤ d j) : 0 < dStar d :=
  Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j)

/-- Frobenius inner product `⟨A, B⟩ = ∑ idx, A idx * B idx`. -/
def frobInner (A B : Tensor d) : ℝ := ∑ idx : TensorIdx d, A idx * B idx

/-- Squared Frobenius norm `‖A‖_F² = ⟨A, A⟩`. -/
def frobNormSq (A : Tensor d) : ℝ := frobInner A A

/-- Frobenius norm `‖A‖_F = √⟨A, A⟩`. -/
noncomputable def frobNorm (A : Tensor d) : ℝ := Real.sqrt (frobNormSq A)

/-- Entrywise (Hadamard) product `A ⊙ B`. -/
def hadamard (A B : Tensor d) : Tensor d := fun idx => A idx * B idx

lemma frobInner_eq_dotProduct (A B : Tensor d) : frobInner A B = dotProduct A B := rfl

lemma frobInner_comm (A B : Tensor d) : frobInner A B = frobInner B A := by
  simp [frobInner, mul_comm]

lemma frobInner_add_left (A B C : Tensor d) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner, add_mul, Finset.sum_add_distrib]

lemma frobInner_add_right (A B C : Tensor d) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, mul_add, Finset.sum_add_distrib]

lemma frobInner_sub_left (A B C : Tensor d) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_sub_right (A B C : Tensor d) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, mul_sub, Finset.sum_sub_distrib]

lemma frobInner_smul_left (c : ℝ) (A B : Tensor d) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner, Finset.mul_sum, mul_assoc]

lemma frobInner_smul_right (c : ℝ) (A B : Tensor d) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Finset.mul_sum, mul_left_comm]

lemma frobInner_neg_left (A B : Tensor d) :
    frobInner (-A) B = -frobInner A B := by
  simp [frobInner]

lemma frobInner_neg_right (A B : Tensor d) :
    frobInner A (-B) = -frobInner A B := by
  simp [frobInner]

lemma frobInner_zero_left (B : Tensor d) : frobInner (0 : Tensor d) B = 0 := by
  simp [frobInner]

lemma frobInner_zero_right (A : Tensor d) : frobInner A (0 : Tensor d) = 0 := by
  simp [frobInner]

lemma frobInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Tensor d) (B : Tensor d) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, frobInner_add_left, ih]

lemma frobInner_sum_right {ι : Type*} (s : Finset ι) (A : Tensor d) (f : ι → Tensor d) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  rw [frobInner_comm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => frobInner_comm _ _

lemma frobNormSq_nonneg (A : Tensor d) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma frobNorm_nonneg (A : Tensor d) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

lemma frobNorm_sq (A : Tensor d) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

lemma frobNormSq_eq_sum_sq (A : Tensor d) :
    frobNormSq A = ∑ idx : TensorIdx d, A idx ^ 2 := by
  simp [frobNormSq, frobInner, sq]

lemma frobNormSq_eq_zero_iff (A : Tensor d) : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h; ext idx; exact sq_eq_zero_iff.mp (h idx (Finset.mem_univ _))
  · rintro rfl idx _; simp

lemma frobNorm_eq_zero_iff (A : Tensor d) : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_eq_zero_iff]

lemma frobInner_sq_le (A B : Tensor d) :
    frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
  simpa [frobInner, frobNormSq, sq] using
    sum_mul_sq_le_sq_mul_sq_finset Finset.univ A B

lemma abs_frobInner_le (A B : Tensor d) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have h1 : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [sq_abs, mul_pow, frobNorm_sq, frobNorm_sq]
    exact frobInner_sq_le A B
  have h2 : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [sq_abs (frobInner A B), abs_nonneg (frobInner A B)]

lemma frobNormSq_add (A B : Tensor d) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  simp only [frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_comm B A]
  ring

lemma frobNormSq_sub (A B : Tensor d) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  simp only [frobNormSq, frobInner_sub_left, frobInner_sub_right, frobInner_comm B A]
  ring

lemma frobNorm_add_le (A B : Tensor d) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have h1 : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, frobNormSq_add, add_sq, frobNorm_sq, frobNorm_sq]
    have hcs := abs_frobInner_le A B
    linarith [le_abs_self (frobInner A B)]
  have h2 : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [frobNorm_nonneg (A + B)]

/-- Canonical orthogonal projection of a tensor onto any linear subspace `S ≤ Tensor d` under the
Frobenius inner product (defined uniquely via `exists_unique_orthProj`). -/
noncomputable def projSubspace (S : Submodule ℝ (Tensor d)) (X : Tensor d) : Tensor d :=
  Classical.choose (exists_unique_orthProj S X)

lemma projSubspace_spec (S : Submodule ℝ (Tensor d)) (X : Tensor d) :
    projSubspace S X ∈ S ∧ ∀ Z ∈ S, frobInner (X - projSubspace S X) Z = 0 :=
  (Classical.choose_spec (exists_unique_orthProj S X)).1

lemma projSubspace_mem (S : Submodule ℝ (Tensor d)) (X : Tensor d) :
    projSubspace S X ∈ S := (projSubspace_spec S X).1

lemma projSubspace_orth (S : Submodule ℝ (Tensor d)) (X : Tensor d) {Z : Tensor d} (hZ : Z ∈ S) :
    frobInner (X - projSubspace S X) Z = 0 := (projSubspace_spec S X).2 Z hZ

lemma projSubspace_eq_iff (S : Submodule ℝ (Tensor d)) (X Y : Tensor d) :
    projSubspace S X = Y ↔ Y ∈ S ∧ ∀ Z ∈ S, frobInner (X - Y) Z = 0 := by
  constructor
  · rintro rfl; exact projSubspace_spec S X
  · intro hY; exact ((Classical.choose_spec (exists_unique_orthProj S X)).2 Y hY).symm

lemma projSubspace_add (S : Submodule ℝ (Tensor d)) (X Y : Tensor d) :
    projSubspace S (X + Y) = projSubspace S X + projSubspace S Y := by
  rw [projSubspace_eq_iff]
  refine ⟨S.add_mem (projSubspace_mem S X) (projSubspace_mem S Y), fun Z hZ => ?_⟩
  have hsub : X + Y - (projSubspace S X + projSubspace S Y) =
      (X - projSubspace S X) + (Y - projSubspace S Y) := by abel
  rw [hsub, frobInner_add_left, projSubspace_orth S X hZ, projSubspace_orth S Y hZ, add_zero]

lemma projSubspace_smul (S : Submodule ℝ (Tensor d)) (c : ℝ) (X : Tensor d) :
    projSubspace S (c • X) = c • projSubspace S X := by
  rw [projSubspace_eq_iff]
  refine ⟨S.smul_mem c (projSubspace_mem S X), fun Z hZ => ?_⟩
  have hsub : c • X - c • projSubspace S X = c • (X - projSubspace S X) := by
    rw [smul_sub]
  rw [hsub, frobInner_smul_left, projSubspace_orth S X hZ, mul_zero]

lemma projSubspace_self (S : Submodule ℝ (Tensor d)) {X : Tensor d} (hX : X ∈ S) :
    projSubspace S X = X :=
  (projSubspace_eq_iff S X X).mpr ⟨hX, fun Z _ => by simp [frobInner_zero_left]⟩

lemma projSubspace_inner_eq (S : Submodule ℝ (Tensor d)) (X : Tensor d) {Z : Tensor d}
    (hZ : Z ∈ S) : frobInner Z (projSubspace S X) = frobInner Z X := by
  have h := projSubspace_orth S X hZ
  rw [frobInner_comm, frobInner_sub_right] at h
  linarith

lemma projSubspace_inner_self (S : Submodule ℝ (Tensor d)) (X : Tensor d) :
    frobInner (projSubspace S X) X = frobNormSq (projSubspace S X) :=
  (projSubspace_inner_eq S X (projSubspace_mem S X)).symm

/-- Complementary multi-index set `∏_{k ≠ j} [d_k]` for mode-`j` matricization. -/
abbrev ModeComplIdx (d : Fin m → ℕ) (j : Fin m) := ∀ k : {k : Fin m // k ≠ j}, Fin (d k.val)

/-- Combine a mode-`j` index `a` and complementary index `b` into a full tensor multi-index. -/
def joinIdx (j : Fin m) (a : Fin (d j)) (b : ModeComplIdx d j) : TensorIdx d :=
  fun k => if h : k = j then h ▸ a else b ⟨k, h⟩

/-- Split a full tensor multi-index into its mode-`j` coordinate and complementary coordinates. -/
def splitIdx (j : Fin m) (idx : TensorIdx d) : Fin (d j) × ModeComplIdx d j :=
  (idx j, fun k => idx k.val)

/-- Equivalence between `TensorIdx d` and `Fin (d j) × ModeComplIdx d j`. -/
def splitIdxEquiv (j : Fin m) : TensorIdx d ≃ Fin (d j) × ModeComplIdx d j where
  toFun := splitIdx j
  invFun p := joinIdx j p.1 p.2
  left_inv idx := by
    ext k
    simp only [joinIdx, splitIdx]
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · simp [joinIdx, splitIdx]
    · rename_i k
      simp [joinIdx, splitIdx, k.property]

@[simp] lemma joinIdx_self (j : Fin m) (a : Fin (d j)) (b : ModeComplIdx d j) :
    joinIdx j a b j = a := by simp [joinIdx]

@[simp] lemma joinIdx_ne (j : Fin m) (a : Fin (d j)) (b : ModeComplIdx d j)
    {k : Fin m} (hk : k ≠ j) : joinIdx j a b k = b ⟨k, hk⟩ := by
  simp [joinIdx, hk]

/-- Mode-`j` matricization `mat_j(T) ∈ ℝ^{d_j × d_{-j}}`. -/
def modeUnfold (j : Fin m) (T : Tensor d) : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ :=
  fun a b => T (joinIdx j a b)

/-- Inverse of mode-`j` matricization. -/
def modeFold (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ) : Tensor d :=
  fun idx => M (idx j) (fun k => idx k.val)

lemma modeUnfold_modeFold (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ) :
    modeUnfold j (modeFold j M) = M := by
  ext a b
  simp only [modeUnfold, modeFold, joinIdx_self]
  congr 1
  funext k
  exact joinIdx_ne j a b k.property

lemma modeFold_modeUnfold (j : Fin m) (T : Tensor d) :
    modeFold j (modeUnfold j T) = T := by
  ext idx
  simp only [modeFold, modeUnfold]
  exact congrArg T ((splitIdxEquiv j).left_inv idx)

lemma modeUnfold_add (j : Fin m) (A B : Tensor d) :
    modeUnfold j (A + B) = modeUnfold j A + modeUnfold j B := rfl

lemma modeUnfold_smul (j : Fin m) (c : ℝ) (A : Tensor d) :
    modeUnfold j (c • A) = c • modeUnfold j A := rfl

lemma frobInner_eq_modeUnfold (j : Fin m) (A B : Tensor d) :
    frobInner A B = ∑ a : Fin (d j), ∑ b : ModeComplIdx d j,
      modeUnfold j A a b * modeUnfold j B a b := by
  rw [frobInner, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (splitIdxEquiv j) _ _ fun idx => ?_)
  have hinv : joinIdx j (idx j) (fun k => idx k.val) = idx := (splitIdxEquiv j).left_inv idx
  simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx, modeUnfold, hinv]

/-- Mode-`j` matricization rank `rank_j(T) := finrank ℝ (range (modeUnfold j T).mulVecLin)`. -/
noncomputable def modeRank (j : Fin m) (T : Tensor d) : ℕ := matRank (modeUnfold j T)

/-- Fixed multilinear-rank Tucker manifold `M_r := { T | ∀ j, rank_j(T) = r j }`. -/
def tuckerManifold (r : Fin m → ℕ) : Set (Tensor d) :=
  { T : Tensor d | ∀ j : Fin m, modeRank j T = r j }

/-! ### Smallest Mode Singular Value `σ_min(T)` (Canonical, Gauge-Independent) -/

/-- Minimum positive mode-`j` singular value `σ_{r_j}(mat_j(T))` defined variationally on the
column space `im(mat_j(T))`. -/
noncomputable def modeMinSV (j : Fin m) (T : Tensor d) : ℝ :=
  sInf { x : ℝ | ∃ u : Fin (d j) → ℝ,
    u ∈ LinearMap.range (modeUnfold j T).mulVecLin ∧
    (∑ i, u i ^ 2 = 1) ∧
    x = Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) }

/-- Minimum mode singular value `σ_min(T) := min_j σ_{r_j}(mat_j(T))`. -/
noncomputable def sigmaMin (hm : 0 < m) (T : Tensor d) : ℝ :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun j => modeMinSV j T)

/-- Matrix Frobenius squared norm. -/
def matFrobSq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : ℝ :=
  ∑ a, ∑ b, M a b ^ 2

lemma matFrobSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    0 ≤ matFrobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma matFrobSq_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    matFrobSq (A * B) ≤ matFrobSq A * matFrobSq B := by
  simp only [matFrobSq, Matrix.mul_apply]
  calc ∑ a, ∑ c, (∑ b, A a b * B b c) ^ 2
      ≤ ∑ a, ∑ c, (∑ b, A a b ^ 2) * (∑ b, B b c ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
        exact sum_mul_sq_le_sq_mul_sq_finset Finset.univ (fun b => A a b) (fun b => B b c)
    _ = (∑ a, ∑ b, A a b ^ 2) * (∑ b, ∑ c, B b c ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        exact Finset.sum_comm

lemma frobNormSq_eq_matFrobSq (j : Fin m) (T : Tensor d) :
    frobNormSq T = matFrobSq (modeUnfold j T) := by
  rw [frobNormSq, frobInner_eq_modeUnfold j]
  simp [matFrobSq, sq]

lemma modeMinSV_le_mulVec (j : Fin m) (T : Tensor d) (u : Fin (d j) → ℝ)
    (hu : u ∈ LinearMap.range (modeUnfold j T).mulVecLin) :
    modeMinSV j T * Real.sqrt (∑ i, u i ^ 2) ≤
      Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) := by
  by_cases h0 : ∑ i, u i ^ 2 = 0
  · simp [h0, Real.sqrt_nonneg]
  · have hpos : 0 < ∑ i, u i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    set s := Real.sqrt (∑ i, u i ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    set u' : Fin (d j) → ℝ := s⁻¹ • u
    have hu'mem : u' ∈ LinearMap.range (modeUnfold j T).mulVecLin :=
      Submodule.smul_mem _ _ hu
    have hu'norm : ∑ i, u' i ^ 2 = 1 := by
      simp only [u', Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hbdd : BddBelow { x : ℝ | ∃ v : Fin (d j) → ℝ,
        v ∈ LinearMap.range (modeUnfold j T).mulVecLin ∧
        (∑ i, v i ^ 2 = 1) ∧
        x = Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec v b) ^ 2) } :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hle : modeMinSV j T ≤ Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u' b) ^ 2) :=
      csInf_le hbdd ⟨u', hu'mem, hu'norm, rfl⟩
    have hscale : Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u' b) ^ 2) =
        s⁻¹ * Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) := by
      have hmv : (modeUnfold j T)ᵀ.mulVec u' = s⁻¹ • (modeUnfold j T)ᵀ.mulVec u :=
        Matrix.mulVec_smul _ _ _
      simp only [hmv, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hs.le)]
    rw [hscale] at hle
    have := mul_le_mul_of_nonneg_right hle hs.le
    rw [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one] at this
    exact this

lemma modeMinSV_pos {r : Fin m → ℕ} (j : Fin m) {T : Tensor d}
    (hr : 1 ≤ r j) (hT : modeRank j T = r j) : 0 < modeMinSV j T := by
  let M := modeUnfold j T
  let R := LinearMap.range M.mulVecLin
  let S : Set (Fin (d j) → ℝ) := { u | u ∈ R ∧ ∑ i, u i ^ 2 = 1 }
  have hS_closed : IsClosed S := by
    have hR : IsClosed (R : Set (Fin (d j) → ℝ)) := submodule_isClosed_pi R
    have hEq : IsClosed { u : Fin (d j) → ℝ | ∑ i, u i ^ 2 = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
    exact hR.inter hEq
  have hS_sub_box : S ⊆ Set.univ.pi (fun _ : Fin (d j) => Set.Icc (-1 : ℝ) 1) := by
    intro u hu i _
    have hle : u i ^ 2 ≤ ∑ k, u k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
    rw [hu.2] at hle
    exact ⟨by nlinarith, by nlinarith⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub_box
  have hS_nonempty : S.Nonempty := by
    have hdim : 0 < Module.finrank ℝ R := by
      have : Module.finrank ℝ R = r j := hT
      omega
    obtain ⟨v, hvR, hv0⟩ : ∃ v ∈ R, v ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : R = ⊥ := (Submodule.eq_bot_iff R).mpr h
      rw [hbot, finrank_bot] at hdim
      exact lt_irrefl 0 hdim
    have hvsq : 0 < ∑ i, v i ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
      intro heq
      apply hv0
      ext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        sq_nonneg _)).mp heq.symm i (Finset.mem_univ _))
    refine ⟨(Real.sqrt (∑ i, v i ^ 2))⁻¹ • v, Submodule.smul_mem _ _ hvR, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hvsq.le, inv_mul_cancel₀ hvsq.ne']
  let f : (Fin (d j) → ℝ) → ℝ := fun u => Real.sqrt (∑ b, (Mᵀ.mulVec u b) ^ 2)
  have hf_cont : Continuous f := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun b _ => ?_)
    refine Continuous.pow ?_ 2
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨u₀, hu₀S, hu₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont.continuousOn
  have hfu₀_pos : 0 < f u₀ := by
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
    intro hzero
    have hMT : Mᵀ.mulVec u₀ = 0 := by
      ext b
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          sq_nonneg _)).mp hzero.symm b (Finset.mem_univ _))
    rcases hu₀S.1 with ⟨w, hw⟩
    have hdot : dotProduct u₀ u₀ = 0 := by
      calc dotProduct u₀ u₀ = dotProduct u₀ (M.mulVec w) := by rw [← hw]; rfl
        _ = dotProduct (Mᵀ.mulVec u₀) w := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hMT, zero_dotProduct]
    have hsum0 : ∑ i, u₀ i ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    linarith [hu₀S.2]
  have hle_sInf : f u₀ ≤ modeMinSV j T := by
    refine le_csInf ?_ ?_
    · exact ⟨f u₀, u₀, hu₀S.1, hu₀S.2, rfl⟩
    · rintro x ⟨v, hvR, hv1, rfl⟩
      exact hu₀min ⟨hvR, hv1⟩
  exact lt_of_lt_of_le hfu₀_pos hle_sInf

lemma sigmaMin_pos {r : Fin m → ℕ} (hm : 0 < m) {T : Tensor d}
    (hr : ∀ j, 1 ≤ r j) (hT : T ∈ tuckerManifold r) : 0 < sigmaMin hm T := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [sigmaMin, Finset.lt_inf'_iff]
  intro j _
  exact modeMinSV_pos j (hr j) (hT j)

/-! ### Tucker Product, Mode Unfolding, Inner-Product Identity, and Tucker Decomposition -/

/-- Multilinear Tucker product `C ×₁ U₁ ⋯ ×ₘ Uₘ`. -/
def tuckerProd {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) : Tensor d :=
  fun idx => ∑ α : TensorIdx r, C α * ∏ j : Fin m, U j (idx j) (α j)

/-- Kronecker product of all factor matrices except mode `j`: `U_{-j} ∈ ℝ^{d_{-j} × r_{-j}}`. -/
def kronCompl {r : Fin m → ℕ} (j : Fin m)
    (U : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r k)) ℝ) :
    Matrix (ModeComplIdx d j) (ModeComplIdx r j) ℝ :=
  fun b β => ∏ k : {k : Fin m // k ≠ j}, U k.val (b k) (β k)

lemma modeUnfold_tuckerProd {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m) :
    modeUnfold j (tuckerProd C U) = U j * modeUnfold j C * (kronCompl j U)ᵀ := by
  ext a b
  simp only [modeUnfold, tuckerProd, Matrix.mul_apply, Matrix.transpose_apply, kronCompl]
  have hrhs : ∑ β : ModeComplIdx r j,
      (∑ γ : Fin (r j), U j a γ * C (joinIdx j γ β)) *
        ∏ k : {k : Fin m // k ≠ j}, U k.val (b k) (β k) =
      ∑ p : Fin (r j) × ModeComplIdx r j,
        C (joinIdx j p.1 p.2) *
          (U j a p.1 * ∏ k : {k : Fin m // k ≠ j}, U k.val (b k) (p.2 k)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrhs]
  refine Fintype.sum_equiv (splitIdxEquiv j) _ _ fun α => ?_
  simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx]
  have hprod : ∏ k : Fin m, U k (joinIdx j a b k) (α k) =
      U j a (α j) * ∏ k : {k : Fin m // k ≠ j}, U k.val (b k) (α k.val) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), joinIdx_self]
    congr 1
    refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
      (fun k hk => by rw [joinIdx_ne j a b (Finset.mem_erase.mp hk).1])
  rw [hprod]
  have hC : C α = C (joinIdx j (α j) (fun k => α k.val)) :=
    congrArg C ((splitIdxEquiv j).left_inv α).symm
  rw [hC]

lemma kronCompl_mul_transpose {r₁ r₂ : Fin m → ℕ} (j : Fin m)
    (U : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r₁ k)) ℝ)
    (V : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r₂ k)) ℝ) :
    (kronCompl j U)ᵀ * kronCompl j V =
      fun α β => ∏ k : {k : Fin m // k ≠ j}, ((U k.val)ᵀ * V k.val) (α k) (β k) := by
  ext α β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kronCompl]
  have h1 : ∀ b : ModeComplIdx d j,
      (∏ k : {k : Fin m // k ≠ j}, U k.val (b k) (α k)) *
      (∏ k : {k : Fin m // k ≠ j}, V k.val (b k) (β k)) =
      ∏ k : {k : Fin m // k ≠ j}, (U k.val (b k) (α k) * V k.val (b k) (β k)) :=
    fun b => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (i : Fin (d k.val)) =>
    U k.val i (α k) * V k.val i (β k))).symm

lemma kronCompl_transpose_mul_self {r : Fin m → ℕ} (j : Fin m)
    (U : ∀ k : Fin m, Matrix (Fin (d k)) (Fin (r k)) ℝ)
    (hU : ∀ k, (U k)ᵀ * U k = 1) :
    (kronCompl j U)ᵀ * kronCompl j U = 1 := by
  rw [kronCompl_mul_transpose]
  ext α β
  simp_rw [hU]
  by_cases h : α = β
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨k, hk⟩ : ∃ k, α k ≠ β k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- Master Frobenius inner-product identity for Tucker products. -/
lemma frobInner_tuckerProd {r₁ r₂ : Fin m → ℕ}
    (C₁ : Tensor r₁) (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₁ j)) ℝ)
    (C₂ : Tensor r₂) (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₂ j)) ℝ) :
    frobInner (tuckerProd C₁ U) (tuckerProd C₂ V) =
      ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
        C₁ α * C₂ β * ∏ j : Fin m, ((U j)ᵀ * V j) (α j) (β j) := by
  simp only [frobInner, tuckerProd]
  calc ∑ idx : TensorIdx d,
        (∑ α : TensorIdx r₁, C₁ α * ∏ j, U j (idx j) (α j)) *
        (∑ β : TensorIdx r₂, C₂ β * ∏ j, V j (idx j) (β j))
      = ∑ idx : TensorIdx d, ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
          (C₁ α * C₂ β) * ∏ j, (U j (idx j) (α j) * V j (idx j) (β j)) := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.prod_mul_distrib]; ring
    _ = ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
          (C₁ α * C₂ β) * ∑ idx : TensorIdx d, ∏ j, (U j (idx j) (α j) * V j (idx j) (β j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ α : TensorIdx r₁, ∑ β : TensorIdx r₂,
          C₁ α * C₂ β * ∏ j : Fin m, ((U j)ᵀ * V j) (α j) (β j) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        congr 1
        rw [(Fintype.prod_sum (fun (j : Fin m) (i : Fin (d j)) => U j i (α j) * V j i (β j))).symm]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [Matrix.mul_apply, Matrix.transpose_apply]

lemma frobInner_tuckerProd_orthonormal {r : Fin m → ℕ}
    (C₁ C₂ : Tensor r) (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hU : ∀ j, (U j)ᵀ * U j = 1) :
    frobInner (tuckerProd C₁ U) (tuckerProd C₂ U) = frobInner C₁ C₂ := by
  rw [frobInner_tuckerProd]
  simp_rw [hU]
  rw [frobInner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ β j := by
      by_contra h; push Not at h; exact hβα (funext h).symm
    have h0 : (∏ k : Fin m, (1 : Matrix (Fin (r k)) (Fin (r k)) ℝ) (α k) (β k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ α) h

lemma frobInner_tuckerProd_eq_zero_of_orth {r₁ r₂ : Fin m → ℕ}
    (C₁ : Tensor r₁) (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₁ j)) ℝ)
    (C₂ : Tensor r₂) (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r₂ j)) ℝ)
    (j₀ : Fin m) (horth : (U j₀)ᵀ * V j₀ = 0) :
    frobInner (tuckerProd C₁ U) (tuckerProd C₂ V) = 0 := by
  rw [frobInner_tuckerProd]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  have h0 : ∏ j : Fin m, ((U j)ᵀ * V j) (α j) (β j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [horth])
  simp [h0]

lemma tuckerProd_add_core {r : Fin m → ℕ} (C₁ C₂ : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd (C₁ + C₂) U = tuckerProd C₁ U + tuckerProd C₂ U := by
  ext idx
  simp [tuckerProd, add_mul, Finset.sum_add_distrib]

lemma tuckerProd_smul_core {r : Fin m → ℕ} (c : ℝ) (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd (c • C) U = c • tuckerProd C U := by
  ext idx
  simp [tuckerProd, Finset.mul_sum, mul_assoc]

lemma tuckerProd_zero_core {r : Fin m → ℕ}
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd (0 : Tensor r) U = 0 := by
  ext idx
  simp [tuckerProd]

lemma tuckerProd_update_add {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m)
    (A B : Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd C (Function.update U j (A + B)) =
      tuckerProd C (Function.update U j A) + tuckerProd C (Function.update U j B) := by
  ext idx
  simp only [tuckerProd, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsplit : ∀ M : Matrix (Fin (d j)) (Fin (r j)) ℝ,
      ∏ k : Fin m, Function.update U j M k (idx k) (α k) =
        M (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, U k (idx k) (α k) := by
    intro M
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit (A + B), hsplit A, hsplit B]
  simp only [Matrix.add_apply]
  ring

lemma tuckerProd_update_smul {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m)
    (c : ℝ) (A : Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    tuckerProd C (Function.update U j (c • A)) =
      c • tuckerProd C (Function.update U j A) := by
  ext idx
  simp only [tuckerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsplit : ∀ M : Matrix (Fin (d j)) (Fin (r j)) ℝ,
      ∏ k : Fin m, Function.update U j M k (idx k) (α k) =
        M (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, U k (idx k) (α k) := by
    intro M
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit (c • A), hsplit A]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

lemma tuckerProd_update_zero {r : Fin m → ℕ} (C : Tensor r)
    (U : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (j : Fin m) :
    tuckerProd C (Function.update U j 0) = 0 := by
  ext idx
  simp only [tuckerProd, Pi.zero_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  have h0 : ∏ k : Fin m, Function.update U j 0 k (idx k) (α k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  simp [h0]

/-- An orthonormal Tucker decomposition `T = C ×₁ U₁ ⋯ ×ₘ Uₘ` with `U_jᵀ U_j = I_{r_j}` and
full mode-`j` core rank `rank_j(C) = r_j`. -/
structure TuckerDecomp (r : Fin m → ℕ) (T : Tensor d) where
  /-- Core tensor of shape `r`. -/
  core : Tensor r
  /-- Orthonormal factor matrix `U_j` for each mode `j`. -/
  factor : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ
  orthonormal : ∀ j : Fin m, (factor j)ᵀ * factor j = 1
  reconstruct : tuckerProd core factor = T
  core_rank : ∀ j : Fin m, modeRank j core = r j

/-- Existence of an orthonormal Tucker decomposition for every tensor `T ∈ M_r`. -/
theorem exists_tuckerDecomp {r : Fin m → ℕ} {T : Tensor d} (hT : T ∈ tuckerManifold r) :
    Nonempty (TuckerDecomp r T) := by
  have hU_exists : ∀ j : Fin m,
      ∃ Uj : Matrix (Fin (d j)) (Fin (r j)) ℝ,
        Ujᵀ * Uj = 1 ∧ Uj * Ujᵀ * modeUnfold j T = modeUnfold j T := by
    intro j
    let M := modeUnfold j T
    let R := LinearMap.range M.mulVecLin
    obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule R
    have hdim : Module.finrank ℝ R = r j := hT j
    let e' : Fin (r j) → (Fin (d j) → ℝ) := fun α => e (finCongr hdim.symm α)
    let Uj : Matrix (Fin (d j)) (Fin (r j)) ℝ := fun a α => e' α a
    have he'_orth : ∀ α β, dotProduct (e' α) (e' β) = if α = β then 1 else 0 := by
      intro α β
      simp only [e', he_orth, Equiv.apply_eq_iff_eq]
    refine ⟨Uj, ?_, ?_⟩
    · ext α β
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      simp only [Uj, Matrix.one_apply]
      simpa [dotProduct] using he'_orth α β
    · ext a col
      let v : Fin (d j) → ℝ := fun i => M i col
      have hvR : v ∈ R := ⟨Pi.single col 1, by
        ext i
        simp only [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single col]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro h; exact absurd (Finset.mem_univ col) h⟩
      have hproj_eq : ∑ α : Fin (r j), dotProduct v (e' α) • e' α = v := by
        have hsum_eq : ∑ α : Fin (r j), dotProduct v (e' α) • e' α =
            ∑ i : Fin (Module.finrank ℝ R), dotProduct v (e i) • e i :=
          Fintype.sum_equiv (finCongr hdim.symm) _ _ fun _ => rfl
        rw [hsum_eq]
        have hdiff_mem : v - ∑ i, dotProduct v (e i) • e i ∈ R :=
          R.sub_mem hvR (Submodule.sum_mem R fun i _ => Submodule.smul_mem R _ (he_mem i))
        have hdiff_orth_e : ∀ j₀, dotProduct (v - ∑ i, dotProduct v (e i) • e i) (e j₀) = 0 := by
          intro j₀
          simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
          have hs : ∑ i, dotProduct v (e i) * dotProduct (e i) (e j₀) = dotProduct v (e j₀) := by
            rw [Finset.sum_eq_single j₀]
            · simp [he_orth j₀ j₀]
            · intro i _ hij; simp [he_orth i j₀, hij]
            · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
          linarith
        have hdiff_orth : ∀ z ∈ R, dotProduct (v - ∑ i, dotProduct v (e i) • e i) z = 0 := by
          intro z hz
          rw [← he_span] at hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨j₀, rfl⟩; exact hdiff_orth_e j₀
          · simp
          · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
          · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
        have h0 := hdiff_orth _ hdiff_mem
        exact (sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp h0)).symm
      have hpt := congrFun hproj_eq a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpt
      have hcol : (Uj * Ujᵀ * M) a col = ∑ α : Fin (r j), dotProduct v (e' α) * e' α a := by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
        simp only [Uj, v, dotProduct]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hcol, hpt]
  choose U hUorth hUproj using hU_exists
  let C : Tensor r := fun α => ∑ idx : TensorIdx d, T idx * ∏ j : Fin m, U j (idx j) (α j)
  let applySet (s : Finset (Fin m)) : Tensor d :=
    fun idx => ∑ idx' : TensorIdx d, T idx' *
      ∏ j : Fin m, if j ∈ s then (U j * (U j)ᵀ) (idx j) (idx' j)
                   else if idx j = idx' j then 1 else 0
  have happly_empty : applySet ∅ = T := by
    ext idx
    simp only [applySet, Finset.notMem_empty, ↓reduceIte]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro idx' _ hne
      obtain ⟨j, hj⟩ : ∃ j, idx j ≠ idx' j := by
        by_contra h; push Not at h; exact hne (funext h).symm
      have h0 : (∏ k : Fin m, if idx k = idx' k then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have happly_insert : ∀ (s : Finset (Fin m)) (j : Fin m), j ∉ s →
      applySet s = T → applySet (insert j s) = T := by
    intro s j hj hs
    ext idx
    have hrewrite : applySet (insert j s) idx =
        ∑ a' : Fin (d j), (U j * (U j)ᵀ) (idx j) a' *
          applySet s (joinIdx j a' (fun k => idx k.val)) := by
      simp only [applySet, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      rw [Finset.sum_eq_single (idx' j)]
      · rw [← mul_assoc, mul_comm ((U j * (U j)ᵀ) (idx j) (idx' j)) (T idx'), mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        rw [← Finset.mul_prod_erase Finset.univ (fun k =>
          if k ∈ s then _ else _) (Finset.mem_univ j)]
        simp only [Finset.mem_insert_self, ↓reduceIte, hj, joinIdx_self]
        rw [one_mul]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [Finset.mem_insert, hkj]
      · intro a' _ ha'
        have h0 : (∏ k : Fin m, if k ∈ s then
            (U k * (U k)ᵀ) (joinIdx j a' (fun k => idx k.val) k) (idx' k)
            else if joinIdx j a' (fun k => idx k.val) k = idx' k then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, ha'])
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrewrite, hs]
    have hrow := congrFun (congrFun (hUproj j) (idx j)) (fun k => idx k.val)
    have hinv : joinIdx j (idx j) (fun k => idx k.val) = idx := (splitIdxEquiv j).left_inv idx
    simpa [Matrix.mul_apply, modeUnfold, hinv] using hrow
  have happly_univ : applySet Finset.univ = T := by
    suffices ∀ s : Finset (Fin m), applySet s = T from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact happly_empty
    | insert j s hj ih => exact happly_insert s j hj ih
  have hreconstruct : tuckerProd C U = T := by
    rw [← happly_univ]
    ext idx
    simp only [tuckerProd, C, applySet, Finset.mem_univ, ↓reduceIte]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hprod_mul : ∀ α : TensorIdx r,
        (∏ j : Fin m, U j (idx' j) (α j)) * (∏ j : Fin m, U j (idx j) (α j)) =
          ∏ j : Fin m, (U j (idx j) (α j) * U j (idx' j) (α j)) := by
      intro α
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => mul_comm _ _
    simp_rw [hprod_mul]
    rw [(Fintype.prod_sum (fun (j : Fin m) (αj : Fin (r j)) =>
      U j (idx j) αj * U j (idx' j) αj)).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hcore_rank : ∀ j : Fin m, modeRank j C = r j := by
    intro j
    have h1 : modeUnfold j T = U j * modeUnfold j C * (kronCompl j U)ᵀ := by
      rw [← hreconstruct, modeUnfold_tuckerProd]
    have h2 : modeUnfold j C = (U j)ᵀ * modeUnfold j T * kronCompl j U := by
      rw [h1]
      calc modeUnfold j C
          = (1 : Matrix (Fin (r j)) (Fin (r j)) ℝ) * modeUnfold j C *
              (1 : Matrix (ModeComplIdx r j) (ModeComplIdx r j) ℝ) := by simp
        _ = ((U j)ᵀ * U j) * modeUnfold j C * ((kronCompl j U)ᵀ * kronCompl j U) := by
            rw [hUorth j, kronCompl_transpose_mul_self j U hUorth]
        _ = (U j)ᵀ * (U j * modeUnfold j C * (kronCompl j U)ᵀ) * kronCompl j U := by
            simp [Matrix.mul_assoc]
    have hle1 : modeRank j T ≤ modeRank j C := by
      simp only [modeRank, h1]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
    have hle2 : modeRank j C ≤ modeRank j T := by
      simp only [modeRank, h2]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
    rw [← hT j]
    exact le_antisymm hle2 hle1
  exact ⟨⟨C, U, hUorth, hreconstruct, hcore_rank⟩⟩


end TensorBasics
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
