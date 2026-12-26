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

public import Papers.tucker_crlb.Part01

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
2)

Part 2 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section TensorBasics
variable {m : ℕ} {d : Fin m → ℕ}

/-- Every orthonormal Tucker decomposition preserves `σ_min`: `σ_min(T) ≤ ‖C_{(j)}ᵀ v‖₂ / ‖v‖₂`. -/
lemma sigmaMin_le_core_mulVec {r : Fin m → ℕ} (hm : 0 < m) {T : Tensor d}
    (td : TuckerDecomp r T) (j : Fin m) (v : Fin (r j) → ℝ) :
    sigmaMin hm T * Real.sqrt (∑ α, v α ^ 2) ≤
      Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsmin_le : sigmaMin hm T ≤ modeMinSV j T := Finset.inf'_le _ (Finset.mem_univ j)
  let u : Fin (d j) → ℝ := (td.factor j).mulVec v
  have hunfold : modeUnfold j T = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ :=
    by
    have h := congrArg (modeUnfold j) td.reconstruct
    rw [modeUnfold_tuckerProd] at h
    exact h.symm
  have hu_mem : u ∈ LinearMap.range (modeUnfold j T).mulVecLin := by
    have hsurj : Function.Surjective (modeUnfold j td.core).mulVecLin := by
      have hfin : Module.finrank ℝ (LinearMap.range (modeUnfold j td.core).mulVecLin) =
          Module.finrank ℝ (Fin (r j) → ℝ) := by
        simpa [modeRank, matRank] using td.core_rank j
      have htop := Submodule.eq_top_of_finrank_eq hfin
      exact LinearMap.range_eq_top.mp htop
    obtain ⟨w, hw⟩ := hsurj v
    refine ⟨(kronCompl j td.factor).mulVec w, ?_⟩
    change (modeUnfold j T).mulVec ((kronCompl j td.factor).mulVec w) = u
    rw [hunfold, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    simpa [u, Matrix.mulVecLin_apply] using congrArg (td.factor j).mulVec hw
  have hu_norm : ∑ i, u i ^ 2 = ∑ α, v α ^ 2 := by
    have hdot : dotProduct u u = dotProduct v v := by
      calc dotProduct ((td.factor j).mulVec v) ((td.factor j).mulVec v)
          = dotProduct ((td.factor j)ᵀ.mulVec ((td.factor j).mulVec v)) v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (((td.factor j)ᵀ * td.factor j).mulVec v) v := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct v v := by rw [td.orthonormal j, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hMTu_norm : ∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2 =
      ∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2 := by
    have hvec : (modeUnfold j T)ᵀ.mulVec u =
        (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec v) := by
      rw [hunfold]
      simp only [u, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
      rw [td.orthonormal j, Matrix.mul_one]
    rw [hvec]
    set z := (modeUnfold j td.core)ᵀ.mulVec v
    have hdot : dotProduct ((kronCompl j td.factor).mulVec z) ((kronCompl j td.factor).mulVec z) =
        dotProduct z z := by
      calc dotProduct ((kronCompl j td.factor).mulVec z) ((kronCompl j td.factor).mulVec z)
          = dotProduct ((kronCompl j td.factor)ᵀ.mulVec ((kronCompl j td.factor).mulVec z)) z := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (((kronCompl j td.factor)ᵀ * kronCompl j td.factor).mulVec z) z := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct z z := by
            rw [kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  calc sigmaMin hm T * Real.sqrt (∑ α, v α ^ 2)
      ≤ modeMinSV j T * Real.sqrt (∑ α, v α ^ 2) :=
        mul_le_mul_of_nonneg_right hsmin_le (Real.sqrt_nonneg _)
    _ = modeMinSV j T * Real.sqrt (∑ i, u i ^ 2) := by rw [hu_norm]
    _ ≤ Real.sqrt (∑ b, ((modeUnfold j T)ᵀ.mulVec u b) ^ 2) := modeMinSV_le_mulVec j T u hu_mem
    _ = Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2) := by rw [hMTu_norm]

/-- Row-wise coercivity: `σ_min(T)² ‖M‖_F² ≤ ‖M C_{(j)}‖_F²` for any matrix `M`. -/
lemma sigmaMin_sq_mul_matFrobSq_le {r : Fin m → ℕ} {α : Type*} [Fintype α]
    (hm : 0 < m) {T : Tensor d} (td : TuckerDecomp r T) (j : Fin m)
    (M : Matrix α (Fin (r j)) ℝ) (hsmin : 0 ≤ sigmaMin hm T) :
    sigmaMin hm T ^ 2 * matFrobSq M ≤ matFrobSq (M * modeUnfold j td.core) := by
  simp only [matFrobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hrow := sigmaMin_le_core_mulVec hm td j (fun k => M a k)
  have hsq : (sigmaMin hm T * Real.sqrt (∑ k, M a k ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec (fun k => M a k) β) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hsmin (Real.sqrt_nonneg _)) hrow 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum] at hsq
  refine hsq.trans_eq ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]

end TensorBasics

/-! ## Section 2: Geometric Tangent Space, Second Fundamental Form, Minimality, and Curvature
Bounds -/

section CalculusHelpers

/-- Elementary 1D derivative rules derived directly from `HasFDerivAt` / `HasDerivAt`
(so we stay strictly within the pre-built Mathlib olean cache). -/
lemma hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.add hg using 1
  ext; simp

lemma hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.sub hg using 1
  ext; simp

lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.mul hg using 1
  ext; simp; ring

lemma hasDerivAt_const_mul' (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  simpa using hasDerivAt_mul' (hasDerivAt_const x c) hf

lemma hasDerivAt_pi' {ι : Type*} {f : ℝ → (ι → ℝ)} {f' : ι → ℝ} {x : ℝ} :
    HasDerivAt f f' x ↔ ∀ i, HasDerivAt (fun t => f t i) (f' i) x := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext t; simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
  simp_rw [hasDerivAt_iff_hasFDerivAt]

lemma contDiff_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_deriv' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := by
  have hEq : deriv f = fun x => fderiv ℝ f x 1 := by ext x; rfl
  rw [hEq]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

lemma contDiffAt_deriv' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n + 1) f x) :
    ContDiffAt ℝ n (deriv f) x := by
  have hEq : deriv f = fun t => fderiv ℝ f t 1 := by ext t; rfl
  rw [hEq]
  exact (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma hasDerivAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact hasDerivAt_add' (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hmul := hasDerivAt_mul' h1 h2
      convert hmul using 1
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      have herase : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hia
      rw [herase, Finset.prod_insert (by simp [ha])]
      ring

/-- Second derivative of a product `f * g` at `0` when `f 0 = 0` and `g 0 = 0` equals `2 * f' 0 *
g' 0`. -/
lemma hasDerivAt_deriv_mul_of_zero {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun t => deriv (fun s => f s * g s) t) (2 * deriv f 0 * deriv g 0) 0 := by
  have hfg_diff : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 f t :=
      (hf.of_le (by norm_num)).eventually (by decide)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 g t :=
      (hg.of_le (by norm_num)).eventually (by decide)
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht1.differentiableAt (by norm_num), ht2.differentiableAt (by norm_num)⟩
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s => f s * g s) t = deriv f t * g t + f t * deriv g t := by
    filter_upwards [hfg_diff] with t ⟨htf, htg⟩
    exact (hasDerivAt_mul' htf.hasDerivAt htg.hasDerivAt).deriv
  have hderiv_f : DifferentiableAt ℝ (deriv f) 0 :=
    (contDiffAt_deriv' (n := 1) (hf.of_le (by norm_num))).differentiableAt (by norm_num)
  have hderiv_g : DifferentiableAt ℝ (deriv g) 0 :=
    (contDiffAt_deriv' (n := 1) (hg.of_le (by norm_num))).differentiableAt (by norm_num)
  have hf1 : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g 0 := hg.differentiableAt (by norm_num)
  have hsum : HasDerivAt (fun t => deriv f t * g t + f t * deriv g t)
      ((deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0) +
       (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) 0 :=
    hasDerivAt_add' (hasDerivAt_mul' hderiv_f.hasDerivAt hg1.hasDerivAt)
      (hasDerivAt_mul' hf1.hasDerivAt hderiv_g.hasDerivAt)
  rw [hf0, hg0] at hsum
  have hval : (deriv (deriv f) 0 * 0 + deriv f 0 * deriv g 0) +
      (deriv f 0 * deriv g 0 + 0 * deriv (deriv g) 0) = 2 * deriv f 0 * deriv g 0 := by ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq hderiv_ev

end CalculusHelpers

section TuckerGeometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- Smooth curve `γ : ℝ → Tensor d` staying in the Tucker manifold `M_r` on a neighborhood of `0`
with basepoint `γ 0 = T₀`. -/
def IsSmoothCurveIn (r : Fin m → ℕ) (T₀ : Tensor d) (γ : ℝ → Tensor d) : Prop :=
  ContDiff ℝ ⊤ γ ∧ γ 0 = T₀ ∧ ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ tuckerManifold r

/-- Geometric tangent set of `M_r` at `T₀`: velocities `γ'(0)` of smooth curves in `M_r`. -/
def geometricTangentSet (r : Fin m → ℕ) (T₀ : Tensor d) : Set (Tensor d) :=
  { V : Tensor d | ∃ γ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ ∧ HasDerivAt γ V 0 }

/-- Unique Tucker tangent-space gauge `(dC, dU₁, ..., dUₘ)` with `U_jᵀ dU_j = 0`. -/
structure TangentGauge {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) where
  /-- Tangent variation `dC` of the core tensor. -/
  dCore : Tensor r
  /-- Tangent variation `dU_j` of the mode-`j` factor matrix. -/
  dFactor : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ
  orth : ∀ j : Fin m, (td.factor j)ᵀ * dFactor j = 0

/-- Map a tangent gauge `(dC, dU)` to its ambient tangent tensor
`dC × U + ∑_j C ×_j dU_j ×_{k ≠ j} U_k`. -/
def gaugeToTangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : Tensor d :=
  tuckerProd g.dCore td.factor +
    ∑ j : Fin m, tuckerProd td.core (Function.update td.factor j (g.dFactor j))

/-- Zero tangent gauge. -/
def TangentGauge.zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) :
    TangentGauge td where
  dCore := 0
  dFactor := fun _ => 0
  orth := fun j => by simp

/-- Sum of two tangent gauges. -/
def TangentGauge.add {r : Fin m → ℕ} {T₀ : Tensor d} {td : TuckerDecomp r T₀}
    (g₁ g₂ : TangentGauge td) : TangentGauge td where
  dCore := g₁.dCore + g₂.dCore
  dFactor := fun j => g₁.dFactor j + g₂.dFactor j
  orth := fun j => by rw [Matrix.mul_add, g₁.orth j, g₂.orth j, add_zero]

/-- Difference of two tangent gauges. -/
def TangentGauge.sub {r : Fin m → ℕ} {T₀ : Tensor d} {td : TuckerDecomp r T₀}
    (g₁ g₂ : TangentGauge td) : TangentGauge td where
  dCore := g₁.dCore - g₂.dCore
  dFactor := fun j => g₁.dFactor j - g₂.dFactor j
  orth := fun j => by rw [Matrix.mul_sub, g₁.orth j, g₂.orth j, sub_self]

/-- Scalar multiple of a tangent gauge. -/
def TangentGauge.smul {r : Fin m → ℕ} {T₀ : Tensor d} {td : TuckerDecomp r T₀}
    (c : ℝ) (g : TangentGauge td) : TangentGauge td where
  dCore := c • g.dCore
  dFactor := fun j => c • g.dFactor j
  orth := fun j => by rw [Matrix.mul_smul, g.orth j, smul_zero]

lemma gaugeToTangent_zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) :
    gaugeToTangent td (TangentGauge.zero td) = 0 := by
  simp [gaugeToTangent, TangentGauge.zero, tuckerProd_zero_core, tuckerProd_update_zero]

lemma gaugeToTangent_add {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    gaugeToTangent td (g₁.add g₂) = gaugeToTangent td g₁ + gaugeToTangent td g₂ := by
  simp only [gaugeToTangent, TangentGauge.add, tuckerProd_add_core, tuckerProd_update_add,
    Finset.sum_add_distrib]
  abel

lemma gaugeToTangent_smul {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (c : ℝ) (g : TangentGauge td) :
    gaugeToTangent td (g.smul c) = c • gaugeToTangent td g := by
  simp only [gaugeToTangent, TangentGauge.smul, tuckerProd_smul_core, tuckerProd_update_smul,
    Finset.smul_sum, smul_add]

lemma gaugeToTangent_sub {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    gaugeToTangent td (g₁.sub g₂) = gaugeToTangent td g₁ - gaugeToTangent td g₂ := by
  have h : g₁.sub g₂ = g₁.add (g₂.smul (-1)) := by
    cases g₁; cases g₂
    simp only [TangentGauge.sub, TangentGauge.add, TangentGauge.smul, sub_eq_add_neg, neg_one_smul]
  rw [h, gaugeToTangent_add, gaugeToTangent_smul, neg_one_smul, sub_eq_add_neg]

/-- Explicit Tucker tangent subspace `T_{T₀} M_r` associated with a Tucker decomposition `td`. -/
def tuckerTangentSubspace {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) :
    Submodule ℝ (Tensor d) where
  carrier := { V | ∃ g : TangentGauge td, gaugeToTangent td g = V }
  add_mem' := by
    rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    exact ⟨g₁.add g₂, gaugeToTangent_add td g₁ g₂⟩
  zero_mem' := ⟨TangentGauge.zero td, gaugeToTangent_zero td⟩
  smul_mem' := by
    rintro c _ ⟨g, rfl⟩
    exact ⟨g.smul c, gaugeToTangent_smul td c g⟩

lemma frobNormSq_tuckerProd_update {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (Fin (r j)) ℝ) :
    frobNormSq (tuckerProd td.core (Function.update td.factor j M)) =
      matFrobSq (M * modeUnfold j td.core) := by
  rw [frobNormSq_eq_matFrobSq j, modeUnfold_tuckerProd]
  have hup : Function.update td.factor j M j = M := Function.update_self j M td.factor
  have hkron : kronCompl j (Function.update td.factor j M) = kronCompl j td.factor := by
    ext b β
    simp only [kronCompl]
    exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
  rw [hup, hkron]
  set A := M * modeUnfold j td.core
  set K := kronCompl j td.factor
  have hK : Kᵀ * K = 1 := kronCompl_transpose_mul_self j td.factor td.orthonormal
  simp only [matFrobSq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdot : dotProduct (K.mulVec (fun β => A a β)) (K.mulVec (fun β => A a β)) =
      dotProduct (fun β => A a β) (fun β => A a β) := by
    calc dotProduct (K.mulVec (fun β => A a β)) (K.mulVec (fun β => A a β))
        = dotProduct (Kᵀ.mulVec (K.mulVec (fun β => A a β))) (fun β => A a β) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct ((Kᵀ * K).mulVec (fun β => A a β)) (fun β => A a β) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct (fun β => A a β) (fun β => A a β) := by rw [hK, Matrix.one_mulVec]
  have hlhs : ∑ b : ModeComplIdx d j, (A * Kᵀ) a b ^ 2 =
      dotProduct (K.mulVec (fun β => A a β)) (K.mulVec (fun β => A a β)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsum : ∑ x : ModeComplIdx r j, A a x * K b x =
        ∑ x : ModeComplIdx r j, K b x * A a x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum]
  rw [hlhs, hdot]
  simp [dotProduct, sq]

lemma frobInner_gaugeToTangent_orth_core_factor {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (dC : Tensor r) (j : Fin m)
    (dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ) (horth : (td.factor j)ᵀ * dUj = 0) :
    frobInner (tuckerProd dC td.factor) (tuckerProd td.core (Function.update td.factor j dUj)) =
      0 :=
  frobInner_tuckerProd_eq_zero_of_orth dC td.factor td.core (Function.update td.factor j dUj) j
    (by simpa [Function.update_self] using horth)

lemma frobInner_gaugeToTangent_orth_factors {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) {j ℓ : Fin m} (hjℓ : j ≠ ℓ)
    (dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ) (dUℓ : Matrix (Fin (d ℓ)) (Fin (r ℓ)) ℝ)
    (horth_j : (td.factor j)ᵀ * dUj = 0) :
    frobInner (tuckerProd td.core (Function.update td.factor j dUj))
      (tuckerProd td.core (Function.update td.factor ℓ dUℓ)) = 0 := by
  refine frobInner_tuckerProd_eq_zero_of_orth td.core (Function.update td.factor j dUj)
    td.core (Function.update td.factor ℓ dUℓ) j ?_
  rw [Function.update_self, Function.update_of_ne hjℓ]
  have hT := congrArg Matrix.transpose horth_j
  simpa [Matrix.transpose_mul] using hT

/-- Exact orthogonal-block Frobenius norm identity for Tucker tangent vectors:
`‖V‖_F² = ‖dC‖_F² + ∑_j ‖dU_j C_{(j)}‖_F²`. -/
lemma frobNormSq_gaugeToTangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) :
    frobNormSq (gaugeToTangent td g) =
      frobNormSq g.dCore + ∑ j : Fin m, matFrobSq (g.dFactor j * modeUnfold j td.core) := by
  rw [gaugeToTangent, frobNormSq_add]
  have hcross : frobInner (tuckerProd g.dCore td.factor)
      (∑ j : Fin m, tuckerProd td.core (Function.update td.factor j (g.dFactor j))) = 0 := by
    rw [frobInner_sum_right]
    exact Finset.sum_eq_zero fun j _ =>
      frobInner_gaugeToTangent_orth_core_factor td g.dCore j (g.dFactor j) (g.orth j)
  have hcore : frobNormSq (tuckerProd g.dCore td.factor) = frobNormSq g.dCore :=
    frobInner_tuckerProd_orthonormal g.dCore g.dCore td.factor td.orthonormal
  have hfactors :
    frobNormSq (∑ j : Fin m, tuckerProd td.core (Function.update td.factor j (g.dFactor j))) =
      ∑ j : Fin m, matFrobSq (g.dFactor j * modeUnfold j td.core) := by
    rw [frobNormSq, frobInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_sum_right, Finset.sum_eq_single j]
    · exact frobNormSq_tuckerProd_update td j (g.dFactor j)
    · intro ℓ _ hℓj
      exact frobInner_gaugeToTangent_orth_factors td hℓj.symm (g.dFactor j) (g.dFactor ℓ) (g.orth j)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hcross, hcore, hfactors]
  ring

/-- Uniqueness of tangent gauge for every `V ∈ tuckerTangentSubspace td`. -/
lemma gaugeToTangent_injective {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    {g₁ g₂ : TangentGauge td} (heq : gaugeToTangent td g₁ = gaugeToTangent td g₂) :
    g₁.dCore = g₂.dCore ∧ ∀ j, g₁.dFactor j = g₂.dFactor j := by
  have hdiff : gaugeToTangent td (g₁.sub g₂) = 0 := by
    rw [gaugeToTangent_sub, heq, sub_self]
  have hns : frobNormSq (g₁.sub g₂).dCore +
      ∑ j : Fin m, matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) = 0 := by
    rw [← frobNormSq_gaugeToTangent td (g₁.sub g₂), hdiff]
    simp [frobNormSq, frobInner_zero_left]
  have hcore0 : frobNormSq (g₁.sub g₂).dCore = 0 := by
    have h1 := frobNormSq_nonneg (g₁.sub g₂).dCore
    have h2 : 0 ≤ ∑ j : Fin m, matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) :=
      Finset.sum_nonneg fun _ _ => matFrobSq_nonneg _
    linarith
  have hsum0 : ∑ j : Fin m, matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) = 0 := by
    linarith
  have hdC : g₁.dCore = g₂.dCore :=
    sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hcore0)
  have hsmin_pos : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  refine ⟨hdC, fun j => ?_⟩
  have hj0 : matFrobSq ((g₁.sub g₂).dFactor j * modeUnfold j td.core) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      matFrobSq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
  have hcoerc := sigmaMin_sq_mul_matFrobSq_le hm td j ((g₁.sub g₂).dFactor j) hsmin_pos.le
  rw [hj0] at hcoerc
  have hM0 : matFrobSq ((g₁.sub g₂).dFactor j) = 0 := by
    have hnn := matFrobSq_nonneg ((g₁.sub g₂).dFactor j)
    nlinarith [sq_pos_of_pos hsmin_pos]
  ext a α
  have ha0 : ∑ β : Fin (r j), ((g₁.sub g₂).dFactor j a β) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
      hM0 a (Finset.mem_univ a)
  have hα0 : ((g₁.sub g₂).dFactor j a α) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha0 α (Finset.mem_univ α)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hα0)

/-! ### Perturbation Membership in `M_r` and Explicit Polynomial Curves/Surfaces -/

/-- General perturbation lemma: if `‖ΔC‖_F < σ_min(T₀)` and `U_jᵀ ΔU_j = 0` for all `j`,
then `(C + ΔC) ×_j (U_j + ΔU_j) ∈ M_r`. -/
lemma tuckerProd_perturb_mem_tuckerManifold {r : Fin m → ℕ} (hm : 0 < m)
    {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (ΔC : Tensor r) (ΔU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hΔC : frobNorm ΔC < sigmaMin hm T₀)
    (hΔU : ∀ j : Fin m, (td.factor j)ᵀ * ΔU j = 0) :
    tuckerProd (td.core + ΔC) (fun j => td.factor j + ΔU j) ∈ tuckerManifold r := by
  let W : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ := fun j => td.factor j + ΔU j
  -- Each W j has a left inverse L j = (W_jᵀ W_j)⁻¹ W_jᵀ
  have hleft_inv : ∀ j : Fin m, ∃ L : Matrix (Fin (r j)) (Fin (d j)) ℝ, L * W j = 1 := by
    intro j
    let G : Matrix (Fin (r j)) (Fin (r j)) ℝ := (W j)ᵀ * W j
    have hG_eq : G = 1 + (ΔU j)ᵀ * ΔU j := by
      simp only [G, W, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, td.orthonormal j,
        hΔU j]
      have hT : (ΔU j)ᵀ * td.factor j = 0 := by
        have h := congrArg Matrix.transpose (hΔU j)
        simpa [Matrix.transpose_mul] using h
      rw [hT, zero_add, add_zero]
    have hG_inj : Function.Injective G.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdot : dotProduct v (G.mulVec v) = 0 := by
        change dotProduct v (G.mulVecLin v) = 0; rw [hv, dotProduct_zero]
      have hge : dotProduct v v ≤ dotProduct v (G.mulVec v) := by
        rw [hG_eq, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
        have hnn : 0 ≤ dotProduct v (((ΔU j)ᵀ * ΔU j).mulVec v) := by
          have heq : dotProduct v (((ΔU j)ᵀ * ΔU j).mulVec v) =
              dotProduct ((ΔU j).mulVec v) ((ΔU j).mulVec v) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
          rw [heq]
          exact dotProduct_self_nonneg _
        linarith
      exact (dotProduct_self_eq_zero_iff v).mp (le_antisymm (hdot ▸ hge) (dotProduct_self_nonneg v))
    have hG_bij : Function.Bijective G.mulVecLin :=
      ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩
    let Ginv : Matrix (Fin (r j)) (Fin (r j)) ℝ :=
      LinearMap.toMatrix' (LinearEquiv.ofBijective G.mulVecLin hG_bij).symm.toLinearMap
    have hGinvG : Ginv * G = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      change (Ginv * G).mulVecLin v = (1 : Matrix (Fin (r j)) (Fin (r j)) ℝ).mulVecLin v
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.comp_apply, LinearMap.id_apply]
      have h1 : Ginv.mulVecLin =
        (LinearEquiv.ofBijective G.mulVecLin hG_bij).symm.toLinearMap :=
        LinearMap.mulVecLin_toMatrix' _
      rw [h1]
      exact (LinearEquiv.ofBijective G.mulVecLin hG_bij).symm_apply_apply v
    refine ⟨Ginv * (W j)ᵀ, ?_⟩
    rw [Matrix.mul_assoc, hGinvG]
  choose L hL using hleft_inv
  -- Show modeRank j (tuckerProd (C + ΔC) W) = modeRank j (C + ΔC) = r j
  intro j
  let KL : Matrix (ModeComplIdx r j) (ModeComplIdx d j) ℝ :=
    fun α b => ∏ k : {k : Fin m // k ≠ j}, L k.val (α k) (b k)
  have hKL : KL * kronCompl j W = 1 := by
    ext α β
    rw [Matrix.mul_apply]
    simp only [KL, kronCompl]
    have h1 : ∀ b : ModeComplIdx d j,
        (∏ k : {k : Fin m // k ≠ j}, L k.val (α k) (b k)) *
        (∏ k : {k : Fin m // k ≠ j}, W k.val (b k) (β k)) =
        ∏ k : {k : Fin m // k ≠ j}, (L k.val (α k) (b k) * W k.val (b k) (β k)) :=
      fun b => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    rw [(Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (i : Fin (d k.val)) =>
      L k.val (α k) i * W k.val i (β k))).symm]
    have hmul : ∀ k : {k : Fin m // k ≠ j},
        ∑ i : Fin (d k.val), L k.val (α k) i * W k.val i (β k) =
          (1 : Matrix (Fin (r k.val)) (Fin (r k.val)) ℝ) (α k) (β k) := by
      intro k
      have hk := congrFun (congrFun (hL k.val) (α k)) (β k)
      simpa [Matrix.mul_apply] using hk
    simp_rw [hmul]
    by_cases h : α = β
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      obtain ⟨k, hk⟩ : ∃ k, α k ≠ β k := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
  have h1 : modeUnfold j (tuckerProd (td.core + ΔC) W) =
      W j * modeUnfold j (td.core + ΔC) * (kronCompl j W)ᵀ :=
    modeUnfold_tuckerProd (td.core + ΔC) W j
  have h2 : modeUnfold j (td.core + ΔC) =
      L j * modeUnfold j (tuckerProd (td.core + ΔC) W) * KLᵀ := by
    rw [h1]
    have hKT : (kronCompl j W)ᵀ * KLᵀ = 1 := by
      rw [← Matrix.transpose_mul, hKL, Matrix.transpose_one]
    calc modeUnfold j (td.core + ΔC)
        = (1 : Matrix (Fin (r j)) (Fin (r j)) ℝ) * modeUnfold j (td.core + ΔC) *
            (1 : Matrix (ModeComplIdx r j) (ModeComplIdx r j) ℝ) := by simp
      _ = (L j * W j) * modeUnfold j (td.core + ΔC) * ((kronCompl j W)ᵀ * KLᵀ) := by
          rw [hL j, hKT]
      _ = L j * (W j * modeUnfold j (td.core + ΔC) * (kronCompl j W)ᵀ) * KLᵀ := by
          simp [Matrix.mul_assoc]
  have hrank_eq : modeRank j (tuckerProd (td.core + ΔC) W) = modeRank j (td.core + ΔC) := by
    refine le_antisymm ?_ ?_
    · simp only [modeRank, h1]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
    · simp only [modeRank, h2]
      exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)
  rw [hrank_eq]
  -- Show modeRank j (td.core + ΔC) = r j by showing range (modeUnfold j (td.core + ΔC)).mulVecLin
  -- = ⊤
  let M := modeUnfold j (td.core + ΔC)
  have hrange_top : LinearMap.range M.mulVecLin = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x : Fin (r j) → ℝ, x ∉ LinearMap.range M.mulVecLin := by
      by_contra hall; push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨y, ⟨hy_mem, hy_orth⟩, _⟩ := exists_unique_orthProj (LinearMap.range M.mulVecLin) x
    set v := x - y
    have hv_ne : v ≠ 0 := by
      intro hv0; exact hx (sub_eq_zero.mp hv0 ▸ hy_mem)
    have hv_MT : Mᵀ.mulVec v = 0 := by
      ext β
      have hcol : (fun a => M a β) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single β 1, by
        ext a
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single β]
        · simp
        · intro γ _ hγ; simp [Pi.single_eq_of_ne hγ]
        · intro h; exact absurd (Finset.mem_univ β) h⟩
      have horth := hy_orth _ hcol
      simpa [v, Matrix.mulVec, dotProduct, mul_comm] using horth
    -- Now contradict hΔC < sigmaMin using Mᵀ v = 0 => C_{(j)}ᵀ v = -(ΔC)_{(j)}ᵀ v
    have hC_eq : (modeUnfold j td.core)ᵀ.mulVec v = -((modeUnfold j ΔC)ᵀ.mulVec v) := by
      have hadd : (modeUnfold j td.core)ᵀ.mulVec v + (modeUnfold j ΔC)ᵀ.mulVec v = 0 := by
        simpa [M, modeUnfold_add, Matrix.transpose_add, Matrix.add_mulVec] using hv_MT
      exact eq_neg_of_add_eq_zero_left hadd
    have hv_norm_pos : 0 < Real.sqrt (∑ α, v α ^ 2) := by
      refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
      intro h0
      apply hv_ne
      ext α
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        sq_nonneg _)).mp h0.symm α (Finset.mem_univ _))
    have hlb := sigmaMin_le_core_mulVec hm td j v
    have hub : Real.sqrt (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2) ≤
        frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2) := by
      have hsq : ∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2 ≤
          frobNormSq ΔC * ∑ α, v α ^ 2 := by
        rw [frobNormSq_eq_matFrobSq j, matFrobSq]
        calc ∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2
            ≤ ∑ β, (∑ α, (modeUnfold j ΔC α β) ^ 2) * (∑ α, v α ^ 2) := by
              refine Finset.sum_le_sum fun β _ => ?_
              simpa [Matrix.mulVec, dotProduct] using
                sum_mul_sq_le_sq_mul_sq_finset Finset.univ (fun α => modeUnfold j ΔC α β) v
          _ = (∑ α, ∑ β, (modeUnfold j ΔC α β) ^ 2) * (∑ α, v α ^ 2) := by
              rw [← Finset.sum_mul, Finset.sum_comm]
      have hsq' : Real.sqrt (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2) ^ 2 ≤
          (frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, frobNorm_sq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hsq
      have hnn : 0 ≤ frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2) :=
        mul_nonneg (frobNorm_nonneg ΔC) (Real.sqrt_nonneg _)
      nlinarith [Real.sqrt_nonneg (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2)]
    have heq_norm : Real.sqrt (∑ β, ((modeUnfold j td.core)ᵀ.mulVec v β) ^ 2) =
        Real.sqrt (∑ β, ((modeUnfold j ΔC)ᵀ.mulVec v β) ^ 2) := by
      congr 1
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hC_eq, Pi.neg_apply, neg_sq]
    rw [heq_norm] at hlb
    have hlt : frobNorm ΔC * Real.sqrt (∑ α, v α ^ 2) <
        sigmaMin hm T₀ * Real.sqrt (∑ α, v α ^ 2) :=
      mul_lt_mul_of_pos_right hΔC hv_norm_pos
    linarith
  change matRank M = r j
  rw [matRank, hrange_top, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Explicit polynomial curve `γ(s) = (C + s dC) ×_j (U_j + s dU_j)` through `T₀` with velocity
`V`. -/
def polyCurve {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) (s : ℝ) : Tensor d :=
  tuckerProd (td.core + s • g.dCore) (fun j => td.factor j + s • g.dFactor j)

lemma polyCurve_zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : polyCurve td g 0 = T₀ := by
  simp [polyCurve, td.reconstruct]

lemma polyCurve_contDiff {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : ContDiff ℝ ⊤ (polyCurve td g) := by
  rw [contDiff_pi]
  intro idx
  simp only [polyCurve, tuckerProd]
  refine ContDiff.sum fun α _ => ContDiff.mul ?_ ?_
  · exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · refine contDiff_finset_prod' Finset.univ fun j _ => ?_
    exact contDiff_const.add (contDiff_id.mul contDiff_const)

lemma polyCurve_hasDerivAt {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : HasDerivAt (polyCurve td g) (gaugeToTangent td g) 0 := by
  rw [hasDerivAt_pi']
  intro idx
  simp only [polyCurve, tuckerProd, gaugeToTangent, Pi.add_apply, Finset.sum_apply]
  have hterm : ∀ α : TensorIdx r,
      HasDerivAt (fun s : ℝ => (td.core α + s * g.dCore α) *
        ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j)))
        (g.dCore α * (∏ j : Fin m, td.factor j (idx j) (α j)) +
         td.core α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
           ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) 0 := by
    intro α
    have h1 : HasDerivAt (fun s : ℝ => td.core α + s * g.dCore α) (g.dCore α) 0 := by
      simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.core α))
        (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dCore α) (hasDerivAt_id (0 : ℝ)))
    have h2 : HasDerivAt (fun s : ℝ => ∏ j : Fin m,
        (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j)))
        (∑ j : Fin m, g.dFactor j (idx j) (α j) *
          ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) 0 := by
      have hp := hasDerivAt_finset_prod' Finset.univ (x := (0 : ℝ))
        (f := fun j s => td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))
        (f' := fun j => g.dFactor j (idx j) (α j))
        fun j _ => by
          simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.factor j (idx j) (α j)))
            (by
              simpa [mul_comm] using
                hasDerivAt_const_mul' (g.dFactor j (idx j) (α j)) (hasDerivAt_id (0 : ℝ)))
      simpa using hp
    simpa using hasDerivAt_mul' h1 h2
  have hsum := hasDerivAt_finset_sum' Finset.univ fun α _ => hterm α
  convert hsum using 1
  · ext t
    simp [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∏ k : Fin m, Function.update td.factor j (g.dFactor j) k (idx k) (α k) =
      g.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit]

lemma polyCurve_isSmoothCurveIn {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g : TangentGauge td) : IsSmoothCurveIn r T₀ (polyCurve td g) := by
  refine ⟨polyCurve_contDiff td g, polyCurve_zero td g, ?_⟩
  have hsmin : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  have hcont : Continuous (fun s : ℝ => |s| * frobNorm g.dCore) :=
    continuous_abs.mul continuous_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * frobNorm g.dCore < sigmaMin hm T₀ := by
    have h0 : |(0 : ℝ)| * frobNorm g.dCore < sigmaMin hm T₀ := by simpa using hsmin
    exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
  filter_upwards [hev] with s hs
  refine tuckerProd_perturb_mem_tuckerManifold hm td (s • g.dCore) (fun j => s • g.dFactor j) ?_ ?_
  · have hnorm : frobNorm (s • g.dCore) = |s| * frobNorm g.dCore := by
      rw [frobNorm, frobNormSq, frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]; rfl
    rw [hnorm]; exact hs
  · intro j; rw [Matrix.mul_smul, g.orth j, smul_zero]

/-! ### Normal-Orthogonality Characterization of `tuckerTangentSubspace` and Curve-Independence -/

/-- Projection of a tensor onto block `S ⊆ Fin m` (applying `P_j^⊥ = I - U_j U_jᵀ` on `j ∈ S`
and `P_j = U_j U_jᵀ` on `j ∉ S`). -/
def blockProj {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (S : Finset (Fin m)) (Y : Tensor d) : Tensor d :=
  fun idx => ∑ idx' : TensorIdx d, Y idx' *
    ∏ j : Fin m, (if j ∈ S then (1 - td.factor j * (td.factor j)ᵀ)
                  else (td.factor j * (td.factor j)ᵀ)) (idx j) (idx' j)

lemma sum_blockProj {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) (Y : Tensor d) :
    ∑ S : Finset (Fin m), blockProj td S Y = Y := by
  ext idx
  simp only [Finset.sum_apply, blockProj]
  rw [Finset.sum_comm]
  have hinner : ∀ idx' : TensorIdx d,
      ∑ S : Finset (Fin m), Y idx' *
        ∏ j : Fin m, (if j ∈ S then (1 - td.factor j * (td.factor j)ᵀ)
                      else (td.factor j * (td.factor j)ᵀ)) (idx j) (idx' j) =
      Y idx' * ∏ j : Fin m, (1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) (idx j) (idx' j) := by
    intro idx'
    rw [← Finset.mul_sum]
    congr 1
    have hprod_add : ∏ j : Fin m,
        (((1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) - td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) +
         (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j)) =
        ∑ S ∈ Finset.univ.powerset,
          (∏ j ∈ S,
            ((1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) -
            td.factor j * (td.factor j)ᵀ) (idx j) (idx' j)) *
          (∏ j ∈ Finset.univ \ S, (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j)) :=
      Finset.prod_add _ _ _
    have h1 : ∀ j : Fin m,
        ((1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) - td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) +
        (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) =
        (1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) (idx j) (idx' j) := by
      intro j; simp [Matrix.sub_apply]
    simp_rw [h1] at hprod_add
    rw [hprod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
    have hf1 : Finset.filter (fun j => j ∈ S) Finset.univ = S := by ext j; simp
    have hf2 : Finset.filter (fun j => j ∉ S) Finset.univ = Finset.univ \ S := by ext j; simp
    rw [hf1, hf2]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by simp [hj]
    · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
  simp_rw [hinner]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro idx' _ hne
    obtain ⟨j, hj⟩ : ∃ j, idx j ≠ idx' j := by
      by_contra h; push Not at h; exact hne (funext h).symm
    have h0 : (∏ k : Fin m, (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) (idx k) (idx' k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Every tangent vector `Z ∈ tuckerTangentSubspace td` annihilates all normal test pairs `(u, w)`
where `U_jᵀ u = 0` and `mat_j(T₀) w = 0`. -/
lemma tangent_normal_orth {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    {Z : Tensor d} (hZ : Z ∈ tuckerTangentSubspace td)
    (j : Fin m) (u : Fin (d j) → ℝ) (hu : (td.factor j)ᵀ.mulVec u = 0)
    (w : ModeComplIdx d j → ℝ) (hw : (modeUnfold j T₀).mulVec w = 0) :
    dotProduct u ((modeUnfold j Z).mulVec w) = 0 := by
  rcases hZ with ⟨g, rfl⟩
  have hUnfold_T0 : modeUnfold j T₀ =
      td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
    have h := congrArg (modeUnfold j) td.reconstruct
    rw [modeUnfold_tuckerProd] at h; exact h.symm
  have hCw : (modeUnfold j td.core * (kronCompl j td.factor)ᵀ).mulVec w = 0 := by
    have h := congrArg (td.factor j)ᵀ.mulVec hw
    rw [Matrix.mulVec_zero, hUnfold_T0, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, td.orthonormal j, Matrix.one_mul] at h
    exact h
  have hterm_core : dotProduct u ((modeUnfold j (tuckerProd g.dCore td.factor)).mulVec w) = 0 := by
    rw [modeUnfold_tuckerProd, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, zero_dotProduct]
  have hterm_fac : ∀ ℓ : Fin m,
      dotProduct u
        ((modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))).mulVec w)
        = 0 := by
    intro ℓ
    rw [modeUnfold_tuckerProd]
    by_cases hℓj : ℓ = j
    · subst hℓj
      rw [Function.update_self]
      have hk : kronCompl ℓ (Function.update td.factor ℓ (g.dFactor ℓ)) = kronCompl ℓ td.factor :=
        by
        ext b β; simp only [kronCompl]
        exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
      rw [hk, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hCw, Matrix.mulVec_zero, dotProduct_zero]
    · rw [Function.update_of_ne (Ne.symm hℓj), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, zero_dotProduct]
  have hsum : modeUnfold j (gaugeToTangent td g) =
      modeUnfold j (tuckerProd g.dCore td.factor) +
        ∑ ℓ : Fin m,
          modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) := by
    ext a b
    simp [gaugeToTangent, modeUnfold, Matrix.sum_apply]
  rw [hsum, Matrix.add_mulVec, dotProduct_add, hterm_core, zero_add]
  have hmul_sum :
    (∑ ℓ : Fin m,
    modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))).mulVec w =
      ∑ ℓ : Fin m,
        (modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))).mulVec w :=
        by
    ext a
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hmul_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun ℓ _ => hterm_fac ℓ


end TuckerGeometry
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
