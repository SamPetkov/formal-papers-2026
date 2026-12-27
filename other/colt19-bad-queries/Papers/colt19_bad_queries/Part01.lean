module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic
Least Squares",
Hexagon 2612.01041v1 (3 December 2026), https://hexagonmath.org/2612.01041v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/colt19-bad-queries-lean/tree/6737e036469fe5648da26345795f108d07ab140e
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 1)

Part 1 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter

namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-! ## Section 0: Basic Vector and Matrix Helpers -/

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def normSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

/-- Squared Frobenius norm on `Matrix (Fin d) (Fin d) ℝ`. -/
def frobSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2

/-- Continuous linear map `h ↦ ∑ i, g i * h i` representing the Euclidean inner product with `g`. -/
noncomputable def dotCLM {d : ℕ} (g : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

lemma dotCLM_apply {d : ℕ} (g h : Fin d → ℝ) :
    dotCLM g h = dotProduct g h := by
  simp [dotCLM, dotProduct]

lemma normSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_eq_dotProduct {d : ℕ} (v : Fin d → ℝ) : normSq v = dotProduct v v := by
  simp [normSq, dotProduct, sq]

lemma normSq_neg {d : ℕ} (v : Fin d → ℝ) : normSq (-v) = normSq v := by
  simp [normSq]

lemma normSq_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) : normSq (c • v) = c ^ 2 * normSq v := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma normSq_add_normSq_sub {d : ℕ} (a b : Fin d → ℝ) :
    normSq (a - b) + normSq (a + b) = 2 * normSq a + 2 * normSq b := by
  simp only [normSq, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma normSq_single {d : ℕ} (r : Fin d) (c : ℝ) :
    normSq (Pi.single r c : Fin d → ℝ) = c ^ 2 := by
  simp [normSq, Pi.single_apply]

lemma frobSq_eq_sum_col_normSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobSq A = ∑ r : Fin d, normSq (A *ᵥ Pi.single r (1 : ℝ)) := by
  unfold frobSq normSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Standard Rademacher sign `{false ↦ -1, true ↦ +1}`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

lemma radSign_sq (b : Bool) : (radSign b) ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

lemma sum_bool_radSign : ∑ b : Bool, radSign b = 0 := by
  simp [radSign]

/-- Canonical `HasFDerivAt` for the isotropic quadratic plus linear perturbation
`v ↦ (λ / 2) ∑ i (v i - w* i)^2 - ∑ i a i * v i`. -/
lemma hasFDerivAt_quad_sub_linear {d : ℕ} (lam : ℝ) (wStar a : Fin d → ℝ) (w : Fin d → ℝ) :
    HasFDerivAt
      (fun v : Fin d → ℝ => (lam / 2) * ∑ i : Fin d, (v i - wStar i) ^ 2 - ∑ i : Fin d, a i * v i)
      (dotCLM (fun i : Fin d => lam * (w i - wStar i) - a i)) w := by
  have h1 : ∀ i : Fin d,
      HasFDerivAt (fun v : Fin d → ℝ => (lam / 2) * (v i - wStar i) ^ 2 - a i * v i)
        ((lam * (w i - wStar i) - a i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) w := by
    intro i
    have hproj : HasFDerivAt (fun v : Fin d → ℝ => v i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
    have hsub := hproj.sub_const (wStar i)
    have hpow := hsub.pow 2
    have hmul1 := hpow.const_mul (lam / 2)
    have hmul2 := hproj.const_mul (a i)
    have hdiff := hmul1.sub hmul2
    convert hdiff using 1
    ext h
    change (lam * (w i - wStar i) - a i) * h i =
      (lam / 2) * (((2 : ℕ) • (w i - wStar i) ^ (2 - 1)) * h i) - a i * h i
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i
  have hfun : (fun v : Fin d → ℝ =>
      (lam / 2) * ∑ i : Fin d, (v i - wStar i) ^ 2 - ∑ i : Fin d, a i * v i) =
      (fun v : Fin d → ℝ => ∑ i : Fin d, ((lam / 2) * (v i - wStar i) ^ 2 - a i * v i)) := by
    ext v
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hfun]
  exact hsum

/-- Convexity of the shifted isotropic quadratic `v ↦ (lam / 2) * normSq (v - wStar) + c`
when `0 ≤ lam`. -/
lemma convexOn_iso_quad {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (wStar : Fin d → ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun v : Fin d → ℝ => (lam / 2) * normSq (v - wStar) + c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, normSq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have hpt : ∀ i : Fin d,
      (a * x i + b * y i - wStar i) ^ 2 ≤
        a * (x i - wStar i) ^ 2 + b * (y i - wStar i) ^ 2 := by
    intro i
    have hdiff :
        a * (x i - wStar i) ^ 2 + b * (y i - wStar i) ^ 2 -
          (a * x i + b * y i - wStar i) ^ 2 = a * b * (x i - y i) ^ 2 := by
      have : a * x i + b * y i - wStar i =
          a * (x i - wStar i) + b * (y i - wStar i) := by
        calc
          a * x i + b * y i - wStar i = a * x i + b * y i - (a + b) * wStar i := by
            rw [hab, one_mul]
          _ = a * (x i - wStar i) + b * (y i - wStar i) := by ring
      rw [this]
      have h1 : a - a ^ 2 = a * b := by nlinarith
      have h2 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    have hnn : 0 ≤ a * b * (x i - y i) ^ 2 := by positivity
    linarith
  have hsum : ∑ i : Fin d, (a * x i + b * y i - wStar i) ^ 2 ≤
      a * (∑ i : Fin d, (x i - wStar i) ^ 2) + b * (∑ i : Fin d, (y i - wStar i) ^ 2) := by
    calc
      ∑ i : Fin d, (a * x i + b * y i - wStar i) ^ 2
        ≤ ∑ i : Fin d, (a * (x i - wStar i) ^ 2 + b * (y i - wStar i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = a * (∑ i : Fin d, (x i - wStar i) ^ 2) +
          b * (∑ i : Fin d, (y i - wStar i) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmul : (lam / 2) * ∑ i : Fin d, (a * x i + b * y i - wStar i) ^ 2 ≤
      (lam / 2) * (a * (∑ i : Fin d, (x i - wStar i) ^ 2) +
        b * (∑ i : Fin d, (y i - wStar i) ^ 2)) :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

/-! ## Section 1: Authoritative Problem Formulation -/

/-- A stochastic convex optimization instance `(F, D)` on `ℝ^d` with finite-support oracle
distribution `D` over `Xi`, sample loss `f(w; ξ)`, genuine sample gradient `∇f(w; ξ)`,
convex expected objective `F(w) = 𝔼_{ξ∼D}[f(w; ξ)]`, and global minimizer `w*`. -/
structure StochConvexProblem (d : ℕ) where
  /-- Field `Xi` of `StochConvexProblem`. -/
  Xi : Type
  [instFintype : Fintype Xi]
  /-- Field `prob` of `StochConvexProblem`. -/
  prob : Xi → ℝ
  prob_nonneg : ∀ ξ, 0 ≤ prob ξ
  prob_sum : ∑ ξ, prob ξ = 1
  /-- Field `f` of `StochConvexProblem`. -/
  f : (Fin d → ℝ) → Xi → ℝ
  /-- Field `gradSample` of `StochConvexProblem`. -/
  gradSample : (Fin d → ℝ) → Xi → (Fin d → ℝ)
  hasFDeriv_f : ∀ ξ w, HasFDerivAt (fun v => f v ξ) (dotCLM (gradSample w ξ)) w
  /-- Field `wStar` of `StochConvexProblem`. -/
  wStar : Fin d → ℝ
  convex_F : ConvexOn ℝ Set.univ (fun w => ∑ ξ, prob ξ * f w ξ)
  is_minimizer : ∀ w, (∑ ξ, prob ξ * f wStar ξ) ≤ (∑ ξ, prob ξ * f w ξ)

attribute [instance] StochConvexProblem.instFintype

/-- Expected objective `F(w) = 𝔼_{ξ∼D}[f(w; ξ)]`. -/
def StochConvexProblem.F {d : ℕ} (P : StochConvexProblem d) (w : Fin d → ℝ) : ℝ :=
  ∑ ξ : P.Xi, P.prob ξ * P.f w ξ

/-- Expected excess risk `F(w) - F(w*) ≥ 0`. -/
def StochConvexProblem.excess {d : ℕ} (P : StochConvexProblem d) (w : Fin d → ℝ) : ℝ :=
  P.F w - P.F P.wStar

lemma StochConvexProblem.excess_nonneg {d : ℕ} (P : StochConvexProblem d) (w : Fin d → ℝ) :
    0 ≤ P.excess w :=
  sub_nonneg.mpr (P.is_minimizer w)

/-- Expected gradient `∇F(w) = 𝔼_{ξ∼D}[∇f(w; ξ)]`. -/
def StochConvexProblem.gradObj {d : ℕ} (P : StochConvexProblem d) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ ξ : P.Xi, P.prob ξ * P.gradSample w ξ i

/-- Canonical stochastic least-squares / quadratic SCO problem class `P_LS(μ, L, D, σ)`
(Ge et al. COLT 2019, Assumption (3)) on `ℝ^d`:
all orthogonally diagonalizable symmetric positive-definite Hessians `H = Qᵀ diag(eig) Q`
with `0 < eig_i`, `μ ≤ eig_i ≤ L`, minimizer `‖w*‖₂ ≤ D`, and unbiased additive-noise
stochastic gradient `∇f(w; ξ) = H (w - w*) - ε(ξ)` with `𝔼[ε] = 0` and
`𝔼[⟨ε, v⟩²] ≤ σ² ⟨v, H v⟩` for all `v ∈ ℝ^d`. -/
def InLSClass (d : ℕ) (μ L D σ : ℝ) (P : StochConvexProblem d) : Prop :=
  ∃ (H Q : Matrix (Fin d) (Fin d) ℝ) (eig : Fin d → ℝ) (eps : P.Xi → Fin d → ℝ),
    Q.transpose * Q = 1 ∧
    Q * Q.transpose = 1 ∧
    (∀ i, 0 < eig i ∧ μ ≤ eig i ∧ eig i ≤ L) ∧
    H = Q.transpose * Matrix.diagonal eig * Q ∧
    normSq P.wStar ≤ D ^ 2 ∧
    (∀ w, P.excess w = (1 / 2) * dotProduct (w - P.wStar) (H *ᵥ (w - P.wStar))) ∧
    (∀ w ξ, P.gradSample w ξ = H *ᵥ (w - P.wStar) - eps ξ) ∧
    (∀ i, ∑ ξ : P.Xi, P.prob ξ * eps ξ i = 0) ∧
    (∀ v : Fin d → ℝ,
      ∑ ξ : P.Xi, P.prob ξ * (dotProduct (eps ξ) v) ^ 2 ≤ σ ^ 2 * dotProduct v (H *ᵥ v))

/-- Probability of an i.i.d. `t`-step oracle trajectory `ξs : Fin t → P.Xi`. -/
def trajProb {d : ℕ} (P : StochConvexProblem d) (t : ℕ) (ξs : Fin t → P.Xi) : ℝ :=
  ∏ j : Fin t, P.prob (ξs j)

lemma trajProb_nonneg {d : ℕ} (P : StochConvexProblem d) (t : ℕ) (ξs : Fin t → P.Xi) :
    0 ≤ trajProb P t ξs :=
  Finset.prod_nonneg fun j _ => P.prob_nonneg (ξs j)

lemma sum_trajProb {d : ℕ} (P : StochConvexProblem d) (t : ℕ) :
    ∑ ξs : Fin t → P.Xi, trajProb P t ξs = 1 := by
  unfold trajProb
  rw [← Fintype.prod_sum]
  simp [P.prob_sum]

/-- A deterministic adaptive first-order algorithm making `t` oracle queries in `ℝ^d`
and outputting an `F_t`-measurable point `ŵ_t ∈ ℝ^d`. -/
structure FirstOrderAlgorithm (d t : ℕ) where
  /-- Field `query` of `FirstOrderAlgorithm`. -/
  query : ∀ k : Fin t, (Fin k.val → Fin d → ℝ) → (Fin d → ℝ)
  /-- Field `output` of `FirstOrderAlgorithm`. -/
  output : (Fin t → Fin d → ℝ) → (Fin d → ℝ)

/-- Observed gradients up to step `n ≤ t` when running `A` on `P` along trajectory `ξs`. -/
def execGrads {d t : ℕ} (A : FirstOrderAlgorithm d t) (P : StochConvexProblem d)
    (ξs : Fin t → P.Xi) : ∀ n : ℕ, n ≤ t → (Fin n → Fin d → ℝ)
  | 0, _ => Fin.elim0
  | n + 1, hn =>
      let prev := execGrads A P ξs n (Nat.le_of_succ_le hn)
      let k : Fin t := ⟨n, hn⟩
      let w_k := A.query k prev
      let g_k := P.gradSample w_k (ξs k)
      Fin.snoc prev g_k

/-- Output `ŵ_t` produced by deterministic algorithm `A` on `P` along trajectory `ξs`. -/
def execOutput {d t : ℕ} (A : FirstOrderAlgorithm d t) (P : StochConvexProblem d)
    (ξs : Fin t → P.Xi) : Fin d → ℝ :=
  A.output (execGrads A P ξs t le_rfl)

/-- Expected excess risk `𝔼[F(ŵ_t) - F(w*)]` of deterministic `t`-query algorithm `A` on `P`. -/
def detAlgoRisk {d t : ℕ} (A : FirstOrderAlgorithm d t) (P : StochConvexProblem d) : ℝ :=
  ∑ ξs : Fin t → P.Xi, trajProb P t ξs * P.excess (execOutput A P ξs)

lemma detAlgoRisk_nonneg {d t : ℕ} (A : FirstOrderAlgorithm d t) (P : StochConvexProblem d) :
    0 ≤ detAlgoRisk A P :=
  Finset.sum_nonneg fun ξs _ => mul_nonneg (trajProb_nonneg P t ξs) (P.excess_nonneg _)

/-- A randomized adaptive `t`-query first-order algorithm (arbitrary countable/discrete
probability mixture of deterministic adaptive `t`-query algorithms). -/
structure RandFirstOrderAlgorithm (d t : ℕ) where
  /-- Field `Seed` of `RandFirstOrderAlgorithm`. -/
  Seed : Type
  /-- Field `weight` of `RandFirstOrderAlgorithm`. -/
  weight : Seed → ENNReal
  weight_sum : ∑' s : Seed, weight s = 1
  /-- Field `algo` of `RandFirstOrderAlgorithm`. -/
  algo : Seed → FirstOrderAlgorithm d t

/-- Expected excess risk of a randomized `t`-query algorithm `A` on `P` in `ℝ≥0∞`. -/
noncomputable def randAlgoRisk {d t : ℕ} (A : RandFirstOrderAlgorithm d t)
    (P : StochConvexProblem d) : ENNReal :=
  ∑' s : A.Seed, A.weight s * ENNReal.ofReal (detAlgoRisk (A.algo s) P)

/-- Deterministic embedding of a `FirstOrderAlgorithm` as a `RandFirstOrderAlgorithm`. -/
def FirstOrderAlgorithm.toRand {d t : ℕ} (A : FirstOrderAlgorithm d t) :
    RandFirstOrderAlgorithm d t where
  Seed := Unit
  weight := fun _ => 1
  weight_sum := by simp
  algo := fun _ => A

lemma randAlgoRisk_toRand {d t : ℕ} (A : FirstOrderAlgorithm d t) (P : StochConvexProblem d) :
    randAlgoRisk A.toRand P = ENNReal.ofReal (detAlgoRisk A P) := by
  simp [randAlgoRisk, FirstOrderAlgorithm.toRand]

/-- Minimax expected excess-risk rate `R_t* := inf_A sup_{P ∈ C} 𝔼[F(ŵ_t) - F(w*)]`
after `t` oracle calls, over all randomized adaptive `t`-query algorithms. -/
noncomputable def minimaxRate (d : ℕ) (C : StochConvexProblem d → Prop) (t : ℕ) : ENNReal :=
  ⨅ A : RandFirstOrderAlgorithm d t, ⨆ (P : StochConvexProblem d) (_ : C P), randAlgoRisk A P

/-- A non-adaptive first-order algorithm on `W = ℝ^d`: deterministic vectors `b_k ∈ ℝ^d` and
deterministic matrices `A_{k, j} ∈ ℝ^{d×d}` such that the `(k+1)`-th query is
`w_k = b_k + ∑_{j < k} A_{k, j} g_j`. -/
structure NonAdaptiveAlgorithm (d : ℕ) where
  /-- Field `b` of `NonAdaptiveAlgorithm`. -/
  b : ℕ → Fin d → ℝ
  /-- Field `A` of `NonAdaptiveAlgorithm`. -/
  A : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ

/-- Query point `w_k` (0-based, i.e., the `(k+1)`-th query) of a non-adaptive algorithm on `P`
given past noise realizations `ξs : ℕ → P.Xi`. -/
def nonAdaptiveQuery {d : ℕ} (alg : NonAdaptiveAlgorithm d) (P : StochConvexProblem d)
    (ξs : ℕ → P.Xi) : ℕ → Fin d → ℝ
  | k =>
      alg.b k + ∑ j : Fin k,
        alg.A k j.val *ᵥ P.gradSample (nonAdaptiveQuery alg P ξs j.val) (ξs j.val)
termination_by k => k

lemma nonAdaptiveQuery_eq {d : ℕ} (alg : NonAdaptiveAlgorithm d) (P : StochConvexProblem d)
    (ξs : ℕ → P.Xi) (k : ℕ) :
    nonAdaptiveQuery alg P ξs k =
      alg.b k + ∑ j ∈ Finset.range k,
        alg.A k j *ᵥ P.gradSample (nonAdaptiveQuery alg P ξs j) (ξs j) := by
  rw [nonAdaptiveQuery]
  dsimp only
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    alg.A k j *ᵥ P.gradSample (nonAdaptiveQuery alg P ξs j) (ξs j))]

/-- `nonAdaptiveQuery alg P ξs k` depends only on `ξs j` for `j < k`. -/
lemma nonAdaptiveQuery_congr {d : ℕ} (alg : NonAdaptiveAlgorithm d) (P : StochConvexProblem d)
    {ξs₁ ξs₂ : ℕ → P.Xi} :
    ∀ k : ℕ, (∀ j < k, ξs₁ j = ξs₂ j) →
      nonAdaptiveQuery alg P ξs₁ k = nonAdaptiveQuery alg P ξs₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hξ
      rw [nonAdaptiveQuery_eq, nonAdaptiveQuery_eq]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [hξ j hjk, ih j hjk (fun i hi => hξ i (lt_trans hi hjk))]

/-- Extend a finite trajectory `ξs : Fin k → α` to `ℕ → α` using a default element when `k > 0`,
or directly compute `nonAdaptiveQuery` using `Fin k → P.Xi`. -/
def nonAdaptiveQueryFin {d : ℕ} (alg : NonAdaptiveAlgorithm d) (P : StochConvexProblem d)
    {k : ℕ} (ξs : Fin k → P.Xi) : ∀ m : ℕ, m ≤ k → Fin d → ℝ
  | m, hm =>
      alg.b m + ∑ j : Fin m,
        alg.A m j.val *ᵥ P.gradSample
          (nonAdaptiveQueryFin alg P ξs j.val (le_trans (Nat.le_of_lt j.isLt) hm))
          (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
termination_by m => m

lemma nonAdaptiveQueryFin_eq {d : ℕ} (alg : NonAdaptiveAlgorithm d) (P : StochConvexProblem d)
    {k : ℕ} (ξs : Fin k → P.Xi) (m : ℕ) (hm : m ≤ k) :
    nonAdaptiveQueryFin alg P ξs m hm =
      alg.b m + ∑ j : Fin m,
        alg.A m j.val *ᵥ P.gradSample
          (nonAdaptiveQueryFin alg P ξs j.val (le_trans (Nat.le_of_lt j.isLt) hm))
          (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := by
  rw [nonAdaptiveQueryFin]

lemma nonAdaptiveQueryFin_eq_inf {d : ℕ} (alg : NonAdaptiveAlgorithm d) (P : StochConvexProblem d)
    {k : ℕ} (ξs : ℕ → P.Xi) :
    ∀ (m : ℕ) (hm : m ≤ k),
      nonAdaptiveQueryFin alg P (fun j : Fin k => ξs j.val) m hm =
        nonAdaptiveQuery alg P ξs m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      rw [nonAdaptiveQueryFin_eq, nonAdaptiveQuery]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j.val j.isLt (le_trans (Nat.le_of_lt j.isLt) hm)]

/-- Expected excess risk `𝔼[F(w_t) - F(w*)]` of the `t`-th query (`t ≥ 1`, index `t - 1`)
of a non-adaptive algorithm `alg` on `P`. -/
def nonAdaptiveQueryRisk {d : ℕ} (alg : NonAdaptiveAlgorithm d) (P : StochConvexProblem d)
    (t : ℕ) : ℝ :=
  ∑ ξs : Fin (t - 1) → P.Xi,
    trajProb P (t - 1) ξs * P.excess (nonAdaptiveQueryFin alg P ξs (t - 1) le_rfl)

lemma nonAdaptiveQueryRisk_nonneg {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    (P : StochConvexProblem d) (t : ℕ) : 0 ≤ nonAdaptiveQueryRisk alg P t :=
  Finset.sum_nonneg fun ξs _ => mul_nonneg (trajProb_nonneg P (t - 1) ξs) (P.excess_nonneg _)

/-- Worst-case expected excess risk `sup_{P ∈ C} 𝔼[F(w_t) - F(w*)]` in `ℝ≥0∞`. -/
noncomputable def supNonAdaptiveRisk {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    (C : StochConvexProblem d → Prop) (t : ℕ) : ENNReal :=
  ⨆ (P : StochConvexProblem d) (_ : C P), ENNReal.ofReal (nonAdaptiveQueryRisk alg P t)

/-! ## Section 2: Concrete Test Instances in `InLSClass` -/

/-- Helper: uniform probability over `Fin d → Bool` sums to `1`. -/
lemma sum_uniform_bool_vec (d : ℕ) :
    ∑ _ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  field_simp

/-- Expectation of `radSign (ξ i)` under uniform distribution on `Fin d → Bool` is `0`. -/
lemma sum_uniform_radSign (d : ℕ) (i : Fin d) :
    ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * radSign (ξ i) = 0 := by
  rw [← Finset.mul_sum]
  suffices h : ∑ ξ : Fin d → Bool, radSign (ξ i) = 0 by rw [h, mul_zero]
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun ξ => Function.update ξ i (!(ξ i))
      invFun := fun ξ => Function.update ξ i (!(ξ i))
      left_inv := fun ξ => by ext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun ξ => by ext j; by_cases hj : j = i <;> simp [hj] }
  have hbij : ∑ ξ : Fin d → Bool, radSign ((e ξ) i) = ∑ ξ : Fin d → Bool, radSign (ξ i) :=
    Equiv.sum_comp e (fun ξ => radSign (ξ i))
  have hneg : ∀ ξ : Fin d → Bool, radSign ((e ξ) i) = -radSign (ξ i) := by
    intro ξ
    simp only [e, Equiv.coe_fn_mk, Function.update_self]
    cases ξ i <;> norm_num [radSign]
  simp_rw [hneg, Finset.sum_neg_distrib] at hbij
  linarith

/-- Cross-coordinate orthogonality of Rademacher signs on `Fin d → Bool`. -/
lemma sum_uniform_radSign_mul (d : ℕ) (i j : Fin d) :
    ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * (radSign (ξ i) * radSign (ξ j)) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, radSign_sq, mul_one]
    exact sum_uniform_bool_vec d
  · simp only [hij, ↓reduceIte]
    rw [← Finset.mul_sum]
    suffices h : ∑ ξ : Fin d → Bool, radSign (ξ i) * radSign (ξ j) = 0 by rw [h, mul_zero]
    let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun ξ => Function.update ξ i (!(ξ i))
        invFun := fun ξ => Function.update ξ i (!(ξ i))
        left_inv := fun ξ => by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ξ => by ext k; by_cases hk : k = i <;> simp [hk] }
    have hbij : ∑ ξ : Fin d → Bool, radSign ((e ξ) i) * radSign ((e ξ) j) =
        ∑ ξ : Fin d → Bool, radSign (ξ i) * radSign (ξ j) :=
      Equiv.sum_comp e (fun ξ => radSign (ξ i) * radSign (ξ j))
    have hneg : ∀ ξ : Fin d → Bool,
        radSign ((e ξ) i) * radSign ((e ξ) j) = -(radSign (ξ i) * radSign (ξ j)) := by
      intro ξ
      have hji : j ≠ i := Ne.symm hij
      simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hji]
      cases ξ i <;> cases ξ j <;> norm_num [radSign]
    simp_rw [hneg, Finset.sum_neg_distrib] at hbij
    linarith

/-- Concrete Rademacher additive-noise isotropic quadratic instance in `InLSClass`:
`f(w; ξ) = (λ/2) ‖w - w*‖² - ∑_i σ √λ radSign(ξ_i) w_i` with uniform `ξ ∈ {false, true}^d`. -/
noncomputable def rademacherLSInstance (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (wStar : Fin d → ℝ) (σ : ℝ) : StochConvexProblem d where
  Xi := Fin d → Bool
  prob := fun _ => 1 / (2 : ℝ) ^ d
  prob_nonneg := fun _ => by positivity
  prob_sum := sum_uniform_bool_vec d
  f := fun w ξ =>
    (lam / 2) * normSq (w - wStar) - ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * w i
  gradSample := fun w ξ i =>
    lam * (w i - wStar i) - σ * Real.sqrt lam * radSign (ξ i)
  hasFDeriv_f := fun ξ w => by
    simpa [normSq] using hasFDerivAt_quad_sub_linear lam wStar
      (fun i => σ * Real.sqrt lam * radSign (ξ i)) w
  wStar := wStar
  convex_F := by
    have hF : (fun w : Fin d → ℝ =>
        ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
          ((lam / 2) * normSq (w - wStar) -
            ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * w i)) =
        (fun w : Fin d → ℝ => (lam / 2) * normSq (w - wStar) + 0) := by
      ext w
      simp only [mul_sub, Finset.sum_sub_distrib, add_zero]
      have h1 : ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * ((lam / 2) * normSq (w - wStar)) =
          (lam / 2) * normSq (w - wStar) := by
        rw [← Finset.sum_mul, sum_uniform_bool_vec, one_mul]
      have h2 : ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
          ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * w i = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : ∑ ξ : Fin d → Bool,
            (1 / (2 : ℝ) ^ d) * ((σ * Real.sqrt lam * radSign (ξ i)) * w i) =
            (σ * Real.sqrt lam * w i) *
              ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * radSign (ξ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          ring
        rw [this, sum_uniform_radSign, mul_zero]
      rw [h1, h2, sub_zero]
    rw [hF]
    exact convexOn_iso_quad (le_of_lt hlam) wStar 0
  is_minimizer := by
    intro w
    have hF : ∀ v : Fin d → ℝ,
        ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
          ((lam / 2) * normSq (v - wStar) -
            ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i) =
        (lam / 2) * normSq (v - wStar) := by
      intro v
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * ((lam / 2) * normSq (v - wStar)) =
          (lam / 2) * normSq (v - wStar) := by
        rw [← Finset.sum_mul, sum_uniform_bool_vec, one_mul]
      have h2 : ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
          ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : ∑ ξ : Fin d → Bool,
            (1 / (2 : ℝ) ^ d) * ((σ * Real.sqrt lam * radSign (ξ i)) * v i) =
            (σ * Real.sqrt lam * v i) *
              ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * radSign (ξ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          ring
        rw [this, sum_uniform_radSign, mul_zero]
      rw [h1, h2, sub_zero]
    rw [hF wStar, hF w]
    have h0 : normSq (wStar - wStar) = 0 := by simp [normSq]
    rw [h0, mul_zero]
    exact mul_nonneg (by linarith) (normSq_nonneg _)

lemma rademacherLSInstance_excess {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (wStar : Fin d → ℝ) (σ : ℝ) (w : Fin d → ℝ) :
    (rademacherLSInstance d hlam wStar σ).excess w = (lam / 2) * normSq (w - wStar) := by
  unfold StochConvexProblem.excess StochConvexProblem.F rademacherLSInstance
  dsimp only
  have hF : ∀ v : Fin d → ℝ,
      ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
        ((lam / 2) * normSq (v - wStar) -
          ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i) =
      (lam / 2) * normSq (v - wStar) := by
    intro v
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * ((lam / 2) * normSq (v - wStar)) =
        (lam / 2) * normSq (v - wStar) := by
      rw [← Finset.sum_mul, sum_uniform_bool_vec, one_mul]
    have h2 : ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
        ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ ξ : Fin d → Bool,
          (1 / (2 : ℝ) ^ d) * ((σ * Real.sqrt lam * radSign (ξ i)) * v i) =
          (σ * Real.sqrt lam * v i) *
            ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * radSign (ξ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        ring
      rw [this, sum_uniform_radSign, mul_zero]
    rw [h1, h2, sub_zero]
  rw [hF w, hF wStar]
  simp [normSq]

lemma rademacherLSInstance_inLSClass {d : ℕ} {μ L D σ lam : ℝ}
    (hlam : 0 < lam) (hμ : μ ≤ lam) (hL : lam ≤ L)
    {wStar : Fin d → ℝ} (hw : normSq wStar ≤ D ^ 2) :
    InLSClass d μ L D σ (rademacherLSInstance d hlam wStar σ) := by
  refine ⟨Matrix.diagonal (fun _ => lam), 1, (fun _ => lam),
    (fun ξ i => σ * Real.sqrt lam * radSign (ξ i)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro _; exact ⟨hlam, hμ, hL⟩
  · simp
  · exact hw
  · intro w
    rw [rademacherLSInstance_excess]
    simp only [rademacherLSInstance, Matrix.mulVec_diagonal, dotProduct, normSq, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro w ξ
    ext i
    simp [rademacherLSInstance]
  · intro i
    dsimp only [rademacherLSInstance]
    have : ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * (σ * Real.sqrt lam * radSign (ξ i)) =
        (σ * Real.sqrt lam) * ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * radSign (ξ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      ring
    change ∑ ξ : Fin d → Bool, _ = 0
    rw [this, sum_uniform_radSign, mul_zero]
  · intro v
    dsimp only [rademacherLSInstance]
    have hexp : ∑ ξ : Fin d → Bool,
        (1 / (2 : ℝ) ^ d) * (dotProduct (fun i => σ * Real.sqrt lam * radSign (ξ i)) v) ^ 2 =
        σ ^ 2 * lam * dotProduct v v := by
      have hsq : ∀ ξ : Fin d → Bool,
          (dotProduct (fun i => σ * Real.sqrt lam * radSign (ξ i)) v) ^ 2 =
          (σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d,
            (v i * v j) * (radSign (ξ i) * radSign (ξ j)) := by
        intro ξ
        simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
        have hsqrt : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (le_of_lt hlam)
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc
          σ * Real.sqrt lam * radSign (ξ j) * v j * (σ * Real.sqrt lam * radSign (ξ i) * v i)
            = σ * σ * (Real.sqrt lam * Real.sqrt lam) *
                (v i * v j * (radSign (ξ i) * radSign (ξ j))) := by ring
          _ = σ * σ * lam * (v i * v j * (radSign (ξ i) * radSign (ξ j))) := by rw [hsqrt]
      simp_rw [hsq]
      calc
        ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
            ((σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d,
              (v i * v j) * (radSign (ξ i) * radSign (ξ j)))
          = (σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d, (v i * v j) *
              ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * (radSign (ξ i) * radSign (ξ j)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun ξ _ => ?_
            ring
        _ = (σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (if i = j then 1 else 0) := by
            congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [sum_uniform_radSign_mul]
        _ = σ ^ 2 * lam * dotProduct v v := by
            simp [dotProduct]
    change ∑ ξ : Fin d → Bool, _ ≤ _
    rw [hexp]
    have hdot : dotProduct v (Matrix.diagonal (fun _ : Fin d => lam) *ᵥ v) =
        lam * dotProduct v v := by
      simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdot]
    linarith

/-- Single-bit Bernoulli probability weight for mean `2 u ∈ [-1, 1]`:
`p(true) = 1/2 + u`, `p(false) = 1/2 - u`. -/
noncomputable def bernBitProb (u : ℝ) (b : Bool) : ℝ :=
  if b then 1 / 2 + u else 1 / 2 - u

lemma bernBitProb_nonneg {u : ℝ} (hu : |u| ≤ 1 / 2) (b : Bool) : 0 ≤ bernBitProb u b := by
  have h1 : -(1 / 2) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  cases b <;> simp only [bernBitProb, ↓reduceIte, Bool.false_eq_true] <;> linarith

lemma sum_bernBitProb (u : ℝ) : ∑ b : Bool, bernBitProb u b = 1 := by
  simp [bernBitProb]
  ring

lemma sum_bernBitProb_radSign (u : ℝ) : ∑ b : Bool, bernBitProb u b * radSign b = 2 * u := by
  simp [bernBitProb, radSign]
  ring

/-- Product Bernoulli probability on `Fin d → Bool` with coordinate means `2 u_i`. -/
noncomputable def bernVecProb {d : ℕ} (u : Fin d → ℝ) (ξ : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, bernBitProb (u i) (ξ i)

lemma bernVecProb_nonneg {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, |u i| ≤ 1 / 2)
    (ξ : Fin d → Bool) : 0 ≤ bernVecProb u ξ :=
  Finset.prod_nonneg fun i _ => bernBitProb_nonneg (hu i) (ξ i)

lemma sum_bernVecProb {d : ℕ} (u : Fin d → ℝ) :
    ∑ ξ : Fin d → Bool, bernVecProb u ξ = 1 := by
  unfold bernVecProb
  rw [← Fintype.prod_sum (fun i b => bernBitProb (u i) b)]
  refine Finset.prod_eq_one fun i _ => sum_bernBitProb (u i)

lemma sum_bernVecProb_coord {d : ℕ} (u : Fin d → ℝ) (i : Fin d) (g : Bool → ℝ) :
    ∑ ξ : Fin d → Bool, bernVecProb u ξ * g (ξ i) =
      ∑ b : Bool, bernBitProb (u i) b * g b := by
  have hfact : ∀ ξ : Fin d → Bool,
      bernVecProb u ξ * g (ξ i) =
        ∏ j : Fin d, (if j = i then bernBitProb (u j) (ξ j) * g (ξ j)
          else bernBitProb (u j) (ξ j)) := by
    intro ξ
    unfold bernVecProb
    rw [← Finset.mul_prod_erase Finset.univ (fun j => bernBitProb (u j) (ξ j)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then bernBitProb (u j) (ξ j) * g (ξ j) else bernBitProb (u j) (ξ j))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest :
        ∏ j ∈ Finset.univ.erase i,
          (if j = i then bernBitProb (u j) (ξ j) * g (ξ j) else bernBitProb (u j) (ξ j)) =
        ∏ j ∈ Finset.univ.erase i, bernBitProb (u j) (ξ j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    rw [hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun j b =>
    if j = i then bernBitProb (u j) b * g b else bernBitProb (u j) b)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest :
      ∏ j ∈ Finset.univ.erase i,
        ∑ b : Bool, (if j = i then bernBitProb (u j) b * g b else bernBitProb (u j) b) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj, bernBitProb]
    ring
  rw [hrest, mul_one]

lemma sum_bernVecProb_two_coords {d : ℕ} (u : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j)
    (g₁ g₂ : Bool → ℝ) :
    ∑ ξ : Fin d → Bool, bernVecProb u ξ * (g₁ (ξ i) * g₂ (ξ j)) =
      (∑ b : Bool, bernBitProb (u i) b * g₁ b) * (∑ b : Bool, bernBitProb (u j) b * g₂ b) := by
  have hfact : ∀ ξ : Fin d → Bool,
      bernVecProb u ξ * (g₁ (ξ i) * g₂ (ξ j)) =
        ∏ k : Fin d,
          (if k = i then bernBitProb (u k) (ξ k) * g₁ (ξ k)
            else if k = j then bernBitProb (u k) (ξ k) * g₂ (ξ k)
            else bernBitProb (u k) (ξ k)) := by
    intro ξ
    unfold bernVecProb
    let F : Fin d → ℝ := fun k =>
      if k = i then bernBitProb (u k) (ξ k) * g₁ (ξ k)
      else if k = j then bernBitProb (u k) (ξ k) * g₂ (ξ k)
      else bernBitProb (u k) (ξ k)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => bernBitProb (u k) (ξ k)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => bernBitProb (u k) (ξ k)) hj_mem]
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) F hj_mem]
    have hFi : F i = bernBitProb (u i) (ξ i) * g₁ (ξ i) := by simp [F]
    have hFj : F j = bernBitProb (u j) (ξ j) * g₂ (ξ j) := by simp [F, hij.symm]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j, F k =
        ∏ k ∈ (Finset.univ.erase i).erase j, bernBitProb (u k) (ξ k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [F, hki, hkj]
    rw [hFi, hFj, hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun k b =>
    if k = i then bernBitProb (u k) b * g₁ b
    else if k = j then bernBitProb (u k) b * g₂ b
    else bernBitProb (u k) b)]
  let G : Fin d → ℝ := fun k =>
    ∑ b : Bool,
      (if k = i then bernBitProb (u k) b * g₁ b
        else if k = j then bernBitProb (u k) b * g₂ b
        else bernBitProb (u k) b)
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) G hj_mem]
  have hGi : G i = ∑ b : Bool, bernBitProb (u i) b * g₁ b := by simp [G]
  have hGj : G j = ∑ b : Bool, bernBitProb (u j) b * g₂ b := by simp [G, hij.symm]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, G k = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [G, hki, hkj, bernBitProb]
    ring
  rw [hGi, hGj, hrest, mul_one]

/-- Fixed-support Bernoulli isotropic quadratic instance used for the minimax lower bound:
`f(w; ξ) = (λ/2) ‖w‖² - ∑_i σ √λ radSign(ξ_i) w_i`, where `ξ_i ∼ Bern(1/2 + u_i)` and
`w*_i = (2 σ / √λ) u_i`. Crucially, `gradSample w ξ` does NOT depend on `u`! -/
noncomputable def bernoulliLSInstance (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (σ : ℝ) {u : Fin d → ℝ} (hu : ∀ i, |u i| ≤ 1 / 2) : StochConvexProblem d where
  Xi := Fin d → Bool
  prob := bernVecProb u
  prob_nonneg := bernVecProb_nonneg hu
  prob_sum := sum_bernVecProb u
  f := fun w ξ =>
    (lam / 2) * normSq w - ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * w i
  gradSample := fun w ξ i =>
    lam * w i - σ * Real.sqrt lam * radSign (ξ i)
  hasFDeriv_f := fun ξ w => by
    simpa [normSq] using hasFDerivAt_quad_sub_linear lam 0
      (fun i => σ * Real.sqrt lam * radSign (ξ i)) w
  wStar := fun i => (2 * σ / Real.sqrt lam) * u i
  convex_F := by
    let w_st : Fin d → ℝ := fun i => (2 * σ / Real.sqrt lam) * u i
    have hF : (fun w : Fin d → ℝ =>
        ∑ ξ : Fin d → Bool, bernVecProb u ξ *
          ((lam / 2) * normSq w - ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * w i)) =
        (fun w : Fin d → ℝ => (lam / 2) * normSq (w - w_st) + (-(lam / 2) * normSq w_st)) := by
      ext w
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ ξ : Fin d → Bool, bernVecProb u ξ * ((lam / 2) * normSq w) =
          (lam / 2) * normSq w := by
        rw [← Finset.sum_mul, sum_bernVecProb, one_mul]
      have h2 : ∑ ξ : Fin d → Bool, bernVecProb u ξ *
          ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * w i =
          ∑ i : Fin d, lam * w_st i * w i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hstep : ∑ ξ : Fin d → Bool,
            bernVecProb u ξ * ((σ * Real.sqrt lam * radSign (ξ i)) * w i) =
            (σ * Real.sqrt lam * w i) *
              ∑ ξ : Fin d → Bool, bernVecProb u ξ * radSign (ξ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          ring
        rw [hstep, sum_bernVecProb_coord u i radSign, sum_bernBitProb_radSign]
        have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
        have hsqrt : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
        dsimp only [w_st]
        field_simp
        rw [hsqrt]
        ring
      rw [h1, h2]
      simp only [normSq, Pi.sub_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hF]
    exact convexOn_iso_quad (le_of_lt hlam) w_st (-(lam / 2) * normSq w_st)
  is_minimizer := by
    intro w
    let w_st : Fin d → ℝ := fun i => (2 * σ / Real.sqrt lam) * u i
    have hF : ∀ v : Fin d → ℝ,
        ∑ ξ : Fin d → Bool, bernVecProb u ξ *
          ((lam / 2) * normSq v - ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i) =
        (lam / 2) * normSq (v - w_st) - (lam / 2) * normSq w_st := by
      intro v
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ ξ : Fin d → Bool, bernVecProb u ξ * ((lam / 2) * normSq v) =
          (lam / 2) * normSq v := by
        rw [← Finset.sum_mul, sum_bernVecProb, one_mul]
      have h2 : ∑ ξ : Fin d → Bool, bernVecProb u ξ *
          ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i =
          ∑ i : Fin d, lam * w_st i * v i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hstep : ∑ ξ : Fin d → Bool,
            bernVecProb u ξ * ((σ * Real.sqrt lam * radSign (ξ i)) * v i) =
            (σ * Real.sqrt lam * v i) *
              ∑ ξ : Fin d → Bool, bernVecProb u ξ * radSign (ξ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          ring
        rw [hstep, sum_bernVecProb_coord u i radSign, sum_bernBitProb_radSign]
        have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
        have hsqrt : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
        dsimp only [w_st]
        field_simp
        rw [hsqrt]
        ring
      rw [h1, h2]
      simp only [normSq, Pi.sub_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hF w_st, hF w]
    have h0 : normSq (w_st - w_st) = 0 := by simp [normSq]
    rw [h0, mul_zero]
    have hnn : 0 ≤ (lam / 2) * normSq (w - w_st) := mul_nonneg (by linarith) (normSq_nonneg _)
    linarith

lemma bernoulliLSInstance_excess {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (σ : ℝ) {u : Fin d → ℝ} (hu : ∀ i, |u i| ≤ 1 / 2) (w : Fin d → ℝ) :
    (bernoulliLSInstance d hlam σ hu).excess w =
      (lam / 2) * normSq (w - fun i => (2 * σ / Real.sqrt lam) * u i) := by
  unfold StochConvexProblem.excess StochConvexProblem.F bernoulliLSInstance
  dsimp only
  let w_st : Fin d → ℝ := fun i => (2 * σ / Real.sqrt lam) * u i
  have hF : ∀ v : Fin d → ℝ,
      ∑ ξ : Fin d → Bool, bernVecProb u ξ *
        ((lam / 2) * normSq v - ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i) =
      (lam / 2) * normSq (v - w_st) - (lam / 2) * normSq w_st := by
    intro v
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ ξ : Fin d → Bool, bernVecProb u ξ * ((lam / 2) * normSq v) =
        (lam / 2) * normSq v := by
      rw [← Finset.sum_mul, sum_bernVecProb, one_mul]
    have h2 : ∑ ξ : Fin d → Bool, bernVecProb u ξ *
        ∑ i : Fin d, (σ * Real.sqrt lam * radSign (ξ i)) * v i =
        ∑ i : Fin d, lam * w_st i * v i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstep : ∑ ξ : Fin d → Bool,
          bernVecProb u ξ * ((σ * Real.sqrt lam * radSign (ξ i)) * v i) =
          (σ * Real.sqrt lam * v i) *
            ∑ ξ : Fin d → Bool, bernVecProb u ξ * radSign (ξ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        ring
      rw [hstep, sum_bernVecProb_coord u i radSign, sum_bernBitProb_radSign]
      have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      have hsqrt : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
      dsimp only [w_st]
      field_simp
      rw [hsqrt]
      ring
    rw [h1, h2]
    simp only [normSq, Pi.sub_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hF w, hF w_st]
  have h0 : normSq (w_st - w_st) = 0 := by simp [normSq]
  rw [h0, mul_zero]
  ring

lemma bernoulliLSInstance_inLSClass {d : ℕ} {μ L D σ lam : ℝ}
    (hlam : 0 < lam) (hμ : μ ≤ lam) (hL : lam ≤ L)
    {u : Fin d → ℝ} (hu : ∀ i, |u i| ≤ 1 / 2)
    (hw : normSq (fun i => (2 * σ / Real.sqrt lam) * u i) ≤ D ^ 2) :
    InLSClass d μ L D σ (bernoulliLSInstance d hlam σ hu) := by
  let eps : (Fin d → Bool) → Fin d → ℝ :=
    fun ξ i => σ * Real.sqrt lam * (radSign (ξ i) - 2 * u i)
  refine ⟨Matrix.diagonal (fun _ => lam), 1, (fun _ => lam), eps,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro _; exact ⟨hlam, hμ, hL⟩
  · simp
  · exact hw
  · intro w
    rw [bernoulliLSInstance_excess]
    simp only [bernoulliLSInstance, Matrix.mulVec_diagonal, dotProduct, normSq, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro w ξ
    ext i
    simp only [bernoulliLSInstance, Matrix.mulVec_diagonal, Pi.sub_apply, eps]
    have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have hsqrt : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
    field_simp
    ring_nf
    rw [hsqrt]
    ring
  · intro i
    dsimp only [bernoulliLSInstance, eps]
    have hstep : ∑ ξ : Fin d → Bool,
        bernVecProb u ξ * (σ * Real.sqrt lam * (radSign (ξ i) - 2 * u i)) =
        (σ * Real.sqrt lam) *
          ∑ ξ : Fin d → Bool, bernVecProb u ξ * (radSign (ξ i) - 2 * u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      ring
    change ∑ ξ : Fin d → Bool, _ = 0
    rw [hstep, sum_bernVecProb_coord u i (fun b => radSign b - 2 * u i)]
    have hz : ∑ b : Bool, bernBitProb (u i) b * (radSign b - 2 * u i) = 0 := by
      simp [bernBitProb, radSign]; ring
    rw [hz, mul_zero]
  · intro v
    dsimp only [bernoulliLSInstance, eps]
    have hcov : ∑ ξ : Fin d → Bool,
        bernVecProb u ξ *
          (dotProduct (fun i => σ * Real.sqrt lam * (radSign (ξ i) - 2 * u i)) v) ^ 2 =
        σ ^ 2 * lam * ∑ i : Fin d, (1 - 4 * (u i) ^ 2) * (v i) ^ 2 := by
      have hsq : ∀ ξ : Fin d → Bool,
          (dotProduct (fun i => σ * Real.sqrt lam * (radSign (ξ i) - 2 * u i)) v) ^ 2 =
          (σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d,
            (v i * v j) * ((radSign (ξ i) - 2 * u i) * (radSign (ξ j) - 2 * u j)) := by
        intro ξ
        simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
        have hsqrt : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (le_of_lt hlam)
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc
          σ * Real.sqrt lam * (radSign (ξ j) - 2 * u j) * v j *
              (σ * Real.sqrt lam * (radSign (ξ i) - 2 * u i) * v i)
            = σ * σ * (Real.sqrt lam * Real.sqrt lam) *
                (v i * v j * ((radSign (ξ i) - 2 * u i) * (radSign (ξ j) - 2 * u j))) := by ring
          _ = σ * σ * lam *
                (v i * v j * ((radSign (ξ i) - 2 * u i) * (radSign (ξ j) - 2 * u j))) := by
                rw [hsqrt]
      simp_rw [hsq]
      calc
        ∑ ξ : Fin d → Bool, bernVecProb u ξ *
            ((σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d,
              (v i * v j) * ((radSign (ξ i) - 2 * u i) * (radSign (ξ j) - 2 * u j)))
          = (σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d, (v i * v j) *
              ∑ ξ : Fin d → Bool, bernVecProb u ξ *
                ((radSign (ξ i) - 2 * u i) * (radSign (ξ j) - 2 * u j)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun ξ _ => ?_
            ring
        _ = (σ ^ 2 * lam) * ∑ i : Fin d, ∑ j : Fin d,
              (v i * v j) * (if i = j then 1 - 4 * (u i) ^ 2 else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            congr 1
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte]
              rw [sum_bernVecProb_coord u i (fun b =>
                (radSign b - 2 * u i) * (radSign b - 2 * u i))]
              simp [bernBitProb, radSign]
              ring
            · simp only [hij, ↓reduceIte]
              rw [sum_bernVecProb_two_coords u hij
                (fun b => radSign b - 2 * u i) (fun b => radSign b - 2 * u j)]
              have hz : ∑ b : Bool, bernBitProb (u i) b * (radSign b - 2 * u i) = 0 := by
                simp [bernBitProb, radSign]; ring
              rw [hz, zero_mul]
        _ = σ ^ 2 * lam * ∑ i : Fin d, (1 - 4 * (u i) ^ 2) * (v i) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [sq, mul_comm]
    change ∑ ξ : Fin d → Bool, _ ≤ _
    rw [hcov]
    have hdot : dotProduct v (Matrix.diagonal (fun _ : Fin d => lam) *ᵥ v) =
        lam * ∑ i : Fin d, (v i) ^ 2 := by
      simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum, sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdot]
    have hle : ∑ i : Fin d, (1 - 4 * (u i) ^ 2) * (v i) ^ 2 ≤ ∑ i : Fin d, (v i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (u i), sq_nonneg (v i)]
    have hnn : 0 ≤ σ ^ 2 * lam := by positivity
    nlinarith

/-! ## Section 3: Minimax Rate Bounds (Polyak-Ruppert Upper Bound & Le Cam Lower Bound) -/

/-- Bernoulli's inequality `(1 - x)^n ≥ 1 - n * x` for `0 ≤ x ≤ 1`. -/
lemma one_sub_mul_le_pow_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := one_sub_mul_le_pow_self hx0 hx1 n
      have h1 : 0 ≤ 1 - x := by linarith
      have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1
      have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith

/-- Finite geometric sum identity `(1 - q) * ∑_{k < n} q^k = 1 - q^n`. -/
lemma one_sub_mul_geom_sum (q : ℝ) :
    ∀ n : ℕ, (1 - q) * ∑ k ∈ Finset.range n, q ^ k = 1 - q ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum q n, pow_succ]
      ring

/-- Expectation of a single coordinate function `g (ξs j)` under `trajProb P t`. -/
lemma sum_trajProb_coord {d : ℕ} (P : StochConvexProblem d) (t : ℕ) (j : Fin t)
    (g : P.Xi → ℝ) :
    ∑ ξs : Fin t → P.Xi, trajProb P t ξs * g (ξs j) = ∑ ξ : P.Xi, P.prob ξ * g ξ := by
  have hfact : ∀ ξs : Fin t → P.Xi,
      trajProb P t ξs * g (ξs j) =
        ∏ k : Fin t, (if k = j then P.prob (ξs k) * g (ξs k) else P.prob (ξs k)) := by
    intro ξs
    unfold trajProb
    rw [← Finset.mul_prod_erase Finset.univ (fun k => P.prob (ξs k)) (Finset.mem_univ j)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k => if k = j then P.prob (ξs k) * g (ξs k) else P.prob (ξs k)) (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest :
        ∏ k ∈ Finset.univ.erase j,
          (if k = j then P.prob (ξs k) * g (ξs k) else P.prob (ξs k)) =
        ∏ k ∈ Finset.univ.erase j, P.prob (ξs k) :=
      Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    rw [hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun k ξ => if k = j then P.prob ξ * g ξ else P.prob ξ)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  have hrest :
      ∏ k ∈ Finset.univ.erase j,
        ∑ ξ : P.Xi, (if k = j then P.prob ξ * g ξ else P.prob ξ) = 1 :=
    Finset.prod_eq_one fun k hk => by simp [Finset.ne_of_mem_erase hk, P.prob_sum]
  rw [hrest, mul_one]

/-- Expectation of a product at two distinct times `j₁ ≠ j₂` under `trajProb P t`. -/
lemma sum_trajProb_two_coords {d : ℕ} (P : StochConvexProblem d) (t : ℕ)
    {j₁ j₂ : Fin t} (hj : j₁ ≠ j₂) (g₁ g₂ : P.Xi → ℝ) :
    ∑ ξs : Fin t → P.Xi, trajProb P t ξs * (g₁ (ξs j₁) * g₂ (ξs j₂)) =
      (∑ ξ : P.Xi, P.prob ξ * g₁ ξ) * (∑ ξ : P.Xi, P.prob ξ * g₂ ξ) := by
  have hfact : ∀ ξs : Fin t → P.Xi,
      trajProb P t ξs * (g₁ (ξs j₁) * g₂ (ξs j₂)) =
        ∏ k : Fin t,
          (if k = j₁ then P.prob (ξs k) * g₁ (ξs k)
            else if k = j₂ then P.prob (ξs k) * g₂ (ξs k)
            else P.prob (ξs k)) := by
    intro ξs
    unfold trajProb
    let F : Fin t → ℝ := fun k =>
      if k = j₁ then P.prob (ξs k) * g₁ (ξs k)
      else if k = j₂ then P.prob (ξs k) * g₂ (ξs k)
      else P.prob (ξs k)
    have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => P.prob (ξs k)) (Finset.mem_univ j₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun k => P.prob (ξs k)) hj₂_mem]
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ j₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) F hj₂_mem]
    have hF1 : F j₁ = P.prob (ξs j₁) * g₁ (ξs j₁) := by simp [F]
    have hF2 : F j₂ = P.prob (ξs j₂) * g₂ (ξs j₂) := by simp [F, hj.symm]
    have hrest :
        ∏ k ∈ (Finset.univ.erase j₁).erase j₂, F k =
        ∏ k ∈ (Finset.univ.erase j₁).erase j₂, P.prob (ξs k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk2 : k ≠ j₂ := Finset.ne_of_mem_erase hk
      have hk1 : k ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [F, hk1, hk2]
    rw [hF1, hF2, hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun k ξ =>
    if k = j₁ then P.prob ξ * g₁ ξ
    else if k = j₂ then P.prob ξ * g₂ ξ
    else P.prob ξ)]
  let G : Fin t → ℝ := fun k =>
    ∑ ξ : P.Xi,
      (if k = j₁ then P.prob ξ * g₁ ξ
        else if k = j₂ then P.prob ξ * g₂ ξ
        else P.prob ξ)
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
  rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ j₁)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) G hj₂_mem]
  have hG1 : G j₁ = ∑ ξ : P.Xi, P.prob ξ * g₁ ξ := by simp [G]
  have hG2 : G j₂ = ∑ ξ : P.Xi, P.prob ξ * g₂ ξ := by simp [G, hj.symm]
  have hrest : ∏ k ∈ (Finset.univ.erase j₁).erase j₂, G k = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hk2 : k ≠ j₂ := Finset.ne_of_mem_erase hk
    have hk1 : k ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [G, hk1, hk2, P.prob_sum]
  rw [hG1, hG2, hrest, mul_one]


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
