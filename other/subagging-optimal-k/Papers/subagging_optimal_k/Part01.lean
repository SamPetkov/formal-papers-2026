module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator
Subagging",
Hexagon 2612.01042v1 (9 December 2026), https://hexagonmath.org/2612.01042v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subagging-optimal-k-lean/tree/fbb1cfba74831159484aba0ef6ad7c68fb8976ab
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Real

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 1)

Part 1 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section

open Filter Topology BigOperators Matrix

namespace SolveAll.SubaggingOptimalSubsampleSize

/-! ## Section 1: Euclidean Geometry, Huber-Ridge M-Estimator, Existence, Uniqueness, Continuity -/

/-- Euclidean inner product on `Fin p → ℝ`. -/
def dot {p : ℕ} (u v : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, u j * v j

/-- Squared Euclidean norm on `Fin p → ℝ`. -/
def sqNorm {p : ℕ} (u : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, (u j) ^ 2

lemma sqNorm_nonneg {p : ℕ} (u : Fin p → ℝ) : 0 ≤ sqNorm u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_eq_dot {p : ℕ} (u : Fin p → ℝ) : sqNorm u = dot u u := by
  simp [sqNorm, dot, sq]

lemma sqNorm_eq_zero_iff {p : ℕ} (u : Fin p → ℝ) : sqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext j
    have h0 : (u j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).mp h j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp h0
  · rintro rfl
    simp [sqNorm]

lemma dot_comm {p : ℕ} (u v : Fin p → ℝ) : dot u v = dot v u := by
  simp [dot, mul_comm]

lemma dot_add_left {p : ℕ} (u v w : Fin p → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {p : ℕ} (u v w : Fin p → ℝ) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {p : ℕ} (u v w : Fin p → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {p : ℕ} (u v w : Fin p → ℝ) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {p : ℕ} (c : ℝ) (u v : Fin p → ℝ) : dot (c • u) v = c * dot u v := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_smul_right {p : ℕ} (c : ℝ) (u v : Fin p → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma sqNorm_smul {p : ℕ} (c : ℝ) (u : Fin p → ℝ) : sqNorm (c • u) = c ^ 2 * sqNorm u := by
  simp [sqNorm, mul_pow, Finset.mul_sum]

lemma sqNorm_neg {p : ℕ} (u : Fin p → ℝ) : sqNorm (-u) = sqNorm u := by
  simp [sqNorm]

lemma sqNorm_add {p : ℕ} (u v : Fin p → ℝ) :
    sqNorm (u + v) = sqNorm u + 2 * dot u v + sqNorm v := by
  simp only [sqNorm, dot, Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

lemma sqNorm_sub {p : ℕ} (u v : Fin p → ℝ) :
    sqNorm (u - v) = sqNorm u - 2 * dot u v + sqNorm v := by
  simp only [sqNorm, dot, Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  ring_nf

lemma sqNorm_add_le {p : ℕ} (u v : Fin p → ℝ) :
    sqNorm (u + v) ≤ 2 * sqNorm u + 2 * sqNorm v := by
  have h : 0 ≤ sqNorm (u - v) := sqNorm_nonneg _
  rw [sqNorm_sub] at h
  rw [sqNorm_add]
  linarith

lemma sqNorm_sub_le {p : ℕ} (u v : Fin p → ℝ) :
    sqNorm (u - v) ≤ 2 * sqNorm u + 2 * sqNorm v := by
  have h : 0 ≤ sqNorm (u + v) := sqNorm_nonneg _
  rw [sqNorm_add] at h
  rw [sqNorm_sub]
  linarith

lemma dot_sq_le_sqNorm_mul {p : ℕ} (u v : Fin p → ℝ) :
    (dot u v) ^ 2 ≤ sqNorm u * sqNorm v := by
  simpa [dot, sqNorm] using
    Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := u) (g := v)

lemma abs_dot_le_sqrt_mul_sqrt {p : ℕ} (u v : Fin p → ℝ) :
    |dot u v| ≤ Real.sqrt (sqNorm u) * Real.sqrt (sqNorm v) := by
  rw [← Real.sqrt_mul (sqNorm_nonneg u)]
  exact Real.abs_le_sqrt (dot_sq_le_sqNorm_mul u v)

lemma sq_apply_le_sqNorm {p : ℕ} (u : Fin p → ℝ) (j : Fin p) :
    (u j) ^ 2 ≤ sqNorm u :=
  Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ j)

lemma sqNorm_le_p_mul_norm_sq {p : ℕ} (u : Fin p → ℝ) :
    sqNorm u ≤ (p : ℝ) * ‖u‖ ^ 2 := by
  calc
    sqNorm u = ∑ j : Fin p, (u j) ^ 2 := rfl
    _ ≤ ∑ _j : Fin p, ‖u‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : |u j| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
      nlinarith [sq_abs (u j), abs_nonneg (u j), norm_nonneg u]
    _ = (p : ℝ) * ‖u‖ ^ 2 := by simp

lemma norm_sq_le_sqNorm {p : ℕ} (u : Fin p → ℝ) : ‖u‖ ^ 2 ≤ sqNorm u := by
  have hle : ‖u‖ ≤ Real.sqrt (sqNorm u) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (sq_apply_le_sqNorm u j)
  calc
    ‖u‖ ^ 2 ≤ (Real.sqrt (sqNorm u)) ^ 2 := by nlinarith [norm_nonneg u]
    _ = sqNorm u := Real.sq_sqrt (sqNorm_nonneg u)

lemma continuous_dot {p : ℕ} :
    Continuous (fun pair : (Fin p → ℝ) × (Fin p → ℝ) => dot pair.1 pair.2) := by
  unfold dot
  fun_prop

lemma continuous_sqNorm {p : ℕ} : Continuous (sqNorm (p := p)) := by
  unfold sqNorm
  fun_prop

/-! ### Explicit Counterexample Parameters -/

/-- Aspect ratio `δ = n / p = 6400`, so `γ = p / n = 1 / 6400 ∈ (0, 1)`. -/
def delta : ℕ := 6400

/-- Signal coordinate standard deviation `ρ = 100`. -/
def rhoVal : ℝ := 100

/-- Outlier shift `M = 200000`. -/
def outlierShift : ℝ := 200000

/-- Inlier standard deviation `σ_in = 1 / 10`. -/
def inlierStd : ℝ := 1 / 10

/-- Upper regularization scale `λ₀ = 10^{-14}`. -/
def lam0 : ℝ := 1 / 10 ^ 14

/-- Vanishing regularization sequence `λ_p = λ₀ / p` for `p ≥ 1`. -/
def regSeq (p : ℕ) : ℝ := lam0 / (p : ℝ)

lemma lam0_pos : 0 < lam0 := by unfold lam0; positivity

lemma regSeq_pos {p : ℕ} (hp : 0 < p) : 0 < regSeq p :=
  div_pos lam0_pos (Nat.cast_pos.mpr hp)

lemma regSeq_le_lam0 {p : ℕ} (hp : 1 ≤ p) : regSeq p ≤ lam0 := by
  unfold regSeq
  exact div_le_self (le_of_lt lam0_pos) (by exact_mod_cast hp)

lemma tendsto_regSeq : Tendsto regSeq atTop (nhds 0) := by
  unfold regSeq
  simpa using (tendsto_const_nhds (x := lam0)).div_atTop tendsto_natCast_atTop_atTop

/-! ### Huber Loss and Ridge Penalty -/

/-- Standard Huber loss with threshold `1`. -/
def huberLoss (r : ℝ) : ℝ :=
  if |r| ≤ 1 then r ^ 2 / 2 else |r| - 1 / 2

/-- Derivative of the Huber loss: clipping function `ψ(r) = max(-1, min(1, r))`. -/
def huberDeriv (r : ℝ) : ℝ :=
  max (-1) (min 1 r)

/-- Standard ridge penalty `reg(b) = b^2 / 2`. -/
def ridgeReg (b : ℝ) : ℝ :=
  b ^ 2 / 2

lemma huberLoss_neg (r : ℝ) : huberLoss (-r) = huberLoss r := by
  simp [huberLoss]

lemma huberDeriv_neg (r : ℝ) : huberDeriv (-r) = -huberDeriv r := by
  simp only [huberDeriv, min_def, max_def]
  split_ifs <;> linarith

lemma huberLoss_zero : huberLoss 0 = 0 := by
  simp [huberLoss]

lemma huberLoss_nonneg (r : ℝ) : 0 ≤ huberLoss r := by
  unfold huberLoss
  split_ifs with h
  · positivity
  · push Not at h; linarith

lemma huberDeriv_abs_le_one (r : ℝ) : |huberDeriv r| ≤ 1 := by
  unfold huberDeriv
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma monotone_huberDeriv : Monotone huberDeriv := by
  intro a b hab
  unfold huberDeriv
  exact max_le_max_left (-1) (min_le_min_left 1 hab)

lemma abs_huberDeriv_sub_le (a b : ℝ) : |huberDeriv a - huberDeriv b| ≤ |a - b| := by
  unfold huberDeriv
  rw [abs_le]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

lemma hasDerivAt_huberLoss (r : ℝ) : HasDerivAt huberLoss (huberDeriv r) r := by
  have hdiff : ∀ x y : ℝ,
      |huberLoss y - huberLoss x - huberDeriv x * (y - x)| ≤ (y - x) ^ 2 / 2 := by
    intro x y
    unfold huberLoss huberDeriv
    rw [abs_le]
    by_cases hx1 : x ≤ -1
    · have hderiv : max (-1) (min 1 x) = -1 := by
        rw [min_eq_right (by linarith), max_eq_left hx1]
      have hvalx : (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) = -x - 1 / 2 := by
        split_ifs with h
        · have : x = -1 := by linarith [neg_le_abs x]
          subst this; norm_num
        · rw [abs_of_neg (by linarith)]
      rw [hderiv, hvalx]
      by_cases hy1 : y ≤ -1
      · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = -y - 1 / 2 := by
          split_ifs with h
          · have : y = -1 := by linarith [neg_le_abs y]
            subst this; norm_num
          · rw [abs_of_neg (by linarith)]
        rw [hvaly]; constructor <;> nlinarith
      · by_cases hy2 : y ≤ 1
        · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = y ^ 2 / 2 := by
            rw [ite_eq_left (abs_le.mpr ⟨by linarith, hy2⟩)]
          rw [hvaly]; constructor <;> nlinarith
        · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = y - 1 / 2 := by
            rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
          rw [hvaly]; constructor <;> nlinarith
    · push Not at hx1
      by_cases hx2 : x ≤ 1
      · have hderiv : max (-1) (min 1 x) = x := by
          rw [min_eq_right hx2, max_eq_right (by linarith)]
        have hvalx : (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) = x ^ 2 / 2 := by
          rw [ite_eq_left (abs_le.mpr ⟨by linarith, hx2⟩)]
        rw [hderiv, hvalx]
        by_cases hy1 : y ≤ -1
        · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = -y - 1 / 2 := by
            split_ifs with h
            · have : y = -1 := by linarith [neg_le_abs y]
              subst this; norm_num
            · rw [abs_of_neg (by linarith)]
          rw [hvaly]; constructor <;> nlinarith
        · by_cases hy2 : y ≤ 1
          · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = y ^ 2 / 2 := by
              rw [ite_eq_left (abs_le.mpr ⟨by linarith, hy2⟩)]
            rw [hvaly]; constructor <;> nlinarith
          · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = y - 1 / 2 := by
              rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by
                linarith)]
            rw [hvaly]; constructor <;> nlinarith
      · push Not at hx2
        have hderiv : max (-1) (min 1 x) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        have hvalx : (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) = x - 1 / 2 := by
          rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
        rw [hderiv, hvalx]
        by_cases hy1 : y ≤ -1
        · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = -y - 1 / 2 := by
            split_ifs with h
            · have : y = -1 := by linarith [neg_le_abs y]
              subst this; norm_num
            · rw [abs_of_neg (by linarith)]
          rw [hvaly]; constructor <;> nlinarith
        · by_cases hy2 : y ≤ 1
          · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = y ^ 2 / 2 := by
              rw [ite_eq_left (abs_le.mpr ⟨by linarith, hy2⟩)]
            rw [hvaly]; constructor <;> nlinarith
          · have hvaly : (if |y| ≤ 1 then y ^ 2 / 2 else |y| - 1 / 2) = y - 1 / 2 := by
              rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by
                linarith)]
            rw [hvaly]; constructor <;> nlinarith
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds r (show 0 < 2 * c by linarith)] with y hy
  have hdist : |y - r| < 2 * c := by simpa [Real.dist_eq] using hy
  have hd := hdiff r y
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (y - r) (huberDeriv r)]
  calc
    |huberLoss y - huberLoss r - huberDeriv r * (y - r)|
        ≤ (y - r) ^ 2 / 2 := hd
    _ = (|y - r| / 2) * |y - r| := by rw [← sq_abs]; ring
    _ ≤ c * |y - r| := by nlinarith [abs_nonneg (y - r)]

lemma differentiable_huberLoss : Differentiable ℝ huberLoss :=
  fun r => (hasDerivAt_huberLoss r).differentiableAt

lemma deriv_huberLoss : deriv huberLoss = huberDeriv := by
  ext r
  exact (hasDerivAt_huberLoss r).deriv

lemma continuous_huberLoss : Continuous huberLoss :=
  differentiable_huberLoss.continuous

lemma huberLoss_sub_ge_deriv (x y : ℝ) :
    huberLoss x + huberDeriv x * (y - x) ≤ huberLoss y := by
  unfold huberLoss huberDeriv
  by_cases hx1 : x ≤ -1
  · have hderiv : max (-1) (min 1 x) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left hx1]
    have hvalx : (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) = -x - 1 / 2 := by
      split_ifs with h
      · have : x = -1 := by linarith [neg_le_abs x]
        subst this; norm_num
      · rw [abs_of_neg (by linarith)]
    rw [hderiv, hvalx]
    by_cases hy : |y| ≤ 1
    · rw [ite_eq_left hy]; nlinarith [sq_nonneg (y + 1)]
    · rw [ite_eq_right hy]; linarith [neg_le_abs y]
  · push Not at hx1
    by_cases hx2 : x ≤ 1
    · have hderiv : max (-1) (min 1 x) = x := by
        rw [min_eq_right hx2, max_eq_right (by linarith)]
      have hvalx : (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) = x ^ 2 / 2 := by
        rw [ite_eq_left (abs_le.mpr ⟨by linarith, hx2⟩)]
      rw [hderiv, hvalx]
      by_cases hy : |y| ≤ 1
      · rw [ite_eq_left hy]; nlinarith [sq_nonneg (y - x)]
      · rw [ite_eq_right hy]
        rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
          have hygt : 1 < y := by rwa [abs_of_nonneg hy0, not_le] at hy
          nlinarith [sq_nonneg (x - 1)]
        · rw [abs_of_nonpos hy0]
          have hylt : y < -1 := by rw [abs_of_nonpos hy0, not_le] at hy; linarith
          nlinarith [sq_nonneg (x + 1)]
    · push Not at hx2
      have hderiv : max (-1) (min 1 x) = 1 := by
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      have hvalx : (if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2) = x - 1 / 2 := by
        rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
      rw [hderiv, hvalx]
      by_cases hy : |y| ≤ 1
      · rw [ite_eq_left hy]; nlinarith [sq_nonneg (y - 1)]
      · rw [ite_eq_right hy]; linarith [le_abs_self y]

lemma convexOn_huberLoss : ConvexOn ℝ Set.univ huberLoss := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let m := a * x + b * y
  have hx := huberLoss_sub_ge_deriv m x
  have hy := huberLoss_sub_ge_deriv m y
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have hcomb : a * (x - m) + b * (y - m) = 0 := by
    dsimp [m]
    have : a * x + b * y - (a + b) * (a * x + b * y) = 0 := by rw [hab]; ring
    linarith
  have hsum : (a + b) * huberLoss m + huberDeriv m * (a * (x - m) + b * (y - m))
      ≤ a * huberLoss x + b * huberLoss y := by linarith
  rw [hab, one_mul, hcomb, mul_zero, add_zero] at hsum
  simpa [smul_eq_mul, m] using hsum

lemma huberLoss_le_abs (r : ℝ) : huberLoss r ≤ |r| := by
  unfold huberLoss
  split_ifs with h
  · nlinarith [abs_nonneg r, sq_abs r]
  · linarith

lemma abs_sub_half_le_huberLoss (r : ℝ) : |r| - 1 / 2 ≤ huberLoss r := by
  unfold huberLoss
  split_ifs with h
  · nlinarith [sq_abs r]
  · linarith

lemma abs_huberLoss_sub_le (x y : ℝ) : |huberLoss x - huberLoss y| ≤ |x - y| := by
  have h1 := huberLoss_sub_ge_deriv x y
  have h2 := huberLoss_sub_ge_deriv y x
  have hd1 := huberDeriv_abs_le_one x
  have hd2 := huberDeriv_abs_le_one y
  rw [abs_le]
  constructor
  · have hmul : |huberDeriv y * (x - y)| ≤ |x - y| := by
      rw [abs_mul]; nlinarith [abs_nonneg (x - y)]
    linarith [(abs_le.mp hmul).1]
  · have hmul : |huberDeriv x * (y - x)| ≤ |x - y| := by
      rw [abs_mul, abs_sub_comm]; nlinarith [abs_nonneg (x - y)]
    linarith [(abs_le.mp hmul).1]

lemma hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := by
  rw [hasDerivAt_iff_isLittleO] at hf hg ⊢
  have h := hf.add hg
  refine h.congr_left fun t => ?_
  simp only [smul_eq_mul]; ring

lemma hasDerivAt_const_mul' {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  have h := hf.const_mul_left c
  refine h.congr_left fun t => ?_
  simp only [smul_eq_mul]; ring

lemma hasDerivAt_const_add' {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c + f t) f' x := by
  have h := hasDerivAt_add' (hasDerivAt_const x c) hf
  simpa using h

lemma hasDerivAt_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasDerivAt_add' (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiable_ridgeReg : Differentiable ℝ ridgeReg := by
  intro b
  have h : HasDerivAt ridgeReg b b := by
    have h1 := hasDerivAt_const_mul' ((1 : ℝ) / 2) (hasDerivAt_pow 2 b)
    have heq : (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) = ridgeReg := by
      ext x; unfold ridgeReg; ring
    rw [heq] at h1
    convert h1 using 1; ring
  exact h.differentiableAt

lemma convexOn_ridgeReg : ConvexOn ℝ Set.univ ridgeReg := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold ridgeReg
  simp only [smul_eq_mul]
  have h1 : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  have h2 : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    nlinarith
  linarith

lemma ridgeReg_nonneg (b : ℝ) : 0 ≤ ridgeReg b := by
  unfold ridgeReg; positivity

lemma ridgeReg_zero : ridgeReg 0 = 0 := by
  simp [ridgeReg]

/-! ### Regularized M-Estimator Objective, Gradient, Uniqueness, and Continuity -/

/-- Regularized M-estimator objective on subsample `I`. -/
def mEstObj {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) : ℝ :=
  (∑ i ∈ I, huberLoss (y i - dot (X i) b)) + lam * (∑ j : Fin p, ridgeReg (b j))

/-- Gradient of `mEstObj` with respect to `b`. -/
def mEstGrad {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) : Fin p → ℝ :=
  fun j => -(∑ i ∈ I, huberDeriv (y i - dot (X i) b) * X i j) + lam * b j

lemma mEstObj_eq_sqNorm {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (b : Fin p → ℝ) :
    mEstObj I lam X y b = (∑ i ∈ I, huberLoss (y i - dot (X i) b)) + (lam / 2) * sqNorm b := by
  unfold mEstObj ridgeReg sqNorm
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

lemma mEstObj_sub_ge {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (b w : Fin p → ℝ) :
    mEstObj I lam X y b + dot (mEstGrad I lam X y b) (w - b) + (lam / 2) * sqNorm (w - b)
      ≤ mEstObj I lam X y w := by
  have hloss :
      (∑ i ∈ I, huberLoss (y i - dot (X i) b))
        - (∑ i ∈ I, huberDeriv (y i - dot (X i) b) * dot (X i) (w - b))
      ≤ ∑ i ∈ I, huberLoss (y i - dot (X i) w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := huberLoss_sub_ge_deriv (y i - dot (X i) b) (y i - dot (X i) w)
    have hsub : (y i - dot (X i) w) - (y i - dot (X i) b) = -dot (X i) (w - b) := by
      rw [dot_sub_right]; ring
    rw [hsub] at h
    linarith
  have hdot :
      dot (mEstGrad I lam X y b) (w - b) =
        -(∑ i ∈ I, huberDeriv (y i - dot (X i) b) * dot (X i) (w - b))
        + lam * dot b (w - b) := by
    unfold dot mEstGrad
    simp only [Pi.sub_apply, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold dot; ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  have hquad :
      (lam / 2) * sqNorm b + lam * dot b (w - b) + (lam / 2) * sqNorm (w - b)
        = (lam / 2) * sqNorm w := by
    have hsq : sqNorm w = sqNorm b + 2 * dot b (w - b) + sqNorm (w - b) := by
      have hw : w = b + (w - b) := (add_sub_cancel b w).symm
      conv_lhs => rw [hw]
      exact sqNorm_add b (w - b)
    rw [hsq]; ring
  rw [mEstObj_eq_sqNorm, mEstObj_eq_sqNorm, hdot]
  linarith

lemma hasDerivAt_mEstObj_line {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (b v : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mEstObj I lam X y (b + s • v))
      (dot (mEstGrad I lam X y (b + t • v)) v) t := by
  have h1 : HasDerivAt (fun s : ℝ => ∑ i ∈ I, huberLoss (y i - dot (X i) (b + s • v)))
      (∑ i ∈ I, huberDeriv (y i - dot (X i) (b + t • v)) * (-dot (X i) v)) t := by
    refine hasDerivAt_finset_sum' I _ _ fun i _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => y i - dot (X i) (b + s • v)) (-dot (X i) v) t := by
      have heq : (fun s : ℝ => y i - dot (X i) (b + s • v))
          = (fun s : ℝ => (y i - dot (X i) b) + (-dot (X i) v) * s) := by
        ext s
        rw [dot_add_right, dot_smul_right]
        ring
      rw [heq]
      simpa using hasDerivAt_const_add' (y i - dot (X i) b)
        (hasDerivAt_const_mul' (-dot (X i) v) (hasDerivAt_id t))
    exact (hasDerivAt_huberLoss (y i - dot (X i) (b + t • v))).comp t hlin
  have h2 : HasDerivAt (fun s : ℝ => (lam / 2) * sqNorm (b + s • v))
      (lam * dot (b + t • v) v) t := by
    have heq : (fun s : ℝ => (lam / 2) * sqNorm (b + s • v))
        = (fun s : ℝ => (lam / 2) * sqNorm b + lam * dot b v * s + (lam / 2) * sqNorm v * s ^ 2) :=
          by
      ext s
      rw [sqNorm_add, dot_smul_right, sqNorm_smul]
      ring
    rw [heq]
    have hd1 : HasDerivAt (fun s : ℝ => (lam / 2) * sqNorm b + lam * dot b v * s)
        (lam * dot b v) t := by
      simpa using hasDerivAt_const_add' ((lam / 2) * sqNorm b)
        (hasDerivAt_const_mul' (lam * dot b v) (hasDerivAt_id t))
    have hd2 : HasDerivAt (fun s : ℝ => (lam / 2) * sqNorm v * s ^ 2)
        (lam * sqNorm v * t) t := by
      have hm := hasDerivAt_const_mul' ((lam / 2) * sqNorm v) (hasDerivAt_pow 2 t)
      convert hm using 1
      ring
    have hadd := hasDerivAt_add' hd1 hd2
    have hval : lam * dot b v + lam * sqNorm v * t = lam * dot (b + t • v) v := by
      rw [dot_add_left, dot_smul_left, sqNorm_eq_dot]; ring
    rw [hval] at hadd
    exact hadd
  have hfun : (fun s : ℝ => mEstObj I lam X y (b + s • v)) =
      (fun s : ℝ => (∑ i ∈ I, huberLoss (y i - dot (X i) (b + s • v)))
        + (lam / 2) * sqNorm (b + s • v)) := by
    ext s; exact mEstObj_eq_sqNorm I lam X y (b + s • v)
  rw [hfun]
  have hval : (∑ i ∈ I, huberDeriv (y i - dot (X i) (b + t • v)) * (-dot (X i) v))
      + lam * dot (b + t • v) v = dot (mEstGrad I lam X y (b + t • v)) v := by
    unfold dot mEstGrad
    simp only [add_mul, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold dot; ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  rw [← hval]
  exact hasDerivAt_add' h1 h2

lemma mEstGrad_eq_zero_of_isMinOn {n p : ℕ} {I : Finset (Fin n)} {lam : ℝ}
    {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {b : Fin p → ℝ}
    (hmin : IsMinOn (mEstObj I lam X y) Set.univ b) :
    mEstGrad I lam X y b = 0 := by
  ext j
  let v : Fin p → ℝ := Pi.single j 1
  let g : ℝ → ℝ := fun s => mEstObj I lam X y (b + s • v)
  have hgmin : ∀ s : ℝ, g 0 ≤ g s := fun s => by
    simpa [g] using hmin (Set.mem_univ (b + s • v))
  have hd : HasDerivAt g (dot (mEstGrad I lam X y b) v) 0 := by
    simpa [g] using hasDerivAt_mEstObj_line I lam X y b v 0
  have h0 : dot (mEstGrad I lam X y b) v = 0 := by
    by_contra hne
    set c := dot (mEstGrad I lam X y b) v
    have hcpos : 0 < |c| / 2 := by positivity
    have hlo := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hd)) hcpos
    rw [Metric.eventually_nhds_iff] at hlo
    obtain ⟨δ, hδpos, hδ⟩ := hlo
    let s : ℝ := if 0 < c then -(δ / 2) else δ / 2
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      dsimp [s]
      split_ifs
      · rw [abs_neg, abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hs_bound := hδ hs_dist
    simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul] at hs_bound
    have hcs : s * c = -(|c| * (δ / 2)) := by
      dsimp [s]
      split_ifs with hc
      · rw [abs_of_pos hc]; ring
      · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hc) hne
        rw [abs_of_neg hcn]; ring
    have hs_abs : |s| = δ / 2 := by
      dsimp [s]
      split_ifs
      · rw [abs_neg, abs_of_pos (by linarith)]
      · rw [abs_of_pos (by linarith)]
    rw [hcs, hs_abs] at hs_bound
    have hle := (abs_le.mp hs_bound).2
    have hge := hgmin s
    nlinarith [abs_pos.mpr hne]
  have hv : dot (mEstGrad I lam X y b) v = mEstGrad I lam X y b j := by
    unfold dot v
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← hv]
  exact h0

lemma isMinOn_of_mEstGrad_eq_zero {n p : ℕ} {I : Finset (Fin n)} {lam : ℝ}
    (hlam : 0 < lam) {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {b : Fin p → ℝ}
    (hgrad : mEstGrad I lam X y b = 0) :
    IsMinOn (mEstObj I lam X y) Set.univ b := by
  intro w _
  change mEstObj I lam X y b ≤ mEstObj I lam X y w
  have h := mEstObj_sub_ge I lam X y b w
  rw [hgrad] at h
  have hdot0 : dot (0 : Fin p → ℝ) (w - b) = 0 := by simp [dot]
  rw [hdot0] at h
  have hsq : 0 ≤ (lam / 2) * sqNorm (w - b) :=
    mul_nonneg (by positivity) (sqNorm_nonneg _)
  linarith

lemma continuous_mEstObj {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Continuous (mEstObj I lam X y) := by
  have heq : mEstObj I lam X y = fun b =>
      (∑ i ∈ I, huberLoss (y i - dot (X i) b)) + (lam / 2) * sqNorm b := by
    ext b; exact mEstObj_eq_sqNorm I lam X y b
  rw [heq]
  refine Continuous.add ?_ (continuous_const.mul continuous_sqNorm)
  refine continuous_finsetSum I fun i _ => ?_
  exact continuous_huberLoss.comp (continuous_const.sub
    (continuous_dot.comp (continuous_const.prodMk continuous_id)))

/-- Existence and uniqueness of the Huber-ridge regularized M-estimator for every `λ > 0`. -/
theorem existsUnique_mEstMin {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    ∃! b : Fin p → ℝ, IsMinOn (mEstObj I lam X y) Set.univ b := by
  let R : ℝ := Real.sqrt (2 * mEstObj I lam X y 0 / lam) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  let K : Set (Fin p → ℝ) := Metric.closedBall 0 R
  have hK_compact : IsCompact K := isCompact_closedBall 0 R
  have h0K : (0 : Fin p → ℝ) ∈ K := Metric.mem_closedBall_self hR_nonneg
  obtain ⟨b, hbK, hbMinK⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩
    (continuous_mEstObj I lam X y).continuousOn
  have hbMin : IsMinOn (mEstObj I lam X y) Set.univ b := by
    intro w _
    by_cases hwK : w ∈ K
    · exact hbMinK hwK
    · have hwgt : R < ‖w‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hwK
      have h0nonneg : 0 ≤ mEstObj I lam X y 0 := by
        rw [mEstObj_eq_sqNorm]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => huberLoss_nonneg _)
          (mul_nonneg (by positivity) (sqNorm_nonneg _))
      have hR2 : 2 * mEstObj I lam X y 0 / lam ≤ R ^ 2 := by
        have hs : Real.sqrt (2 * mEstObj I lam X y 0 / lam) ≤ R := by dsimp [R]; linarith
        calc
          2 * mEstObj I lam X y 0 / lam
              = (Real.sqrt (2 * mEstObj I lam X y 0 / lam)) ^ 2 :=
                (Real.sq_sqrt (by positivity)).symm
          _ ≤ R ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * mEstObj I lam X y 0 / lam)]
      have hobjw : mEstObj I lam X y 0 ≤ mEstObj I lam X y w := by
        rw [mEstObj_eq_sqNorm I lam X y w]
        have hloss : 0 ≤ ∑ i ∈ I, huberLoss (y i - dot (X i) w) :=
          Finset.sum_nonneg fun _ _ => huberLoss_nonneg _
        have hns : R ^ 2 ≤ sqNorm w :=
          le_trans (by nlinarith) (norm_sq_le_sqNorm w)
        have hpen : mEstObj I lam X y 0 ≤ (lam / 2) * sqNorm w := by
          have h1 : 2 * mEstObj I lam X y 0 / lam ≤ sqNorm w := le_trans hR2 hns
          have h2 : 2 * mEstObj I lam X y 0 ≤ sqNorm w * lam := (div_le_iff₀ hlam).mp h1
          linarith
        linarith
      exact le_trans (hbMinK h0K) hobjw
  refine ⟨b, hbMin, ?_⟩
  intro w hwMin
  have hgb : mEstGrad I lam X y b = 0 := mEstGrad_eq_zero_of_isMinOn hbMin
  have hstrong := mEstObj_sub_ge I lam X y b w
  rw [hgb] at hstrong
  have hdot0 : dot (0 : Fin p → ℝ) (w - b) = 0 := by simp [dot]
  rw [hdot0] at hstrong
  have hwb : mEstObj I lam X y w ≤ mEstObj I lam X y b := hwMin (Set.mem_univ b)
  have hsq0 : sqNorm (w - b) ≤ 0 := by nlinarith
  have hsub0 : w - b = 0 := (sqNorm_eq_zero_iff _).mp (le_antisymm hsq0 (sqNorm_nonneg _))
  exact sub_eq_zero.mp hsub0

/-- The unique regularized Huber-ridge base learner `θ̂_I(λ)` on subsample `I` (for `λ > 0`). -/
def baseLearner {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  if h : 0 < lam then (existsUnique_mEstMin I h X y).choose else 0

lemma baseLearner_isMinOn {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    IsMinOn (mEstObj I lam X y) Set.univ (baseLearner I lam X y) := by
  simp only [baseLearner, dite_eq_left hlam]
  exact (existsUnique_mEstMin I hlam X y).choose_spec.1

lemma baseLearner_eq_of_isMinOn {n p : ℕ} {I : Finset (Fin n)} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {b : Fin p → ℝ}
    (hb : IsMinOn (mEstObj I lam X y) Set.univ b) :
    baseLearner I lam X y = b := by
  simp only [baseLearner, dite_eq_left hlam]
  exact ((existsUnique_mEstMin I hlam X y).choose_spec.2 b hb).symm

lemma baseLearner_grad_eq_zero {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    mEstGrad I lam X y (baseLearner I lam X y) = 0 :=
  mEstGrad_eq_zero_of_isMinOn (baseLearner_isMinOn I hlam X y)

lemma baseLearner_sqNorm_le {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    sqNorm (baseLearner I lam X y) ≤ (2 / lam) * ∑ i ∈ I, |y i| := by
  have hmin : mEstObj I lam X y (baseLearner I lam X y) ≤ mEstObj I lam X y 0 :=
    baseLearner_isMinOn I hlam X y (Set.mem_univ 0)
  rw [mEstObj_eq_sqNorm, mEstObj_eq_sqNorm] at hmin
  have hloss_nonneg : 0 ≤ ∑ i ∈ I, huberLoss (y i - dot (X i) (baseLearner I lam X y)) :=
    Finset.sum_nonneg fun _ _ => huberLoss_nonneg _
  have hloss0 : ∑ i ∈ I, huberLoss (y i - dot (X i) 0) ≤ ∑ i ∈ I, |y i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : dot (X i) 0 = 0 := by simp [dot]
    rw [h0, sub_zero]
    exact huberLoss_le_abs (y i)
  have hsq0 : sqNorm (0 : Fin p → ℝ) = 0 := by simp [sqNorm]
  rw [hsq0, mul_zero, add_zero] at hmin
  have h1 : (lam / 2) * sqNorm (baseLearner I lam X y) ≤ ∑ i ∈ I, |y i| := by linarith
  calc
    sqNorm (baseLearner I lam X y)
        ≤ (2 * ∑ i ∈ I, |y i|) / lam := (le_div_iff₀ hlam).mpr (by linarith)
    _ = (2 / lam) * ∑ i ∈ I, |y i| := by ring

/-- Continuity of `baseLearner` in `(X, y)` via strong convexity and 1-Lipschitzness of Huber. -/
lemma continuous_baseLearner {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => baseLearner I lam q.1 q.2) := by
  rw [Metric.continuous_iff]
  intro q₁ ε hε
  let b₁ := baseLearner I lam q₁.1 q₁.2
  let M_y : ℝ := (∑ i ∈ I, |q₁.2 i|) + (I.card : ℝ)
  let B : ℝ := Real.sqrt (2 / lam * M_y) + Real.sqrt (sqNorm b₁) + 1
  have hB_pos : 0 < B := by positivity
  let C_lip : ℝ := (I.card : ℝ) * (1 + Real.sqrt (p : ℝ) * B)
  have hC_nonneg : 0 ≤ C_lip := by positivity
  let δ_val : ℝ := min 1 ((lam * ε ^ 2) / (4 * (C_lip + 1)))
  have hδ_pos : 0 < δ_val := lt_min zero_lt_one (by positivity)
  refine ⟨δ_val, hδ_pos, fun q₂ hq => ?_⟩
  let b₂ := baseLearner I lam q₂.1 q₂.2
  have hq1 : dist q₂.1 q₁.1 < δ_val := lt_of_le_of_lt (le_max_left _ _) hq
  have hq2 : dist q₂.2 q₁.2 < δ_val := lt_of_le_of_lt (le_max_right _ _) hq
  have hq2_le1 : dist q₂.2 q₁.2 ≤ 1 := le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
  have hy2_sum : ∑ i ∈ I, |q₂.2 i| ≤ M_y := by
    have hstep : ∑ i ∈ I, |q₂.2 i| ≤ ∑ i ∈ I, (|q₁.2 i| + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |q₂.2 i - q₁.2 i| ≤ 1 := by
        have hdi : dist (q₂.2 i) (q₁.2 i) ≤ dist q₂.2 q₁.2 := dist_le_pi_dist q₂.2 q₁.2 i
        rw [Real.dist_eq] at hdi
        exact le_trans hdi hq2_le1
      linarith [(abs_le.mp hi).1, (abs_le.mp hi).2, abs_sub_abs_le_abs_sub (q₂.2 i) (q₁.2 i)]
    simpa [M_y, Finset.sum_add_distrib] using hstep
  have hb2_norm : Real.sqrt (sqNorm b₂) ≤ B := by
    have hsq := baseLearner_sqNorm_le I hlam q₂.1 q₂.2
    have h1 : sqNorm b₂ ≤ 2 / lam * M_y := le_trans hsq (by gcongr)
    calc
      Real.sqrt (sqNorm b₂) ≤ Real.sqrt (2 / lam * M_y) := Real.sqrt_le_sqrt h1
      _ ≤ B := by dsimp [B]; linarith [Real.sqrt_nonneg (sqNorm b₁)]
  have hb1_norm : Real.sqrt (sqNorm b₁) ≤ B := by
    dsimp [B]; linarith [Real.sqrt_nonneg (2 / lam * M_y)]
  have hpert : ∀ b : Fin p → ℝ, Real.sqrt (sqNorm b) ≤ B →
      |mEstObj I lam q₁.1 q₁.2 b - mEstObj I lam q₂.1 q₂.2 b| ≤ C_lip * δ_val := by
    intro b hb
    rw [mEstObj_eq_sqNorm, mEstObj_eq_sqNorm]
    have hsub : ((∑ i ∈ I, huberLoss (q₁.2 i - dot (q₁.1 i) b)) + lam / 2 * sqNorm b)
        - ((∑ i ∈ I, huberLoss (q₂.2 i - dot (q₂.1 i) b)) + lam / 2 * sqNorm b)
        = ∑ i ∈ I, (huberLoss (q₁.2 i - dot (q₁.1 i) b) - huberLoss (q₂.2 i - dot (q₂.1 i) b)) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    rw [hsub]
    calc
      |∑ i ∈ I, (huberLoss (q₁.2 i - dot (q₁.1 i) b) - huberLoss (q₂.2 i - dot (q₂.1 i) b))|
          ≤ ∑ i ∈ I, |huberLoss (q₁.2 i - dot (q₁.1 i) b) - huberLoss (q₂.2 i - dot (q₂.1 i) b)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, |(q₁.2 i - dot (q₁.1 i) b) - (q₂.2 i - dot (q₂.1 i) b)| :=
            Finset.sum_le_sum fun i _ => abs_huberLoss_sub_le _ _
      _ ≤ ∑ _i ∈ I, ((1 + Real.sqrt (p : ℝ) * B) * δ_val) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hdiff : (q₁.2 i - dot (q₁.1 i) b) - (q₂.2 i - dot (q₂.1 i) b)
                = (q₁.2 i - q₂.2 i) + dot (q₂.1 i - q₁.1 i) b := by
              rw [dot_sub_left]; ring
            rw [hdiff]
            have hdy : |q₁.2 i - q₂.2 i| ≤ δ_val := by
              rw [abs_sub_comm]
              exact le_of_lt (lt_of_le_of_lt (by
                simpa [Real.dist_eq] using dist_le_pi_dist q₂.2 q₁.2 i) hq2)
            have hdx : Real.sqrt (sqNorm (q₂.1 i - q₁.1 i)) ≤ Real.sqrt (p : ℝ) * δ_val := by
              have hn : ‖q₂.1 i - q₁.1 i‖ ≤ δ_val := by
                have h1 : dist (q₂.1 i) (q₁.1 i) ≤ dist q₂.1 q₁.1 := dist_le_pi_dist q₂.1 q₁.1 i
                rw [dist_eq_norm] at h1
                exact le_of_lt (lt_of_le_of_lt h1 hq1)
              have hsq : sqNorm (q₂.1 i - q₁.1 i) ≤ (p : ℝ) * δ_val ^ 2 := by
                calc
                  sqNorm (q₂.1 i - q₁.1 i) ≤ (p : ℝ) * ‖q₂.1 i - q₁.1 i‖ ^ 2 :=
                    sqNorm_le_p_mul_norm_sq _
                  _ ≤ (p : ℝ) * δ_val ^ 2 := by
                    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
                    have hnsq : ‖q₂.1 i - q₁.1 i‖ ^ 2 ≤ δ_val ^ 2 := by
                      nlinarith [norm_nonneg (q₂.1 i - q₁.1 i)]
                    exact mul_le_mul_of_nonneg_left hnsq hp0
              calc
                Real.sqrt (sqNorm (q₂.1 i - q₁.1 i))
                    ≤ Real.sqrt ((p : ℝ) * δ_val ^ 2) := Real.sqrt_le_sqrt hsq
                _ = Real.sqrt (p : ℝ) * δ_val := by
                    rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq (le_of_lt hδ_pos)]
            have hdot : |dot (q₂.1 i - q₁.1 i) b| ≤ Real.sqrt (p : ℝ) * B * δ_val := by
              calc
                |dot (q₂.1 i - q₁.1 i) b|
                    ≤ Real.sqrt (sqNorm (q₂.1 i - q₁.1 i)) * Real.sqrt (sqNorm b) :=
                      abs_dot_le_sqrt_mul_sqrt _ _
                _ ≤ (Real.sqrt (p : ℝ) * δ_val) * B := by gcongr
                _ = Real.sqrt (p : ℝ) * B * δ_val := by ring
            calc
              |(q₁.2 i - q₂.2 i) + dot (q₂.1 i - q₁.1 i) b|
                  ≤ |q₁.2 i - q₂.2 i| + |dot (q₂.1 i - q₁.1 i) b| := abs_add_le _ _
              _ ≤ δ_val + Real.sqrt (p : ℝ) * B * δ_val := by linarith
              _ = (1 + Real.sqrt (p : ℝ) * B) * δ_val := by ring
      _ = C_lip * δ_val := by simp [C_lip, mul_assoc]
  have hstrong := mEstObj_sub_ge I lam q₁.1 q₁.2 b₁ b₂
  have hgb1 : mEstGrad I lam q₁.1 q₁.2 b₁ = 0 := baseLearner_grad_eq_zero I hlam q₁.1 q₁.2
  rw [hgb1] at hstrong
  have hdot0 : dot (0 : Fin p → ℝ) (b₂ - b₁) = 0 := by simp [dot]
  rw [hdot0, add_zero] at hstrong
  have hmin2 : mEstObj I lam q₂.1 q₂.2 b₂ ≤ mEstObj I lam q₂.1 q₂.2 b₁ :=
    baseLearner_isMinOn I hlam q₂.1 q₂.2 (Set.mem_univ b₁)
  have hp1 := (abs_le.mp (hpert b₁ hb1_norm)).1
  have hp2 := (abs_le.mp (hpert b₂ hb2_norm)).2
  have hsq_le : (lam / 2) * sqNorm (b₂ - b₁) ≤ 2 * C_lip * δ_val := by linarith
  have hδ_le : δ_val ≤ (lam * ε ^ 2) / (4 * (C_lip + 1)) := min_le_right _ _
  have hsq_lt : sqNorm (b₂ - b₁) < ε ^ 2 := by
    have h1 : 2 * C_lip * δ_val < lam / 2 * ε ^ 2 := by
      have hc_lt : C_lip < C_lip + 1 := by linarith
      have hmul : C_lip * δ_val < (C_lip + 1) * ((lam * ε ^ 2) / (4 * (C_lip + 1))) := by
        calc
          C_lip * δ_val ≤ C_lip * ((lam * ε ^ 2) / (4 * (C_lip + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le hC_nonneg
          _ < (C_lip + 1) * ((lam * ε ^ 2) / (4 * (C_lip + 1))) := by gcongr
      have hsimp : (C_lip + 1) * ((lam * ε ^ 2) / (4 * (C_lip + 1))) = (lam * ε ^ 2) / 4 := by
        field_simp [show (C_lip + 1 : ℝ) ≠ 0 by positivity]
      linarith
    nlinarith
  rw [dist_eq_norm]
  have hns : ‖b₂ - b₁‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt (norm_sq_le_sqNorm (b₂ - b₁)) hsq_lt
  nlinarith [norm_nonneg (b₂ - b₁)]

/-- Full-ensemble (`M → ∞`) subagging estimator averaged uniformly over all `k`-subsamples. -/
def fullEnsemble {n p : ℕ} (lam : ℝ) (k : ℕ)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  ((Nat.choose n k : ℝ)⁻¹) •
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, baseLearner I lam X y

lemma continuous_fullEnsemble {n p : ℕ} {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => fullEnsemble lam k q.1 q.2) := by
  unfold fullEnsemble
  exact (continuous_finsetSum _ fun I _ => continuous_baseLearner I hlam).const_smul
    ((Nat.choose n k : ℝ)⁻¹)

/-- Linear response vector `y_i = ⟨x_i, θ⟩ + z_i`. -/
def responseVec {n p : ℕ} (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => dot (X i) θ + z i

lemma continuous_responseVec {n p : ℕ} :
    Continuous (fun ω : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      responseVec ω.1 ω.2.1 ω.2.2) := by
  refine continuous_pi fun i => ?_
  unfold responseVec
  have h1 : Continuous (fun ω : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      dot (ω.1 i) ω.2.1) := by
    change Continuous ((fun pair : (Fin p → ℝ) × (Fin p → ℝ) => dot pair.1 pair.2) ∘
      fun ω : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => (ω.1 i, ω.2.1))
    exact continuous_dot.comp (((continuous_apply i).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun ω : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      ω.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  exact h1.add h2

/-! ## Section 2: Real Exponential, Mean Value Theorem, Riemann & Improper Integrals, and 2D
Fubini -/

/-- Power series term `x^n / n!` for the real exponential function. -/
def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

lemma factorial_pos_real (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

lemma expTerm_tail_le (x : ℝ) (K : ℕ) (hK : 2 * |x| ≤ (K : ℝ) + 1) :
    ∀ m : ℕ, |expTerm x (K + m)| ≤ |expTerm x K| * ((1 / 2 : ℝ) ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : |expTerm x (K + (m + 1))| = |expTerm x (K + m)| * (|x| / ((K + m : ℕ) + 1 : ℝ)) :=
      by
      unfold expTerm
      have hfac : (((K + (m + 1)).factorial : ℝ)) =
        (((K + m : ℕ) + 1 : ℝ)) * ((K + m).factorial : ℝ) := by
        have : K + (m + 1) = (K + m) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast; ring
      rw [hfac, show K + (m + 1) = (K + m) + 1 by omega, pow_succ, abs_div, abs_mul, abs_div,
        abs_mul, abs_of_pos (factorial_pos_real (K + m)),
        abs_of_pos (show (0 : ℝ) < ((K + m : ℕ) + 1 : ℝ) by positivity)]
      have h1 : ((K + m).factorial : ℝ) ≠ 0 := (factorial_pos_real (K + m)).ne'
      have h2 : (((K + m : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
      field_simp [h1, h2]
    have hratio : |x| / ((K + m : ℕ) + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm : (K : ℝ) + 1 ≤ ((K + m : ℕ) + 1 : ℝ) := by push_cast; linarith
      linarith
    calc
      |expTerm x (K + (m + 1))|
          = |expTerm x (K + m)| * (|x| / ((K + m : ℕ) + 1 : ℝ)) := hstep
      _ ≤ (|expTerm x K| * (1 / 2 : ℝ) ^ m) * (1 / 2) := by gcongr
      _ = |expTerm x K| * (1 / 2 : ℝ) ^ (m + 1) := by ring

lemma summable_norm_expTerm (x : ℝ) : Summable (fun n => ‖expTerm x n‖) := by
  let K : ℕ := Nat.ceil (2 * |x|)
  have hK : 2 * |x| ≤ (K : ℝ) + 1 := by
    have := Nat.le_ceil (2 * |x|)
    linarith
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    (summable_geometric_two.mul_left |expTerm x K|)
  rw [add_comm m K]
  simpa [Real.norm_eq_abs] using expTerm_tail_le x K hK m

lemma summable_expTerm (x : ℝ) : Summable (expTerm x) :=
  (summable_norm_expTerm x).of_norm

/-- Real exponential function defined via its everywhere-convergent power series. -/
def expR (x : ℝ) : ℝ := ∑' n : ℕ, expTerm x n

lemma expR_zero : expR 0 = 1 := by
  unfold expR
  rw [tsum_eq_single 0]
  · simp [expTerm]
  · intro n hn
    simp [expTerm, zero_pow hn]

lemma expR_add (x y : ℝ) : expR (x + y) = expR x * expR y := by
  unfold expR
  have hprod : Summable (fun p : ℕ × ℕ => expTerm x p.1 * expTerm y p.2) := by
    refine Summable.of_norm ?_
    have h1 := (summable_norm_expTerm x).mul_of_nonneg (summable_norm_expTerm y)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    simpa [norm_mul] using h1
  rw [((summable_expTerm x).tsum_mul_tsum_eq_tsum_sum_range (summable_expTerm y) hprod)]
  congr 1
  ext n
  unfold expTerm
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) :=
    by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfk : (k.factorial : ℝ) ≠ 0 := (factorial_pos_real k).ne'
  have hfnk : ((n - k).factorial : ℝ) ≠ 0 := (factorial_pos_real (n - k)).ne'
  have hfn : (n.factorial : ℝ) ≠ 0 := (factorial_pos_real n).ne'
  field_simp [hfk, hfnk, hfn]
  have hre : x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)
      = x ^ k * y ^ (n - k) * ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    ring
  rw [hre, hch]

lemma expTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ expTerm x n := by
  unfold expTerm; positivity

lemma pow_div_factorial_le_expR {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ expR x := by
  unfold expR
  have h := (summable_expTerm x).sum_le_tsum ({k} : Finset ℕ) (fun n _ => expTerm_nonneg hx n)
  simpa [expTerm] using h

lemma expR_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < expR x := by
  have h := pow_div_factorial_le_expR hx 0
  simp at h
  linarith

lemma expR_pos (x : ℝ) : 0 < expR x := by
  rcases le_total 0 x with hx | hx
  · exact expR_pos_of_nonneg hx
  · have hmul : expR x * expR (-x) = 1 := by
      rw [← expR_add, add_neg_cancel, expR_zero]
    have hpos : 0 < expR (-x) := expR_pos_of_nonneg (neg_nonneg.mpr hx)
    nlinarith

lemma expR_neg (x : ℝ) : expR (-x) = (expR x)⁻¹ := by
  have h : expR x * expR (-x) = 1 := by rw [← expR_add, add_neg_cancel, expR_zero]
  exact eq_inv_of_mul_eq_one_right h

lemma expR_sub (x y : ℝ) : expR (x - y) = expR x / expR y := by
  rw [sub_eq_add_neg, expR_add, expR_neg, div_eq_mul_inv]

lemma expR_nat_mul (n : ℕ) (x : ℝ) : expR ((n : ℝ) * x) = (expR x) ^ n := by
  induction n with
  | zero => simp [expR_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, expR_add, ih, pow_succ]

lemma expR_neg_le_div_pow {u : ℝ} (hu : 0 < u) (k : ℕ) :
    expR (-u) ≤ (k.factorial : ℝ) / u ^ k := by
  rw [expR_neg]
  have h := pow_div_factorial_le_expR (le_of_lt hu) k
  have hpos : 0 < u ^ k / (k.factorial : ℝ) := by positivity
  calc
    (expR u)⁻¹ ≤ (u ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ hpos h
    _ = (k.factorial : ℝ) / u ^ k := by field_simp

lemma sum_range_expTerm_le_expR {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range N, expTerm x n ≤ expR x :=
  (summable_expTerm x).sum_le_tsum (Finset.range N) (fun n _ => expTerm_nonneg hx n)

/-- Alternating-series lower bound: for `0 ≤ u ≤ 2 * m + 1`, the partial sum of `expR (-u)`
    through an odd degree `2 * m - 1` is a lower bound for `expR (-u)`. -/
lemma expR_neg_ge_even_tail {u : ℝ} (hu0 : 0 ≤ u) (m : ℕ) (hum : u ≤ 2 * (m : ℝ) + 1) :
    ∑ n ∈ Finset.range (2 * m), expTerm (-u) n ≤ expR (-u) := by
  unfold expR
  have hsplit := (summable_expTerm (-u)).sum_add_tsum_nat_add (2 * m)
  rw [← hsplit]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, expTerm (-u) (k + 2 * m) := by
    have hsum_shifted : Summable (fun k : ℕ => expTerm (-u) (k + 2 * m)) :=
      (summable_nat_add_iff (2 * m)).mpr (summable_expTerm (-u))
    have hpair_nonneg : ∀ j : ℕ,
        0 ≤ expTerm (-u) (2 * j + 2 * m) + expTerm (-u) (2 * j + 1 + 2 * m) := by
      intro j
      unfold expTerm
      have h1 : 2 * j + 2 * m = 2 * (j + m) := by omega
      have h2 : 2 * j + 1 + 2 * m = 2 * (j + m) + 1 := by omega
      rw [h1, h2]
      have heven : (-u) ^ (2 * (j + m)) = u ^ (2 * (j + m)) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      have hodd : (-u) ^ (2 * (j + m) + 1) = -(u ^ (2 * (j + m) + 1)) := by
        rw [pow_succ, heven]; ring
      rw [heven, hodd, Nat.factorial_succ]
      push_cast
      have hfpos : (0 : ℝ) < ((2 * (j + m)).factorial : ℝ) := factorial_pos_real _
      have hden : (0 : ℝ) < (2 * (j + m : ℝ) + 1) := by positivity
      have hle : u ≤ 2 * (j + m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
      have hpow : u ^ (2 * (j + m) + 1) = u ^ (2 * (j + m)) * u := pow_succ u _
      rw [hpow]
      have heq : u ^ (2 * (j + m)) / ((2 * (j + m)).factorial : ℝ)
          + -(u ^ (2 * (j + m)) * u) / ((2 * (j + m : ℝ) + 1) * ((2 * (j + m)).factorial : ℝ))
          = (u ^ (2 * (j + m)) / (((2 * (j + m)).factorial : ℝ) * (2 * (j + m : ℝ) + 1)))
            * (2 * (j + m : ℝ) + 1 - u) := by
        field_simp [hfpos.ne', hden.ne']; ring
      rw [heq]
      exact mul_nonneg (by positivity) (by linarith)
    have h2N_tendsto : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), expTerm (-u) (k + 2 * m))
        atTop (𝓝 (∑' k : ℕ, expTerm (-u) (k + 2 * m))) :=
      (hsum_shifted.hasSum.tendsto_sum_nat).comp h2N_tendsto
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
    induction N with
    | zero => simp
    | succ N ih =>
      have h2N : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [h2N, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hpair_nonneg N]
  linarith

lemma add_one_le_expR (x : ℝ) : 1 + x ≤ expR x := by
  rcases le_total 0 x with hx | hx
  · have h := sum_range_expTerm_le_expR hx 2
    simp [Finset.sum_range_succ, expTerm] at h
    linarith
  · by_cases hx1 : x ≤ -1
    · linarith [expR_pos x]
    · push Not at hx1
      have h := expR_neg_ge_even_tail (u := -x) (by linarith) 1 (by norm_num; linarith)
      simp [Finset.sum_range_succ, expTerm] at h
      linarith

lemma expR_neg_ge_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu5 : u ≤ 5) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ expR (-u) := by
  have h := expR_neg_ge_even_tail hu0 2 (by norm_num; linarith)
  simp only [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    expTerm] at h
  norm_num [Nat.factorial] at h
  linarith

lemma strictMono_expR : StrictMono expR := by
  intro a b hab
  have h1 : 1 < expR (b - a) := by
    have := add_one_le_expR (b - a)
    linarith
  have h2 : expR b = expR a * expR (b - a) := by
    rw [← expR_add]; congr 1; ring
  rw [h2]
  nlinarith [expR_pos a]

lemma monotone_expR : Monotone expR := strictMono_expR.monotone


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
