module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Local Charge Fluctuations and a Screening Bound for the Lieb-Oxford Constant",
Hexagon 2612.03324v1 (2026), https://hexagonmath.org/2612.03324v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/lieb-oxford-screening/tree/98e163b25435f85fc38aae70f351b424f0ceaa53
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Non-Separable Rank-1 Variance Kernel Identity and Discrete Coupled 1D Variance ODE

Author: Samuil Petkov

This module formalizes Lemmas 2.1, 2.2(3), and 2.4 of our Lieb–Oxford upper-bound proof:

1. `rank1_square_identity`:
   Pointwise 3D Euclidean completion of the square for an arbitrary rank-1 non-separable weight
   `λ(s, t) = b(t) / p(s) > 0`:
   `2 ⟨u, v⟩ = (b / p) ‖u‖² + (p / b) ‖v‖² - ‖√(b/p) u - (√(b/p))⁻¹ v‖²`.
2. `discrete_nonseparable_variance_identity`:
   Exact finite-quadrature Tonelli/Fubini variance identity for any strictly positive functions
   `p, b` (generalizing Pálsson's separable choice `b = p = T'`):
   `2 ∑_{i < j} w_i w_j F_i (1 - F_j) ⟨Z'_i, Z'_j⟩ = ∑_i w_i K_{p,b}(i) ‖Z'_i‖² - Rem_{p,b}`.
3. `large_slope_remainder_lb`:
   Pointwise reverse-triangle lower bound on the non-separable remainder term when
   `‖Z'(t)‖ ≤ σ⁻¹ ‖Z'(s)‖`, justifying the large-slope credit `U_{p,b}(s, σ)`.
4. `discrete_stieltjes_ibp` and `discrete_coupled_ode_closure`:
   Exact discrete Stieltjes summation by parts and step-induction closure of the coupled 1D
   variance ODE, proving `J - (3/8) Var_f(Z) ≥ ∑_i Φ_i V_{i+1} + c_T ∑_i 3 t_i V_{i+1}` from
   the binwise ODE step inequality and nonnegativity `P_i ≥ 0`.
5. `pPoly_pos`, `bPoly_pos`, `pPoly_mono`, `bPoly_mono`, `inv_second_deriv_bounds`:
   Positivity and monotonicity of the exact polynomials `p(z), b(z)` used in `lts/run.py`,
   plus the exact rational second-derivative bracket for `g(x) = 1 / f(x)` used in midpoint-Taylor
   integration.
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford

open scoped BigOperators

/-- 3D Euclidean vector represented explicitly as a triple of reals. -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- Euclidean inner product on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Squared Euclidean norm on `Vec3`. -/
def normSq3 (u : Vec3) : ℝ :=
  u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2

/-- Scalar multiplication on `Vec3`. -/
def smul3 (c : ℝ) (u : Vec3) : Vec3 :=
  (c * u.1, c * u.2.1, c * u.2.2)

/-- Vector subtraction on `Vec3`. -/
def sub3 (u v : Vec3) : Vec3 :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

lemma normSq3_nonneg (u : Vec3) : 0 ≤ normSq3 u := by
  unfold normSq3
  positivity

/-- 3D Lagrange identity proving Cauchy–Schwarz `(dot3 u v)^2 ≤ normSq3 u * normSq3 v`. -/
theorem cauchy_schwarz_sq_vec3 (u v : Vec3) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  have hlag : normSq3 u * normSq3 v - (dot3 u v) ^ 2 =
      (u.1 * v.2.1 - u.2.1 * v.1) ^ 2 +
      (u.1 * v.2.2 - u.2.2 * v.1) ^ 2 +
      (u.2.1 * v.2.2 - u.2.2 * v.2.1) ^ 2 := by
    unfold normSq3 dot3
    ring
  have hnn : 0 ≤ normSq3 u * normSq3 v - (dot3 u v) ^ 2 := by
    rw [hlag]
    positivity
  linarith

/-- Linear Cauchy–Schwarz bound `dot3 u v ≤ √(normSq3 u) * √(normSq3 v)`. -/
theorem dot3_le_sqrt_mul_sqrt (u v : Vec3) :
    dot3 u v ≤ Real.sqrt (normSq3 u) * Real.sqrt (normSq3 v) := by
  have hsq : (dot3 u v) ^ 2 ≤ (Real.sqrt (normSq3 u) * Real.sqrt (normSq3 v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (normSq3_nonneg u), Real.sq_sqrt (normSq3_nonneg v)]
    exact cauchy_schwarz_sq_vec3 u v
  have hrhs : 0 ≤ Real.sqrt (normSq3 u) * Real.sqrt (normSq3 v) := by positivity
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (dot3 u v - Real.sqrt (normSq3 u) * Real.sqrt (normSq3 v)) *
      (dot3 u v + Real.sqrt (normSq3 u) * Real.sqrt (normSq3 v)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- **Pointwise Non-Separable Rank-1 Completion-of-the-Square Identity (Lemma 2.1, eq. 2.3).**
For any `p > 0`, `b > 0`, and `u, v ∈ ℝ³` with `λ = b / p`:
`2 ⟨u, v⟩ = (b / p) ‖u‖² + (p / b) ‖v‖² - ‖√(b/p) u - (√(b/p))⁻¹ v‖²`. -/
theorem rank1_square_identity {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (u v : Vec3) :
    2 * dot3 u v =
      (b / p) * normSq3 u + (p / b) * normSq3 v -
        normSq3 (sub3 (smul3 (Real.sqrt (b / p)) u) (smul3 (Real.sqrt (b / p))⁻¹ v)) := by
  have hlam : 0 < b / p := div_pos hb hp
  have hs_pos : 0 < Real.sqrt (b / p) := Real.sqrt_pos.mpr hlam
  have hs_ne : Real.sqrt (b / p) ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt (b / p) ^ 2 = b / p := Real.sq_sqrt (le_of_lt hlam)
  have hexp : normSq3 (sub3 (smul3 (Real.sqrt (b / p)) u) (smul3 (Real.sqrt (b / p))⁻¹ v)) =
      (Real.sqrt (b / p) ^ 2) * normSq3 u -
        2 * (Real.sqrt (b / p) * (Real.sqrt (b / p))⁻¹) * dot3 u v +
        ((Real.sqrt (b / p) ^ 2)⁻¹) * normSq3 v := by
    unfold normSq3 sub3 smul3 dot3
    ring
  rw [hexp, hs_sq, mul_inv_cancel₀ hs_ne, inv_div]
  ring

/-- **Pointwise Large-Slope Remainder Lower Bound (Lemma 2.2(3), eq. 2.5).**
Whenever `‖v‖² ≤ ‖u‖² / σ²` with `σ > 0` and `λ = b / p > 0`, the non-separable remainder
integrand satisfies
`max(0, √λ - 1 / (σ √λ))² ‖u‖² ≤ ‖√λ u - (√λ)⁻¹ v‖²`. -/
theorem large_slope_remainder_lb {p b σ : ℝ} (hp : 0 < p) (hb : 0 < b) (hσ : 0 < σ)
    {u v : Vec3} (hbound : normSq3 v ≤ normSq3 u / σ ^ 2) :
    (max 0 (Real.sqrt (b / p) - 1 / (σ * Real.sqrt (b / p)))) ^ 2 * normSq3 u ≤
      normSq3 (sub3 (smul3 (Real.sqrt (b / p)) u) (smul3 (Real.sqrt (b / p))⁻¹ v)) := by
  set s : ℝ := Real.sqrt (b / p)
  have hlam : 0 < b / p := div_pos hb hp
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam
  have hs_ne : s ≠ 0 := hs_pos.ne'
  by_cases hneg : s - 1 / (σ * s) ≤ 0
  · rw [max_eq_left hneg]
    have h0 : (0 : ℝ) ^ 2 * normSq3 u = 0 := by ring
    rw [h0]
    exact normSq3_nonneg _
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    set nu : ℝ := Real.sqrt (normSq3 u)
    set nv : ℝ := Real.sqrt (normSq3 v)
    have hnu : 0 ≤ nu := Real.sqrt_nonneg _
    have hnv : 0 ≤ nv := Real.sqrt_nonneg _
    have hnu_sq : nu ^ 2 = normSq3 u := Real.sq_sqrt (normSq3_nonneg u)
    have hnv_sq : nv ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg v)
    have hnv_le : nv ≤ nu / σ := by
      have hsq : nv ^ 2 ≤ (nu / σ) ^ 2 := by
        rw [hnv_sq, div_pow, hnu_sq]
        exact hbound
      have hdiv_nn : 0 ≤ nu / σ := div_nonneg hnu (le_of_lt hσ)
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (nv - nu / σ) * (nv + nu / σ) := mul_pos (by linarith) (by linarith)
      linarith
    have hcs : dot3 u v ≤ nu * nv := dot3_le_sqrt_mul_sqrt u v
    have hlin : (s - 1 / (σ * s)) * nu ≤ s * nu - s⁻¹ * nv := by
      have h1 : s⁻¹ * nv ≤ s⁻¹ * (nu / σ) :=
        mul_le_mul_of_nonneg_left hnv_le (inv_nonneg.mpr (le_of_lt hs_pos))
      have h2 : s⁻¹ * (nu / σ) = (1 / (σ * s)) * nu := by ring
      linarith
    have hlin_nn : 0 ≤ (s - 1 / (σ * s)) * nu := mul_nonneg (le_of_lt hneg) hnu
    have hsq_step : ((s - 1 / (σ * s)) * nu) ^ 2 ≤ (s * nu - s⁻¹ * nv) ^ 2 :=
      pow_le_pow_left₀ hlin_nn hlin 2
    have hrhs_eq :
        normSq3 (sub3 (smul3 s u) (smul3 s⁻¹ v)) =
          (s * nu - s⁻¹ * nv) ^ 2 + 2 * (nu * nv - dot3 u v) := by
      have hexp : normSq3 (sub3 (smul3 s u) (smul3 s⁻¹ v)) =
          s ^ 2 * normSq3 u - 2 * (s * s⁻¹) * dot3 u v + (s⁻¹) ^ 2 * normSq3 v := by
        unfold normSq3 sub3 smul3 dot3
        ring
      rw [hexp, mul_inv_cancel₀ hs_ne, ← hnu_sq, ← hnv_sq]
      have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_ne
      calc s ^ 2 * nu ^ 2 - 2 * 1 * dot3 u v + (s⁻¹) ^ 2 * nv ^ 2
          = (s * nu - s⁻¹ * nv) ^ 2 + 2 * (s * s⁻¹) * (nu * nv) - 2 * dot3 u v := by ring
        _ = (s * nu - s⁻¹ * nv) ^ 2 + 2 * (nu * nv - dot3 u v) := by rw [hss]; ring
    have hlhs_eq : (s - 1 / (σ * s)) ^ 2 * normSq3 u = ((s - 1 / (σ * s)) * nu) ^ 2 := by
      rw [mul_pow, hnu_sq]
    rw [hlhs_eq, hrhs_eq]
    linarith

/-- **Discrete Non-Separable Rank-1 Variance Identity (Lemma 2.1, finite Tonelli form).**
For arbitrary strictly positive weights `p, b : Fin N → ℝ` (not required to be equal),
cumulative profile `F : Fin N → ℝ`, quadrature weights `w : Fin N → ℝ`, and `Zp : Fin N → Vec3`,
the covariance quadratic form equals the diagonal kernel sum minus the exact nonnegative
non-separable remainder. -/
theorem discrete_nonseparable_variance_identity {N : ℕ}
    (p b F w : Fin N → ℝ) (Zp : Fin N → Vec3)
    (hp : ∀ i, 0 < p i) (hb : ∀ i, 0 < b i) :
    2 * ∑ i : Fin N, ∑ j : Fin N,
        (if i < j then w i * w j * (F i * (1 - F j)) * dot3 (Zp i) (Zp j) else 0) =
      (∑ i : Fin N,
        w i *
          (F i * (∑ j : Fin N, if i < j then w j * (1 - F j) * b j else 0) / p i +
           (1 - F i) * (∑ j : Fin N, if j < i then w j * F j * p j else 0) / b i) *
          normSq3 (Zp i)) -
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          w i * w j * (F i * (1 - F j)) *
            normSq3 (sub3 (smul3 (Real.sqrt (b j / p i)) (Zp i))
                          (smul3 (Real.sqrt (b j / p i))⁻¹ (Zp j)))
        else 0) := by
  have hterm : ∀ i j : Fin N,
      2 * (if i < j then w i * w j * (F i * (1 - F j)) * dot3 (Zp i) (Zp j) else 0) =
        (if i < j then w i * w j * (F i * (1 - F j)) * ((b j / p i) * normSq3 (Zp i)) else 0) +
        (if i < j then w i * w j * (F i * (1 - F j)) * ((p i / b j) * normSq3 (Zp j)) else 0) -
        (if i < j then
          w i * w j * (F i * (1 - F j)) *
            normSq3 (sub3 (smul3 (Real.sqrt (b j / p i)) (Zp i))
                          (smul3 (Real.sqrt (b j / p i))⁻¹ (Zp j)))
        else 0) := by
    intro i j
    split_ifs
    · have hid := rank1_square_identity (hp i) (hb j) (Zp i) (Zp j)
      calc 2 * (w i * w j * (F i * (1 - F j)) * dot3 (Zp i) (Zp j))
          = w i * w j * (F i * (1 - F j)) * (2 * dot3 (Zp i) (Zp j)) := by ring
        _ = w i * w j * (F i * (1 - F j)) *
              ((b j / p i) * normSq3 (Zp i) + (p i / b j) * normSq3 (Zp j) -
                normSq3 (sub3 (smul3 (Real.sqrt (b j / p i)) (Zp i))
                              (smul3 (Real.sqrt (b j / p i))⁻¹ (Zp j)))) := by rw [hid]
        _ = _ := by ring
    · ring
  have h1 :
      2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then w i * w j * (F i * (1 - F j)) * dot3 (Zp i) (Zp j) else 0) =
        (∑ i : Fin N, ∑ j : Fin N,
          if i < j then w i * w j * (F i * (1 - F j)) * ((b j / p i) * normSq3 (Zp i)) else 0) +
        (∑ i : Fin N, ∑ j : Fin N,
          if i < j then w i * w j * (F i * (1 - F j)) * ((p i / b j) * normSq3 (Zp j)) else 0) -
        (∑ i : Fin N, ∑ j : Fin N,
          if i < j then
            w i * w j * (F i * (1 - F j)) *
              normSq3 (sub3 (smul3 (Real.sqrt (b j / p i)) (Zp i))
                            (smul3 (Real.sqrt (b j / p i))⁻¹ (Zp j)))
          else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hup :
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j then w i * w j * (F i * (1 - F j)) * ((b j / p i) * normSq3 (Zp i)) else 0) =
      ∑ i : Fin N,
        w i * (F i * (∑ j : Fin N, if i < j then w j * (1 - F j) * b j else 0) / p i) *
          normSq3 (Zp i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfactor :
        w i * (F i * (∑ j : Fin N, if i < j then w j * (1 - F j) * b j else 0) / p i) *
          normSq3 (Zp i) =
        (w i * F i / p i * normSq3 (Zp i)) *
          (∑ j : Fin N, if i < j then w j * (1 - F j) * b j else 0) := by
      ring
    rw [hfactor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hdn :
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j then w i * w j * (F i * (1 - F j)) * ((p i / b j) * normSq3 (Zp j)) else 0) =
      ∑ j : Fin N,
        w j * ((1 - F j) * (∑ i : Fin N, if i < j then w i * F i * p i else 0) / b j) *
          normSq3 (Zp j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfactor :
        w j * ((1 - F j) * (∑ i : Fin N, if i < j then w i * F i * p i else 0) / b j) *
          normSq3 (Zp j) =
        (w j * (1 - F j) / b j * normSq3 (Zp j)) *
          (∑ i : Fin N, if i < j then w i * F i * p i else 0) := by
      ring
    rw [hfactor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h1, hup, hdn, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Discrete Stieltjes Integration by Parts and 1D Coupled Variance ODE Closure -/

/-- Exact discrete Stieltjes summation by parts with `P 0 = 0`. -/
theorem discrete_stieltjes_ibp (M : ℕ) (P V : ℕ → ℝ) (hP0 : P 0 = 0) :
    ∑ i ∈ Finset.range M, (P (i + 1) - P i) * V (i + 1) =
      P M * V M + ∑ i ∈ Finset.range M, P i * (V i - V (i + 1)) := by
  induction M with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, hP0]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Discrete Coupled 1D Variance ODE Step-Induction Closure (Lemma 2.4).**
Given a nonnegative discrete ODE trajectory `P_0 = 0, P_1, ..., P_M ≥ 0` (including arbitrary
sound downward rounding jumps, since the step condition is an inequality `P_{i+1} - P_i ≤ ...`),
a nonincreasing nonnegative moment curve `V`, and a binwise slope/remainder reserve `G_i ≤ K_i`,
proves the global coupled reserve inequality
`J - (3/8) Var ≥ ∑_i Φ_i V_{i+1} + c_T ∑_i 3 t_i V_{i+1}`. -/
theorem discrete_coupled_ode_closure (M : ℕ)
    (P V Y w W K U G phi t : ℕ → ℝ) (J Var cT : ℝ)
    (hP0 : P 0 = 0)
    (hPM : 0 ≤ P M)
    (hV_nn : ∀ i, 0 ≤ V i)
    (hw_nn : ∀ i ∈ Finset.range M, 0 ≤ w i)
    (hY_le_V : ∀ i ∈ Finset.range M, Y i ≤ V (i + 1))
    (hG_le_K : ∀ i ∈ Finset.range M, G i ≤ K i)
    (hODE_step : ∀ i ∈ Finset.range M,
      P (i + 1) - P i ≤ w i * (W i - K i + G i) - (8 / 3 : ℝ) * phi i - 8 * cT * t i)
    (hSlope_reserve : ∀ i ∈ Finset.range M,
      w i * G i * Y i ≤ P i * (V i - V (i + 1)) + w i * U i * Y i)
    (hBase : (8 / 3 : ℝ) * (J - (3 / 8 : ℝ) * Var) ≥
      ∑ i ∈ Finset.range M, w i * (W i * V (i + 1) - (K i - U i) * Y i)) :
    (∑ i ∈ Finset.range M, phi i * V (i + 1)) +
        cT * (∑ i ∈ Finset.range M, 3 * t i * V (i + 1)) ≤
      J - (3 / 8 : ℝ) * Var := by
  have hbin : ∀ i ∈ Finset.range M,
      (P (i + 1) - P i) * V (i + 1) +
        ((8 / 3 : ℝ) * phi i + 8 * cT * t i) * V (i + 1) ≤
      w i * (W i * V (i + 1) - (K i - U i) * Y i) + P i * (V i - V (i + 1)) := by
    intro i hi
    have h1 : (P (i + 1) - P i) * V (i + 1) ≤
        (w i * (W i - K i + G i) - (8 / 3 : ℝ) * phi i - 8 * cT * t i) * V (i + 1) :=
      mul_le_mul_of_nonneg_right (hODE_step i hi) (hV_nn (i + 1))
    have hKG_nn : 0 ≤ w i * (K i - G i) :=
      mul_nonneg (hw_nn i hi) (sub_nonneg.mpr (hG_le_K i hi))
    have h2 : w i * (K i - G i) * Y i ≤ w i * (K i - G i) * V (i + 1) :=
      mul_le_mul_of_nonneg_left (hY_le_V i hi) hKG_nn
    have h3 := hSlope_reserve i hi
    linarith
  have hsum :
      ∑ i ∈ Finset.range M,
        ((P (i + 1) - P i) * V (i + 1) + ((8 / 3 : ℝ) * phi i + 8 * cT * t i) * V (i + 1)) ≤
      ∑ i ∈ Finset.range M,
        (w i * (W i * V (i + 1) - (K i - U i) * Y i) + P i * (V i - V (i + 1))) :=
    Finset.sum_le_sum hbin
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, discrete_stieltjes_ibp M P V hP0] at hsum
  have hPMVM : 0 ≤ P M * V M := mul_nonneg hPM (hV_nn M)
  have hlin_sum :
      ∑ i ∈ Finset.range M, ((8 / 3 : ℝ) * phi i + 8 * cT * t i) * V (i + 1) =
        (8 / 3 : ℝ) *
          ((∑ i ∈ Finset.range M, phi i * V (i + 1)) +
            cT * (∑ i ∈ Finset.range M, 3 * t i * V (i + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlin_sum] at hsum
  linarith

/-! ### Exact Kernel Polynomials `p(z), b(z)` and Midpoint-Taylor Second-Derivative Bracket -/

/-- Exact positive increasing polynomial `p(z) = 1 + (3/8)z + (9/4)z² + (1/3)z⁴` from `lts/run.py`.
-/
noncomputable def pPoly (z : ℝ) : ℝ :=
  1 + (3 / 8 : ℝ) * z + (9 / 4 : ℝ) * z ^ 2 + (1 / 3 : ℝ) * z ^ 4

/-- Exact positive increasing polynomial `b(z)` from `lts/run.py`. -/
noncomputable def bPoly (z : ℝ) : ℝ :=
  (5 / 4 : ℝ) + (9 / 20 : ℝ) * z + (18 / 5 : ℝ) * z ^ 2 + (6 / 5 : ℝ) * z ^ 4 +
    (7 / 4 : ℝ) * z ^ 7 + z ^ 11

theorem pPoly_pos {z : ℝ} (hz : 0 ≤ z) : 0 < pPoly z := by
  unfold pPoly
  positivity

theorem bPoly_pos {z : ℝ} (hz : 0 ≤ z) : 0 < bPoly z := by
  unfold bPoly
  positivity

theorem pPoly_mono {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h : z₁ ≤ z₂) : pPoly z₁ ≤ pPoly z₂ := by
  unfold pPoly
  have h2 : z₁ ^ 2 ≤ z₂ ^ 2 := pow_le_pow_left₀ hz₁ h 2
  have h4 : z₁ ^ 4 ≤ z₂ ^ 4 := pow_le_pow_left₀ hz₁ h 4
  linarith

theorem bPoly_mono {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h : z₁ ≤ z₂) : bPoly z₁ ≤ bPoly z₂ := by
  unfold bPoly
  have h2 : z₁ ^ 2 ≤ z₂ ^ 2 := pow_le_pow_left₀ hz₁ h 2
  have h4 : z₁ ^ 4 ≤ z₂ ^ 4 := pow_le_pow_left₀ hz₁ h 4
  have h7 : z₁ ^ 7 ≤ z₂ ^ 7 := pow_le_pow_left₀ hz₁ h 7
  have h11 : z₁ ^ 11 ≤ z₂ ^ 11 := pow_le_pow_left₀ hz₁ h 11
  linarith

/-- Exact rational second-derivative bracket for `g(ξ) = 1 / f(ξ)` when `f, f', f'' ≥ 0` are
nondecreasing on `[x_l, x_h]` with `f(x_l) > 0`:
`-max(0, f(x_h) f''(x_h) - 2 f'(x_l)^2) / f(x_l)^3 ≤ (2 f'(ξ)^2 - f(ξ) f''(ξ)) / f(ξ)^3 ≤
  max(0, 2 f'(x_h)^2 - f(x_l) f''(x_l)) / f(x_l)^3`. -/
theorem inv_second_deriv_bounds
    {fl f fh f1l f1 f1h f2l f2 f2h : ℝ}
    (hfl_pos : 0 < fl) (hfl : fl ≤ f) (hfh : f ≤ fh)
    (hf1l_nn : 0 ≤ f1l) (hf1l : f1l ≤ f1) (hf1h : f1 ≤ f1h)
    (hf2l_nn : 0 ≤ f2l) (hf2l : f2l ≤ f2) (hf2h : f2 ≤ f2h) :
    -(max 0 (fh * f2h - 2 * f1l ^ 2)) / fl ^ 3 ≤ (2 * f1 ^ 2 - f * f2) / f ^ 3 ∧
      (2 * f1 ^ 2 - f * f2) / f ^ 3 ≤ (max 0 (2 * f1h ^ 2 - fl * f2l)) / fl ^ 3 := by
  have hf_pos : 0 < f := lt_of_lt_of_le hfl_pos hfl
  have hfl3_pos : 0 < fl ^ 3 := pow_pos hfl_pos 3
  have hf3_pos : 0 < f ^ 3 := pow_pos hf_pos 3
  have hfl3_le : fl ^ 3 ≤ f ^ 3 := pow_le_pow_left₀ (le_of_lt hfl_pos) hfl 3
  have hf1_nn : 0 ≤ f1 := le_trans hf1l_nn hf1l
  have hf2_nn : 0 ≤ f2 := le_trans hf2l_nn hf2l
  have hsq_lo : f1l ^ 2 ≤ f1 ^ 2 := pow_le_pow_left₀ hf1l_nn hf1l 2
  have hsq_hi : f1 ^ 2 ≤ f1h ^ 2 := pow_le_pow_left₀ hf1_nn hf1h 2
  have hprod_lo : fl * f2l ≤ f * f2 :=
    mul_le_mul hfl hf2l hf2l_nn (le_of_lt hf_pos)
  have hprod_hi : f * f2 ≤ fh * f2h :=
    mul_le_mul hfh hf2h hf2_nn (le_trans (le_of_lt hf_pos) hfh)
  constructor
  · have hnum : -(max 0 (fh * f2h - 2 * f1l ^ 2)) ≤ 2 * f1 ^ 2 - f * f2 := by
      have hm : fh * f2h - 2 * f1l ^ 2 ≤ max 0 (fh * f2h - 2 * f1l ^ 2) := le_max_right _ _
      linarith
    have hmax_nn : 0 ≤ max 0 (fh * f2h - 2 * f1l ^ 2) := le_max_left _ _
    have hstep1 : -(max 0 (fh * f2h - 2 * f1l ^ 2)) / fl ^ 3 ≤
        -(max 0 (fh * f2h - 2 * f1l ^ 2)) / f ^ 3 := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hmax_nn hfl3_pos hfl3_le
    have hstep2 : -(max 0 (fh * f2h - 2 * f1l ^ 2)) / f ^ 3 ≤ (2 * f1 ^ 2 - f * f2) / f ^ 3 :=
      div_le_div_of_nonneg_right hnum (le_of_lt hf3_pos)
    exact le_trans hstep1 hstep2
  · have hnum : 2 * f1 ^ 2 - f * f2 ≤ max 0 (2 * f1h ^ 2 - fl * f2l) := by
      have hm : 2 * f1h ^ 2 - fl * f2l ≤ max 0 (2 * f1h ^ 2 - fl * f2l) := le_max_right _ _
      linarith
    have hmax_nn : 0 ≤ max 0 (2 * f1h ^ 2 - fl * f2l) := le_max_left _ _
    have hstep1 : (2 * f1 ^ 2 - f * f2) / f ^ 3 ≤ (max 0 (2 * f1h ^ 2 - fl * f2l)) / f ^ 3 :=
      div_le_div_of_nonneg_right hnum (le_of_lt hf3_pos)
    have hstep2 : (max 0 (2 * f1h ^ 2 - fl * f2l)) / f ^ 3 ≤
        (max 0 (2 * f1h ^ 2 - fl * f2l)) / fl ^ 3 :=
      div_le_div_of_nonneg_left hmax_nn hfl3_pos hfl3_le
    exact le_trans hstep1 hstep2

end LiebOxford

end

end Papers.lieb_oxford_screening
