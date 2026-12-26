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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Singularity-Free `p = 2` Occupancy Bounds and Exact Pointwise Moment Inequalities

Author: Samuil Petkov

This module formalizes Lemmas 3.2 and 3.3 of our Lieb–Oxford upper-bound proof:

1. `E_moment_pointwise`, `D_moment_pointwise`, `moment_quad_identity`:
   Exact pointwise algebraic inequalities
   `(1 - 1 / u)_+^2 ≤ (1 - d)(1 - u)^2 + d` and
   `(1 - u (1 - d))_+^2 ≤ (1 - d)(1 - u)^2 + d` for all `u > 0`, `d ∈ [0, 1]`,
   which immediately yield `‖E_s‖₂² ≤ (9/4) v(s)` and `‖D_s‖₂² ≤ (9/4) v(s)` (eq. 3.8).
2. `pointwise_occupancy_step`:
   Pointwise differential-integral step (eq. 3.62) deriving
   `(t B_u / B_t) q_u³ ≤ S_t + t q_u D_t + (t q_u / B_t) intE` from
   `q_t² ≤ c_t S_t / q_t + D_t`, `t c_t ≤ 1`, `0 < q_u ≤ q_t`, and
   `B_u q_u² - B_t q_t² ≤ intE`.
3. `b0Poly_pos`, `b0Poly_mono`, `CTsqPoly_pos`, `CTsqPoly_mono`:
   Strict positivity and monotonicity on `(0, 1]` of the singularity-free occupancy polynomials
   `b₀(z) = (1 - ε₀) ((3/4) z⁴ - (3/8) z⁶)` and
   `C_T(z)² = (9 / (4 (1 - ε₀)²)) ((3/4) z⁴ - (3/4) z⁶ + (27/128) z⁸)` (eq. 3.6), proved via
   elementary sum-of-squares / Simpson-quadrature algebraic identities with zero calculus imports.
4. `occupancy_young_bound`:
   Exact Young's inequality elimination (eq. 3.7) proving
   `X ≤ (1 / ((1 - θ) b₀)) L + (u C_T² / (4 θ (1 - θ) b₀²)) T` from
   `b₀ X ≤ L + C_T √(u X T)`.
5. `case1_closure`, `case1_concrete_delta`, `case2_A_lower_bound`:
   Two-case split on `η_T = 3 T / (4 I)` at `ε₀ = 10⁻⁴` (Lemma 3.2), certifying
   `δ_case1 = 1 / 15000000` in Case 1 and `z⁴ A ≥ I - (3/2) T` in Case 2.
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford

/-! ### 1. Exact Pointwise Moment Inequalities (`‖E_s‖₂², ‖D_s‖₂² ≤ (9/4) v(s)`) -/

/-- Exact quadratic moment identity matching (3.8):
`(1 - d)(1 - c k)² + d = 1 - 2 c k (1 - d) + c² k² (1 - d)`. -/
theorem moment_quad_identity (c k d : ℝ) :
    (1 - d) * (1 - c * k) ^ 2 + d =
      1 - 2 * c * k * (1 - d) + c ^ 2 * k ^ 2 * (1 - d) := by
  ring

/-- **Pointwise `E_s` moment inequality (Lemma 3.3, eq. 3.8):**
`(max 0 (1 - 1 / u))² ≤ (1 - d)(1 - u)² + d` for all `u > 0` and `d ∈ [0, 1]`. -/
theorem E_moment_pointwise {u d : ℝ} (hu : 0 < u) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (max 0 (1 - 1 / u)) ^ 2 ≤ (1 - d) * (1 - u) ^ 2 + d := by
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd1
  by_cases hu1 : u ≤ 1
  · have hle0 : 1 - 1 / u ≤ 0 := by
      have hinv : 1 ≤ 1 / u := (le_div_iff₀ hu).mpr (by linarith)
      linarith
    rw [max_eq_left hle0]
    have h0 : (0 : ℝ) ^ 2 = 0 := by ring
    rw [h0]
    positivity
  · push Not at hu1
    have hgt0 : 0 < 1 - 1 / u := by
      have hinv : 1 / u < 1 := (div_lt_iff₀ hu).mpr (by linarith)
      linarith
    rw [max_eq_right (le_of_lt hgt0)]
    have hle_sq : (1 - 1 / u) ^ 2 ≤ (1 - u) ^ 2 := by
      have hdiff : (1 - u) ^ 2 - (1 - 1 / u) ^ 2 =
          (u - 1) ^ 2 * (u - 1) * (u + 1) / u ^ 2 := by
        field_simp [hu.ne']
        ring
      have hu1_nn : 0 ≤ u - 1 := by linarith
      have hnn : 0 ≤ (u - 1) ^ 2 * (u - 1) * (u + 1) / u ^ 2 := by positivity
      linarith
    have hle_one : (1 - 1 / u) ^ 2 ≤ 1 := by
      have hdiff : 1 - (1 - 1 / u) ^ 2 = (2 * u - 1) / u ^ 2 := by
        field_simp [hu.ne']
        ring
      have h2u : 0 ≤ 2 * u - 1 := by linarith
      have hnn : 0 ≤ (2 * u - 1) / u ^ 2 := by positivity
      linarith
    have hm1 : (1 - d) * (1 - 1 / u) ^ 2 ≤ (1 - d) * (1 - u) ^ 2 :=
      mul_le_mul_of_nonneg_left hle_sq h1d
    have hm2 : d * (1 - 1 / u) ^ 2 ≤ d * 1 :=
      mul_le_mul_of_nonneg_left hle_one hd0
    linarith

/-- **Pointwise `D_s` moment inequality (Lemma 3.3, eq. 3.8):**
`(max 0 (1 - u (1 - d)))² ≤ (1 - d)(1 - u)² + d` for all `u ≥ 0` and `d ∈ [0, 1]`. -/
theorem D_moment_pointwise {u d : ℝ} (_hu : 0 ≤ u) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (max 0 (1 - u * (1 - d))) ^ 2 ≤ (1 - d) * (1 - u) ^ 2 + d := by
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd1
  by_cases hneg : 1 - u * (1 - d) ≤ 0
  · rw [max_eq_left hneg]
    have h0 : (0 : ℝ) ^ 2 = 0 := by ring
    rw [h0]
    positivity
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    have hdiff : ((1 - d) * (1 - u) ^ 2 + d) - (1 - u * (1 - d)) ^ 2 =
        u ^ 2 * (1 - d) * d := by
      ring
    have hnn : 0 ≤ u ^ 2 * (1 - d) * d := by positivity
    linarith

/-! ### 2. Pointwise Differential-Integral Occupancy Step -/

/-- Pointwise occupancy comparison (Lemma 3.3, eq. 3.62): from `q_t² ≤ c_t S_t / q_t + D_t`,
`t c_t ≤ 1`, `0 < q_u ≤ q_t`, `B_t > 0`, and `B_u q_u² ≤ B_t q_t² + intE`, we obtain
`(t B_u / B_t) q_u³ ≤ S_t + t q_u D_t + (t q_u / B_t) intE`. -/
theorem pointwise_occupancy_step {t Bu Bt qu qt ct St Dt intE : ℝ}
    (ht : 0 < t) (hBt : 0 < Bt) (hqu : 0 < qu) (hqu_le : qu ≤ qt)
    (hSt : 0 ≤ St) (hct : 0 ≤ ct) (htc : t * ct ≤ 1)
    (hqt_bound : qt ^ 2 ≤ ct * St / qt + Dt)
    (hint : Bu * qu ^ 2 ≤ Bt * qt ^ 2 + intE) :
    (t * Bu / Bt) * qu ^ 3 ≤ St + t * qu * Dt + (t * qu / Bt) * intE := by
  have hdiv_le : qt ^ 2 ≤ ct * St / qu + Dt := by
    have h1 : ct * St / qt ≤ ct * St / qu :=
      div_le_div_of_nonneg_left (mul_nonneg hct hSt) hqu hqu_le
    linarith
  have hmul_Bt : Bu * qu ^ 2 ≤ Bt * (ct * St / qu + Dt) + intE := by
    have h1 : Bt * qt ^ 2 ≤ Bt * (ct * St / qu + Dt) :=
      mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hBt)
    linarith
  have hscale : 0 < t * qu / Bt := div_pos (mul_pos ht hqu) hBt
  have h2 : (t * qu / Bt) * (Bu * qu ^ 2) ≤
      (t * qu / Bt) * (Bt * (ct * St / qu + Dt) + intE) :=
    mul_le_mul_of_nonneg_left hmul_Bt (le_of_lt hscale)
  have hlhs : (t * qu / Bt) * (Bu * qu ^ 2) = (t * Bu / Bt) * qu ^ 3 := by
    ring
  have hrhs : (t * qu / Bt) * (Bt * (ct * St / qu + Dt) + intE) =
      (t * ct) * St + t * qu * Dt + (t * qu / Bt) * intE := by
    field_simp [hBt.ne', hqu.ne']
  have htcSt : (t * ct) * St ≤ St := by
    have h1 := mul_le_mul_of_nonneg_right htc hSt
    linarith
  linarith

/-! ### 3. Singularity-Free Occupancy Polynomials `b₀(z)` and `C_T(z)²` (Lemma 3.3) -/

/-- Singularity-free occupancy coefficient `b₀(z) = (1 - ε₀) ((3/4) z⁴ - (3/8) z⁶)`. -/
noncomputable def b0Poly (eps0 z : ℝ) : ℝ :=
  (1 - eps0) * ((3 / 4 : ℝ) * z ^ 4 - (3 / 8 : ℝ) * z ^ 6)

/-- Singularity-free occupancy error coefficient
`C_T(z)² = (9 / (4 (1 - ε₀)²)) ((3/4) z⁴ - (3/4) z⁶ + (27/128) z⁸)`. -/
noncomputable def CTsqPoly (eps0 z : ℝ) : ℝ :=
  ((9 : ℝ) / (4 * (1 - eps0) ^ 2)) *
    ((3 / 4 : ℝ) * z ^ 4 - (3 / 4 : ℝ) * z ^ 6 + (27 / 128 : ℝ) * z ^ 8)

/-- Strict positivity of `b₀(z)` for `ε₀ < 1` and `z ∈ (0, 1]`. -/
theorem b0Poly_pos {eps0 z : ℝ} (heps : eps0 < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < b0Poly eps0 z := by
  unfold b0Poly
  have h1e : 0 < 1 - eps0 := sub_pos.mpr heps
  have hz2_le : z ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (le_of_lt hz0) hz1 2
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
  have hfac : (3 / 4 : ℝ) * z ^ 4 - (3 / 8 : ℝ) * z ^ 6 =
      (3 / 8 : ℝ) * z ^ 4 * (2 - z ^ 2) := by ring
  rw [hfac]
  have h2z : 0 < 2 - z ^ 2 := by linarith
  positivity

/-- Monotonicity of `b₀(z)` on `[0, 1]` (zero calculus imports; elementary algebraic factorization).
-/
theorem b0Poly_mono {eps0 z₁ z₂ : ℝ} (heps : eps0 < 1)
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) :
    b0Poly eps0 z₁ ≤ b0Poly eps0 z₂ := by
  unfold b0Poly
  set a : ℝ := z₁ ^ 2
  set b : ℝ := z₂ ^ 2
  have ha0 : 0 ≤ a := sq_nonneg z₁
  have hb0 : 0 ≤ b := sq_nonneg z₂
  have hab : a ≤ b := pow_le_pow_left₀ hz₁ hz₁₂ 2
  have hb1 : b ≤ 1 := by
    have h := pow_le_pow_left₀ (le_trans hz₁ hz₁₂) hz₂ 2
    dsimp only [b]
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
  have ha1 : a ≤ 1 := le_trans hab hb1
  have hdiff : ((3 / 4 : ℝ) * z₂ ^ 4 - (3 / 8 : ℝ) * z₂ ^ 6) -
      ((3 / 4 : ℝ) * z₁ ^ 4 - (3 / 8 : ℝ) * z₁ ^ 6) =
      (3 / 8 : ℝ) * (b - a) * (a * (1 - a) + b * (1 - b) + a * (1 - b) + b) := by
    dsimp only [a, b]
    ring
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hnn : 0 ≤ (3 / 8 : ℝ) * (b - a) * (a * (1 - a) + b * (1 - b) + a * (1 - b) + b) := by
    positivity
  have h1e : 0 < 1 - eps0 := sub_pos.mpr heps
  exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1e)

/-- Strict positivity of `C_T(z)²` for `ε₀ < 1` and all `z > 0`. -/
theorem CTsqPoly_pos {eps0 z : ℝ} (heps : eps0 < 1) (hz0 : 0 < z) :
    0 < CTsqPoly eps0 z := by
  unfold CTsqPoly
  have h1e : 0 < 1 - eps0 := sub_pos.mpr heps
  have hfac : (3 / 4 : ℝ) * z ^ 4 - (3 / 4 : ℝ) * z ^ 6 + (27 / 128 : ℝ) * z ^ 8 =
      (3 / 128 : ℝ) * z ^ 4 * ((3 * z ^ 2 - 16 / 3) ^ 2 + 32 / 9) := by
    ring
  rw [hfac]
  positivity

/-- Monotonicity of `C_T(z)²` for all `0 ≤ z₁ ≤ z₂` (exact Simpson sum-of-squares identity;
requires zero calculus imports and holds even beyond `z = 1`!). -/
theorem CTsqPoly_mono {eps0 z₁ z₂ : ℝ} (heps : eps0 < 1) (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    CTsqPoly eps0 z₁ ≤ CTsqPoly eps0 z₂ := by
  unfold CTsqPoly
  set a : ℝ := z₁ ^ 2
  set b : ℝ := z₂ ^ 2
  have ha0 : 0 ≤ a := sq_nonneg z₁
  have hb0 : 0 ≤ b := sq_nonneg z₂
  have hab : a ≤ b := pow_le_pow_left₀ hz₁ hz₁₂ 2
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdiff :
      ((3 / 4 : ℝ) * z₂ ^ 4 - (3 / 4 : ℝ) * z₂ ^ 6 + (27 / 128 : ℝ) * z₂ ^ 8) -
      ((3 / 4 : ℝ) * z₁ ^ 4 - (3 / 4 : ℝ) * z₁ ^ 6 + (27 / 128 : ℝ) * z₁ ^ 8) =
      ((b - a) / 128) *
        (2 * a * (4 - 3 * a) ^ 2 +
         4 * (a + b) * (4 - (3 / 2 : ℝ) * (a + b)) ^ 2 +
         2 * b * (4 - 3 * b) ^ 2) := by
    dsimp only [a, b]
    ring
  have hnn : 0 ≤ ((b - a) / 128) *
      (2 * a * (4 - 3 * a) ^ 2 +
       4 * (a + b) * (4 - (3 / 2 : ℝ) * (a + b)) ^ 2 +
       2 * b * (4 - 3 * b) ^ 2) := by
    positivity
  have h1e : 0 < 1 - eps0 := sub_pos.mpr heps
  have hpre : 0 < (9 : ℝ) / (4 * (1 - eps0) ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpre)

/-! ### 4. Young's Inequality Elimination and Two-Case Closure (Lemmas 3.2–3.3) -/

/-- **Occupancy Young Elimination (Lemma 3.3, eq. 3.7):**
From `b₀ X ≤ L + C_T √(u X T)` with `b₀ > 0`, `θ ∈ (0, 1)`, `u, X, T, C_T ≥ 0`,
deduces `X ≤ (1 / ((1 - θ) b₀)) L + (u C_T² / (4 θ (1 - θ) b₀²)) T`. -/
theorem occupancy_young_bound {b₀ X L CT u T θ : ℝ}
    (hb₀ : 0 < b₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hu : 0 ≤ u) (hX : 0 ≤ X) (hT : 0 ≤ T) (_hCT : 0 ≤ CT)
    (hocc : b₀ * X ≤ L + CT * Real.sqrt (u * X * T)) :
    X ≤ (1 / ((1 - θ) * b₀)) * L + (u * CT ^ 2 / (4 * θ * (1 - θ) * b₀ ^ 2)) * T := by
  have hsq_nn : 0 ≤ (2 * θ * b₀ * Real.sqrt X - CT * Real.sqrt (u * T)) ^ 2 := sq_nonneg _
  have hsqrt_mul : Real.sqrt (u * X * T) = Real.sqrt X * Real.sqrt (u * T) := by
    have heq : u * X * T = X * (u * T) := by ring
    rw [heq, Real.sqrt_mul hX]
  have hX_sq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
  have huT_sq : Real.sqrt (u * T) ^ 2 = u * T := Real.sq_sqrt (mul_nonneg hu hT)
  have hyoung_raw : 4 * θ * b₀ * (CT * Real.sqrt (u * X * T)) ≤
      4 * θ ^ 2 * b₀ ^ 2 * X + CT ^ 2 * (u * T) := by
    have hexp : (2 * θ * b₀ * Real.sqrt X - CT * Real.sqrt (u * T)) ^ 2 =
        4 * θ ^ 2 * b₀ ^ 2 * Real.sqrt X ^ 2 -
          4 * θ * b₀ * (CT * (Real.sqrt X * Real.sqrt (u * T))) +
          CT ^ 2 * Real.sqrt (u * T) ^ 2 := by
      ring
    rw [hX_sq, huT_sq, ← hsqrt_mul] at hexp
    linarith
  have h4tb : 0 < 4 * θ * b₀ := by positivity
  have hyoung : CT * Real.sqrt (u * X * T) ≤
      θ * b₀ * X + u * CT ^ 2 * T / (4 * θ * b₀) := by
    have hrhs : (4 * θ * b₀) * (θ * b₀ * X + u * CT ^ 2 * T / (4 * θ * b₀)) =
        4 * θ ^ 2 * b₀ ^ 2 * X + CT ^ 2 * (u * T) := by
      field_simp [hθ0.ne', hb₀.ne']
    exact le_of_mul_le_mul_left (by linarith) h4tb
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hden : 0 < (1 - θ) * b₀ := mul_pos h1θ hb₀
  have hstep : (1 - θ) * b₀ * X ≤ L + u * CT ^ 2 * T / (4 * θ * b₀) := by linarith
  have hrhs2 : ((1 - θ) * b₀) *
      ((1 / ((1 - θ) * b₀)) * L + (u * CT ^ 2 / (4 * θ * (1 - θ) * b₀ ^ 2)) * T) =
      L + u * CT ^ 2 * T / (4 * θ * b₀) := by
    field_simp [h1θ.ne', hb₀.ne', hθ0.ne']
  exact le_of_mul_le_mul_left (by linarith) hden

/-- **Case 1 Closure (Lemma 3.2(1)):** when `η_T = 3 T / (4 I) ≥ ε₀` and the coupled ODE
certifies `reserve ≥ λ_{T,1} T`, we obtain `reserve ≥ (4/3) ε₀ λ_{T,1} I`. -/
theorem case1_closure {T I eps0 lamT1 reserve : ℝ}
    (hI : 0 < I) (hlam : 0 ≤ lamT1)
    (hcase1 : eps0 ≤ 3 * T / (4 * I))
    (hode : lamT1 * T ≤ reserve) :
    (4 / 3 : ℝ) * eps0 * lamT1 * I ≤ reserve := by
  have hT_ge : (4 / 3 : ℝ) * eps0 * I ≤ T := by
    have h4I : 0 < 4 * I := by positivity
    have h1 : eps0 * (4 * I) ≤ 3 * T := (le_div_iff₀ h4I).mp hcase1
    linarith
  have hmul : lamT1 * ((4 / 3 : ℝ) * eps0 * I) ≤ lamT1 * T :=
    mul_le_mul_of_nonneg_left hT_ge hlam
  linarith

/-- Concrete Case 1 constant in `lts/run.py`: `(4/3) * 10⁻⁴ * (1/2000) = 1 / 15000000`. -/
theorem case1_concrete_delta :
    (4 / 3 : ℝ) * ((1 : ℝ) / 10000) * ((1 : ℝ) / 2000) = (1 : ℝ) / 15000000 := by
  norm_num

/-- **Case 2 `A_u` Lower Bound (Lemma 3.2(2), eq. 3.3):**
From `z² √A ≥ √I - 3 T / (4 √I)` with `I > 0`, `A ≥ 0`, expanding `(z² √A - √I)² ≥ 0` yields
`z⁴ A ≥ I - (3/2) T`. -/
theorem case2_A_lower_bound {z A I T : ℝ} (hI : 0 < I) (hA : 0 ≤ A)
    (hroot : Real.sqrt I - 3 * T / (4 * Real.sqrt I) ≤ z ^ 2 * Real.sqrt A) :
    I - (3 / 2 : ℝ) * T ≤ z ^ 4 * A := by
  have hsI_pos : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have hsI_sq : Real.sqrt I ^ 2 = I := Real.sq_sqrt (le_of_lt hI)
  have hsA_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hsq : 0 ≤ (z ^ 2 * Real.sqrt A - Real.sqrt I) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt I * (Real.sqrt I - 3 * T / (4 * Real.sqrt I)) ≤
      Real.sqrt I * (z ^ 2 * Real.sqrt A) :=
    mul_le_mul_of_nonneg_left hroot (le_of_lt hsI_pos)
  have hsimp : Real.sqrt I * (Real.sqrt I - 3 * T / (4 * Real.sqrt I)) =
      I - (3 / 4 : ℝ) * T := by
    have hne : Real.sqrt I ≠ 0 := hsI_pos.ne'
    calc Real.sqrt I * (Real.sqrt I - 3 * T / (4 * Real.sqrt I))
        = Real.sqrt I ^ 2 - (3 / 4 : ℝ) * T * (Real.sqrt I / Real.sqrt I) := by ring
      _ = I - (3 / 4 : ℝ) * T := by rw [hsI_sq, div_self hne]; ring
  have hexp : (z ^ 2 * Real.sqrt A - Real.sqrt I) ^ 2 =
      z ^ 4 * A - 2 * (Real.sqrt I * (z ^ 2 * Real.sqrt A)) + I := by
    calc (z ^ 2 * Real.sqrt A - Real.sqrt I) ^ 2
        = z ^ 4 * (Real.sqrt A ^ 2) - 2 * (Real.sqrt I * (z ^ 2 * Real.sqrt A)) +
          Real.sqrt I ^ 2 := by ring
      _ = z ^ 4 * A - 2 * (Real.sqrt I * (z ^ 2 * Real.sqrt A)) + I := by rw [hsA_sq, hsI_sq]
  linarith

end LiebOxford

end

end Papers.lieb_oxford_screening
