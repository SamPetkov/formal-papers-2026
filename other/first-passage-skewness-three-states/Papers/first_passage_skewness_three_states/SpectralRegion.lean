module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A sharp lower bound for entropy first-passage skewness in a three-state Markov
ring",
Hexagon 2611.00566v1 (2026), https://hexagonmath.org/2611.00566v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/first-passage-skewness-three-states/tree/010e6ca1e68bab62ab75ab7411cd29762554695e
-/

public import Papers.first_passage_skewness_three_states.Determinant
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Spectral outer region and denominator positivity

This module formalizes Section 4 of *A sharp lower bound for entropy first-passage
skewness in a three-state Markov ring* (Samuil Petkov), eqs. (38)–(49):

- `α > √3` and its parameterization `α = (1 + 3x) / (2√x)` with `x ∈ (0, 1/3)`.
- Local extrema of `g(y) = y³ + α y² + y` at `-√x` and `-1 / (3√x)`, exact cubic
  discriminant factorization `Δ(α, 1, γ) = -27 (g(-√x) + γ)(g(-1/(3√x)) + γ)`, and
  deduction of both critical-value inequalities from `Δ ≥ 0`.
- The upper bound `δ ≤ d_k(x) := k √x (1 - x) / 2` and spectral compatibility
  `R(x) := (9x - 1) / (27 x² (1 - x)) ≤ k²`.
- Purely algebraic strict monotonicity of `R` on `(1/9, 1/3)`, the exact endpoint
  `x₀ = (v² - v + 1) / (3 (v² + v + 1)) ∈ (1/9, 1/3)` with `R(x₀) = k²`, and
  containment of every admissible rate matrix in the outer region
  `0 < x ≤ x₀`, `0 < δ ≤ d_k(x)` (paper eq. (48), `eq:outer`).
- Positive denominator bound `c - 2 α δ ≥ (3 - k²) / (6k) > 0` throughout the entire
  closed outer region (paper eq. (49), `eq:denominator`), yielding unconditional positivity `j₂ > 0`
  and `c₂ > 0` for every admissible rate matrix.
-/

namespace Papers.first_passage_skewness_three_states

@[expose] public section

noncomputable section

namespace FirstPassageSkewness

/-! ### Parameterization of `α > √3` and cubic stationary values -/

/-- Parameterization `α(x) = (1 + 3x) / (2√x)` for `x ∈ (0, 1/3)` (paper eq. (42), `eq:x`). -/
def alphaOfX (x : ℝ) : ℝ := (1 + 3 * x) / (2 * Real.sqrt x)

/-- Upper envelope `d_k(x) = k √x (1 - x) / 2` for `δ` (paper eq. (44), `eq:delta-bound`). -/
def deltaBound (k x : ℝ) : ℝ := k * Real.sqrt x * (1 - x) / 2

/-- Spectral compatibility function `R(x) = (9x - 1) / (27 x² (1 - x))` (paper eq. (45)). -/
def compatR (x : ℝ) : ℝ := (9 * x - 1) / (27 * x ^ 2 * (1 - x))

/-- Homogeneous upper endpoint `x₀(v) = (v² - v + 1) / (3 (v² + v + 1))` (paper eq. (47)). -/
def xZero (v : ℝ) : ℝ := (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))

/-- Shifted cubic `g_α(y) = y³ + α y² + y`. -/
def cubicG (α y : ℝ) : ℝ := y ^ 3 + α * y ^ 2 + y

lemma alphaOfX_pos {x : ℝ} (hx : 0 < x) : 0 < alphaOfX x :=
  div_pos (by linarith) (mul_pos two_pos (Real.sqrt_pos.mpr hx))

lemma alphaOfX_sq_gt_three {x : ℝ} (hx : 0 < x) (hx3 : x < 1 / 3) :
    3 < alphaOfX x ^ 2 := by
  unfold alphaOfX
  rw [div_pow, mul_pow, Real.sq_sqrt hx.le, lt_div_iff₀ (by linarith : 0 < 2 ^ 2 * x)]
  nlinarith

lemma deltaBound_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) (hx1 : x < 1) :
    0 < deltaBound k x := by
  unfold deltaBound
  exact div_pos (mul_pos (mul_pos hk (Real.sqrt_pos.mpr hx)) (by linarith)) two_pos

lemma cubicG_at_min {x : ℝ} (hx : 0 < x) :
    cubicG (alphaOfX x) (-Real.sqrt x) = -(Real.sqrt x * (1 - x) / 2) := by
  unfold cubicG alphaOfX
  set s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hsq : s ^ 2 = x := Real.sq_sqrt hx.le
  rw [neg_sq]
  have hterm : (1 + 3 * x) / (2 * s) * s ^ 2 = (1 + 3 * x) * s / 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero two_ne_zero hs.ne') two_ne_zero]
    ring
  rw [hterm]
  calc (-s) ^ 3 + (1 + 3 * x) * s / 2 + -s
      = -(s ^ 2 * s) + (1 + 3 * x) * s / 2 - s := by ring
    _ = -(x * s) + (1 + 3 * x) * s / 2 - s := by rw [hsq]
    _ = -(s * (1 - x) / 2) := by ring

lemma cubicG_at_max {x : ℝ} (hx : 0 < x) :
    cubicG (alphaOfX x) (-(1 / (3 * Real.sqrt x))) = (1 - 9 * x) / (54 * x * Real.sqrt x) := by
  unfold cubicG alphaOfX
  set s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hsq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hden : 54 * x * s ≠ 0 := (mul_pos (mul_pos (by linarith) hx) hs).ne'
  rw [neg_sq]
  have ht1 : (-(1 / (3 * s))) ^ 3 = (-2) / (54 * x * s) := by
    rw [show (-(1 / (3 * s))) ^ 3 = -((1 / (3 * s)) ^ 3) by ring, one_div_pow, mul_pow,
      ← neg_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 (by linarith : (3 : ℝ) ≠ 0))
        (pow_ne_zero 3 hs.ne')) hden]
    calc (-1 : ℝ) * (54 * x * s) = (-1) * (54 * s ^ 2 * s) := by rw [hsq]
      _ = (-2) * (3 ^ 3 * s ^ 3) := by ring
  have ht2 : (1 + 3 * x) / (2 * s) * (1 / (3 * s)) ^ 2 = (3 + 9 * x) / (54 * x * s) := by
    rw [one_div_pow, mul_pow, div_mul_div_comm,
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne')
          (mul_ne_zero (pow_ne_zero 2 (by linarith : (3 : ℝ) ≠ 0)) (pow_ne_zero 2 hs.ne'))) hden]
    calc (1 + 3 * x) * 1 * (54 * x * s) = (1 + 3 * x) * (54 * s ^ 2 * s) := by rw [hsq]; ring
      _ = (3 + 9 * x) * (2 * s * (3 ^ 2 * s ^ 2)) := by ring
  have ht3 : -(1 / (3 * s)) = (-18 * x) / (54 * x * s) := by
    rw [← neg_div, div_eq_div_iff (mul_ne_zero (by linarith : (3 : ℝ) ≠ 0) hs.ne') hden]
    ring
  rw [ht1, ht2, ht3, ← add_div, ← add_div]
  congr 1; ring

/-- Exact factorization of the normalized cubic discriminant in terms of the two critical
values of `g(y) + γ`. -/
lemma cubicDisc_eq_neg_27_mul {x γ : ℝ} (hx : 0 < x) :
    cubicDisc (alphaOfX x) 1 γ =
      -27 * (-(Real.sqrt x * (1 - x) / 2) + γ) * ((1 - 9 * x) / (54 * x * Real.sqrt x) + γ) := by
  unfold cubicDisc alphaOfX
  set s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hsq : s ^ 2 = x := Real.sq_sqrt hx.le
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs.ne'
  have h54 : 54 * x * s ≠ 0 := (mul_pos (mul_pos (by linarith) hx) hs).ne'
  have h8s3 : 8 * s ^ 3 ≠ 0 := (mul_pos (by linarith) (pow_pos hs 3)).ne'
  apply mul_right_cancel₀ h8s3
  have ha2 : ((1 + 3 * x) / (2 * s)) ^ 2 * (8 * s ^ 3) = 2 * s * (1 + 3 * x) ^ 2 := by
    rw [div_pow, show 8 * s ^ 3 = (2 * s) ^ 2 * (2 * s) by ring,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 h2s)]; ring
  have ha3 : ((1 + 3 * x) / (2 * s)) ^ 3 * (8 * s ^ 3) = (1 + 3 * x) ^ 3 := by
    rw [div_pow, show 8 * s ^ 3 = (2 * s) ^ 3 by ring, div_mul_cancel₀ _ (pow_ne_zero 3 h2s)]
  have ha1 : ((1 + 3 * x) / (2 * s)) * (8 * s ^ 3) = 4 * s ^ 2 * (1 + 3 * x) := by
    rw [show 8 * s ^ 3 = (2 * s) * (4 * s ^ 2) by ring,
      ← mul_assoc, div_mul_cancel₀ _ h2s]; ring
  have hmax_mul : ((1 - 9 * x) / (54 * x * s)) * (54 * x * s) = 1 - 9 * x :=
    div_mul_cancel₀ _ h54
  have h54_eq : 54 * x * s = 54 * s ^ 3 := by rw [← hsq]; ring
  have hrhs :
      (-27 * (-(s * (1 - x) / 2) + γ) * ((1 - 9 * x) / (54 * x * s) + γ)) * (8 * s ^ 3) =
      -4 * (-(s * (1 - x) / 2) + γ) * (1 - 9 * x + 54 * s ^ 3 * γ) := by
    have hmul : ((1 - 9 * x) / (54 * x * s) + γ) * (54 * x * s) = 1 - 9 * x + 54 * s ^ 3 * γ := by
      rw [add_mul, hmax_mul, h54_eq]; ring
    calc (-27 * (-(s * (1 - x) / 2) + γ) * ((1 - 9 * x) / (54 * x * s) + γ)) * (8 * s ^ 3)
        = (-4) * (-(s * (1 - x) / 2) + γ) *
            (((1 - 9 * x) / (54 * x * s) + γ) * (54 * s ^ 3)) := by ring
      _ = (-4) * (-(s * (1 - x) / 2) + γ) *
            (((1 - 9 * x) / (54 * x * s) + γ) * (54 * x * s)) := by rw [← h54_eq]
      _ = -4 * (-(s * (1 - x) / 2) + γ) * (1 - 9 * x + 54 * s ^ 3 * γ) := by rw [hmul]
  rw [hrhs]
  calc (((1 + 3 * x) / (2 * s)) ^ 2 * 1 ^ 2 - 4 * 1 ^ 3 -
          4 * ((1 + 3 * x) / (2 * s)) ^ 3 * γ +
          18 * ((1 + 3 * x) / (2 * s)) * 1 * γ - 27 * γ ^ 2) * (8 * s ^ 3)
      = ((1 + 3 * x) / (2 * s)) ^ 2 * (8 * s ^ 3) - 4 * (8 * s ^ 3) -
          4 * (((1 + 3 * x) / (2 * s)) ^ 3 * (8 * s ^ 3)) * γ +
          18 * (((1 + 3 * x) / (2 * s)) * (8 * s ^ 3)) * γ - 27 * γ ^ 2 * (8 * s ^ 3) := by ring
    _ = 2 * s * (1 + 3 * x) ^ 2 - 32 * s ^ 3 - 4 * (1 + 3 * x) ^ 3 * γ +
          18 * (4 * s ^ 2 * (1 + 3 * x)) * γ - 216 * s ^ 3 * γ ^ 2 := by rw [ha2, ha3, ha1]; ring
    _ = 2 * s * (1 + 3 * s ^ 2) ^ 2 - 32 * s ^ 3 - 4 * (1 + 3 * s ^ 2) ^ 3 * γ +
          72 * s ^ 2 * (1 + 3 * s ^ 2) * γ - 216 * s ^ 3 * γ ^ 2 := by rw [← hsq]; ring
    _ = -4 * (-(s * (1 - s ^ 2) / 2) + γ) * (1 - 9 * s ^ 2 + 54 * s ^ 3 * γ) := by ring
    _ = -4 * (-(s * (1 - x) / 2) + γ) * (1 - 9 * x + 54 * s ^ 3 * γ) := by rw [hsq]

lemma cubicG_min_lt_max {x : ℝ} (hx : 0 < x) (hx3 : x < 1 / 3) :
    -(Real.sqrt x * (1 - x) / 2) < (1 - 9 * x) / (54 * x * Real.sqrt x) := by
  set s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hsq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hden : 0 < 54 * x * s := mul_pos (mul_pos (by linarith) hx) hs
  have hdiff : (1 - 9 * x) / (54 * x * s) - (-(s * (1 - x) / 2)) =
      (1 - 3 * x) ^ 3 / (54 * x * s) := by
    rw [sub_neg_eq_add, eq_div_iff hden.ne', add_mul, div_mul_cancel₀ _ hden.ne']
    calc 1 - 9 * x + s * (1 - x) / 2 * (54 * x * s)
        = 1 - 9 * x + 27 * x * (1 - x) * s ^ 2 := by ring
      _ = 1 - 9 * x + 27 * x * (1 - x) * x := by rw [hsq]
      _ = (1 - 3 * x) ^ 3 := by ring
  have hpos : 0 < (1 - 3 * x) ^ 3 / (54 * x * s) := div_pos (pow_pos (by linarith) 3) hden
  linarith

/-- Nonnegative discriminant forces the translated cubic to be nonpositive at its local
minimum and nonnegative at its local maximum. -/
lemma cubic_bounds_of_disc_nonneg {x γ : ℝ} (hx : 0 < x) (hx3 : x < 1 / 3)
    (hdisc : 0 ≤ cubicDisc (alphaOfX x) 1 γ) :
    -(Real.sqrt x * (1 - x) / 2) + γ ≤ 0 ∧
    0 ≤ (1 - 9 * x) / (54 * x * Real.sqrt x) + γ := by
  rw [cubicDisc_eq_neg_27_mul hx] at hdisc
  have hlt := cubicG_min_lt_max hx hx3
  set A := -(Real.sqrt x * (1 - x) / 2) + γ
  set B := (1 - 9 * x) / (54 * x * Real.sqrt x) + γ
  have hAB_lt : A < B := by dsimp only [A, B]; linarith
  have hprod : A * B ≤ 0 := by linarith [mul_assoc (-27 : ℝ) A B]
  refine ⟨?_, ?_⟩
  · by_contra hA
    have hA' : 0 < A := lt_of_not_ge hA
    have hB' : 0 < B := by linarith
    linarith [mul_pos hA' hB']
  · by_contra hB
    have hB' : B < 0 := lt_of_not_ge hB
    have hA' : A < 0 := by linarith
    linarith [mul_pos_of_neg_of_neg hA' hB']

/-! ### Monotonicity of `R` and the homogeneous endpoint `x₀` -/

/-- Purely algebraic strict monotonicity of `R(x)` on `(1/9, 1/3)` (paper Section 4). -/
theorem compatR_strictMono {x₁ x₂ : ℝ} (h1 : 1 / 9 < x₁) (h12 : x₁ < x₂) (h2 : x₂ < 1 / 3) :
    compatR x₁ < compatR x₂ := by
  unfold compatR
  have hx1_pos : 0 < x₁ := by linarith
  have hx2_pos : 0 < x₂ := by linarith
  have h1m1 : 0 < 1 - x₁ := by linarith
  have h1m2 : 0 < 1 - x₂ := by linarith
  have hd1 : 0 < 27 * x₁ ^ 2 * (1 - x₁) :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos hx1_pos)) h1m1
  have hd2 : 0 < 27 * x₂ ^ 2 * (1 - x₂) :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos hx2_pos)) h1m2
  rw [div_lt_div_iff₀ hd1 hd2]
  have hpoly_pos :
      0 < 9 * x₁ ^ 2 * x₂ - x₁ ^ 2 + 9 * x₁ * x₂ ^ 2 - 10 * x₁ * x₂ + x₁ - x₂ ^ 2 + x₂ := by
    have h9 : 9 * (9 * x₁ ^ 2 * x₂ - x₁ ^ 2 + 9 * x₁ * x₂ ^ 2 - 10 * x₁ * x₂ + x₁ - x₂ ^ 2 + x₂) =
        (1 - 3 * x₁) ^ 2 * (9 * x₂ - 1) + (1 - 3 * x₂) ^ 2 * (9 * x₁ - 1) +
        2 * (1 - 3 * x₁) * (1 - 3 * x₂) := by ring
    have ht1 : 0 < 1 - 3 * x₁ := by linarith
    have ht2 : 0 < 1 - 3 * x₂ := by linarith
    have hu1 : 0 < 9 * x₁ - 1 := by linarith
    have hu2 : 0 < 9 * x₂ - 1 := by linarith
    have hterm1 : 0 < (1 - 3 * x₁) ^ 2 * (9 * x₂ - 1) := mul_pos (sq_pos_of_pos ht1) hu2
    have hterm2 : 0 < (1 - 3 * x₂) ^ 2 * (9 * x₁ - 1) := mul_pos (sq_pos_of_pos ht2) hu1
    have hterm3 : 0 < 2 * (1 - 3 * x₁) * (1 - 3 * x₂) := mul_pos (mul_pos two_pos ht1) ht2
    linarith
  have hdiff :
      (9 * x₂ - 1) * (27 * x₁ ^ 2 * (1 - x₁)) - (9 * x₁ - 1) * (27 * x₂ ^ 2 * (1 - x₂)) =
      27 * (x₂ - x₁) *
        (9 * x₁ ^ 2 * x₂ - x₁ ^ 2 + 9 * x₁ * x₂ ^ 2 - 10 * x₁ * x₂ + x₁ - x₂ ^ 2 + x₂) := by
    ring
  have hprod_pos :
      0 < 27 * (x₂ - x₁) *
        (9 * x₁ ^ 2 * x₂ - x₁ ^ 2 + 9 * x₁ * x₂ ^ 2 - 10 * x₁ * x₂ + x₁ - x₂ ^ 2 + x₂) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hpoly_pos
  linarith

lemma xZero_gt_one_ninth {v : ℝ} (hv : 1 < v) : 1 / 9 < xZero v := by
  unfold xZero
  have hden : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
  have hdiff : (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1)) - 1 / 9 =
      2 * (v - 1) ^ 2 / (9 * (v ^ 2 + v + 1)) := by
    rw [div_sub_div _ _ (by linarith : 3 * (v ^ 2 + v + 1) ≠ 0) (by linarith : (9 : ℝ) ≠ 0),
      div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
    ring
  have hpos : 0 < 2 * (v - 1) ^ 2 / (9 * (v ^ 2 + v + 1)) :=
    div_pos (mul_pos two_pos (sq_pos_of_pos (by linarith))) (by linarith)
  linarith

lemma xZero_lt_one_third {v : ℝ} (hv : 1 < v) : xZero v < 1 / 3 := by
  unfold xZero
  have hden : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
  have hdiff : 1 / 3 - (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1)) =
      2 * v / (3 * (v ^ 2 + v + 1)) := by
    rw [div_sub_div _ _ (by linarith : (3 : ℝ) ≠ 0) (by linarith : 3 * (v ^ 2 + v + 1) ≠ 0),
      div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
    ring
  have hpos : 0 < 2 * v / (3 * (v ^ 2 + v + 1)) :=
    div_pos (by linarith) (by linarith)
  linarith

lemma xZero_pos {v : ℝ} (hv : 1 < v) : 0 < xZero v := by
  linarith [xZero_gt_one_ninth hv]

/-- Exact compatibility value `R(x₀(v)) = ((v³ - 1) / (v³ + 1))²` (paper Section 4). -/
theorem compatR_xZero_eq {v : ℝ} (hv : 1 < v) :
    compatR (xZero v) = ((v ^ 3 - 1) / (v ^ 3 + 1)) ^ 2 := by
  unfold compatR xZero
  have hP : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
  have hQ : 0 < v ^ 2 - v + 1 := by
    have : 0 ≤ (v - 1) ^ 2 := sq_nonneg (v - 1)
    linarith [show v ^ 2 - v + 1 = (v - 1) ^ 2 + v by ring]
  have hv3p : 0 < v ^ 3 + 1 := by linarith [pow_pos (by linarith : 0 < v) 3]
  have hnum : 9 * ((v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))) - 1 =
      2 * (v - 1) ^ 2 / (v ^ 2 + v + 1) := by
    rw [← mul_div_assoc, eq_div_iff hP.ne', sub_mul]
    have hc : 9 * (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1)) * (v ^ 2 + v + 1) =
        3 * (v ^ 2 - v + 1) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith : 3 * (v ^ 2 + v + 1) ≠ 0)]; ring
    rw [hc]; ring
  have h1mx : 1 - (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1)) =
      2 * (v + 1) ^ 2 / (3 * (v ^ 2 + v + 1)) := by
    rw [eq_div_iff (by linarith : 3 * (v ^ 2 + v + 1) ≠ 0), sub_mul, one_mul,
      div_mul_cancel₀ _ (by linarith : 3 * (v ^ 2 + v + 1) ≠ 0)]
    ring
  have hden : 27 * ((v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))) ^ 2 *
      (1 - (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))) =
      2 * (v + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 / (v ^ 2 + v + 1) ^ 3 := by
    rw [h1mx, div_pow]
    have hden1 : (3 * (v ^ 2 + v + 1)) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
    have hden2 : 3 * (v ^ 2 + v + 1) ≠ 0 := by linarith
    rw [← mul_div_assoc 27, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hden1 hden2) (pow_pos hP 3).ne']
    ring
  rw [hnum, hden, div_pow]
  have hd_pos : 0 < 2 * (v + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 / (v ^ 2 + v + 1) ^ 3 :=
    div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (by linarith))) (sq_pos_of_pos hQ))
      (pow_pos hP 3)
  rw [div_eq_div_iff hd_pos.ne' (sq_pos_of_pos hv3p).ne']
  apply mul_right_cancel₀ (pow_pos hP 3).ne'
  have hc1 : 2 * (v - 1) ^ 2 / (v ^ 2 + v + 1) * (v ^ 2 + v + 1) = 2 * (v - 1) ^ 2 :=
    div_mul_cancel₀ _ hP.ne'
  have hc2 : 2 * (v + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 / (v ^ 2 + v + 1) ^ 3 * (v ^ 2 + v + 1) ^ 3 =
      2 * (v + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 :=
    div_mul_cancel₀ _ (pow_pos hP 3).ne'
  calc 2 * (v - 1) ^ 2 / (v ^ 2 + v + 1) * (v ^ 3 + 1) ^ 2 * (v ^ 2 + v + 1) ^ 3
      = (2 * (v - 1) ^ 2 / (v ^ 2 + v + 1) * (v ^ 2 + v + 1)) * (v ^ 3 + 1) ^ 2 *
          (v ^ 2 + v + 1) ^ 2 := by ring
    _ = 2 * (v - 1) ^ 2 * (v ^ 3 + 1) ^ 2 * (v ^ 2 + v + 1) ^ 2 := by rw [hc1]
    _ = (v ^ 3 - 1) ^ 2 * (2 * (v + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2) := by ring
    _ = (v ^ 3 - 1) ^ 2 *
          (2 * (v + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 / (v ^ 2 + v + 1) ^ 3 * (v ^ 2 + v + 1) ^ 3) := by
        rw [hc2]
    _ = (v ^ 3 - 1) ^ 2 *
          (2 * (v + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 / (v ^ 2 + v + 1) ^ 3) * (v ^ 2 + v + 1) ^ 3 := by
        ring

/-! ### Outer region containment for every admissible rate matrix -/

namespace RingRates

lemma paramAlpha_sq_gt_three (Q : RingRates) : 3 < Q.paramAlpha ^ 2 := by
  unfold paramAlpha
  rw [div_pow, Real.sq_sqrt Q.coeffB_pos.le, lt_div_iff₀ Q.coeffB_pos]
  exact Q.a_sq_gt_three_b

lemma paramAlpha_gt_sqrt_three (Q : RingRates) : Real.sqrt 3 < Q.paramAlpha := by
  by_contra h
  have hle : Q.paramAlpha ≤ Real.sqrt 3 := le_of_not_gt h
  have hsq : Q.paramAlpha ^ 2 ≤ 3 := by
    calc Q.paramAlpha ^ 2 = Q.paramAlpha * Q.paramAlpha := sq _
      _ ≤ Real.sqrt 3 * Real.sqrt 3 :=
        mul_le_mul hle hle Q.paramAlpha_pos.le (Real.sqrt_nonneg 3)
      _ = 3 := Real.mul_self_sqrt (by linarith)
  linarith [Q.paramAlpha_sq_gt_three]

/-- Spectral parameter `x ∈ (0, 1/3)` satisfying `α = (1 + 3x) / (2√x)` (paper eq. (42)). -/
def paramX (Q : RingRates) : ℝ :=
  ((Q.paramAlpha - Real.sqrt (Q.paramAlpha ^ 2 - 3)) / 3) ^ 2

private lemma sqrt_alpha_sq_sub_three_lt (Q : RingRates) :
    Real.sqrt (Q.paramAlpha ^ 2 - 3) < Q.paramAlpha := by
  by_contra h
  have hle : Q.paramAlpha ≤ Real.sqrt (Q.paramAlpha ^ 2 - 3) := le_of_not_gt h
  have hpos : 0 < Q.paramAlpha ^ 2 - 3 := by linarith [Q.paramAlpha_sq_gt_three]
  have hsq : Q.paramAlpha ^ 2 ≤ Q.paramAlpha ^ 2 - 3 := by
    calc Q.paramAlpha ^ 2 = Q.paramAlpha * Q.paramAlpha := sq _
      _ ≤ Real.sqrt (Q.paramAlpha ^ 2 - 3) * Real.sqrt (Q.paramAlpha ^ 2 - 3) :=
        mul_le_mul hle hle Q.paramAlpha_pos.le (Real.sqrt_nonneg _)
      _ = Q.paramAlpha ^ 2 - 3 := Real.mul_self_sqrt hpos.le
  linarith

lemma sqrt_paramX_eq (Q : RingRates) :
    Real.sqrt Q.paramX = (Q.paramAlpha - Real.sqrt (Q.paramAlpha ^ 2 - 3)) / 3 := by
  unfold paramX
  have ht : 0 < (Q.paramAlpha - Real.sqrt (Q.paramAlpha ^ 2 - 3)) / 3 :=
    div_pos (sub_pos.mpr Q.sqrt_alpha_sq_sub_three_lt) (by linarith)
  exact Real.sqrt_sq ht.le

lemma paramX_pos (Q : RingRates) : 0 < Q.paramX := by
  unfold paramX
  exact sq_pos_of_pos (div_pos (sub_pos.mpr Q.sqrt_alpha_sq_sub_three_lt) (by linarith))

lemma paramX_lt_one_third (Q : RingRates) : Q.paramX < 1 / 3 := by
  unfold paramX
  set s := Real.sqrt (Q.paramAlpha ^ 2 - 3)
  have hpos : 0 < Q.paramAlpha ^ 2 - 3 := by linarith [Q.paramAlpha_sq_gt_three]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = Q.paramAlpha ^ 2 - 3 := Real.sq_sqrt hpos.le
  have hs_lt : s < Q.paramAlpha := Q.sqrt_alpha_sq_sub_three_lt
  have hdiff : 1 / 3 - ((Q.paramAlpha - s) / 3) ^ 2 = 2 * s * (Q.paramAlpha - s) / 9 := by
    have h9 : 3 - (Q.paramAlpha - s) ^ 2 = 2 * s * (Q.paramAlpha - s) := by
      linarith [show 3 - (Q.paramAlpha - s) ^ 2 - 2 * s * (Q.paramAlpha - s) =
          3 - Q.paramAlpha ^ 2 + s ^ 2 by ring, hs_sq]
    calc 1 / 3 - ((Q.paramAlpha - s) / 3) ^ 2 = (3 - (Q.paramAlpha - s) ^ 2) / 9 := by ring
      _ = 2 * s * (Q.paramAlpha - s) / 9 := by rw [h9]
  have hgt : 0 < 2 * s * (Q.paramAlpha - s) / 9 :=
    div_pos (mul_pos (mul_pos two_pos hs_pos) (by linarith)) (by linarith)
  linarith

lemma paramAlpha_eq_alphaOfX (Q : RingRates) : Q.paramAlpha = alphaOfX Q.paramX := by
  unfold alphaOfX
  rw [Q.sqrt_paramX_eq]
  unfold paramX
  set s := Real.sqrt (Q.paramAlpha ^ 2 - 3)
  have hpos : 0 < Q.paramAlpha ^ 2 - 3 := by linarith [Q.paramAlpha_sq_gt_three]
  have hs_sq : s ^ 2 = Q.paramAlpha ^ 2 - 3 := Real.sq_sqrt hpos.le
  have hs_lt : s < Q.paramAlpha := Q.sqrt_alpha_sq_sub_three_lt
  have ht_ne : 2 * ((Q.paramAlpha - s) / 3) ≠ 0 := by linarith
  rw [eq_div_iff ht_ne]
  linarith [show Q.paramAlpha * (2 * ((Q.paramAlpha - s) / 3)) -
      (1 + 3 * ((Q.paramAlpha - s) / 3) ^ 2) = (Q.paramAlpha ^ 2 - 3 - s ^ 2) / 3 by ring, hs_sq]

/-- Upper bound `δ ≤ d_k(x)` from the `θ = π` Hermitian tilt (paper eq. (44), `eq:delta-bound`). -/
theorem paramDelta_le_deltaBound (Q : RingRates) :
    Q.paramDelta ≤ deltaBound Q.paramK Q.paramX := by
  have hdisc := Q.disc_neg_tilt_nonneg
  rw [Q.paramAlpha_eq_alphaOfX] at hdisc
  have hmin := (cubic_bounds_of_disc_nonneg Q.paramX_pos Q.paramX_lt_one_third hdisc).1
  have hle : Q.paramDelta / Q.paramK ≤ Real.sqrt Q.paramX * (1 - Q.paramX) / 2 := by linarith
  have hk := Q.paramK_pos
  have h := (div_le_iff₀ hk).mp hle
  unfold deltaBound
  linarith

/-- Compatibility bound `R(x) ≤ k²` from combining both Hermitian tilts. -/
theorem compatR_paramX_le_paramK_sq (Q : RingRates) :
    compatR Q.paramX ≤ Q.paramK ^ 2 := by
  have hdisc := Q.disc_pos_tilt_nonneg
  rw [Q.paramAlpha_eq_alphaOfX] at hdisc
  have hmax := (cubic_bounds_of_disc_nonneg Q.paramX_pos Q.paramX_lt_one_third hdisc).2
  have hlow : (9 * Q.paramX - 1) / (54 * Q.paramX * Real.sqrt Q.paramX) ≤
      Q.paramK * Q.paramDelta := by
    have hneg : -((1 - 9 * Q.paramX) / (54 * Q.paramX * Real.sqrt Q.paramX)) =
        (9 * Q.paramX - 1) / (54 * Q.paramX * Real.sqrt Q.paramX) := by
      rw [← neg_div]; congr 1; ring
    linarith
  have hup : Q.paramK * Q.paramDelta ≤ Q.paramK ^ 2 * Real.sqrt Q.paramX * (1 - Q.paramX) / 2 := by
    have h := mul_le_mul_of_nonneg_left Q.paramDelta_le_deltaBound Q.paramK_pos.le
    unfold deltaBound at h
    linarith
  have htrans : (9 * Q.paramX - 1) / (54 * Q.paramX * Real.sqrt Q.paramX) ≤
      Q.paramK ^ 2 * Real.sqrt Q.paramX * (1 - Q.paramX) / 2 := hlow.trans hup
  have hx := Q.paramX_pos
  have hx3 := Q.paramX_lt_one_third
  have hs := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt Q.paramX ^ 2 = Q.paramX := Real.sq_sqrt hx.le
  have h54 : 0 < 54 * Q.paramX * Real.sqrt Q.paramX := mul_pos (mul_pos (by linarith) hx) hs
  have hmul := (div_le_iff₀ h54).mp htrans
  unfold compatR
  have h27 : 0 < 27 * Q.paramX ^ 2 * (1 - Q.paramX) :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos hx)) (by linarith)
  rw [div_le_iff₀ h27]
  have hrhs : Q.paramK ^ 2 * Real.sqrt Q.paramX * (1 - Q.paramX) / 2 *
      (54 * Q.paramX * Real.sqrt Q.paramX) =
      Q.paramK ^ 2 * (27 * Q.paramX ^ 2 * (1 - Q.paramX)) := by
    calc Q.paramK ^ 2 * Real.sqrt Q.paramX * (1 - Q.paramX) / 2 *
            (54 * Q.paramX * Real.sqrt Q.paramX)
        = Q.paramK ^ 2 * (27 * Q.paramX * Real.sqrt Q.paramX ^ 2 * (1 - Q.paramX)) := by ring
      _ = Q.paramK ^ 2 * (27 * Q.paramX * Q.paramX * (1 - Q.paramX)) := by rw [hsq]
      _ = Q.paramK ^ 2 * (27 * Q.paramX ^ 2 * (1 - Q.paramX)) := by ring
  linarith

/-- Upper bound `x ≤ x₀(v)` for every admissible rate matrix (paper Section 4). -/
theorem paramX_le_xZero (Q : RingRates) : Q.paramX ≤ xZero Q.paramV := by
  by_contra h
  have hlt : xZero Q.paramV < Q.paramX := lt_of_not_ge h
  have hR_lt : compatR (xZero Q.paramV) < compatR Q.paramX :=
    compatR_strictMono (xZero_gt_one_ninth Q.paramV_gt_one) hlt Q.paramX_lt_one_third
  have hR_eq : compatR (xZero Q.paramV) = Q.paramK ^ 2 := by
    rw [compatR_xZero_eq Q.paramV_gt_one, ← Q.paramK_eq_paramV]
  linarith [Q.compatR_paramX_le_paramK_sq]

/-- Outer-region membership theorem (paper eq. (48), `eq:outer`): every admissible rate matrix
maps into `0 < x ≤ x₀(v)` and `0 < δ ≤ d_k(x)`. -/
theorem mem_outerRegion (Q : RingRates) :
    (0 < Q.paramX ∧ Q.paramX ≤ xZero Q.paramV) ∧
    (0 < Q.paramDelta ∧ Q.paramDelta ≤ deltaBound Q.paramK Q.paramX) :=
  ⟨⟨Q.paramX_pos, Q.paramX_le_xZero⟩, ⟨Q.paramDelta_pos, Q.paramDelta_le_deltaBound⟩⟩

end RingRates

/-! ### Denominator positivity on the enlarged outer region (paper eq. (49)) -/

/-- Product bound `α(x) d_k(x) = k (1 + 2x - 3x²) / 4 ≤ k / 3` (paper eq. (49)). -/
lemma alphaOfX_mul_deltaBound_eq {k x : ℝ} (hx : 0 < x) :
    alphaOfX x * deltaBound k x = k * (1 + 2 * x - 3 * x ^ 2) / 4 := by
  unfold alphaOfX deltaBound
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs) two_ne_zero)
    (by linarith : (4 : ℝ) ≠ 0)]
  ring

lemma alphaOfX_mul_delta_le {k x δ : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hδ : δ ≤ deltaBound k x) :
    alphaOfX x * δ ≤ k / 3 := by
  have h1 : alphaOfX x * δ ≤ alphaOfX x * deltaBound k x :=
    mul_le_mul_of_nonneg_left hδ (alphaOfX_pos hx).le
  rw [alphaOfX_mul_deltaBound_eq hx] at h1
  have h2 : 1 + 2 * x - 3 * x ^ 2 ≤ 4 / 3 := by
    have hsq : 0 ≤ 3 * (x - 1 / 3) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have h3 : k * (1 + 2 * x - 3 * x ^ 2) / 4 ≤ k * (4 / 3) / 4 := by
    nlinarith
  linarith

/-- Uniform positive lower bound `c - 2 α δ ≥ (3 - k²) / (6k) > 0` on the enlarged outer
region (paper eq. (49), `eq:denominator`). -/
theorem denom_ge_lower_bound {k x δ : ℝ} (hk0 : 0 < k) (hx : 0 < x)
    (hδ : δ ≤ deltaBound k x) :
    (3 - k ^ 2) / (6 * k) ≤ (1 + k ^ 2) / (2 * k) - 2 * alphaOfX x * δ := by
  have hαδ := alphaOfX_mul_delta_le hk0 hx hδ
  have hdiff : (1 + k ^ 2) / (2 * k) - 2 * (k / 3) = (3 - k ^ 2) / (6 * k) := by
    rw [eq_div_iff (by linarith : 6 * k ≠ 0), sub_mul]
    have hc : (1 + k ^ 2) / (2 * k) * (6 * k) = 3 * (1 + k ^ 2) := by
      rw [show 6 * k = (2 * k) * 3 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (by linarith : 2 * k ≠ 0)]
      ring
    rw [hc]; ring
  rw [mul_assoc 2]
  linarith [hαδ, hdiff]

lemma denom_lower_bound_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < (3 - k ^ 2) / (6 * k) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  exact div_pos (by linarith) (by linarith)

namespace RingRates

theorem paramDenom_ge_lower_bound (Q : RingRates) :
    (3 - Q.paramK ^ 2) / (6 * Q.paramK) ≤ Q.paramC - 2 * Q.paramAlpha * Q.paramDelta := by
  rw [Q.paramC_eq_of_paramK, Q.paramAlpha_eq_alphaOfX]
  exact denom_ge_lower_bound Q.paramK_pos Q.paramX_pos Q.paramDelta_le_deltaBound

theorem paramDenom_pos (Q : RingRates) :
    0 < Q.paramC - 2 * Q.paramAlpha * Q.paramDelta :=
  (denom_lower_bound_pos Q.paramK_pos Q.paramK_lt_one).trans_le Q.paramDenom_ge_lower_bound

/-- Unconditional positivity of the second entropy-current cumulant `j₂ > 0`. -/
theorem cumulant2_pos (Q : RingRates) : 0 < Q.cumulant2 := by
  rw [Q.cumulant2_eq_param_denom]
  exact mul_pos (div_pos (mul_pos (sq_pos_of_pos Q.affinity_pos) Q.D_pos) Q.coeffB_pos)
    Q.paramDenom_pos

/-- Unconditional positivity of the second cycle-current cumulant `c₂ > 0`. -/
theorem cycleCumulant2_pos (Q : RingRates) : 0 < Q.cycleCumulant2 := by
  have h := Q.cumulant2_pos
  rw [Q.cumulant2_eq_cycle] at h
  exact pos_of_mul_pos_right h (sq_nonneg Q.affinity)

/-- Unconditional equivalence between `S(Q)` and `(3j₂² - j₁j₃) / (√j₁ j₂^(3/2))`
(paper eq. (29) = eq. (35)). -/
theorem skewness_eq_cumulant_ratio_unconditional (Q : RingRates) :
    Q.skewness = (3 * Q.cumulant2 ^ 2 - Q.cumulant1 * Q.cumulant3) /
      (Real.sqrt Q.cumulant1 * (Q.cumulant2 * Real.sqrt Q.cumulant2)) :=
  Q.skewness_eq_cumulant_ratio Q.cumulant2_pos

end RingRates

end FirstPassageSkewness

end
end

end Papers.first_passage_skewness_three_states
