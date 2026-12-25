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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Three-state Markov ring model, cumulants, and skewness objective

This module formalizes the six-rate single-channel three-state Markov ring from
Sections 1–3 of *A sharp lower bound for entropy first-passage skewness in a
three-state Markov ring* (Samuil Petkov):

- Edge-indexed positive finite transition rates `u₀, u₁, u₂` (clockwise) and
  `w₀, w₁, w₂` (reverse) with positive logarithmic cycle affinity `A = log(U / V) > 0`.
- Stationary distribution `π` and positive stationary edge flux `J = D / b > 0`
  satisfying the product identity `∏ (1 + J / (π_{i+1} w_i)) = e^A`.
- Characteristic coefficients `a, b, C, D` and the positive-sum identity `a² - 3b > 0`.
- Dimensionless parameters `c = C / D = coth(A / 2)`, `α = a / √b`, `δ = D / b^(3/2)`,
  `k = tanh(A / 4)`, and `v = exp(A / 6)`.
- Exact current cumulants `j₁, j₂, j₃`, cycle-current cumulants `c₁, c₂, c₃`,
  formal implicit-cubic and inverse-CGF identities through order 3,
  and the exact two-parameter skewness formula `S(Q) = √A · F_α(δ)`.
- The one-stage biased-walk branch function `s(h)` and target lower envelope
  `min {s(A), s(A/2), s(A/3)}`.
-/

namespace Papers.first_passage_skewness_three_states

@[expose] public section

noncomputable section

namespace FirstPassageSkewness

/-! ### Elementary real square comparison helpers -/

lemma eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by
    calc (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have _ := ha
  by_contra hlt
  have hba : b < a := lt_of_not_ge hlt
  have h1 : 0 < (a - b) * (a + b) := mul_pos (by linarith) (by linarith)
  have h2 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
  linarith

/-! ### Three-state Markov ring rate data -/

/-- Six strictly positive finite transition rates on a single-channel three-state ring
with positive cycle affinity `U > V`.
`uᵢ` is the clockwise rate `i → i + 1 (mod 3)` and `wᵢ` is the reverse rate `i + 1 → i`. -/
structure RingRates where
  /-- Clockwise transition rate from state `0` to `1`. -/
  u₀ : ℝ
  /-- Clockwise transition rate from state `1` to `2`. -/
  u₁ : ℝ
  /-- Clockwise transition rate from state `2` to `0`. -/
  u₂ : ℝ
  /-- Counterclockwise transition rate from state `1` to `0`. -/
  w₀ : ℝ
  /-- Counterclockwise transition rate from state `2` to `1`. -/
  w₁ : ℝ
  /-- Counterclockwise transition rate from state `0` to `2`. -/
  w₂ : ℝ
  hu₀ : 0 < u₀
  hu₁ : 0 < u₁
  hu₂ : 0 < u₂
  hw₀ : 0 < w₀
  hw₁ : 0 < w₁
  hw₂ : 0 < w₂
  hU_gt_V : w₀ * w₁ * w₂ < u₀ * u₁ * u₂

namespace RingRates

/-- Clockwise cycle rate product `U = u₀ u₁ u₂`. -/
def U (Q : RingRates) : ℝ := Q.u₀ * Q.u₁ * Q.u₂

/-- Anticlockwise cycle rate product `V = w₀ w₁ w₂`. -/
def V (Q : RingRates) : ℝ := Q.w₀ * Q.w₁ * Q.w₂

/-- Net cycle driving `D = U - V > 0`. -/
def D (Q : RingRates) : ℝ := Q.U - Q.V

/-- Cycle sum `C = U + V > 0`. -/
def C (Q : RingRates) : ℝ := Q.U + Q.V

/-- Logarithmic cycle affinity `A = log(U / V) > 0` (paper eq. (2)). -/
def affinity (Q : RingRates) : ℝ := Real.log (Q.U / Q.V)

/-- Individual clockwise edge entropy increment `ℓᵢ = log(uᵢ / wᵢ)` (paper eq. (3)). -/
def edgeIncrement (Q : RingRates) (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => Real.log (Q.u₀ / Q.w₀)
  | 1 => Real.log (Q.u₁ / Q.w₁)
  | _ => Real.log (Q.u₂ / Q.w₂)

/-- Exit rate from state `0`: `h₀ = u₀ + w₂`. -/
def exit0 (Q : RingRates) : ℝ := Q.u₀ + Q.w₂

/-- Exit rate from state `1`: `h₁ = u₁ + w₀`. -/
def exit1 (Q : RingRates) : ℝ := Q.u₁ + Q.w₀

/-- Exit rate from state `2`: `h₂ = u₂ + w₁`. -/
def exit2 (Q : RingRates) : ℝ := Q.u₂ + Q.w₁

/-- Characteristic trace coefficient `a = ∑ (uᵢ + wᵢ)` (paper eq. (30), `eq:ab`). -/
def coeffA (Q : RingRates) : ℝ :=
  Q.u₀ + Q.u₁ + Q.u₂ + Q.w₀ + Q.w₁ + Q.w₂

/-- Characteristic principal-minor sum `b` (paper eq. (30), `eq:ab`). -/
def coeffB (Q : RingRates) : ℝ :=
  Q.u₀ * Q.u₁ + Q.u₁ * Q.u₂ + Q.u₂ * Q.u₀ +
  Q.w₀ * Q.w₁ + Q.w₁ * Q.w₂ + Q.w₂ * Q.w₀ +
  Q.u₀ * Q.w₁ + Q.u₁ * Q.w₂ + Q.u₂ * Q.w₀

lemma U_pos (Q : RingRates) : 0 < Q.U :=
  mul_pos (mul_pos Q.hu₀ Q.hu₁) Q.hu₂

lemma V_pos (Q : RingRates) : 0 < Q.V :=
  mul_pos (mul_pos Q.hw₀ Q.hw₁) Q.hw₂

lemma D_pos (Q : RingRates) : 0 < Q.D := by
  unfold D U V
  linarith [Q.hU_gt_V]

lemma C_pos (Q : RingRates) : 0 < Q.C :=
  add_pos Q.U_pos Q.V_pos

lemma one_lt_U_div_V (Q : RingRates) : 1 < Q.U / Q.V := by
  rw [lt_div_iff₀ Q.V_pos, one_mul]
  exact Q.hU_gt_V

lemma affinity_pos (Q : RingRates) : 0 < Q.affinity :=
  Real.log_pos Q.one_lt_U_div_V

lemma exp_affinity (Q : RingRates) : Real.exp Q.affinity = Q.U / Q.V :=
  Real.exp_log (div_pos Q.U_pos Q.V_pos)

lemma sum_edgeIncrements (Q : RingRates) :
    Q.edgeIncrement 0 + Q.edgeIncrement 1 + Q.edgeIncrement 2 = Q.affinity := by
  change Real.log (Q.u₀ / Q.w₀) + Real.log (Q.u₁ / Q.w₁) + Real.log (Q.u₂ / Q.w₂) =
    Real.log (Q.U / Q.V)
  have h0 : Q.u₀ / Q.w₀ ≠ 0 := (div_pos Q.hu₀ Q.hw₀).ne'
  have h1 : Q.u₁ / Q.w₁ ≠ 0 := (div_pos Q.hu₁ Q.hw₁).ne'
  have h2 : Q.u₂ / Q.w₂ ≠ 0 := (div_pos Q.hu₂ Q.hw₂).ne'
  have h01 : Q.u₀ / Q.w₀ * (Q.u₁ / Q.w₁) ≠ 0 := mul_ne_zero h0 h1
  rw [← Real.log_mul h0 h1, ← Real.log_mul h01 h2]
  congr 1
  unfold U V
  rw [eq_div_iff (mul_pos (mul_pos Q.hw₀ Q.hw₁) Q.hw₂).ne']
  have hw0 : Q.w₀ ≠ 0 := Q.hw₀.ne'
  have hw1 : Q.w₁ ≠ 0 := Q.hw₁.ne'
  have hw2 : Q.w₂ ≠ 0 := Q.hw₂.ne'
  calc
    Q.u₀ / Q.w₀ * (Q.u₁ / Q.w₁) * (Q.u₂ / Q.w₂) * (Q.w₀ * Q.w₁ * Q.w₂)
      = (Q.u₀ / Q.w₀ * Q.w₀) * (Q.u₁ / Q.w₁ * Q.w₁) * (Q.u₂ / Q.w₂ * Q.w₂) := by ring
    _ = Q.u₀ * Q.u₁ * Q.u₂ := by
      rw [div_mul_cancel₀ _ hw0, div_mul_cancel₀ _ hw1, div_mul_cancel₀ _ hw2]

lemma exit0_pos (Q : RingRates) : 0 < Q.exit0 := add_pos Q.hu₀ Q.hw₂
lemma exit1_pos (Q : RingRates) : 0 < Q.exit1 := add_pos Q.hu₁ Q.hw₀
lemma exit2_pos (Q : RingRates) : 0 < Q.exit2 := add_pos Q.hu₂ Q.hw₁

lemma coeffA_eq_exit_sum (Q : RingRates) :
    Q.coeffA = Q.exit0 + Q.exit1 + Q.exit2 := by
  unfold coeffA exit0 exit1 exit2; ring

lemma coeffA_pos (Q : RingRates) : 0 < Q.coeffA := by
  rw [coeffA_eq_exit_sum]
  exact add_pos (add_pos Q.exit0_pos Q.exit1_pos) Q.exit2_pos

lemma coeffB_pos (Q : RingRates) : 0 < Q.coeffB := by
  unfold coeffB
  have h1 := mul_pos Q.hu₀ Q.hu₁
  have h2 := mul_pos Q.hu₁ Q.hu₂
  have h3 := mul_pos Q.hu₂ Q.hu₀
  have h4 := mul_pos Q.hw₀ Q.hw₁
  have h5 := mul_pos Q.hw₁ Q.hw₂
  have h6 := mul_pos Q.hw₂ Q.hw₀
  have h7 := mul_pos Q.hu₀ Q.hw₁
  have h8 := mul_pos Q.hu₁ Q.hw₂
  have h9 := mul_pos Q.hu₂ Q.hw₀
  linarith

lemma coeffB_eq_exit (Q : RingRates) :
    Q.coeffB = Q.exit0 * Q.exit1 + Q.exit1 * Q.exit2 + Q.exit2 * Q.exit0 -
      Q.u₀ * Q.w₀ - Q.u₁ * Q.w₁ - Q.u₂ * Q.w₂ := by
  unfold coeffB exit0 exit1 exit2; ring

/-- Positive-sum identity `a² - 3b = ½ ∑ (hᵢ - h_{i+1})² + 3 ∑ uᵢ wᵢ` (paper eq. (41)). -/
lemma a_sq_sub_three_b_eq (Q : RingRates) :
    Q.coeffA ^ 2 - 3 * Q.coeffB =
      ((Q.exit0 - Q.exit1) ^ 2 + (Q.exit1 - Q.exit2) ^ 2 + (Q.exit2 - Q.exit0) ^ 2) / 2 +
      3 * (Q.u₀ * Q.w₀ + Q.u₁ * Q.w₁ + Q.u₂ * Q.w₂) := by
  unfold coeffA coeffB exit0 exit1 exit2; ring

lemma a_sq_gt_three_b (Q : RingRates) : 3 * Q.coeffB < Q.coeffA ^ 2 := by
  have h := Q.a_sq_sub_three_b_eq
  have hs1 : 0 ≤ (Q.exit0 - Q.exit1) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (Q.exit1 - Q.exit2) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (Q.exit2 - Q.exit0) ^ 2 := sq_nonneg _
  have hp0 : 0 < Q.u₀ * Q.w₀ := mul_pos Q.hu₀ Q.hw₀
  have hp1 : 0 < Q.u₁ * Q.w₁ := mul_pos Q.hu₁ Q.hw₁
  have hp2 : 0 < Q.u₂ * Q.w₂ := mul_pos Q.hu₂ Q.hw₂
  linarith

/-! ### Stationary distribution and positive edge flux (paper Section 2.2) -/

/-- Unnormalized Kirchhoff spanning-tree weights for the stationary distribution. -/
def piWeight0 (Q : RingRates) : ℝ := Q.u₁ * Q.u₂ + Q.w₀ * Q.w₁ + Q.w₀ * Q.u₂
/-- Unnormalized stationary weight of state `1`. -/
def piWeight1 (Q : RingRates) : ℝ := Q.u₂ * Q.u₀ + Q.w₁ * Q.w₂ + Q.w₁ * Q.u₀
/-- Unnormalized stationary weight of state `2`. -/
def piWeight2 (Q : RingRates) : ℝ := Q.u₀ * Q.u₁ + Q.w₂ * Q.w₀ + Q.w₂ * Q.u₁

/-- Stationary phase probabilities `π₀, π₁, π₂`. -/
def stationaryPi0 (Q : RingRates) : ℝ := Q.piWeight0 / Q.coeffB
/-- Stationary probability `π₁` of state `1`. -/
def stationaryPi1 (Q : RingRates) : ℝ := Q.piWeight1 / Q.coeffB
/-- Stationary probability `π₂` of state `2`. -/
def stationaryPi2 (Q : RingRates) : ℝ := Q.piWeight2 / Q.coeffB

/-- Stationary oriented edge flux `J = D / b > 0` (paper eq. (13)). -/
def stationaryFlux (Q : RingRates) : ℝ := Q.D / Q.coeffB

lemma piWeight0_pos (Q : RingRates) : 0 < Q.piWeight0 := by
  unfold piWeight0
  linarith [mul_pos Q.hu₁ Q.hu₂, mul_pos Q.hw₀ Q.hw₁, mul_pos Q.hw₀ Q.hu₂]

lemma piWeight1_pos (Q : RingRates) : 0 < Q.piWeight1 := by
  unfold piWeight1
  linarith [mul_pos Q.hu₂ Q.hu₀, mul_pos Q.hw₁ Q.hw₂, mul_pos Q.hw₁ Q.hu₀]

lemma piWeight2_pos (Q : RingRates) : 0 < Q.piWeight2 := by
  unfold piWeight2
  linarith [mul_pos Q.hu₀ Q.hu₁, mul_pos Q.hw₂ Q.hw₀, mul_pos Q.hw₂ Q.hu₁]

lemma stationaryPi0_pos (Q : RingRates) : 0 < Q.stationaryPi0 :=
  div_pos Q.piWeight0_pos Q.coeffB_pos

lemma stationaryPi1_pos (Q : RingRates) : 0 < Q.stationaryPi1 :=
  div_pos Q.piWeight1_pos Q.coeffB_pos

lemma stationaryPi2_pos (Q : RingRates) : 0 < Q.stationaryPi2 :=
  div_pos Q.piWeight2_pos Q.coeffB_pos

lemma stationaryPi_sum (Q : RingRates) :
    Q.stationaryPi0 + Q.stationaryPi1 + Q.stationaryPi2 = 1 := by
  unfold stationaryPi0 stationaryPi1 stationaryPi2
  rw [← add_div, ← add_div, div_eq_iff Q.coeffB_pos.ne']
  unfold piWeight0 piWeight1 piWeight2 coeffB; ring

lemma stationaryFlux_pos (Q : RingRates) : 0 < Q.stationaryFlux :=
  div_pos Q.D_pos Q.coeffB_pos

lemma stationaryFlux_edge0 (Q : RingRates) :
    Q.stationaryPi0 * Q.u₀ - Q.stationaryPi1 * Q.w₀ = Q.stationaryFlux := by
  unfold stationaryPi0 stationaryPi1 stationaryFlux
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
    div_eq_div_iff Q.coeffB_pos.ne' Q.coeffB_pos.ne']
  unfold piWeight0 piWeight1 D U V; ring

lemma stationaryFlux_edge1 (Q : RingRates) :
    Q.stationaryPi1 * Q.u₁ - Q.stationaryPi2 * Q.w₁ = Q.stationaryFlux := by
  unfold stationaryPi1 stationaryPi2 stationaryFlux
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
    div_eq_div_iff Q.coeffB_pos.ne' Q.coeffB_pos.ne']
  unfold piWeight1 piWeight2 D U V; ring

lemma stationaryFlux_edge2 (Q : RingRates) :
    Q.stationaryPi2 * Q.u₂ - Q.stationaryPi0 * Q.w₂ = Q.stationaryFlux := by
  unfold stationaryPi2 stationaryPi0 stationaryFlux
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
    div_eq_div_iff Q.coeffB_pos.ne' Q.coeffB_pos.ne']
  unfold piWeight2 piWeight0 D U V; ring

/-- Stationarity balance equations `(π Q)_i = 0` at all three vertices. -/
lemma stationary_balance (Q : RingRates) :
    (Q.stationaryPi2 * Q.u₂ + Q.stationaryPi1 * Q.w₀ - Q.stationaryPi0 * Q.exit0 = 0) ∧
    (Q.stationaryPi0 * Q.u₀ + Q.stationaryPi2 * Q.w₁ - Q.stationaryPi1 * Q.exit1 = 0) ∧
    (Q.stationaryPi1 * Q.u₁ + Q.stationaryPi0 * Q.w₂ - Q.stationaryPi2 * Q.exit2 = 0) := by
  have e0 := Q.stationaryFlux_edge0
  have e1 := Q.stationaryFlux_edge1
  have e2 := Q.stationaryFlux_edge2
  unfold exit0 exit1 exit2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Product identity `∏ (1 + J / (π_{i+1} w_i)) = e^A` (paper eq. (14)). -/
lemma prod_one_add_flux_ratio (Q : RingRates) :
    (1 + Q.stationaryFlux / (Q.stationaryPi1 * Q.w₀)) *
    (1 + Q.stationaryFlux / (Q.stationaryPi2 * Q.w₁)) *
    (1 + Q.stationaryFlux / (Q.stationaryPi0 * Q.w₂)) = Real.exp Q.affinity := by
  rw [Q.exp_affinity]
  have hp0 : Q.stationaryPi1 * Q.w₀ ≠ 0 := (mul_pos Q.stationaryPi1_pos Q.hw₀).ne'
  have hp1 : Q.stationaryPi2 * Q.w₁ ≠ 0 := (mul_pos Q.stationaryPi2_pos Q.hw₁).ne'
  have hp2 : Q.stationaryPi0 * Q.w₂ ≠ 0 := (mul_pos Q.stationaryPi0_pos Q.hw₂).ne'
  have hf0 : 1 + Q.stationaryFlux / (Q.stationaryPi1 * Q.w₀) =
      (Q.stationaryPi0 * Q.u₀) / (Q.stationaryPi1 * Q.w₀) := by
    rw [eq_div_iff hp0, add_mul, one_mul, div_mul_cancel₀ _ hp0]
    linarith [Q.stationaryFlux_edge0]
  have hf1 : 1 + Q.stationaryFlux / (Q.stationaryPi2 * Q.w₁) =
      (Q.stationaryPi1 * Q.u₁) / (Q.stationaryPi2 * Q.w₁) := by
    rw [eq_div_iff hp1, add_mul, one_mul, div_mul_cancel₀ _ hp1]
    linarith [Q.stationaryFlux_edge1]
  have hf2 : 1 + Q.stationaryFlux / (Q.stationaryPi0 * Q.w₂) =
      (Q.stationaryPi2 * Q.u₂) / (Q.stationaryPi0 * Q.w₂) := by
    rw [eq_div_iff hp2, add_mul, one_mul, div_mul_cancel₀ _ hp2]
    linarith [Q.stationaryFlux_edge2]
  rw [hf0, hf1, hf2]
  have hprod : (Q.stationaryPi1 * Q.w₀) * (Q.stationaryPi2 * Q.w₁) * (Q.stationaryPi0 * Q.w₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp0 hp1) hp2
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hprod Q.V_pos.ne']
  unfold U V; ring

/-! ### Dimensionless parameters (paper eqs. (34) and (38)) -/

/-- Dimensionless affinity parameter `c = C / D = coth(A / 2) > 1`. -/
def paramC (Q : RingRates) : ℝ := Q.C / Q.D

/-- Dimensionless trace parameter `α = a / √b`. -/
def paramAlpha (Q : RingRates) : ℝ := Q.coeffA / Real.sqrt Q.coeffB

/-- Dimensionless driving parameter `δ = D / (b √b) = D / b^(3/2)`. -/
def paramDelta (Q : RingRates) : ℝ := Q.D / (Q.coeffB * Real.sqrt Q.coeffB)

/-- Hyperbolic parameter `k = (√U - √V) / (√U + √V) = tanh(A / 4) ∈ (0, 1)`. -/
def paramK (Q : RingRates) : ℝ :=
  (Real.sqrt Q.U - Real.sqrt Q.V) / (Real.sqrt Q.U + Real.sqrt Q.V)

/-- Exponential sixth-root parameter `v = exp(A / 6) > 1`. -/
def paramV (Q : RingRates) : ℝ := Real.exp (Q.affinity / 6)

lemma paramC_gt_one (Q : RingRates) : 1 < Q.paramC := by
  unfold paramC
  rw [lt_div_iff₀ Q.D_pos]
  unfold C D
  linarith [Q.V_pos]

lemma paramC_pos (Q : RingRates) : 0 < Q.paramC := by
  linarith [Q.paramC_gt_one]

lemma paramAlpha_pos (Q : RingRates) : 0 < Q.paramAlpha :=
  div_pos Q.coeffA_pos (Real.sqrt_pos.mpr Q.coeffB_pos)

lemma paramDelta_pos (Q : RingRates) : 0 < Q.paramDelta :=
  div_pos Q.D_pos (mul_pos Q.coeffB_pos (Real.sqrt_pos.mpr Q.coeffB_pos))

lemma sqrt_V_lt_sqrt_U (Q : RingRates) : Real.sqrt Q.V < Real.sqrt Q.U := by
  by_contra h
  have hle : Real.sqrt Q.U ≤ Real.sqrt Q.V := le_of_not_gt h
  have hsq : Q.U ≤ Q.V := by
    calc Q.U = Real.sqrt Q.U * Real.sqrt Q.U := (Real.mul_self_sqrt Q.U_pos.le).symm
    _ ≤ Real.sqrt Q.V * Real.sqrt Q.V :=
      mul_le_mul hle hle (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Q.V := Real.mul_self_sqrt Q.V_pos.le
  have hU_gt : Q.V < Q.U := Q.hU_gt_V
  linarith

lemma paramK_pos (Q : RingRates) : 0 < Q.paramK := by
  unfold paramK
  exact div_pos (sub_pos.mpr Q.sqrt_V_lt_sqrt_U)
    (add_pos (Real.sqrt_pos.mpr Q.U_pos) (Real.sqrt_pos.mpr Q.V_pos))

lemma paramK_lt_one (Q : RingRates) : Q.paramK < 1 := by
  unfold paramK
  have hden : 0 < Real.sqrt Q.U + Real.sqrt Q.V :=
    add_pos (Real.sqrt_pos.mpr Q.U_pos) (Real.sqrt_pos.mpr Q.V_pos)
  rw [div_lt_iff₀ hden]
  linarith [Real.sqrt_pos.mpr Q.V_pos]

lemma paramV_gt_one (Q : RingRates) : 1 < Q.paramV := by
  unfold paramV
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith [Q.affinity_pos])

lemma paramV_pow_two (Q : RingRates) : Q.paramV ^ 2 = Real.exp (Q.affinity / 3) := by
  unfold paramV
  rw [sq, ← Real.exp_add]
  congr 1; ring

lemma paramV_pow_three (Q : RingRates) : Q.paramV ^ 3 = Real.exp (Q.affinity / 2) := by
  unfold paramV
  rw [show Real.exp (Q.affinity / 6) ^ 3 =
      Real.exp (Q.affinity / 6) * Real.exp (Q.affinity / 6) * Real.exp (Q.affinity / 6) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma paramV_pow_six (Q : RingRates) : Q.paramV ^ 6 = Q.U / Q.V := by
  calc Q.paramV ^ 6 = (Q.paramV ^ 3) ^ 2 := by ring
  _ = Real.exp (Q.affinity / 2) ^ 2 := by rw [Q.paramV_pow_three]
  _ = Real.exp (Q.affinity / 2) * Real.exp (Q.affinity / 2) := sq _
  _ = Real.exp (Q.affinity / 2 + Q.affinity / 2) := (Real.exp_add _ _).symm
  _ = Real.exp Q.affinity := by congr 1; ring
  _ = Q.U / Q.V := Q.exp_affinity

lemma exp_half_affinity_eq_sqrt_ratio (Q : RingRates) :
    Real.exp (Q.affinity / 2) = Real.sqrt Q.U / Real.sqrt Q.V := by
  apply eq_of_sq_eq_sq_of_nonneg (Real.exp_pos _).le
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq, ← Real.exp_add, show Q.affinity / 2 + Q.affinity / 2 = Q.affinity by ring,
    Q.exp_affinity, div_pow, Real.sq_sqrt Q.U_pos.le, Real.sq_sqrt Q.V_pos.le]

lemma paramV_pow_three_eq_sqrt_ratio (Q : RingRates) :
    Q.paramV ^ 3 = Real.sqrt Q.U / Real.sqrt Q.V := by
  rw [Q.paramV_pow_three, Q.exp_half_affinity_eq_sqrt_ratio]

/-- `k = (v³ - 1) / (v³ + 1)` (paper Section 4). -/
lemma paramK_eq_paramV (Q : RingRates) :
    Q.paramK = (Q.paramV ^ 3 - 1) / (Q.paramV ^ 3 + 1) := by
  rw [Q.paramV_pow_three_eq_sqrt_ratio]
  unfold paramK
  have hsV : Real.sqrt Q.V ≠ 0 := (Real.sqrt_pos.mpr Q.V_pos).ne'
  have hden1 : Real.sqrt Q.U + Real.sqrt Q.V ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr Q.U_pos) (Real.sqrt_pos.mpr Q.V_pos)).ne'
  have hden2 : Real.sqrt Q.U / Real.sqrt Q.V + 1 ≠ 0 :=
    (add_pos (div_pos (Real.sqrt_pos.mpr Q.U_pos) (Real.sqrt_pos.mpr Q.V_pos)) zero_lt_one).ne'
  rw [div_eq_div_iff hden1 hden2]
  have h1 : (Real.sqrt Q.U / Real.sqrt Q.V + 1) * Real.sqrt Q.V =
      Real.sqrt Q.U + Real.sqrt Q.V := by
    rw [add_mul, div_mul_cancel₀ _ hsV, one_mul]
  have h2 : (Real.sqrt Q.U / Real.sqrt Q.V - 1) * Real.sqrt Q.V =
      Real.sqrt Q.U - Real.sqrt Q.V := by
    rw [sub_mul, div_mul_cancel₀ _ hsV, one_mul]
  have hmul :
      ((Real.sqrt Q.U - Real.sqrt Q.V) * (Real.sqrt Q.U / Real.sqrt Q.V + 1)) * Real.sqrt Q.V =
      ((Real.sqrt Q.U / Real.sqrt Q.V - 1) * (Real.sqrt Q.U + Real.sqrt Q.V)) * Real.sqrt Q.V := by
    calc ((Real.sqrt Q.U - Real.sqrt Q.V) * (Real.sqrt Q.U / Real.sqrt Q.V + 1)) * Real.sqrt Q.V
        = (Real.sqrt Q.U - Real.sqrt Q.V) *
            ((Real.sqrt Q.U / Real.sqrt Q.V + 1) * Real.sqrt Q.V) := by ring
      _ = (Real.sqrt Q.U - Real.sqrt Q.V) * (Real.sqrt Q.U + Real.sqrt Q.V) := by rw [h1]
      _ = ((Real.sqrt Q.U / Real.sqrt Q.V - 1) * Real.sqrt Q.V) *
            (Real.sqrt Q.U + Real.sqrt Q.V) := by rw [h2]
      _ = ((Real.sqrt Q.U / Real.sqrt Q.V - 1) * (Real.sqrt Q.U + Real.sqrt Q.V)) *
            Real.sqrt Q.V := by ring
  exact mul_right_cancel₀ hsV hmul

/-- `k = tanh(A / 4)` (paper eq. (38), `eq:kv`). -/
lemma paramK_eq_tanh (Q : RingRates) : Q.paramK = Real.tanh (Q.affinity / 4) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set w := Real.exp (Q.affinity / 4)
  have hw_pos : 0 < w := Real.exp_pos _
  have hw_sq : w ^ 2 = Real.exp (Q.affinity / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(Q.affinity / 4)) = w⁻¹ := Real.exp_neg _
  rw [hinv]
  have hden : (w + w⁻¹) / 2 ≠ 0 := (div_pos (add_pos hw_pos (inv_pos.mpr hw_pos)) two_pos).ne'
  have hw2_den : w ^ 2 + 1 ≠ 0 := (add_pos (sq_pos_of_pos hw_pos) zero_lt_one).ne'
  have hrat : (w - w⁻¹) / 2 / ((w + w⁻¹) / 2) = (w ^ 2 - 1) / (w ^ 2 + 1) := by
    rw [div_eq_div_iff hden hw2_den]
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_pos.ne'
    calc (w - w⁻¹) / 2 * (w ^ 2 + 1)
        = (w ^ 3 + w - (w * w⁻¹) * w - w⁻¹) / 2 := by ring
      _ = (w ^ 3 - w⁻¹) / 2 := by rw [hww]; ring
      _ = (w ^ 3 + w * (w * w⁻¹) - w - w⁻¹) / 2 := by rw [hww]; ring
      _ = (w ^ 2 - 1) * ((w + w⁻¹) / 2) := by ring
  rw [hrat, hw_sq, ← Q.paramV_pow_three, Q.paramK_eq_paramV]

/-- `c = (1 + k²) / (2k)` (paper eq. (38), `eq:kv`). -/
lemma paramC_eq_of_paramK (Q : RingRates) :
    Q.paramC = (1 + Q.paramK ^ 2) / (2 * Q.paramK) := by
  unfold paramC paramK C D
  have hU : Real.sqrt Q.U ^ 2 = Q.U := Real.sq_sqrt Q.U_pos.le
  have hV : Real.sqrt Q.V ^ 2 = Q.V := Real.sq_sqrt Q.V_pos.le
  have hsum_pos : 0 < Real.sqrt Q.U + Real.sqrt Q.V :=
    add_pos (Real.sqrt_pos.mpr Q.U_pos) (Real.sqrt_pos.mpr Q.V_pos)
  have hdiff_pos : 0 < Real.sqrt Q.U - Real.sqrt Q.V := sub_pos.mpr Q.sqrt_V_lt_sqrt_U
  have h2k_ne : 2 * ((Real.sqrt Q.U - Real.sqrt Q.V) / (Real.sqrt Q.U + Real.sqrt Q.V)) ≠ 0 :=
    mul_ne_zero two_ne_zero (div_pos hdiff_pos hsum_pos).ne'
  have hD_ne : Q.U - Q.V ≠ 0 := Q.D_pos.ne'
  rw [div_eq_div_iff hD_ne h2k_ne]
  have hmul : (Q.U + Q.V) *
      (2 * ((Real.sqrt Q.U - Real.sqrt Q.V) / (Real.sqrt Q.U + Real.sqrt Q.V))) *
      (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 =
      (1 + ((Real.sqrt Q.U - Real.sqrt Q.V) / (Real.sqrt Q.U + Real.sqrt Q.V)) ^ 2) *
      (Q.U - Q.V) * (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 := by
    rw [div_pow]
    have hc1 : (Real.sqrt Q.U - Real.sqrt Q.V) / (Real.sqrt Q.U + Real.sqrt Q.V) *
        (Real.sqrt Q.U + Real.sqrt Q.V) = Real.sqrt Q.U - Real.sqrt Q.V :=
      div_mul_cancel₀ _ hsum_pos.ne'
    have hc2 : (Real.sqrt Q.U - Real.sqrt Q.V) ^ 2 / (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 *
        (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 = (Real.sqrt Q.U - Real.sqrt Q.V) ^ 2 :=
      div_mul_cancel₀ _ (sq_pos_of_pos hsum_pos).ne'
    calc (Q.U + Q.V) * (2 * ((Real.sqrt Q.U - Real.sqrt Q.V) / (Real.sqrt Q.U + Real.sqrt Q.V))) *
            (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2
        = 2 * (Q.U + Q.V) *
            ((Real.sqrt Q.U - Real.sqrt Q.V) / (Real.sqrt Q.U + Real.sqrt Q.V) *
              (Real.sqrt Q.U + Real.sqrt Q.V)) * (Real.sqrt Q.U + Real.sqrt Q.V) := by ring
      _ = 2 * (Q.U + Q.V) * (Real.sqrt Q.U - Real.sqrt Q.V) * (Real.sqrt Q.U + Real.sqrt Q.V) := by
          rw [hc1]
      _ = 2 * (Q.U + Q.V) * (Real.sqrt Q.U ^ 2 - Real.sqrt Q.V ^ 2) := by ring
      _ = 2 * (Real.sqrt Q.U ^ 2 + Real.sqrt Q.V ^ 2) *
            (Real.sqrt Q.U ^ 2 - Real.sqrt Q.V ^ 2) := by
          rw [hU, hV]
      _ = ((Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 + (Real.sqrt Q.U - Real.sqrt Q.V) ^ 2) *
            (Real.sqrt Q.U ^ 2 - Real.sqrt Q.V ^ 2) := by ring
      _ = ((Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 +
            (Real.sqrt Q.U - Real.sqrt Q.V) ^ 2 / (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 *
              (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2) * (Q.U - Q.V) := by rw [hc2, hU, hV]
      _ = (1 + (Real.sqrt Q.U - Real.sqrt Q.V) ^ 2 / (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2) *
            (Q.U - Q.V) * (Real.sqrt Q.U + Real.sqrt Q.V) ^ 2 := by ring
  exact mul_right_cancel₀ (sq_pos_of_pos hsum_pos).ne' hmul

/-- `c = cosh(A / 2) / sinh(A / 2) = coth(A / 2)` (paper eq. (34), `eq:parameters`). -/
lemma paramC_eq_cosh_div_sinh (Q : RingRates) :
    Q.paramC = Real.cosh (Q.affinity / 2) / Real.sinh (Q.affinity / 2) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  set r := Real.exp (Q.affinity / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_gt : 1 < r := by
    change 1 < Real.exp (Q.affinity / 2)
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [Q.affinity_pos])
  have hr_sq : r ^ 2 = Q.U / Q.V := by
    rw [sq, ← Real.exp_add,
      show Q.affinity / 2 + Q.affinity / 2 = Q.affinity by ring, Q.exp_affinity]
  have hinv : Real.exp (-(Q.affinity / 2)) = r⁻¹ := Real.exp_neg _
  rw [hinv]
  have hr_sub_pos : 0 < r - r⁻¹ := by
    have h1 : r⁻¹ < 1 := by
      have hmul : r⁻¹ * r < 1 * r := by
        rw [inv_mul_cancel₀ hr_pos.ne', one_mul]
        exact hr_gt
      exact lt_of_mul_lt_mul_right hmul hr_pos.le
    linarith
  have hden : (r - r⁻¹) / 2 ≠ 0 := (div_pos hr_sub_pos two_pos).ne'
  have hr2_sub_ne : r ^ 2 - 1 ≠ 0 := by nlinarith
  have hrat : (r + r⁻¹) / 2 / ((r - r⁻¹) / 2) = (r ^ 2 + 1) / (r ^ 2 - 1) := by
    rw [div_eq_div_iff hden hr2_sub_ne]
    have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
    calc (r + r⁻¹) / 2 * (r ^ 2 - 1)
        = (r ^ 3 - r + (r * r⁻¹) * r - r⁻¹) / 2 := by ring
      _ = (r ^ 3 - r⁻¹) / 2 := by rw [hrr]; ring
      _ = (r ^ 3 - r * (r * r⁻¹) + r - r⁻¹) / 2 := by rw [hrr]; ring
      _ = (r ^ 2 + 1) * ((r - r⁻¹) / 2) := by ring
  rw [hrat, hr_sq]
  unfold paramC C D
  have hden2 : Q.U / Q.V - 1 ≠ 0 := sub_ne_zero.mpr Q.one_lt_U_div_V.ne'
  have hD_ne : Q.U - Q.V ≠ 0 := Q.D_pos.ne'
  rw [div_eq_div_iff hD_ne hden2]
  have hV : Q.V ≠ 0 := Q.V_pos.ne'
  have h1 : (Q.U / Q.V - 1) * Q.V = Q.U - Q.V := by
    rw [sub_mul, div_mul_cancel₀ _ hV, one_mul]
  have h2 : (Q.U / Q.V + 1) * Q.V = Q.U + Q.V := by
    rw [add_mul, div_mul_cancel₀ _ hV, one_mul]
  apply mul_right_cancel₀ hV
  calc (Q.U + Q.V) * (Q.U / Q.V - 1) * Q.V
      = (Q.U + Q.V) * ((Q.U / Q.V - 1) * Q.V) := by ring
    _ = (Q.U + Q.V) * (Q.U - Q.V) := by rw [h1]
    _ = ((Q.U / Q.V + 1) * Q.V) * (Q.U - Q.V) := by rw [h2]
    _ = (Q.U / Q.V + 1) * (Q.U - Q.V) * Q.V := by ring

lemma paramC_eq_exp_ratio (Q : RingRates) :
    Q.paramC = (Real.exp Q.affinity + 1) / (Real.exp Q.affinity - 1) := by
  rw [Q.exp_affinity]
  unfold paramC C D
  have hden : Q.U / Q.V - 1 ≠ 0 := sub_ne_zero.mpr Q.one_lt_U_div_V.ne'
  have hD_ne : Q.U - Q.V ≠ 0 := Q.D_pos.ne'
  rw [div_eq_div_iff hD_ne hden]
  have hV : Q.V ≠ 0 := Q.V_pos.ne'
  apply mul_right_cancel₀ hV
  have h1 : (Q.U / Q.V - 1) * Q.V = Q.U - Q.V := by
    rw [sub_mul, div_mul_cancel₀ _ hV, one_mul]
  have h2 : (Q.U / Q.V + 1) * Q.V = Q.U + Q.V := by
    rw [add_mul, div_mul_cancel₀ _ hV, one_mul]
  calc (Q.U + Q.V) * (Q.U / Q.V - 1) * Q.V
      = (Q.U + Q.V) * ((Q.U / Q.V - 1) * Q.V) := by ring
    _ = (Q.U + Q.V) * (Q.U - Q.V) := by rw [h1]
    _ = ((Q.U / Q.V + 1) * Q.V) * (Q.U - Q.V) := by rw [h2]
    _ = (Q.U / Q.V + 1) * (Q.U - Q.V) * Q.V := by ring

lemma paramK_mul_D (Q : RingRates) :
    Q.paramK * Q.D = Q.C - 2 * Real.sqrt (Q.U * Q.V) := by
  unfold paramK C D
  have hsum : Real.sqrt Q.U + Real.sqrt Q.V ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr Q.U_pos) (Real.sqrt_pos.mpr Q.V_pos)).ne'
  rw [div_mul_eq_mul_div, div_eq_iff hsum, Real.sqrt_mul Q.U_pos.le]
  have hU : Real.sqrt Q.U ^ 2 = Q.U := Real.sq_sqrt Q.U_pos.le
  have hV : Real.sqrt Q.V ^ 2 = Q.V := Real.sq_sqrt Q.V_pos.le
  calc (Real.sqrt Q.U - Real.sqrt Q.V) * (Q.U - Q.V)
      = (Real.sqrt Q.U - Real.sqrt Q.V) * (Real.sqrt Q.U ^ 2 - Real.sqrt Q.V ^ 2) := by rw [hU, hV]
    _ = (Real.sqrt Q.U ^ 2 + Real.sqrt Q.V ^ 2 - 2 * (Real.sqrt Q.U * Real.sqrt Q.V)) *
          (Real.sqrt Q.U + Real.sqrt Q.V) := by ring
    _ = (Q.U + Q.V - 2 * (Real.sqrt Q.U * Real.sqrt Q.V)) * (Real.sqrt Q.U + Real.sqrt Q.V) := by
        rw [hU, hV]

lemma D_div_paramK (Q : RingRates) :
    Q.D / Q.paramK = Q.C + 2 * Real.sqrt (Q.U * Q.V) := by
  rw [div_eq_iff Q.paramK_pos.ne']
  unfold paramK C D
  have hsum : Real.sqrt Q.U + Real.sqrt Q.V ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr Q.U_pos) (Real.sqrt_pos.mpr Q.V_pos)).ne'
  rw [← mul_div_assoc, eq_div_iff hsum, Real.sqrt_mul Q.U_pos.le]
  have hU : Real.sqrt Q.U ^ 2 = Q.U := Real.sq_sqrt Q.U_pos.le
  have hV : Real.sqrt Q.V ^ 2 = Q.V := Real.sq_sqrt Q.V_pos.le
  calc (Q.U - Q.V) * (Real.sqrt Q.U + Real.sqrt Q.V)
      = (Real.sqrt Q.U ^ 2 - Real.sqrt Q.V ^ 2) * (Real.sqrt Q.U + Real.sqrt Q.V) := by rw [hU, hV]
    _ = (Real.sqrt Q.U ^ 2 + Real.sqrt Q.V ^ 2 + 2 * (Real.sqrt Q.U * Real.sqrt Q.V)) *
          (Real.sqrt Q.U - Real.sqrt Q.V) := by ring
    _ = (Q.U + Q.V + 2 * (Real.sqrt Q.U * Real.sqrt Q.V)) * (Real.sqrt Q.U - Real.sqrt Q.V) := by
        rw [hU, hV]

/-! ### Entropy-current and cycle-current cumulants (paper eqs. (28), (33), (62)) -/

/-- First entropy-current cumulant rate `j₁ = A D / b = J A`. -/
def cumulant1 (Q : RingRates) : ℝ := Q.affinity * Q.D / Q.coeffB

/-- Second entropy-current cumulant rate `j₂ = (A² C - 2 a j₁²) / b`. -/
def cumulant2 (Q : RingRates) : ℝ :=
  (Q.affinity ^ 2 * Q.C - 2 * Q.coeffA * Q.cumulant1 ^ 2) / Q.coeffB

/-- Third entropy-current cumulant rate `j₃ = (A³ D - 6 a j₁ j₂ - 6 j₁³) / b`. -/
def cumulant3 (Q : RingRates) : ℝ :=
  (Q.affinity ^ 3 * Q.D - 6 * Q.coeffA * Q.cumulant1 * Q.cumulant2 - 6 * Q.cumulant1 ^ 3) /
    Q.coeffB

/-- Signed cycle-current cumulant rates `c₁, c₂, c₃` (paper Section 6). -/
def cycleCumulant1 (Q : RingRates) : ℝ := Q.D / Q.coeffB
/-- Second scaled cycle-current cumulant `c₂`. -/
def cycleCumulant2 (Q : RingRates) : ℝ :=
  (Q.C - 2 * Q.coeffA * Q.cycleCumulant1 ^ 2) / Q.coeffB
/-- Third scaled cycle-current cumulant `c₃`. -/
def cycleCumulant3 (Q : RingRates) : ℝ :=
  (Q.D - 6 * Q.coeffA * Q.cycleCumulant1 * Q.cycleCumulant2 - 6 * Q.cycleCumulant1 ^ 3) /
    Q.coeffB

lemma cumulant1_pos (Q : RingRates) : 0 < Q.cumulant1 :=
  div_pos (mul_pos Q.affinity_pos Q.D_pos) Q.coeffB_pos

lemma cycleCumulant1_pos (Q : RingRates) : 0 < Q.cycleCumulant1 :=
  div_pos Q.D_pos Q.coeffB_pos

lemma cumulant1_eq_flux_mul_affinity (Q : RingRates) :
    Q.cumulant1 = Q.stationaryFlux * Q.affinity := by
  unfold cumulant1 stationaryFlux; ring

lemma cumulant1_eq_cycle (Q : RingRates) :
    Q.cumulant1 = Q.affinity * Q.cycleCumulant1 := by
  unfold cumulant1 cycleCumulant1; ring

lemma cumulant2_eq_cycle (Q : RingRates) :
    Q.cumulant2 = Q.affinity ^ 2 * Q.cycleCumulant2 := by
  unfold cumulant2 cycleCumulant2
  rw [Q.cumulant1_eq_cycle]; ring

lemma cumulant3_eq_cycle (Q : RingRates) :
    Q.cumulant3 = Q.affinity ^ 3 * Q.cycleCumulant3 := by
  unfold cumulant3 cycleCumulant3
  rw [Q.cumulant1_eq_cycle, Q.cumulant2_eq_cycle]; ring

/-- Implicit-cubic coefficient equations through order 3 (paper eq. (33), `eq:j`). -/
lemma cumulant_implicit_cubic_orders (Q : RingRates) :
    (Q.coeffB * Q.cumulant1 = Q.affinity * Q.D) ∧
    (2 * Q.coeffA * Q.cumulant1 ^ 2 + Q.coeffB * Q.cumulant2 = Q.affinity ^ 2 * Q.C) ∧
    (6 * Q.cumulant1 ^ 3 + 6 * Q.coeffA * Q.cumulant1 * Q.cumulant2 + Q.coeffB * Q.cumulant3 =
      Q.affinity ^ 3 * Q.D) := by
  have hb : Q.coeffB ≠ 0 := Q.coeffB_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold cumulant1; rw [mul_comm, div_mul_cancel₀ _ hb]
  · unfold cumulant2; rw [mul_comm Q.coeffB, div_mul_cancel₀ _ hb]; ring
  · unfold cumulant3; rw [mul_comm Q.coeffB, div_mul_cancel₀ _ hb]; ring

/-- Inverse-CGF passage-cumulant conversion identities through order 3
(paper eq. (28), `eq:conversion`):
with `t₁ = 1/j₁`, `t₂ = j₂/j₁³`, `t₃ = (3j₂² - j₁j₃)/j₁⁵`, the composition `λ(-h(s)) = -s`
holds identically at orders 1, 2, 3. -/
lemma inverse_cgf_conversion_orders (j₁ j₂ j₃ : ℝ) (hj₁ : j₁ ≠ 0) :
    let t₁ := 1 / j₁
    let t₂ := j₂ / j₁ ^ 3
    let t₃ := (3 * j₂ ^ 2 - j₁ * j₃) / j₁ ^ 5
    (-j₁ * t₁ = -1) ∧
    (-j₁ * t₂ + j₂ * t₁ ^ 2 = 0) ∧
    (-j₁ * t₃ + 3 * j₂ * t₁ * t₂ - j₃ * t₁ ^ 3 = 0) := by
  intro t₁ t₂ t₃
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [t₁]
    rw [neg_mul, mul_one_div, div_self hj₁]
  · dsimp only [t₁, t₂]
    have h3 : j₁ ^ 3 ≠ 0 := pow_ne_zero 3 hj₁
    have h2 : j₁ ^ 2 ≠ 0 := pow_ne_zero 2 hj₁
    rw [neg_mul, ← mul_div_assoc, one_div_pow, mul_one_div]
    rw [show -(j₁ * j₂ / j₁ ^ 3) + j₂ / j₁ ^ 2 =
        (-j₁ * j₂ + j₂ * j₁) / j₁ ^ 3 by
      rw [← neg_div, div_add_div _ _ h3 h2, div_eq_div_iff (mul_ne_zero h3 h2) h3]; ring]
    rw [show -j₁ * j₂ + j₂ * j₁ = 0 by ring, zero_div]
  · dsimp only [t₁, t₂, t₃]
    have h5 : j₁ ^ 5 ≠ 0 := pow_ne_zero 5 hj₁
    have h4 : j₁ ^ 4 ≠ 0 := pow_ne_zero 4 hj₁
    have h3 : j₁ ^ 3 ≠ 0 := pow_ne_zero 3 hj₁
    have hterm1 : -j₁ * ((3 * j₂ ^ 2 - j₁ * j₃) / j₁ ^ 5) =
        (-(3 * j₂ ^ 2 - j₁ * j₃)) / j₁ ^ 4 := by
      rw [← mul_div_assoc, div_eq_div_iff h5 h4]; ring
    have hterm2 : 3 * j₂ * (1 / j₁) * (j₂ / j₁ ^ 3) = (3 * j₂ ^ 2) / j₁ ^ 4 := by
      rw [mul_one_div, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hj₁ h3) h4]; ring
    have hterm3 : j₃ * (1 / j₁) ^ 3 = (j₁ * j₃) / j₁ ^ 4 := by
      rw [one_div_pow, mul_one_div, div_eq_div_iff h3 h4]; ring
    rw [hterm1, hterm2, hterm3, ← add_div, ← sub_div]
    rw [show -(3 * j₂ ^ 2 - j₁ * j₃) + 3 * j₂ ^ 2 - j₁ * j₃ = 0 by ring, zero_div]

/-- Express `j₂` in terms of `c - 2 α δ`. -/
lemma cumulant2_eq_param_denom (Q : RingRates) :
    Q.cumulant2 = Q.affinity ^ 2 * Q.D / Q.coeffB *
      (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) := by
  unfold cumulant2 cumulant1 paramC paramAlpha paramDelta
  have hb : Q.coeffB ≠ 0 := Q.coeffB_pos.ne'
  have hsb : Real.sqrt Q.coeffB ≠ 0 := (Real.sqrt_pos.mpr Q.coeffB_pos).ne'
  have hD : Q.D ≠ 0 := Q.D_pos.ne'
  have hsq : Real.sqrt Q.coeffB ^ 2 = Q.coeffB := Real.sq_sqrt Q.coeffB_pos.le
  have hαδ : Q.coeffA / Real.sqrt Q.coeffB * (Q.D / (Q.coeffB * Real.sqrt Q.coeffB)) =
      Q.coeffA * Q.D / Q.coeffB ^ 2 := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hsb (mul_ne_zero hb hsb)) (pow_ne_zero 2 hb)]
    calc Q.coeffA * Q.D * Q.coeffB ^ 2
        = Q.coeffA * Q.D * (Q.coeffB * Real.sqrt Q.coeffB ^ 2) := by rw [hsq]; ring
      _ = Q.coeffA * Q.D * (Real.sqrt Q.coeffB * (Q.coeffB * Real.sqrt Q.coeffB)) := by ring
  rw [mul_assoc 2 (Q.coeffA / Real.sqrt Q.coeffB), hαδ]
  have hsub : Q.C / Q.D - 2 * (Q.coeffA * Q.D / Q.coeffB ^ 2) =
      (Q.C * Q.coeffB ^ 2 - 2 * Q.coeffA * Q.D ^ 2) / (Q.D * Q.coeffB ^ 2) := by
    rw [← mul_div_assoc, div_sub_div _ _ hD (pow_ne_zero 2 hb)]
    ring
  rw [hsub, div_mul_div_comm,
    div_eq_div_iff hb (mul_ne_zero hb (mul_ne_zero hD (pow_ne_zero 2 hb)))]
  have h1 : (Q.affinity * Q.D / Q.coeffB) ^ 2 * Q.coeffB ^ 2 = (Q.affinity * Q.D) ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hb)]
  calc (Q.affinity ^ 2 * Q.C - 2 * Q.coeffA * (Q.affinity * Q.D / Q.coeffB) ^ 2) *
          (Q.coeffB * (Q.D * Q.coeffB ^ 2))
      = Q.affinity ^ 2 * Q.C * Q.D * Q.coeffB ^ 3 -
          2 * Q.coeffA * ((Q.affinity * Q.D / Q.coeffB) ^ 2 * Q.coeffB ^ 2) * Q.D * Q.coeffB := by
        ring
    _ = Q.affinity ^ 2 * Q.C * Q.D * Q.coeffB ^ 3 -
          2 * Q.coeffA * (Q.affinity * Q.D) ^ 2 * Q.D * Q.coeffB := by rw [h1]
    _ = Q.affinity ^ 2 * Q.D * (Q.C * Q.coeffB ^ 2 - 2 * Q.coeffA * Q.D ^ 2) * Q.coeffB := by ring

/-- Express `3 j₂² - j₁ j₃` in terms of `3c² - 1 - 6cαδ + 6δ²`. -/
lemma third_cumulant_num_eq (Q : RingRates) :
    3 * Q.cumulant2 ^ 2 - Q.cumulant1 * Q.cumulant3 =
      (Q.affinity ^ 4 * Q.D ^ 2 / Q.coeffB ^ 2) *
        (3 * Q.paramC ^ 2 - 1 - 6 * Q.paramC * Q.paramAlpha * Q.paramDelta +
          6 * Q.paramDelta ^ 2) := by
  have hb : Q.coeffB ≠ 0 := Q.coeffB_pos.ne'
  have hsb : Real.sqrt Q.coeffB ≠ 0 := (Real.sqrt_pos.mpr Q.coeffB_pos).ne'
  have hD : Q.D ≠ 0 := Q.D_pos.ne'
  have hsq : Real.sqrt Q.coeffB ^ 2 = Q.coeffB := Real.sq_sqrt Q.coeffB_pos.le
  have hαδ : Q.paramAlpha * Q.paramDelta = Q.coeffA * Q.D / Q.coeffB ^ 2 := by
    unfold paramAlpha paramDelta
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hsb (mul_ne_zero hb hsb)) (pow_ne_zero 2 hb)]
    calc Q.coeffA * Q.D * Q.coeffB ^ 2
        = Q.coeffA * Q.D * (Q.coeffB * Real.sqrt Q.coeffB ^ 2) := by rw [hsq]; ring
      _ = Q.coeffA * Q.D * (Real.sqrt Q.coeffB * (Q.coeffB * Real.sqrt Q.coeffB)) := by ring
  have hδ2 : Q.paramDelta ^ 2 = Q.D ^ 2 / Q.coeffB ^ 3 := by
    unfold paramDelta
    rw [div_pow, mul_pow, hsq]
    ring
  rw [mul_assoc (6 * Q.paramC), hαδ, hδ2]
  unfold cumulant3 cumulant2 cumulant1 paramC
  have hstep1 :
      Q.affinity ^ 4 * Q.D ^ 2 / Q.coeffB ^ 2 *
        (3 * (Q.C / Q.D) ^ 2 - 1 - 6 * (Q.C / Q.D) * (Q.coeffA * Q.D / Q.coeffB ^ 2) +
          6 * (Q.D ^ 2 / Q.coeffB ^ 3)) =
      (3 * Q.affinity ^ 4 * Q.C ^ 2 * Q.coeffB ^ 3 - Q.affinity ^ 4 * Q.D ^ 2 * Q.coeffB ^ 3 -
        6 * Q.affinity ^ 4 * Q.C * Q.coeffA * Q.D ^ 2 * Q.coeffB +
        6 * Q.affinity ^ 4 * Q.D ^ 4) / Q.coeffB ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 hb)]
    have hCD : (Q.C / Q.D) * Q.D = Q.C := div_mul_cancel₀ _ hD
    have hCD2 : (Q.C / Q.D) ^ 2 * Q.D ^ 2 = Q.C ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
    have hb2 : (Q.coeffA * Q.D / Q.coeffB ^ 2) * Q.coeffB ^ 2 = Q.coeffA * Q.D :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hb)
    have hb3 : (Q.D ^ 2 / Q.coeffB ^ 3) * Q.coeffB ^ 3 = Q.D ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 3 hb)
    have hA2 : (Q.affinity ^ 4 * Q.D ^ 2 / Q.coeffB ^ 2) * Q.coeffB ^ 2 =
        Q.affinity ^ 4 * Q.D ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hb)
    calc Q.affinity ^ 4 * Q.D ^ 2 / Q.coeffB ^ 2 *
            (3 * (Q.C / Q.D) ^ 2 - 1 - 6 * (Q.C / Q.D) * (Q.coeffA * Q.D / Q.coeffB ^ 2) +
              6 * (Q.D ^ 2 / Q.coeffB ^ 3)) * Q.coeffB ^ 5
        = ((Q.affinity ^ 4 * Q.D ^ 2 / Q.coeffB ^ 2) * Q.coeffB ^ 2) *
            (3 * (Q.C / Q.D) ^ 2 * Q.coeffB ^ 3 - Q.coeffB ^ 3 -
              6 * (Q.C / Q.D) * ((Q.coeffA * Q.D / Q.coeffB ^ 2) * Q.coeffB ^ 2) * Q.coeffB +
              6 * ((Q.D ^ 2 / Q.coeffB ^ 3) * Q.coeffB ^ 3)) := by ring
      _ = Q.affinity ^ 4 * Q.D ^ 2 *
            (3 * (Q.C / Q.D) ^ 2 * Q.coeffB ^ 3 - Q.coeffB ^ 3 -
              6 * (Q.C / Q.D) * (Q.coeffA * Q.D) * Q.coeffB + 6 * Q.D ^ 2) := by
          rw [hA2, hb2, hb3]
      _ = 3 * Q.affinity ^ 4 * ((Q.C / Q.D) ^ 2 * Q.D ^ 2) * Q.coeffB ^ 3 -
            Q.affinity ^ 4 * Q.D ^ 2 * Q.coeffB ^ 3 -
            6 * Q.affinity ^ 4 * ((Q.C / Q.D) * Q.D) * Q.coeffA * Q.D ^ 2 * Q.coeffB +
            6 * Q.affinity ^ 4 * Q.D ^ 4 := by ring
      _ = 3 * Q.affinity ^ 4 * Q.C ^ 2 * Q.coeffB ^ 3 - Q.affinity ^ 4 * Q.D ^ 2 * Q.coeffB ^ 3 -
            6 * Q.affinity ^ 4 * Q.C * Q.coeffA * Q.D ^ 2 * Q.coeffB +
            6 * Q.affinity ^ 4 * Q.D ^ 4 := by rw [hCD2, hCD]
  rw [hstep1, eq_div_iff (pow_ne_zero 5 hb)]
  set j₁ := Q.affinity * Q.D / Q.coeffB
  set j₂ := (Q.affinity ^ 2 * Q.C - 2 * Q.coeffA * j₁ ^ 2) / Q.coeffB
  have hj1b : j₁ * Q.coeffB = Q.affinity * Q.D := div_mul_cancel₀ _ hb
  have hj2b : j₂ * Q.coeffB = Q.affinity ^ 2 * Q.C - 2 * Q.coeffA * j₁ ^ 2 := div_mul_cancel₀ _ hb
  have hj2b3 : j₂ * Q.coeffB ^ 3 = Q.affinity ^ 2 * Q.C * Q.coeffB ^ 2 -
      2 * Q.coeffA * (Q.affinity * Q.D) ^ 2 := by
    calc j₂ * Q.coeffB ^ 3 = (j₂ * Q.coeffB) * Q.coeffB ^ 2 := by ring
      _ = (Q.affinity ^ 2 * Q.C - 2 * Q.coeffA * j₁ ^ 2) * Q.coeffB ^ 2 := by rw [hj2b]
      _ = Q.affinity ^ 2 * Q.C * Q.coeffB ^ 2 - 2 * Q.coeffA * (j₁ * Q.coeffB) ^ 2 := by ring
      _ = Q.affinity ^ 2 * Q.C * Q.coeffB ^ 2 - 2 * Q.coeffA * (Q.affinity * Q.D) ^ 2 := by
        rw [hj1b]
  have hdiv : (Q.affinity ^ 3 * Q.D - 6 * Q.coeffA * j₁ * j₂ - 6 * j₁ ^ 3) / Q.coeffB *
      Q.coeffB = Q.affinity ^ 3 * Q.D - 6 * Q.coeffA * j₁ * j₂ - 6 * j₁ ^ 3 :=
    div_mul_cancel₀ _ hb
  apply mul_right_cancel₀ hb
  calc (3 * j₂ ^ 2 - j₁ *
        ((Q.affinity ^ 3 * Q.D - 6 * Q.coeffA * j₁ * j₂ - 6 * j₁ ^ 3) / Q.coeffB)) *
          Q.coeffB ^ 5 * Q.coeffB
      = 3 * (j₂ * Q.coeffB ^ 3) ^ 2 -
          (j₁ * Q.coeffB) *
            ((Q.affinity ^ 3 * Q.D - 6 * Q.coeffA * j₁ * j₂ - 6 * j₁ ^ 3) / Q.coeffB * Q.coeffB) *
            Q.coeffB ^ 4 := by ring
    _ = 3 * (j₂ * Q.coeffB ^ 3) ^ 2 -
          (j₁ * Q.coeffB) *
            (Q.affinity ^ 3 * Q.D * Q.coeffB ^ 4 -
              6 * Q.coeffA * (j₁ * Q.coeffB) * (j₂ * Q.coeffB ^ 3) -
              6 * (j₁ * Q.coeffB) ^ 3 * Q.coeffB) := by rw [hdiv]; ring
    _ = 3 * (Q.affinity ^ 2 * Q.C * Q.coeffB ^ 2 - 2 * Q.coeffA * (Q.affinity * Q.D) ^ 2) ^ 2 -
          (Q.affinity * Q.D) *
            (Q.affinity ^ 3 * Q.D * Q.coeffB ^ 4 -
              6 * Q.coeffA * (Q.affinity * Q.D) *
                (Q.affinity ^ 2 * Q.C * Q.coeffB ^ 2 - 2 * Q.coeffA * (Q.affinity * Q.D) ^ 2) -
              6 * (Q.affinity * Q.D) ^ 3 * Q.coeffB) := by rw [hj1b, hj2b3]
    _ = (3 * Q.affinity ^ 4 * Q.C ^ 2 * Q.coeffB ^ 3 - Q.affinity ^ 4 * Q.D ^ 2 * Q.coeffB ^ 3 -
          6 * Q.affinity ^ 4 * Q.C * Q.coeffA * Q.D ^ 2 * Q.coeffB +
          6 * Q.affinity ^ 4 * Q.D ^ 4) * Q.coeffB := by ring

end RingRates

/-! ### Exact skewness objective and candidate envelope (paper eqs. (6) and (35)) -/

/-- Exact dimensionless skewness objective `F_α(δ)` (paper eq. (35), `eq:objective`),
with denominator
`(c - 2 α δ) √(c - 2 α δ) = (c - 2 α δ)^(3/2)` for `c - 2 α δ > 0`. -/
def objectiveF (c α δ : ℝ) : ℝ :=
  (3 * c ^ 2 - 1 - 6 * c * α * δ + 6 * δ ^ 2) /
    ((c - 2 * α * δ) * Real.sqrt (c - 2 * α * δ))

/-- Exact scaled first-passage skewness formula `S(Q) = √A · F_α(δ)` (paper eq. (35)). -/
def RingRates.skewness (Q : RingRates) : ℝ :=
  Real.sqrt Q.affinity * objectiveF Q.paramC Q.paramAlpha Q.paramDelta

/-- Equivalence between `S(Q)` and the current-cumulant ratio `(3j₂² - j₁j₃)/(√j₁ j₂^(3/2))`
(paper eq. (29) = eq. (35)), given `0 < j₂` (discharged in `SpectralRegion.lean`). -/
theorem RingRates.skewness_eq_cumulant_ratio (Q : RingRates) (hj₂ : 0 < Q.cumulant2) :
    Q.skewness = (3 * Q.cumulant2 ^ 2 - Q.cumulant1 * Q.cumulant3) /
      (Real.sqrt Q.cumulant1 * (Q.cumulant2 * Real.sqrt Q.cumulant2)) := by
  have hden_pos : 0 < Q.paramC - 2 * Q.paramAlpha * Q.paramDelta := by
    have h := Q.cumulant2_eq_param_denom
    have hfac : 0 < Q.affinity ^ 2 * Q.D / Q.coeffB :=
      div_pos (mul_pos (sq_pos_of_pos Q.affinity_pos) Q.D_pos) Q.coeffB_pos
    nlinarith
  rw [Q.third_cumulant_num_eq]
  unfold RingRates.skewness objectiveF
  have hA : 0 < Q.affinity := Q.affinity_pos
  have hD : 0 < Q.D := Q.D_pos
  have hb : 0 < Q.coeffB := Q.coeffB_pos
  have hj1_pos : 0 < Q.cumulant1 := Q.cumulant1_pos
  have hdenom_eq :
      Real.sqrt Q.cumulant1 * (Q.cumulant2 * Real.sqrt Q.cumulant2) =
        (Q.affinity ^ 3 * Real.sqrt Q.affinity * Q.D ^ 2 / Q.coeffB ^ 2) *
          ((Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) *
            Real.sqrt (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta)) := by
    rw [Q.cumulant2_eq_param_denom]
    have hfac_nonneg : 0 ≤ Q.affinity ^ 2 * Q.D / Q.coeffB :=
      (div_pos (mul_pos (sq_pos_of_pos hA) hD) hb).le
    rw [Real.sqrt_mul hfac_nonneg]
    have hsqrt_j1_mul :
        Real.sqrt Q.cumulant1 * Real.sqrt (Q.affinity ^ 2 * Q.D / Q.coeffB) =
          Q.affinity * Real.sqrt Q.affinity * Q.D / Q.coeffB := by
      apply eq_of_sq_eq_sq_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (mul_nonneg (mul_nonneg hA.le (Real.sqrt_nonneg _)) hD.le) hb.le)
      rw [mul_pow, Real.sq_sqrt hj1_pos.le, Real.sq_sqrt hfac_nonneg]
      unfold RingRates.cumulant1
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hb.ne' hb.ne') (pow_ne_zero 2 hb.ne')]
      ring
    calc Real.sqrt Q.cumulant1 *
            (Q.affinity ^ 2 * Q.D / Q.coeffB * (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) *
              (Real.sqrt (Q.affinity ^ 2 * Q.D / Q.coeffB) *
                Real.sqrt (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta)))
        = (Real.sqrt Q.cumulant1 * Real.sqrt (Q.affinity ^ 2 * Q.D / Q.coeffB)) *
            (Q.affinity ^ 2 * Q.D / Q.coeffB) *
            ((Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) *
              Real.sqrt (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta)) := by ring
      _ = (Q.affinity * Real.sqrt Q.affinity * Q.D / Q.coeffB) *
            (Q.affinity ^ 2 * Q.D / Q.coeffB) *
            ((Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) *
              Real.sqrt (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta)) := by rw [hsqrt_j1_mul]
      _ = (Q.affinity ^ 3 * Real.sqrt Q.affinity * Q.D ^ 2 / Q.coeffB ^ 2) *
            ((Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) *
              Real.sqrt (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta)) := by ring
  rw [hdenom_eq]
  have hV_ne : (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) *
      Real.sqrt (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) ≠ 0 :=
    (mul_pos hden_pos (Real.sqrt_pos.mpr hden_pos)).ne'
  have hpre_ne : Q.affinity ^ 3 * Real.sqrt Q.affinity * Q.D ^ 2 / Q.coeffB ^ 2 ≠ 0 :=
    (div_pos (mul_pos (mul_pos (pow_pos hA 3) (Real.sqrt_pos.mpr hA)) (sq_pos_of_pos hD))
      (sq_pos_of_pos hb)).ne'
  rw [← mul_div_assoc, div_eq_div_iff hV_ne (mul_ne_zero hpre_ne hV_ne)]
  have hAsq : Real.sqrt Q.affinity * Real.sqrt Q.affinity = Q.affinity :=
    Real.mul_self_sqrt hA.le
  set N := 3 * Q.paramC ^ 2 - 1 - 6 * Q.paramC * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2
  set W := (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta) *
      Real.sqrt (Q.paramC - 2 * Q.paramAlpha * Q.paramDelta)
  calc Real.sqrt Q.affinity * N *
      (Q.affinity ^ 3 * Real.sqrt Q.affinity * Q.D ^ 2 / Q.coeffB ^ 2 * W)
      = (Real.sqrt Q.affinity * Real.sqrt Q.affinity) *
          (Q.affinity ^ 3 * Q.D ^ 2 / Q.coeffB ^ 2) * N * W := by ring
    _ = Q.affinity * (Q.affinity ^ 3 * Q.D ^ 2 / Q.coeffB ^ 2) * N * W := by rw [hAsq]
    _ = Q.affinity ^ 4 * Q.D ^ 2 / Q.coeffB ^ 2 * N * W := by ring

/-- Equivalence with the cycle-current cumulant formula (paper eq. (62), `eq:cycle-skew`). -/
theorem RingRates.skewness_eq_cycleCumulant_ratio (Q : RingRates) (hc₂ : 0 < Q.cycleCumulant2) :
    Q.skewness = Real.sqrt Q.affinity *
      (3 * Q.cycleCumulant2 ^ 2 - Q.cycleCumulant1 * Q.cycleCumulant3) /
      (Real.sqrt Q.cycleCumulant1 * (Q.cycleCumulant2 * Real.sqrt Q.cycleCumulant2)) := by
  have hA : 0 < Q.affinity := Q.affinity_pos
  have hj₂ : 0 < Q.cumulant2 := by
    rw [Q.cumulant2_eq_cycle]
    exact mul_pos (sq_pos_of_pos hA) hc₂
  rw [Q.skewness_eq_cumulant_ratio hj₂, Q.cumulant1_eq_cycle, Q.cumulant2_eq_cycle,
    Q.cumulant3_eq_cycle]
  rw [Real.sqrt_mul hA.le, Real.sqrt_mul (sq_nonneg Q.affinity), Real.sqrt_sq hA.le]
  have hc1 : 0 < Q.cycleCumulant1 := Q.cycleCumulant1_pos
  have hden2 : Real.sqrt Q.cycleCumulant1 * (Q.cycleCumulant2 * Real.sqrt Q.cycleCumulant2) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr hc1) (mul_pos hc₂ (Real.sqrt_pos.mpr hc₂))).ne'
  have hden1 : Real.sqrt Q.affinity * Real.sqrt Q.cycleCumulant1 *
      (Q.affinity ^ 2 * Q.cycleCumulant2 * (Q.affinity * Real.sqrt Q.cycleCumulant2)) ≠ 0 := by
    have hpos : 0 < Real.sqrt Q.affinity * Real.sqrt Q.cycleCumulant1 *
        (Q.affinity ^ 2 * Q.cycleCumulant2 * (Q.affinity * Real.sqrt Q.cycleCumulant2)) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hc1))
        (mul_pos (mul_pos (sq_pos_of_pos hA) hc₂) (mul_pos hA (Real.sqrt_pos.mpr hc₂)))
    exact hpos.ne'
  rw [div_eq_div_iff hden1 hden2]
  have hAsq : Real.sqrt Q.affinity * Real.sqrt Q.affinity = Q.affinity :=
    Real.mul_self_sqrt hA.le
  calc (3 * (Q.affinity ^ 2 * Q.cycleCumulant2) ^ 2 -
          Q.affinity * Q.cycleCumulant1 * (Q.affinity ^ 3 * Q.cycleCumulant3)) *
        (Real.sqrt Q.cycleCumulant1 * (Q.cycleCumulant2 * Real.sqrt Q.cycleCumulant2))
      = Q.affinity * Q.affinity ^ 3 *
          (3 * Q.cycleCumulant2 ^ 2 - Q.cycleCumulant1 * Q.cycleCumulant3) *
          (Real.sqrt Q.cycleCumulant1 * (Q.cycleCumulant2 * Real.sqrt Q.cycleCumulant2)) := by ring
    _ = (Real.sqrt Q.affinity * Real.sqrt Q.affinity) * Q.affinity ^ 3 *
          (3 * Q.cycleCumulant2 ^ 2 - Q.cycleCumulant1 * Q.cycleCumulant3) *
          (Real.sqrt Q.cycleCumulant1 * (Q.cycleCumulant2 * Real.sqrt Q.cycleCumulant2)) := by
        rw [hAsq]
    _ = Real.sqrt Q.affinity * (3 * Q.cycleCumulant2 ^ 2 - Q.cycleCumulant1 * Q.cycleCumulant3) *
          (Real.sqrt Q.affinity * Real.sqrt Q.cycleCumulant1 *
            (Q.affinity ^ 2 * Q.cycleCumulant2 * (Q.affinity * Real.sqrt Q.cycleCumulant2))) := by
        ring

/-- Uniform positive rescaling of all six rates (time-unit change). -/
def RingRates.scale (Q : RingRates) (s : ℝ) (hs : 0 < s) : RingRates where
  u₀ := s * Q.u₀
  u₁ := s * Q.u₁
  u₂ := s * Q.u₂
  w₀ := s * Q.w₀
  w₁ := s * Q.w₁
  w₂ := s * Q.w₂
  hu₀ := mul_pos hs Q.hu₀
  hu₁ := mul_pos hs Q.hu₁
  hu₂ := mul_pos hs Q.hu₂
  hw₀ := mul_pos hs Q.hw₀
  hw₁ := mul_pos hs Q.hw₁
  hw₂ := mul_pos hs Q.hw₂
  hU_gt_V := by
    have hs3 : 0 < s ^ 3 := pow_pos hs 3
    have h1 : (s * Q.w₀) * (s * Q.w₁) * (s * Q.w₂) = s ^ 3 * (Q.w₀ * Q.w₁ * Q.w₂) := by ring
    have h2 : (s * Q.u₀) * (s * Q.u₁) * (s * Q.u₂) = s ^ 3 * (Q.u₀ * Q.u₁ * Q.u₂) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left Q.hU_gt_V hs3

/-- Scale invariance of affinity and skewness under a common rate rescaling (paper Section 3). -/
theorem RingRates.scale_affinity (Q : RingRates) (s : ℝ) (hs : 0 < s) :
    (Q.scale s hs).affinity = Q.affinity := by
  unfold RingRates.affinity RingRates.U RingRates.V RingRates.scale
  congr 1
  have hs3 : s ^ 3 ≠ 0 := (pow_pos hs 3).ne'
  rw [show s * Q.u₀ * (s * Q.u₁) * (s * Q.u₂) = (Q.u₀ * Q.u₁ * Q.u₂) * s ^ 3 by ring,
      show s * Q.w₀ * (s * Q.w₁) * (s * Q.w₂) = (Q.w₀ * Q.w₁ * Q.w₂) * s ^ 3 by ring,
      mul_div_mul_right _ _ hs3]

theorem RingRates.skewness_scale_invariant (Q : RingRates) (s : ℝ) (hs : 0 < s) :
    (Q.scale s hs).skewness = Q.skewness := by
  unfold RingRates.skewness
  rw [Q.scale_affinity s hs]
  have hC : (Q.scale s hs).paramC = Q.paramC := by
    unfold paramC C D U V scale
    have hs3 : s ^ 3 ≠ 0 := (pow_pos hs 3).ne'
    rw [show s * Q.u₀ * (s * Q.u₁) * (s * Q.u₂) + s * Q.w₀ * (s * Q.w₁) * (s * Q.w₂) =
          (Q.u₀ * Q.u₁ * Q.u₂ + Q.w₀ * Q.w₁ * Q.w₂) * s ^ 3 by ring,
        show s * Q.u₀ * (s * Q.u₁) * (s * Q.u₂) - s * Q.w₀ * (s * Q.w₁) * (s * Q.w₂) =
          (Q.u₀ * Q.u₁ * Q.u₂ - Q.w₀ * Q.w₁ * Q.w₂) * s ^ 3 by ring,
        mul_div_mul_right _ _ hs3]
  have hb_eq : (Q.scale s hs).coeffB = s ^ 2 * Q.coeffB := by
    unfold coeffB scale; ring
  have ha_eq : (Q.scale s hs).coeffA = s * Q.coeffA := by
    unfold coeffA scale; ring
  have hD_eq : (Q.scale s hs).D = s ^ 3 * Q.D := by
    unfold D U V scale; ring
  have hsb : Real.sqrt (Q.scale s hs).coeffB = s * Real.sqrt Q.coeffB := by
    rw [hb_eq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hα : (Q.scale s hs).paramAlpha = Q.paramAlpha := by
    unfold paramAlpha
    rw [ha_eq, hsb, mul_div_mul_left _ _ hs.ne']
  have hδ : (Q.scale s hs).paramDelta = Q.paramDelta := by
    unfold paramDelta
    rw [hD_eq, hsb, hb_eq]
    rw [show s ^ 2 * Q.coeffB * (s * Real.sqrt Q.coeffB) =
          s ^ 3 * (Q.coeffB * Real.sqrt Q.coeffB) by ring,
        mul_div_mul_left _ _ (pow_pos hs 3).ne']
  rw [hC, hα, hδ]

/-- One-stage biased-walk skewness expression `s(h)` (paper eq. (6)). -/
def branchS (h : ℝ) : ℝ :=
  2 * Real.sqrt h * (1 + 4 * Real.exp h + Real.exp (2 * h)) /
    Real.sqrt ((Real.exp h - 1) * (1 + Real.exp h) ^ 3)

/-- Target three-stage lower envelope `min {s(A), s(A/2), s(A/3)}` (paper Theorem 1). -/
def envelope (A : ℝ) : ℝ :=
  min (branchS A) (min (branchS (A / 2)) (branchS (A / 3)))

lemma branchS_pos {h : ℝ} (hh : 0 < h) : 0 < branchS h := by
  unfold branchS
  have he_gt : 1 < Real.exp h := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hh
  have h2e_pos : 0 < Real.exp (2 * h) := Real.exp_pos (2 * h)
  have hnum : 0 < 2 * Real.sqrt h * (1 + 4 * Real.exp h + Real.exp (2 * h)) :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hh)) (by linarith)
  have hrad : 0 < (Real.exp h - 1) * (1 + Real.exp h) ^ 3 :=
    mul_pos (by linarith) (pow_pos (by linarith) 3)
  exact div_pos hnum (Real.sqrt_pos.mpr hrad)

/-- Equivalent `coth` representation of `s(h)` (used at the `δ = 0` endpoint and for `n`-stage
branches). -/
lemma branchS_eq_coth {h : ℝ} (hh : 0 < h) :
    let ch := (Real.exp h + 1) / (Real.exp h - 1)
    branchS h = Real.sqrt h * (3 * ch ^ 2 - 1) / (ch * Real.sqrt ch) := by
  intro ch
  set e := Real.exp h
  have he_gt : 1 < e := by
    change 1 < Real.exp h; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hh
  have he_sub : 0 < e - 1 := by linarith
  have he_add : 0 < e + 1 := by linarith
  have hch_gt : 1 < ch := by
    dsimp only [ch]; rw [lt_div_iff₀ he_sub]; linarith
  have hch_pos : 0 < ch := by linarith
  have hnum_ch : 0 < 3 * ch ^ 2 - 1 := by nlinarith
  have hrhs_pos : 0 < Real.sqrt h * (3 * ch ^ 2 - 1) / (ch * Real.sqrt ch) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr hh) hnum_ch)
      (mul_pos hch_pos (Real.sqrt_pos.mpr hch_pos))
  apply eq_of_sq_eq_sq_of_nonneg (branchS_pos hh).le hrhs_pos.le
  have he2 : Real.exp (2 * h) = e ^ 2 := by
    rw [show 2 * h = h + h by ring, Real.exp_add, sq]
  have hrad : 0 < (e - 1) * (1 + e) ^ 3 := mul_pos he_sub (pow_pos (by linarith) 3)
  have hlhs_sq : branchS h ^ 2 =
      4 * h * (1 + 4 * e + e ^ 2) ^ 2 / ((e - 1) * (1 + e) ^ 3) := by
    unfold branchS
    change (2 * Real.sqrt h * (1 + 4 * e + Real.exp (2 * h)) /
      Real.sqrt ((e - 1) * (1 + e) ^ 3)) ^ 2 = _
    rw [he2, div_pow, mul_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hrad.le]
    ring
  have hrhs_sq : (Real.sqrt h * (3 * ch ^ 2 - 1) / (ch * Real.sqrt ch)) ^ 2 =
      h * (3 * ch ^ 2 - 1) ^ 2 / ch ^ 3 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hch_pos.le]
    ring
  rw [hlhs_sq, hrhs_sq]
  have h3ch : 3 * ch ^ 2 - 1 = 2 * (1 + 4 * e + e ^ 2) / (e - 1) ^ 2 := by
    dsimp only [ch]
    rw [div_pow, eq_div_iff (pow_pos he_sub 2).ne']
    have hc : (e + 1) ^ 2 / (e - 1) ^ 2 * (e - 1) ^ 2 = (e + 1) ^ 2 :=
      div_mul_cancel₀ _ (pow_pos he_sub 2).ne'
    calc (3 * ((e + 1) ^ 2 / (e - 1) ^ 2) - 1) * (e - 1) ^ 2
        = 3 * ((e + 1) ^ 2 / (e - 1) ^ 2 * (e - 1) ^ 2) - (e - 1) ^ 2 := by ring
      _ = 3 * (e + 1) ^ 2 - (e - 1) ^ 2 := by rw [hc]
      _ = 2 * (1 + 4 * e + e ^ 2) := by ring
  rw [h3ch]
  dsimp only [ch]
  rw [div_pow, div_pow]
  have hch3_ne : (e + 1) ^ 3 / (e - 1) ^ 3 ≠ 0 :=
    (div_pos (pow_pos he_add 3) (pow_pos he_sub 3)).ne'
  rw [div_eq_div_iff hrad.ne' hch3_ne]
  have h1 : (2 * (1 + 4 * e + e ^ 2)) ^ 2 / ((e - 1) ^ 2) ^ 2 * (e - 1) ^ 4 =
      (2 * (1 + 4 * e + e ^ 2)) ^ 2 := by
    rw [show ((e - 1) ^ 2) ^ 2 = (e - 1) ^ 4 by ring,
      div_mul_cancel₀ _ (pow_pos he_sub 4).ne']
  have h2 : (e + 1) ^ 3 / (e - 1) ^ 3 * (e - 1) ^ 3 = (e + 1) ^ 3 :=
    div_mul_cancel₀ _ (pow_pos he_sub 3).ne'
  apply mul_right_cancel₀ (pow_pos he_sub 4).ne'
  calc 4 * h * (1 + 4 * e + e ^ 2) ^ 2 * ((e + 1) ^ 3 / (e - 1) ^ 3) * (e - 1) ^ 4
      = 4 * h * (1 + 4 * e + e ^ 2) ^ 2 * ((e + 1) ^ 3 / (e - 1) ^ 3 * (e - 1) ^ 3) * (e - 1) := by
        ring
    _ = 4 * h * (1 + 4 * e + e ^ 2) ^ 2 * (e + 1) ^ 3 * (e - 1) := by rw [h2]
    _ = h * (2 * (1 + 4 * e + e ^ 2)) ^ 2 * ((e - 1) * (1 + e) ^ 3) := by ring
    _ = h * ((2 * (1 + 4 * e + e ^ 2)) ^ 2 / ((e - 1) ^ 2) ^ 2 * (e - 1) ^ 4) *
          ((e - 1) * (1 + e) ^ 3) := by rw [h1]
    _ = h * ((2 * (1 + 4 * e + e ^ 2)) ^ 2 / ((e - 1) ^ 2) ^ 2) *
          ((e - 1) * (1 + e) ^ 3) * (e - 1) ^ 4 := by ring

end FirstPassageSkewness

end
end

end Papers.first_passage_skewness_three_states
