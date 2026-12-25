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

public import Papers.first_passage_skewness_three_states.SpectralRegion
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Two endpoint reductions and the universal three-state skewness lower bound

This module formalizes Section 5 and the lower-bound half of Theorem 1 of
*A sharp lower bound for entropy first-passage skewness in a three-state Markov ring*
(Samuil Petkov), eqs. (7), (50)–(60):

- Exact first derivative numerator identity `P(δ)` (paper eq. (50), `eq:first-derivative`).
- Purely algebraic **first endpoint reduction** `F_α(δ) ≥ min {F_α(0), H_k(x)}` on
  `0 ≤ δ ≤ d_k(x)` (paper eq. (51), `eq:first-endpoints`), with `F_α(0) = s(A) / √A`.
- Exact cancellation of `√x` along `δ = d_k(x)` producing the reduced curve
  `H_k(x) = N_k(x) / (V_k(x) √(V_k(x)))` (paper eqs. (52)–(54)), together with
  strict positivity `N_k(x) > 0`, `V_k(x) > 0` on `[0, 1/3]` and continuous extension
  at `x = 0`.
- Exact second derivative factorization `2 N_k' V_k - 3 N_k V_k' = -3(3x - 1) G_k(x) / (4k)`
  (paper eqs. (55)–(56)) and antitonicity of `G_k` on `[0, 1/3]` (paper eq. (57)).
- **Second endpoint reduction** `H_k(x) ≥ min {H_k(0), H_k(x₀)}` on `[0, x₀]`
  (paper eq. (58), `eq:second-endpoints`), proved via mean-value monotonicity on the
  rational square `N_k² / V_k³`.
- Exact endpoint identifications `H_k(0) = s(A/2) / √A` (eq. (59)) and
  `H_k(x₀) = s(A/3) / √A` (eq. (60)).
- **Main lower bound theorem** (`skewness_ge_envelope`):
  `min {s(A), s(A/2), s(A/3)} ≤ S(Q)` for every admissible `Q : RingRates`.
-/

namespace Papers.first_passage_skewness_three_states

@[expose] public section

noncomputable section

namespace FirstPassageSkewness

/-! ### First endpoint reduction (paper eqs. (50)–(51)) -/

/-- Numerator `P(δ)` of `F_α'(δ)` (paper eq. (50), `eq:first-derivative`). -/
def firstDerivNum (c α δ : ℝ) : ℝ :=
  3 * α * (c ^ 2 - 1) + 6 * c * (2 - α ^ 2) * δ - 6 * α * δ ^ 2

/-- Exact algebraic identity `2 N'(δ) V(δ) - 3 N(δ) V'(δ) = 2 P(δ)` underlying eq. (50). -/
lemma first_deriv_numerator_identity (c α δ : ℝ) :
    let N := 3 * c ^ 2 - 1 - 6 * c * α * δ + 6 * δ ^ 2
    let N' := -6 * c * α + 12 * δ
    let V := c - 2 * α * δ
    let V' := -2 * α
    2 * N' * V - 3 * N * V' = 2 * firstDerivNum c α δ := by
  intro N N' V V'
  dsimp only [N, N', V, V', firstDerivNum]
  ring

private lemma objectiveF_eq_phi_sqrt {c α t : ℝ} (hα : α ≠ 0) (hu : 0 < c - 2 * α * t) :
    let s := Real.sqrt (c - 2 * α * t)
    let A := 3 / (2 * α ^ 2)
    let B := 3 * c * (α ^ 2 - 1) / α ^ 2
    let C₀ := (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2)
    objectiveF c α t = (A * s ^ 4 + B * s ^ 2 + C₀) / s ^ 3 := by
  intro s A B C₀
  unfold objectiveF
  have hsq : s ^ 2 = c - 2 * α * t := Real.sq_sqrt hu.le
  have hden1 : (c - 2 * α * t) * s = s ^ 3 := by rw [← hsq]; ring
  rw [hden1]
  congr 1
  dsimp only [A, B, C₀]
  have h2a2 : 2 * α ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hα)
  apply mul_right_cancel₀ h2a2
  have hc1 : 3 / (2 * α ^ 2) * (2 * α ^ 2) = 3 := div_mul_cancel₀ _ h2a2
  have hc2 : 3 * c * (α ^ 2 - 1) / α ^ 2 * (2 * α ^ 2) = 6 * c * (α ^ 2 - 1) := by
    rw [show (2 * α ^ 2 : ℝ) = α ^ 2 * 2 by ring, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hα)]; ring
  have hc3 : (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2) * (2 * α ^ 2) = 3 * c ^ 2 - 2 * α ^ 2 :=
    div_mul_cancel₀ _ h2a2
  calc (3 * c ^ 2 - 1 - 6 * c * α * t + 6 * t ^ 2) * (2 * α ^ 2)
      = 3 * (c - 2 * α * t) ^ 2 + 6 * c * (α ^ 2 - 1) * (c - 2 * α * t) +
          (3 * c ^ 2 - 2 * α ^ 2) := by ring
    _ = 3 * (s ^ 2) ^ 2 + 6 * c * (α ^ 2 - 1) * s ^ 2 + (3 * c ^ 2 - 2 * α ^ 2) := by rw [hsq]
    _ = (3 / (2 * α ^ 2) * (2 * α ^ 2)) * s ^ 4 +
          (3 * c * (α ^ 2 - 1) / α ^ 2 * (2 * α ^ 2)) * s ^ 2 +
          ((3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2) * (2 * α ^ 2)) := by rw [hc1, hc2, hc3]; ring
    _ = (3 / (2 * α ^ 2) * s ^ 4 + 3 * c * (α ^ 2 - 1) / α ^ 2 * s ^ 2 +
          (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2)) * (2 * α ^ 2) := by ring

private lemma phi_sub_eq_left {c α s₁ s₂ : ℝ} (hα : α ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    let A := 3 / (2 * α ^ 2)
    let B := 3 * c * (α ^ 2 - 1) / α ^ 2
    let C₀ := (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2)
    let q := fun u : ℝ => A * u ^ 2 - B * u - 3 * C₀
    (A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 - (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3 =
      (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) *
        ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * q (s₁ ^ 2) +
          s₁ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) *
            (s₁ ^ 3 + 2 * s₁ ^ 2 * s₂ + 3 * s₁ * s₂ ^ 2 -
              2 * (α ^ 2 - 1) * c * s₁ - 4 * (α ^ 2 - 1) * c * s₂)) := by
  intro A B C₀ q
  have h12 : s₁ ^ 3 * s₂ ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hs₁) (pow_ne_zero 3 hs₂)
  have h2a2 : 2 * α ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hα)
  apply mul_right_cancel₀ (mul_ne_zero h12 h2a2)
  have hlhs :
      ((A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 - (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3) *
        (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2)) =
      (s₁ ^ 3 * (3 * s₂ ^ 4 + 6 * c * (α ^ 2 - 1) * s₂ ^ 2 + (3 * c ^ 2 - 2 * α ^ 2)) -
        s₂ ^ 3 * (3 * s₁ ^ 4 + 6 * c * (α ^ 2 - 1) * s₁ ^ 2 + (3 * c ^ 2 - 2 * α ^ 2))) := by
    have hA : A * (2 * α ^ 2) = 3 := div_mul_cancel₀ _ h2a2
    have hB : B * (2 * α ^ 2) = 6 * c * (α ^ 2 - 1) := by
      dsimp only [B]
      rw [show (2 * α ^ 2 : ℝ) = α ^ 2 * 2 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hα)]; ring
    have hC : C₀ * (2 * α ^ 2) = 3 * c ^ 2 - 2 * α ^ 2 := div_mul_cancel₀ _ h2a2
    have hdiv2 : (A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 * s₂ ^ 3 = A * s₂ ^ 4 + B * s₂ ^ 2 + C₀ :=
      div_mul_cancel₀ _ (pow_ne_zero 3 hs₂)
    have hdiv1 : (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3 * s₁ ^ 3 = A * s₁ ^ 4 + B * s₁ ^ 2 + C₀ :=
      div_mul_cancel₀ _ (pow_ne_zero 3 hs₁)
    calc ((A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 - (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3) *
            (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2))
        = s₁ ^ 3 * ((A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 * s₂ ^ 3) * (2 * α ^ 2) -
            s₂ ^ 3 * ((A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3 * s₁ ^ 3) * (2 * α ^ 2) := by ring
      _ = s₁ ^ 3 * (A * (2 * α ^ 2) * s₂ ^ 4 + B * (2 * α ^ 2) * s₂ ^ 2 + C₀ * (2 * α ^ 2)) -
            s₂ ^ 3 * (A * (2 * α ^ 2) * s₁ ^ 4 + B * (2 * α ^ 2) * s₁ ^ 2 + C₀ * (2 * α ^ 2)) := by
          rw [hdiv2, hdiv1]; ring
      _ = _ := by rw [hA, hB, hC]
  have hrhs :
      (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) *
        ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * q (s₁ ^ 2) +
          s₁ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) *
            (s₁ ^ 3 + 2 * s₁ ^ 2 * s₂ + 3 * s₁ * s₂ ^ 2 -
              2 * (α ^ 2 - 1) * c * s₁ - 4 * (α ^ 2 - 1) * c * s₂)) *
        (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2)) =
      (s₂ - s₁) *
        ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 *
            (3 * (s₁ ^ 2) ^ 2 - 6 * c * (α ^ 2 - 1) * s₁ ^ 2 - 3 * (3 * c ^ 2 - 2 * α ^ 2)) +
          s₁ ^ 2 * (s₂ - s₁) *
            (s₁ ^ 3 + 2 * s₁ ^ 2 * s₂ + 3 * s₁ * s₂ ^ 2 -
              2 * (α ^ 2 - 1) * c * s₁ - 4 * (α ^ 2 - 1) * c * s₂)) := by
    have hq : q (s₁ ^ 2) * (2 * α ^ 2) =
        3 * (s₁ ^ 2) ^ 2 - 6 * c * (α ^ 2 - 1) * s₁ ^ 2 - 3 * (3 * c ^ 2 - 2 * α ^ 2) := by
      dsimp only [q, A, B, C₀]
      have hA : 3 / (2 * α ^ 2) * (2 * α ^ 2) = 3 := div_mul_cancel₀ _ h2a2
      have hB : 3 * c * (α ^ 2 - 1) / α ^ 2 * (2 * α ^ 2) = 6 * c * (α ^ 2 - 1) := by
        rw [show (2 * α ^ 2 : ℝ) = α ^ 2 * 2 by ring, ← mul_assoc,
          div_mul_cancel₀ _ (pow_ne_zero 2 hα)]; ring
      have hC : (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2) * (2 * α ^ 2) = 3 * c ^ 2 - 2 * α ^ 2 :=
        div_mul_cancel₀ _ h2a2
      calc (3 / (2 * α ^ 2) * (s₁ ^ 2) ^ 2 - 3 * c * (α ^ 2 - 1) / α ^ 2 * s₁ ^ 2 -
              3 * ((3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2))) * (2 * α ^ 2)
          = (3 / (2 * α ^ 2) * (2 * α ^ 2)) * (s₁ ^ 2) ^ 2 -
              (3 * c * (α ^ 2 - 1) / α ^ 2 * (2 * α ^ 2)) * s₁ ^ 2 -
              3 * ((3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2) * (2 * α ^ 2)) := by ring
        _ = _ := by rw [hA, hB, hC]
    have hcancel1 : (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) * (s₁ ^ 3 * s₂ ^ 3) = s₂ - s₁ :=
      div_mul_cancel₀ _ h12
    have hcancel2 : s₁ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) * (2 * α ^ 2) = s₁ ^ 2 * (s₂ - s₁) :=
      div_mul_cancel₀ _ h2a2
    calc (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) *
            ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * q (s₁ ^ 2) +
              s₁ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) *
                (s₁ ^ 3 + 2 * s₁ ^ 2 * s₂ + 3 * s₁ * s₂ ^ 2 -
                  2 * (α ^ 2 - 1) * c * s₁ - 4 * (α ^ 2 - 1) * c * s₂)) *
            (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2))
        = ((s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) * (s₁ ^ 3 * s₂ ^ 3)) *
            ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * (q (s₁ ^ 2) * (2 * α ^ 2)) +
              (s₁ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) * (2 * α ^ 2)) *
                (s₁ ^ 3 + 2 * s₁ ^ 2 * s₂ + 3 * s₁ * s₂ ^ 2 -
                  2 * (α ^ 2 - 1) * c * s₁ - 4 * (α ^ 2 - 1) * c * s₂)) := by ring
      _ = _ := by rw [hcancel1, hq, hcancel2]
  rw [hlhs, hrhs]
  ring

private lemma phi_sub_eq_right {c α s₁ s₂ : ℝ} (hα : α ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    let A := 3 / (2 * α ^ 2)
    let B := 3 * c * (α ^ 2 - 1) / α ^ 2
    let C₀ := (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2)
    let q := fun u : ℝ => A * u ^ 2 - B * u - 3 * C₀
    (A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 - (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3 =
      (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) *
        ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * q (s₂ ^ 2) +
          s₂ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) *
            (4 * (α ^ 2 - 1) * c * s₁ + 2 * (α ^ 2 - 1) * c * s₂ -
              3 * s₁ ^ 2 * s₂ - 2 * s₁ * s₂ ^ 2 - s₂ ^ 3)) := by
  intro A B C₀ q
  have h12 : s₁ ^ 3 * s₂ ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hs₁) (pow_ne_zero 3 hs₂)
  have h2a2 : 2 * α ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hα)
  apply mul_right_cancel₀ (mul_ne_zero h12 h2a2)
  have hlhs :
      ((A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 - (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3) *
        (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2)) =
      (s₁ ^ 3 * (3 * s₂ ^ 4 + 6 * c * (α ^ 2 - 1) * s₂ ^ 2 + (3 * c ^ 2 - 2 * α ^ 2)) -
        s₂ ^ 3 * (3 * s₁ ^ 4 + 6 * c * (α ^ 2 - 1) * s₁ ^ 2 + (3 * c ^ 2 - 2 * α ^ 2))) := by
    have hA : A * (2 * α ^ 2) = 3 := div_mul_cancel₀ _ h2a2
    have hB : B * (2 * α ^ 2) = 6 * c * (α ^ 2 - 1) := by
      dsimp only [B]
      rw [show (2 * α ^ 2 : ℝ) = α ^ 2 * 2 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hα)]; ring
    have hC : C₀ * (2 * α ^ 2) = 3 * c ^ 2 - 2 * α ^ 2 := div_mul_cancel₀ _ h2a2
    have hdiv2 : (A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 * s₂ ^ 3 = A * s₂ ^ 4 + B * s₂ ^ 2 + C₀ :=
      div_mul_cancel₀ _ (pow_ne_zero 3 hs₂)
    have hdiv1 : (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3 * s₁ ^ 3 = A * s₁ ^ 4 + B * s₁ ^ 2 + C₀ :=
      div_mul_cancel₀ _ (pow_ne_zero 3 hs₁)
    calc ((A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 - (A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3) *
            (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2))
        = s₁ ^ 3 * ((A * s₂ ^ 4 + B * s₂ ^ 2 + C₀) / s₂ ^ 3 * s₂ ^ 3) * (2 * α ^ 2) -
            s₂ ^ 3 * ((A * s₁ ^ 4 + B * s₁ ^ 2 + C₀) / s₁ ^ 3 * s₁ ^ 3) * (2 * α ^ 2) := by ring
      _ = s₁ ^ 3 * (A * (2 * α ^ 2) * s₂ ^ 4 + B * (2 * α ^ 2) * s₂ ^ 2 + C₀ * (2 * α ^ 2)) -
            s₂ ^ 3 * (A * (2 * α ^ 2) * s₁ ^ 4 + B * (2 * α ^ 2) * s₁ ^ 2 + C₀ * (2 * α ^ 2)) := by
          rw [hdiv2, hdiv1]; ring
      _ = _ := by rw [hA, hB, hC]
  have hrhs :
      (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) *
        ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * q (s₂ ^ 2) +
          s₂ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) *
            (4 * (α ^ 2 - 1) * c * s₁ + 2 * (α ^ 2 - 1) * c * s₂ -
              3 * s₁ ^ 2 * s₂ - 2 * s₁ * s₂ ^ 2 - s₂ ^ 3)) *
        (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2)) =
      (s₂ - s₁) *
        ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 *
            (3 * (s₂ ^ 2) ^ 2 - 6 * c * (α ^ 2 - 1) * s₂ ^ 2 - 3 * (3 * c ^ 2 - 2 * α ^ 2)) +
          s₂ ^ 2 * (s₂ - s₁) *
            (4 * (α ^ 2 - 1) * c * s₁ + 2 * (α ^ 2 - 1) * c * s₂ -
              3 * s₁ ^ 2 * s₂ - 2 * s₁ * s₂ ^ 2 - s₂ ^ 3)) := by
    have hq : q (s₂ ^ 2) * (2 * α ^ 2) =
        3 * (s₂ ^ 2) ^ 2 - 6 * c * (α ^ 2 - 1) * s₂ ^ 2 - 3 * (3 * c ^ 2 - 2 * α ^ 2) := by
      dsimp only [q, A, B, C₀]
      have hA : 3 / (2 * α ^ 2) * (2 * α ^ 2) = 3 := div_mul_cancel₀ _ h2a2
      have hB : 3 * c * (α ^ 2 - 1) / α ^ 2 * (2 * α ^ 2) = 6 * c * (α ^ 2 - 1) := by
        rw [show (2 * α ^ 2 : ℝ) = α ^ 2 * 2 by ring, ← mul_assoc,
          div_mul_cancel₀ _ (pow_ne_zero 2 hα)]; ring
      have hC : (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2) * (2 * α ^ 2) = 3 * c ^ 2 - 2 * α ^ 2 :=
        div_mul_cancel₀ _ h2a2
      calc (3 / (2 * α ^ 2) * (s₂ ^ 2) ^ 2 - 3 * c * (α ^ 2 - 1) / α ^ 2 * s₂ ^ 2 -
              3 * ((3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2))) * (2 * α ^ 2)
          = (3 / (2 * α ^ 2) * (2 * α ^ 2)) * (s₂ ^ 2) ^ 2 -
              (3 * c * (α ^ 2 - 1) / α ^ 2 * (2 * α ^ 2)) * s₂ ^ 2 -
              3 * ((3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2) * (2 * α ^ 2)) := by ring
        _ = _ := by rw [hA, hB, hC]
    have hcancel1 : (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) * (s₁ ^ 3 * s₂ ^ 3) = s₂ - s₁ :=
      div_mul_cancel₀ _ h12
    have hcancel2 : s₂ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) * (2 * α ^ 2) = s₂ ^ 2 * (s₂ - s₁) :=
      div_mul_cancel₀ _ h2a2
    calc (s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) *
            ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * q (s₂ ^ 2) +
              s₂ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) *
                (4 * (α ^ 2 - 1) * c * s₁ + 2 * (α ^ 2 - 1) * c * s₂ -
                  3 * s₁ ^ 2 * s₂ - 2 * s₁ * s₂ ^ 2 - s₂ ^ 3)) *
            (s₁ ^ 3 * s₂ ^ 3 * (2 * α ^ 2))
        = ((s₂ - s₁) / (s₁ ^ 3 * s₂ ^ 3) * (s₁ ^ 3 * s₂ ^ 3)) *
            ((s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) / 3 * (q (s₂ ^ 2) * (2 * α ^ 2)) +
              (s₂ ^ 2 * (s₂ - s₁) / (2 * α ^ 2) * (2 * α ^ 2)) *
                (4 * (α ^ 2 - 1) * c * s₁ + 2 * (α ^ 2 - 1) * c * s₂ -
                  3 * s₁ ^ 2 * s₂ - 2 * s₁ * s₂ ^ 2 - s₂ ^ 3)) := by ring
      _ = _ := by rw [hcancel1, hq, hcancel2]
  rw [hlhs, hrhs]
  ring

/-- **First endpoint reduction** (paper eq. (51), `eq:first-endpoints`): for `c > 0`, `α > 0`
with `α² > 3`, and `0 ≤ δ ≤ d` with `c - 2 α d > 0`, the minimum of `F_α` on `[0, d]` occurs
at an endpoint. -/
theorem first_endpoint_reduction {c α δ d : ℝ} (hc : 0 < c) (hα : 0 < α) (hα3 : 3 < α ^ 2)
    (hδ0 : 0 ≤ δ) (hδd : δ ≤ d) (hden : 0 < c - 2 * α * d) :
    min (objectiveF c α 0) (objectiveF c α d) ≤ objectiveF c α δ := by
  have hu0 : 0 < c - 2 * α * 0 := by linarith
  have hu : 0 < c - 2 * α * δ := by nlinarith
  set s₀ := Real.sqrt (c - 2 * α * 0)
  set s := Real.sqrt (c - 2 * α * δ)
  set sd := Real.sqrt (c - 2 * α * d)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hu0
  have hs : 0 < s := Real.sqrt_pos.mpr hu
  have hsd : 0 < sd := Real.sqrt_pos.mpr hden
  have hsd_le_s : sd ≤ s := Real.sqrt_le_sqrt (by nlinarith)
  have hs_le_s₀ : s ≤ s₀ := Real.sqrt_le_sqrt (by nlinarith)
  have hs₀_sq : s₀ ^ 2 = c := by
    have h : s₀ ^ 2 = c - 2 * α * 0 := Real.sq_sqrt hu0.le
    linarith
  have hs_sq_le : s ^ 2 ≤ c := by
    have h : s ^ 2 = c - 2 * α * δ := Real.sq_sqrt hu.le
    nlinarith
  have hsd_sq_le : sd ^ 2 ≤ c := by
    have h : sd ^ 2 = c - 2 * α * d := Real.sq_sqrt hden.le
    nlinarith
  set A := 3 / (2 * α ^ 2)
  set B := 3 * c * (α ^ 2 - 1) / α ^ 2
  set C₀ := (3 * c ^ 2 - 2 * α ^ 2) / (2 * α ^ 2)
  set q := fun u : ℝ => A * u ^ 2 - B * u - 3 * C₀
  have hf0 : objectiveF c α 0 = (A * s₀ ^ 4 + B * s₀ ^ 2 + C₀) / s₀ ^ 3 :=
    objectiveF_eq_phi_sqrt hα.ne' hu0
  have hfδ : objectiveF c α δ = (A * s ^ 4 + B * s ^ 2 + C₀) / s ^ 3 :=
    objectiveF_eq_phi_sqrt hα.ne' hu
  have hfd : objectiveF c α d = (A * sd ^ 4 + B * sd ^ 2 + C₀) / sd ^ 3 :=
    objectiveF_eq_phi_sqrt hα.ne' hden
  rcases le_total (q (s ^ 2)) 0 with hq_le | hq_ge
  · refine (min_le_left _ _).trans ?_
    rw [hf0, hfδ]
    have hid := phi_sub_eq_left (c := c) hα.ne' hs.ne' hs₀.ne'
    have hpoly_nonpos :
        s ^ 3 + 2 * s ^ 2 * s₀ + 3 * s * s₀ ^ 2 -
          2 * (α ^ 2 - 1) * c * s - 4 * (α ^ 2 - 1) * c * s₀ ≤ 0 := by
      have h1 : s ^ 3 ≤ c * s := by
        calc s ^ 3 = s ^ 2 * s := by ring
          _ ≤ c * s := mul_le_mul_of_nonneg_right hs_sq_le hs.le
      have h2 : s ^ 2 * s₀ ≤ c * s₀ := mul_le_mul_of_nonneg_right hs_sq_le hs₀.le
      have h3 : s * s₀ ^ 2 = c * s := by rw [hs₀_sq]; ring
      have h4 : 4 * c * s ≤ 2 * (α ^ 2 - 1) * c * s := by
        have h := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ 2 * (α ^ 2 - 1)) (mul_pos hc hs).le
        linarith [show 4 * (c * s) = 4 * c * s by ring,
          show 2 * (α ^ 2 - 1) * (c * s) = 2 * (α ^ 2 - 1) * c * s by ring]
      have h5 : 8 * c * s₀ ≤ 4 * (α ^ 2 - 1) * c * s₀ := by
        have h := mul_le_mul_of_nonneg_right (by linarith : 8 ≤ 4 * (α ^ 2 - 1)) (mul_pos hc hs₀).le
        linarith [show 8 * (c * s₀) = 8 * c * s₀ by ring,
          show 4 * (α ^ 2 - 1) * (c * s₀) = 4 * (α ^ 2 - 1) * c * s₀ by ring]
      have hcs₀ : 0 < c * s₀ := mul_pos hc hs₀
      linarith [
        show 2 * s ^ 2 * s₀ = 2 * (s ^ 2 * s₀) by ring,
        show 3 * s * s₀ ^ 2 = 3 * (s * s₀ ^ 2) by ring,
        show 4 * c * s = 4 * (c * s) by ring,
        show 8 * c * s₀ = 8 * (c * s₀) by ring]
    have hsum_nonneg : 0 ≤ s ^ 2 + s * s₀ + s₀ ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg s) (mul_nonneg hs.le hs₀.le)) (sq_nonneg s₀)
    have ht1 : (s ^ 2 + s * s₀ + s₀ ^ 2) / 3 * q (s ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hsum_nonneg (by linarith)) hq_le
    have ht2 : s ^ 2 * (s₀ - s) / (2 * α ^ 2) *
        (s ^ 3 + 2 * s ^ 2 * s₀ + 3 * s * s₀ ^ 2 -
          2 * (α ^ 2 - 1) * c * s - 4 * (α ^ 2 - 1) * c * s₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) (mul_nonneg two_pos.le (sq_nonneg α)))
        hpoly_nonpos
    have hfac : 0 ≤ (s₀ - s) / (s ^ 3 * s₀ ^ 3) :=
      div_nonneg (by linarith) (mul_pos (pow_pos hs 3) (pow_pos hs₀ 3)).le
    have hdiff_le : (A * s₀ ^ 4 + B * s₀ ^ 2 + C₀) / s₀ ^ 3 -
        (A * s ^ 4 + B * s ^ 2 + C₀) / s ^ 3 ≤ 0 := by
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos hfac (by linarith)
    linarith
  · refine (min_le_right _ _).trans ?_
    rw [hfd, hfδ]
    have hid := phi_sub_eq_right (c := c) hα.ne' hsd.ne' hs.ne'
    have hpoly_nonneg :
        0 ≤ 4 * (α ^ 2 - 1) * c * sd + 2 * (α ^ 2 - 1) * c * s -
          3 * sd ^ 2 * s - 2 * sd * s ^ 2 - s ^ 3 := by
      have h1 : sd * s ≤ c := by
        have hmul : sd * s ≤ s * s := mul_le_mul_of_nonneg_right hsd_le_s hs.le
        linarith [sq s]
      have h2 : sd ^ 2 * s ≤ c * sd := by
        have h := mul_le_mul_of_nonneg_left h1 hsd.le
        linarith [show sd * (sd * s) = sd ^ 2 * s by ring, mul_comm sd c]
      have h3 : sd * s ^ 2 ≤ c * sd := by
        have h := mul_le_mul_of_nonneg_left hs_sq_le hsd.le
        linarith [mul_comm sd c]
      have h4 : s ^ 3 ≤ c * s := by
        calc s ^ 3 = s ^ 2 * s := by ring
          _ ≤ c * s := mul_le_mul_of_nonneg_right hs_sq_le hs.le
      have h5 : 8 * c * sd ≤ 4 * (α ^ 2 - 1) * c * sd := by
        have h := mul_le_mul_of_nonneg_right (by linarith : 8 ≤ 4 * (α ^ 2 - 1)) (mul_pos hc hsd).le
        linarith [show 8 * (c * sd) = 8 * c * sd by ring,
          show 4 * (α ^ 2 - 1) * (c * sd) = 4 * (α ^ 2 - 1) * c * sd by ring]
      have h6 : 4 * c * s ≤ 2 * (α ^ 2 - 1) * c * s := by
        have h := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ 2 * (α ^ 2 - 1)) (mul_pos hc hs).le
        linarith [show 4 * (c * s) = 4 * c * s by ring,
          show 2 * (α ^ 2 - 1) * (c * s) = 2 * (α ^ 2 - 1) * c * s by ring]
      have hcsd : 0 < c * sd := mul_pos hc hsd
      have hcs : 0 < c * s := mul_pos hc hs
      linarith [
        show 3 * sd ^ 2 * s = 3 * (sd ^ 2 * s) by ring,
        show 2 * sd * s ^ 2 = 2 * (sd * s ^ 2) by ring,
        show 8 * c * sd = 8 * (c * sd) by ring,
        show 4 * c * s = 4 * (c * s) by ring]
    have hsum_nonneg : 0 ≤ sd ^ 2 + sd * s + s ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg sd) (mul_nonneg hsd.le hs.le)) (sq_nonneg s)
    have ht1 : 0 ≤ (sd ^ 2 + sd * s + s ^ 2) / 3 * q (s ^ 2) :=
      mul_nonneg (div_nonneg hsum_nonneg (by linarith)) hq_ge
    have ht2 : 0 ≤ s ^ 2 * (s - sd) / (2 * α ^ 2) *
        (4 * (α ^ 2 - 1) * c * sd + 2 * (α ^ 2 - 1) * c * s -
          3 * sd ^ 2 * s - 2 * sd * s ^ 2 - s ^ 3) :=
      mul_nonneg
        (div_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) (mul_nonneg two_pos.le (sq_nonneg α)))
        hpoly_nonneg
    have hfac : 0 ≤ (s - sd) / (sd ^ 3 * s ^ 3) :=
      div_nonneg (by linarith) (mul_pos (pow_pos hsd 3) (pow_pos hs 3)).le
    have hdiff_ge : 0 ≤ (A * s ^ 4 + B * s ^ 2 + C₀) / s ^ 3 -
        (A * sd ^ 4 + B * sd ^ 2 + C₀) / sd ^ 3 := by
      rw [hid]
      exact mul_nonneg hfac (by linarith)
    linarith

/-- Evaluation at the first endpoint `δ = 0`: `F_α(0) = s(A) / √A`. -/
lemma objectiveF_zero_eq_branchS_div_sqrt (Q : RingRates) :
    objectiveF Q.paramC Q.paramAlpha 0 = branchS Q.affinity / Real.sqrt Q.affinity := by
  unfold objectiveF
  have hA_pos : 0 < Q.affinity := Q.affinity_pos
  have hsA : Real.sqrt Q.affinity ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
  rw [Q.paramC_eq_exp_ratio, branchS_eq_coth hA_pos]
  set ch := (Real.exp Q.affinity + 1) / (Real.exp Q.affinity - 1)
  rw [show 3 * ch ^ 2 - 1 - 6 * ch * Q.paramAlpha * 0 + 6 * 0 ^ 2 = 3 * ch ^ 2 - 1 by ring,
      show ch - 2 * Q.paramAlpha * 0 = ch by ring,
      div_div, mul_comm (ch * Real.sqrt ch),
      mul_div_mul_left _ _ hsA]

/-! ### Reduced endpoint curve `H_k(x)` and second endpoint reduction (paper eqs. (52)–(58)) -/

/-- Numerator polynomial `N_k(x)` of `H_k(x)` (paper eq. (53), `eq:N`). -/
def polyN (k x : ℝ) : ℝ :=
  (6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 - 6 * k ^ 2 * x - k ^ 2 + 3) /
    (4 * k ^ 2)

/-- Derivative `N_k'(x)`. -/
def polyNDeriv (k x : ℝ) : ℝ :=
  (18 * k ^ 4 * x ^ 2 - 6 * k ^ 4 * x + 18 * k ^ 2 * x - 6 * k ^ 2) / (4 * k ^ 2)

/-- Denominator polynomial `V_k(x)` of `H_k(x)` (paper eq. (54), `eq:V`). -/
def polyV (k x : ℝ) : ℝ := (3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1) / (2 * k)

/-- Derivative `V_k'(x)`. -/
def polyVDeriv (k x : ℝ) : ℝ := (6 * k ^ 2 * x - 2 * k ^ 2) / (2 * k)

/-- Derivative sign factor `G_k(x) = k²(k² + 3)x² - 4k²x + 1 - k²` (paper eq. (56)). -/
def polyG (k x : ℝ) : ℝ := k ^ 2 * (k ^ 2 + 3) * x ^ 2 - 4 * k ^ 2 * x + 1 - k ^ 2

/-- Reduced upper-boundary skewness curve `H_k(x) = N_k(x) / (V_k(x) √(V_k(x)))`
(paper eq. (52), `eq:H`), continuously extended to `x = 0`. -/
def curveH (k x : ℝ) : ℝ := polyN k x / (polyV k x * Real.sqrt (polyV k x))

/-- Rational square `H_k(x)² = N_k(x)² / V_k(x)³`. -/
def curveHSq (k x : ℝ) : ℝ := polyN k x ^ 2 / polyV k x ^ 3

lemma polyN_pos {k x : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3) :
    0 < polyN k x := by
  unfold polyN
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk0
  have hk2_lt : k ^ 2 < 1 := by nlinarith
  have h1 : 0 < 1 - k ^ 2 := by linarith
  have h2 : 0 < 1 - 3 * k ^ 2 * x := by nlinarith
  have h3 : 0 ≤ 3 * k ^ 2 * x ^ 2 * (3 - k ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (sq_nonneg x)) (by linarith)
  have h4 : 0 ≤ 6 * k ^ 4 * x ^ 3 :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hk0.le 4)) (pow_nonneg hx0 3)
  have hid : 6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 -
      6 * k ^ 2 * x - k ^ 2 + 3 =
      (1 - k ^ 2) + 2 * (1 - 3 * k ^ 2 * x) + 3 * k ^ 2 * x ^ 2 * (3 - k ^ 2) +
      6 * k ^ 4 * x ^ 3 := by ring
  exact div_pos (by linarith) (mul_pos (by linarith) hk2_pos)

lemma polyV_pos {k x : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : 0 < polyV k x := by
  unfold polyV
  have hk2_lt : k ^ 2 < 1 := by nlinarith
  have hid : 3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1 =
      (1 - k ^ 2) + k ^ 2 * (1 - x) ^ 2 + 2 * k ^ 2 * x ^ 2 := by ring
  have h1 : 0 < 1 - k ^ 2 := by linarith
  have h2 : 0 ≤ k ^ 2 * (1 - x) ^ 2 := mul_nonneg (sq_nonneg k) (sq_nonneg (1 - x))
  have h3 : 0 ≤ 2 * k ^ 2 * x ^ 2 := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg k)) (sq_nonneg x)
  exact div_pos (by linarith) (mul_pos two_pos hk0)

lemma curveH_pos {k x : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3) :
    0 < curveH k x := by
  unfold curveH
  have hV := polyV_pos (x := x) hk0 hk1
  exact div_pos (polyN_pos hk0 hk1 hx0 hx3) (mul_pos hV (Real.sqrt_pos.mpr hV))

lemma curveH_sq_eq {k x : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    curveH k x ^ 2 = curveHSq k x := by
  unfold curveH curveHSq
  have hV := polyV_pos (x := x) hk0 hk1
  rw [div_pow, mul_pow, Real.sq_sqrt hV.le]
  congr 1

/-- Exact cancellation of `√x`: `F_{α(x)}(d_k(x)) = H_k(x)` for `x > 0` (paper eq. (52)). -/
theorem objectiveF_at_deltaBound_eq_curveH {k x : ℝ} (hk0 : 0 < k) (hx : 0 < x) :
    objectiveF ((1 + k ^ 2) / (2 * k)) (alphaOfX x) (deltaBound k x) = curveH k x := by
  unfold objectiveF curveH
  have hαδ := alphaOfX_mul_deltaBound_eq (k := k) hx
  have hδ2 : deltaBound k x ^ 2 = k ^ 2 * x * (1 - x) ^ 2 / 4 := by
    unfold deltaBound
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hx.le]
    ring
  have hV_eq : (1 + k ^ 2) / (2 * k) - 2 * alphaOfX x * deltaBound k x = polyV k x := by
    rw [mul_assoc 2, hαδ]
    unfold polyV
    rw [eq_div_iff (by linarith : 2 * k ≠ 0), sub_mul,
      div_mul_cancel₀ _ (by linarith : 2 * k ≠ 0)]
    ring
  have hN_eq : 3 * ((1 + k ^ 2) / (2 * k)) ^ 2 - 1 -
      6 * ((1 + k ^ 2) / (2 * k)) * alphaOfX x * deltaBound k x + 6 * deltaBound k x ^ 2 =
      polyN k x := by
    rw [mul_assoc (6 * ((1 + k ^ 2) / (2 * k))), hαδ, hδ2]
    unfold polyN
    have h4k2 : 4 * k ^ 2 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 2 hk0.ne')
    have h2k : 2 * k ≠ 0 := by linarith
    rw [div_pow, eq_div_iff h4k2]
    have hc1 : (1 + k ^ 2) ^ 2 / (2 * k) ^ 2 * (4 * k ^ 2) = (1 + k ^ 2) ^ 2 := by
      rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, div_mul_cancel₀ _ h4k2]
    have hc2 : (1 + k ^ 2) / (2 * k) * (4 * k ^ 2) = (1 + k ^ 2) * (2 * k) := by
      rw [show 4 * k ^ 2 = (2 * k) * (2 * k) by ring, ← mul_assoc, div_mul_cancel₀ _ h2k]
    calc (3 * ((1 + k ^ 2) ^ 2 / (2 * k) ^ 2) - 1 -
            6 * ((1 + k ^ 2) / (2 * k)) * (k * (1 + 2 * x - 3 * x ^ 2) / 4) +
            6 * (k ^ 2 * x * (1 - x) ^ 2 / 4)) * (4 * k ^ 2)
        = 3 * ((1 + k ^ 2) ^ 2 / (2 * k) ^ 2 * (4 * k ^ 2)) - 4 * k ^ 2 -
            6 * ((1 + k ^ 2) / (2 * k) * (4 * k ^ 2)) * (k * (1 + 2 * x - 3 * x ^ 2) / 4) +
            6 * k ^ 4 * x * (1 - x) ^ 2 := by ring
      _ = 3 * (1 + k ^ 2) ^ 2 - 4 * k ^ 2 -
            6 * ((1 + k ^ 2) * (2 * k)) * (k * (1 + 2 * x - 3 * x ^ 2) / 4) +
            6 * k ^ 4 * x * (1 - x) ^ 2 := by rw [hc1, hc2]
      _ = 6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 -
            6 * k ^ 2 * x - k ^ 2 + 3 := by ring
  rw [hN_eq, hV_eq]

/-- Exact second derivative factorization `2 N_k' V_k - 3 N_k V_k' = -3(3x - 1) G_k(x) / (4k)`
(paper eq. (55), `eq:second-derivative`). -/
lemma second_deriv_factorization {k x : ℝ} (hk : k ≠ 0) :
    2 * polyNDeriv k x * polyV k x - 3 * polyN k x * polyVDeriv k x =
      -(3 * (3 * x - 1)) / (4 * k) * polyG k x := by
  unfold polyN polyNDeriv polyV polyVDeriv polyG
  have h8k3 : 8 * k ^ 3 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 3 hk)
  have h4k : 4 * k ≠ 0 := mul_ne_zero (by linarith) hk
  apply mul_right_cancel₀ h8k3
  have hc1 : (18 * k ^ 4 * x ^ 2 - 6 * k ^ 4 * x + 18 * k ^ 2 * x - 6 * k ^ 2) / (4 * k ^ 2) *
      ((3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1) / (2 * k)) * (8 * k ^ 3) =
      (18 * k ^ 4 * x ^ 2 - 6 * k ^ 4 * x + 18 * k ^ 2 * x - 6 * k ^ 2) *
      (3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1) := by
    rw [div_mul_div_comm, show 4 * k ^ 2 * (2 * k) = 8 * k ^ 3 by ring, div_mul_cancel₀ _ h8k3]
  have hc2 :
      (6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 - 6 * k ^ 2 * x - k ^ 2 + 3) /
      (4 * k ^ 2) * ((6 * k ^ 2 * x - 2 * k ^ 2) / (2 * k)) * (8 * k ^ 3) =
      (6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 - 6 * k ^ 2 * x - k ^ 2 + 3) *
      (6 * k ^ 2 * x - 2 * k ^ 2) := by
    rw [div_mul_div_comm, show 4 * k ^ 2 * (2 * k) = 8 * k ^ 3 by ring, div_mul_cancel₀ _ h8k3]
  have hc3 : -(3 * (3 * x - 1)) / (4 * k) * (8 * k ^ 3) = -(3 * (3 * x - 1)) * (2 * k ^ 2) := by
    rw [show 8 * k ^ 3 = (4 * k) * (2 * k ^ 2) by ring, ← mul_assoc, div_mul_cancel₀ _ h4k]
  calc (2 * ((18 * k ^ 4 * x ^ 2 - 6 * k ^ 4 * x + 18 * k ^ 2 * x - 6 * k ^ 2) / (4 * k ^ 2)) *
          ((3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1) / (2 * k)) -
        3 * ((6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 -
          6 * k ^ 2 * x - k ^ 2 + 3) /
          (4 * k ^ 2)) * ((6 * k ^ 2 * x - 2 * k ^ 2) / (2 * k))) * (8 * k ^ 3)
      = 2 * ((18 * k ^ 4 * x ^ 2 - 6 * k ^ 4 * x + 18 * k ^ 2 * x - 6 * k ^ 2) / (4 * k ^ 2) *
          ((3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1) / (2 * k)) * (8 * k ^ 3)) -
        3 * ((6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 -
          6 * k ^ 2 * x - k ^ 2 + 3) /
          (4 * k ^ 2) * ((6 * k ^ 2 * x - 2 * k ^ 2) / (2 * k)) * (8 * k ^ 3)) := by ring
    _ = 2 * ((18 * k ^ 4 * x ^ 2 - 6 * k ^ 4 * x + 18 * k ^ 2 * x - 6 * k ^ 2) *
          (3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1)) -
        3 * ((6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 -
          6 * k ^ 2 * x - k ^ 2 + 3) *
          (6 * k ^ 2 * x - 2 * k ^ 2)) := by rw [hc1, hc2]
    _ = (-(3 * (3 * x - 1)) * (2 * k ^ 2)) *
        (k ^ 2 * (k ^ 2 + 3) * x ^ 2 - 4 * k ^ 2 * x + 1 - k ^ 2) := by
        ring
    _ = (-(3 * (3 * x - 1)) / (4 * k) * (8 * k ^ 3)) *
          (k ^ 2 * (k ^ 2 + 3) * x ^ 2 - 4 * k ^ 2 * x + 1 - k ^ 2) := by rw [← hc3]
    _ = -(3 * (3 * x - 1)) / (4 * k) * (k ^ 2 * (k ^ 2 + 3) * x ^ 2 - 4 * k ^ 2 * x + 1 - k ^ 2) *
          (8 * k ^ 3) := by ring

/-- Purely algebraic antitonicity of `G_k` on `[0, 1/3]` for `0 < k < 1`. -/
lemma polyG_antitone {k s t : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht3 : t ≤ 1 / 3) :
    polyG k t ≤ polyG k s := by
  have _ := hs0
  unfold polyG
  have hid :
      (k ^ 2 * (k ^ 2 + 3) * s ^ 2 - 4 * k ^ 2 * s + 1 - k ^ 2) -
      (k ^ 2 * (k ^ 2 + 3) * t ^ 2 - 4 * k ^ 2 * t + 1 - k ^ 2) =
      k ^ 2 * (t - s) * (4 - (k ^ 2 + 3) * (s + t)) := by ring
  have hk2_lt : k ^ 2 < 1 := by nlinarith
  have hsum_le : s + t ≤ 2 / 3 := by linarith
  have hprod_le : (k ^ 2 + 3) * (s + t) ≤ 4 * (2 / 3) := by nlinarith
  have hfac_nonneg : 0 ≤ k ^ 2 * (t - s) * (4 - (k ^ 2 + 3) * (s + t)) :=
    mul_nonneg (mul_nonneg (sq_nonneg k) (by linarith)) (by linarith)
  linarith

/-! ### Derivative-sign endpoint lemma and second endpoint reduction -/

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (he : f' = g') : HasDerivAt f g' x :=
  he ▸ h

private lemma hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ 2) (2 * f x * f') x := by
  have h1 : (fun t => f t ^ 2) = (fun t => f t * f t) := funext fun t => sq (f t)
  rw [h1]
  exact hasDerivAt_of_eq (hf.mul hf) (by ring)

private lemma hasDerivAt_cube' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ 3) (3 * f x ^ 2 * f') x := by
  have h1 : (fun t => f t ^ 3) = (fun t => f t ^ 2 * f t) := funext fun t => by ring
  rw [h1]
  exact hasDerivAt_of_eq ((hasDerivAt_sq' hf).mul hf) (by ring)

private lemma hasDerivAt_div_const' {f : ℝ → ℝ} {f' x c : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t / c) (f' / c) x := by
  have h1 : (fun t => f t / c) = (fun t => c⁻¹ * f t) :=
    funext fun t => by rw [div_eq_mul_inv, mul_comm]
  rw [h1]
  exact hasDerivAt_of_eq (hf.const_mul c⁻¹) (by rw [div_eq_mul_inv, mul_comm])

private lemma hasDerivAt_polyN (k x : ℝ) :
    HasDerivAt (polyN k) (polyNDeriv k x) x := by
  unfold polyN polyNDeriv
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
    hasDerivAt_of_eq (hasDerivAt_sq' hid) (by ring)
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x :=
    hasDerivAt_of_eq (hasDerivAt_cube' hid) (by ring)
  have hnum : HasDerivAt
      (fun t => 6 * k ^ 4 * t ^ 3 - 3 * k ^ 4 * t ^ 2 + 9 * k ^ 2 * t ^ 2 -
        6 * k ^ 2 * t - k ^ 2 + 3)
      (18 * k ^ 4 * x ^ 2 - 6 * k ^ 4 * x + 18 * k ^ 2 * x - 6 * k ^ 2) x :=
    hasDerivAt_of_eq
      ((((((h3.const_mul (6 * k ^ 4)).sub (h2.const_mul (3 * k ^ 4))).add
        (h2.const_mul (9 * k ^ 2))).sub (hid.const_mul (6 * k ^ 2))).sub
        (hasDerivAt_const x (k ^ 2))).add (hasDerivAt_const x 3))
      (by ring)
  exact hasDerivAt_div_const' hnum

private lemma hasDerivAt_polyV (k x : ℝ) :
    HasDerivAt (polyV k) (polyVDeriv k x) x := by
  unfold polyV polyVDeriv
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
    hasDerivAt_of_eq (hasDerivAt_sq' hid) (by ring)
  have hnum : HasDerivAt (fun t => 3 * k ^ 2 * t ^ 2 - 2 * k ^ 2 * t + 1)
      (6 * k ^ 2 * x - 2 * k ^ 2) x :=
    hasDerivAt_of_eq
      (((h2.const_mul (3 * k ^ 2)).sub (hid.const_mul (2 * k ^ 2))).add (hasDerivAt_const x 1))
      (by ring)
  exact hasDerivAt_div_const' hnum

private lemma hasDerivAt_curveHSq {k x : ℝ} (hk : k ≠ 0) (hV : polyV k x ≠ 0) :
    HasDerivAt (curveHSq k)
      ((3 * polyN k x * (1 - 3 * x) / (4 * k * polyV k x ^ 4)) * polyG k x) x := by
  unfold curveHSq
  have hN2 := hasDerivAt_sq' (hasDerivAt_polyN k x)
  have hV3 := hasDerivAt_cube' (hasDerivAt_polyV k x)
  refine hasDerivAt_of_eq (hN2.div hV3 (pow_ne_zero 3 hV)) ?_
  have hfac := second_deriv_factorization (x := x) hk
  have hd1 : (polyV k x ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 3 hV)
  have hd2 : 4 * k * polyV k x ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) hk) (pow_ne_zero 4 hV)
  rw [div_mul_eq_mul_div, div_eq_div_iff hd1 hd2]
  have h4k : 4 * k ≠ 0 := mul_ne_zero (by linarith) hk
  have hfac' : (2 * polyNDeriv k x * polyV k x - 3 * polyN k x * polyVDeriv k x) * (4 * k) =
      3 * (1 - 3 * x) * polyG k x := by
    rw [hfac, mul_comm _ (polyG k x), mul_assoc, div_mul_cancel₀ _ h4k]
    ring
  calc (2 * polyN k x * polyNDeriv k x * polyV k x ^ 3 -
          polyN k x ^ 2 * (3 * polyV k x ^ 2 * polyVDeriv k x)) * (4 * k * polyV k x ^ 4)
      = polyN k x * polyV k x ^ 6 *
          ((2 * polyNDeriv k x * polyV k x - 3 * polyN k x * polyVDeriv k x) * (4 * k)) := by
        ring
    _ = polyN k x * polyV k x ^ 6 * (3 * (1 - 3 * x) * polyG k x) := by rw [hfac']
    _ = 3 * polyN k x * (1 - 3 * x) * polyG k x * (polyV k x ^ 3) ^ 2 := by ring

/-- General unimodal endpoint-minimum lemma: if `f'(t) = w(t) g(t)` on `[a, b]` with
`w ≥ 0` and `g` antitone, then `f` attains its minimum on `[a, b]` at an endpoint. -/
lemma min_at_endpoints_of_hasDerivAt
    {f w g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (w t * g t) t)
    (hw : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hg : ∀ s t, a ≤ s → s ≤ t → t ≤ b → g t ≤ g s) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  intro x hx
  rcases le_total 0 (g x) with hgx | hgx
  · have hmono : MonotoneOn f (Set.Icc a x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
      · intro t ht
        exact (hf t ⟨ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt
      · intro t ht
        have ht' := interior_subset ht
        exact (hf t ⟨ht'.1, ht'.2.trans hx.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have ht_ab : t ∈ Set.Icc a b := ⟨ht'.1, ht'.2.trans hx.2⟩
        rw [(hf t ht_ab).deriv]
        exact mul_nonneg (hw t ht_ab) (hgx.trans (hg t x ht'.1 ht'.2 hx.2))
    exact (min_le_left _ _).trans (hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1)
  · have hanti : AntitoneOn f (Set.Icc x b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x b)
      · intro t ht
        exact (hf t ⟨hx.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
      · intro t ht
        have ht' := interior_subset ht
        exact (hf t ⟨hx.1.trans ht'.1, ht'.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have ht_ab : t ∈ Set.Icc a b := ⟨hx.1.trans ht'.1, ht'.2⟩
        rw [(hf t ht_ab).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (hw t ht_ab) ((hg x t hx.1 ht'.1 ht'.2).trans hgx)
    exact (min_le_right _ _).trans (hanti ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2)

/-- **Second endpoint reduction** (paper eq. (58), `eq:second-endpoints`): for `0 < k < 1`
and `0 ≤ x ≤ b ≤ 1/3`, `min {H_k(0), H_k(b)} ≤ H_k(x)`. -/
theorem second_endpoint_reduction {k b x : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hb3 : b ≤ 1 / 3) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    min (curveH k 0) (curveH k b) ≤ curveH k x := by
  have hsq : min (curveHSq k 0) (curveHSq k b) ≤ curveHSq k x := by
    apply min_at_endpoints_of_hasDerivAt
      (w := fun t => 3 * polyN k t * (1 - 3 * t) / (4 * k * polyV k t ^ 4))
      (g := polyG k)
    · intro t ht
      exact hasDerivAt_curveHSq hk0.ne' (polyV_pos (x := t) hk0 hk1).ne'
    · intro t ht
      have ht3 : t ≤ 1 / 3 := ht.2.trans hb3
      have hN := polyN_pos hk0 hk1 ht.1 ht3
      have hV := polyV_pos (x := t) hk0 hk1
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hN.le) (by linarith))
        (mul_pos (mul_pos (by linarith) hk0) (pow_pos hV 4)).le
    · intro s t hs hst ht
      exact polyG_antitone hk0 hk1 hs hst (ht.trans hb3)
    · exact ⟨hx0, hxb⟩
  have h0_pos := curveH_pos hk0 hk1 le_rfl (by linarith)
  have hb_pos := curveH_pos hk0 hk1 (hx0.trans hxb) hb3
  have hx_pos := curveH_pos hk0 hk1 hx0 (hxb.trans hb3)
  rw [← curveH_sq_eq hk0 hk1, ← curveH_sq_eq hk0 hk1, ← curveH_sq_eq hk0 hk1] at hsq
  rcases le_total (curveH k 0) (curveH k b) with h0b | hb0
  · have hsq' : curveH k 0 ^ 2 ≤ curveH k x ^ 2 := by
      have hmin : curveH k 0 ^ 2 ≤ curveH k b ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul h0b h0b h0_pos.le hb_pos.le
      rw [min_eq_left hmin] at hsq
      exact hsq
    rw [min_eq_left h0b]
    exact le_of_sq_le_sq_of_nonneg h0_pos.le hx_pos.le hsq'
  · have hsq' : curveH k b ^ 2 ≤ curveH k x ^ 2 := by
      have hmin : curveH k b ^ 2 ≤ curveH k 0 ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul hb0 hb0 hb_pos.le h0_pos.le
      rw [min_eq_right hmin] at hsq
      exact hsq
    rw [min_eq_right hb0]
    exact le_of_sq_le_sq_of_nonneg hb_pos.le hx_pos.le hsq'

/-! ### Exact endpoint evaluations at `x = 0` and `x = x₀` -/

lemma curveH_zero_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    curveH k 0 = (3 - k ^ 2) / Real.sqrt (2 * k) := by
  have hpos1 := curveH_pos hk0 hk1 le_rfl (by linarith)
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hpos2 : 0 < (3 - k ^ 2) / Real.sqrt (2 * k) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos two_pos hk0))
  apply eq_of_sq_eq_sq_of_nonneg hpos1.le hpos2.le
  rw [curveH_sq_eq hk0 hk1, div_pow, Real.sq_sqrt (mul_pos two_pos hk0).le]
  unfold curveHSq polyN polyV
  have h4k2 : 4 * k ^ 2 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 2 hk0.ne')
  have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk0.ne'
  rw [show 6 * k ^ 4 * 0 ^ 3 - 3 * k ^ 4 * 0 ^ 2 + 9 * k ^ 2 * 0 ^ 2 -
        6 * k ^ 2 * 0 - k ^ 2 + 3 = 3 - k ^ 2 by ring,
      show 3 * k ^ 2 * 0 ^ 2 - 2 * k ^ 2 * 0 + 1 = 1 by ring,
      div_pow, one_div_pow, div_eq_div_iff (div_ne_zero one_ne_zero (pow_ne_zero 3 h2k)) h2k]
  apply mul_right_cancel₀ (pow_ne_zero 3 h2k)
  have hc1 : (3 - k ^ 2) ^ 2 / (4 * k ^ 2) ^ 2 * (4 * k ^ 2) ^ 2 = (3 - k ^ 2) ^ 2 :=
    div_mul_cancel₀ _ (pow_ne_zero 2 h4k2)
  have hc2 : 1 / (2 * k) ^ 3 * (2 * k) ^ 3 = 1 := div_mul_cancel₀ _ (pow_ne_zero 3 h2k)
  calc (3 - k ^ 2) ^ 2 / (4 * k ^ 2) ^ 2 * (2 * k) * (2 * k) ^ 3
      = (3 - k ^ 2) ^ 2 / (4 * k ^ 2) ^ 2 * (4 * k ^ 2) ^ 2 := by ring
    _ = (3 - k ^ 2) ^ 2 * 1 := by rw [hc1]; ring
    _ = (3 - k ^ 2) ^ 2 * (1 / (2 * k) ^ 3 * (2 * k) ^ 3) := by rw [hc2]
    _ = (3 - k ^ 2) ^ 2 * (1 / (2 * k) ^ 3) * (2 * k) ^ 3 := by ring

/-- Exact two-stage endpoint value: `H_k(0) = s(A / 2) / √A` (paper eq. (59)). -/
theorem curveH_zero_eq_branchS_half_div_sqrt {A : ℝ} (hA : 0 < A) :
    let v := Real.exp (A / 6)
    let k := (v ^ 3 - 1) / (v ^ 3 + 1)
    curveH k 0 = branchS (A / 2) / Real.sqrt A := by
  intro v k
  have hv3 : v ^ 3 = Real.exp (A / 2) := by
    change Real.exp (A / 6) ^ 3 = Real.exp (A / 2)
    rw [show Real.exp (A / 6) ^ 3 =
        Real.exp (A / 6) * Real.exp (A / 6) * Real.exp (A / 6) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hv3_gt : 1 < v ^ 3 := by
    rw [hv3, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  have hk1 : k < 1 := by
    dsimp only [k]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hpos1 := curveH_pos hk0 hk1 le_rfl (by linarith)
  have hpos2 : 0 < branchS (A / 2) / Real.sqrt A :=
    div_pos (branchS_pos (by linarith)) (Real.sqrt_pos.mpr hA)
  apply eq_of_sq_eq_sq_of_nonneg hpos1.le hpos2.le
  rw [curveH_zero_eq hk0 hk1, div_pow, Real.sq_sqrt (mul_pos two_pos hk0).le]
  have h2e : Real.exp (2 * (A / 2)) = (v ^ 3) ^ 2 := by
    rw [hv3, show 2 * (A / 2) = A / 2 + A / 2 by ring, Real.exp_add, sq]
  have hrad : 0 < (v ^ 3 - 1) * (1 + v ^ 3) ^ 3 :=
    mul_pos (by linarith) (pow_pos (by linarith) 3)
  have hrhs_sq : (branchS (A / 2) / Real.sqrt A) ^ 2 =
      2 * (1 + 4 * v ^ 3 + (v ^ 3) ^ 2) ^ 2 / ((v ^ 3 - 1) * (1 + v ^ 3) ^ 3) := by
    unfold branchS
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ A / 2),
      Real.sq_sqrt hA.le, ← hv3, h2e, Real.sq_sqrt hrad.le]
    rw [div_div, div_eq_div_iff (mul_ne_zero hrad.ne' hA.ne') hrad.ne']
    ring
  rw [hrhs_sq]
  set r := v ^ 3
  have hr1 : r + 1 ≠ 0 := by linarith
  have h3mk2 : 3 - k ^ 2 = 2 * (1 + 4 * r + r ^ 2) / (r + 1) ^ 2 := by
    dsimp only [k]
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hr1), sub_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hr1)]
    ring
  rw [h3mk2, div_pow]
  have h2k_ne : 2 * k ≠ 0 := (mul_pos two_pos hk0).ne'
  rw [div_eq_div_iff h2k_ne hrad.ne']
  apply mul_right_cancel₀ (pow_ne_zero 4 hr1)
  have hc1 : (2 * (1 + 4 * r + r ^ 2)) ^ 2 / ((r + 1) ^ 2) ^ 2 * (r + 1) ^ 4 =
      (2 * (1 + 4 * r + r ^ 2)) ^ 2 := by
    rw [show ((r + 1) ^ 2) ^ 2 = (r + 1) ^ 4 by ring, div_mul_cancel₀ _ (pow_ne_zero 4 hr1)]
  have hc2 : k * (r + 1) = r - 1 := div_mul_cancel₀ _ hr1
  calc (2 * (1 + 4 * r + r ^ 2)) ^ 2 / ((r + 1) ^ 2) ^ 2 * ((r - 1) * (1 + r) ^ 3) * (r + 1) ^ 4
      = ((2 * (1 + 4 * r + r ^ 2)) ^ 2 / ((r + 1) ^ 2) ^ 2 * (r + 1) ^ 4) *
          ((r - 1) * (1 + r) ^ 3) := by ring
    _ = (2 * (1 + 4 * r + r ^ 2)) ^ 2 * ((r - 1) * (1 + r) ^ 3) := by rw [hc1]
    _ = 2 * (1 + 4 * r + r ^ 2) ^ 2 * (2 * (r - 1)) * (r + 1) ^ 3 := by ring
    _ = 2 * (1 + 4 * r + r ^ 2) ^ 2 * (2 * (k * (r + 1))) * (r + 1) ^ 3 := by rw [hc2]
    _ = 2 * (1 + 4 * r + r ^ 2) ^ 2 * (2 * k) * (r + 1) ^ 4 := by ring

lemma polyN_at_xZero {v : ℝ} (hv : 1 < v) :
    let k := (v ^ 3 - 1) / (v ^ 3 + 1)
    polyN k (xZero v) = 2 * (1 + 4 * v ^ 2 + v ^ 4) / (9 * (v ^ 2 - 1) ^ 2) := by
  intro k
  unfold polyN xZero
  have hv3p : v ^ 3 + 1 ≠ 0 := (by linarith [pow_pos (by linarith : 0 < v) 3] : 0 < v ^ 3 + 1).ne'
  have hP_pos : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
  have hv3m : v ^ 3 - 1 ≠ 0 := by
    have : 0 < (v - 1) * (v ^ 2 + v + 1) := mul_pos (by linarith) hP_pos
    linarith [show v ^ 3 - 1 = (v - 1) * (v ^ 2 + v + 1) by ring]
  have hP : v ^ 2 + v + 1 ≠ 0 := hP_pos.ne'
  have hv2m : v ^ 2 - 1 ≠ 0 := by
    have : 0 < (v - 1) * (v + 1) := mul_pos (by linarith) (by linarith)
    linarith [show v ^ 2 - 1 = (v - 1) * (v + 1) by ring]
  have hk_ne : k ≠ 0 := div_ne_zero hv3m hv3p
  have h4k2 : 4 * k ^ 2 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 2 hk_ne)
  have h9 : 9 * (v ^ 2 - 1) ^ 2 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 2 hv2m)
  rw [div_eq_div_iff h4k2 h9]
  set x := (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))
  have hx_mul : x * (3 * (v ^ 2 + v + 1)) = v ^ 2 - v + 1 :=
    div_mul_cancel₀ _ (mul_ne_zero (by linarith) hP)
  have hk_mul : k * (v ^ 3 + 1) = v ^ 3 - 1 := div_mul_cancel₀ _ hv3p
  have hscale : (3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (by linarith) hP)) (pow_ne_zero 4 hv3p)
  apply mul_right_cancel₀ hscale
  calc (6 * k ^ 4 * x ^ 3 - 3 * k ^ 4 * x ^ 2 + 9 * k ^ 2 * x ^ 2 -
          6 * k ^ 2 * x - k ^ 2 + 3) * (9 * (v ^ 2 - 1) ^ 2) *
          ((3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 4)
      = (6 * (k * (v ^ 3 + 1)) ^ 4 * (x * (3 * (v ^ 2 + v + 1))) ^ 3 -
          3 * (k * (v ^ 3 + 1)) ^ 4 * (x * (3 * (v ^ 2 + v + 1))) ^ 2 * (3 * (v ^ 2 + v + 1)) +
          9 * (k * (v ^ 3 + 1)) ^ 2 * (v ^ 3 + 1) ^ 2 * (x * (3 * (v ^ 2 + v + 1))) ^ 2 *
            (3 * (v ^ 2 + v + 1)) -
          6 * (k * (v ^ 3 + 1)) ^ 2 * (v ^ 3 + 1) ^ 2 * (x * (3 * (v ^ 2 + v + 1))) *
            (3 * (v ^ 2 + v + 1)) ^ 2 -
          (k * (v ^ 3 + 1)) ^ 2 * (v ^ 3 + 1) ^ 2 * (3 * (v ^ 2 + v + 1)) ^ 3 +
          3 * (v ^ 3 + 1) ^ 4 * (3 * (v ^ 2 + v + 1)) ^ 3) * (9 * (v ^ 2 - 1) ^ 2) := by ring
    _ = (6 * (v ^ 3 - 1) ^ 4 * (v ^ 2 - v + 1) ^ 3 -
          3 * (v ^ 3 - 1) ^ 4 * (v ^ 2 - v + 1) ^ 2 * (3 * (v ^ 2 + v + 1)) +
          9 * (v ^ 3 - 1) ^ 2 * (v ^ 3 + 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 * (3 * (v ^ 2 + v + 1)) -
          6 * (v ^ 3 - 1) ^ 2 * (v ^ 3 + 1) ^ 2 * (v ^ 2 - v + 1) * (3 * (v ^ 2 + v + 1)) ^ 2 -
          (v ^ 3 - 1) ^ 2 * (v ^ 3 + 1) ^ 2 * (3 * (v ^ 2 + v + 1)) ^ 3 +
          3 * (v ^ 3 + 1) ^ 4 * (3 * (v ^ 2 + v + 1)) ^ 3) * (9 * (v ^ 2 - 1) ^ 2) := by
        rw [hk_mul, hx_mul]
    _ = 2 * (1 + 4 * v ^ 2 + v ^ 4) * (4 * (v ^ 3 - 1) ^ 2) *
          ((3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 2) := by ring
    _ = 2 * (1 + 4 * v ^ 2 + v ^ 4) * (4 * (k * (v ^ 3 + 1)) ^ 2) *
          ((3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 2) := by rw [← hk_mul]
    _ = 2 * (1 + 4 * v ^ 2 + v ^ 4) * (4 * k ^ 2) *
          ((3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 4) := by ring

lemma polyV_at_xZero {v : ℝ} (hv : 1 < v) :
    let k := (v ^ 3 - 1) / (v ^ 3 + 1)
    polyV k (xZero v) = (v ^ 2 + 1) / (3 * (v ^ 2 - 1)) := by
  intro k
  unfold polyV xZero
  have hv3p : v ^ 3 + 1 ≠ 0 := (by linarith [pow_pos (by linarith : 0 < v) 3] : 0 < v ^ 3 + 1).ne'
  have hP_pos : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
  have hv3m : v ^ 3 - 1 ≠ 0 := by
    have : 0 < (v - 1) * (v ^ 2 + v + 1) := mul_pos (by linarith) hP_pos
    linarith [show v ^ 3 - 1 = (v - 1) * (v ^ 2 + v + 1) by ring]
  have hP : v ^ 2 + v + 1 ≠ 0 := hP_pos.ne'
  have hv2m : v ^ 2 - 1 ≠ 0 := by
    have : 0 < (v - 1) * (v + 1) := mul_pos (by linarith) (by linarith)
    linarith [show v ^ 2 - 1 = (v - 1) * (v + 1) by ring]
  have hk_ne : k ≠ 0 := div_ne_zero hv3m hv3p
  have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk_ne
  have h3v : 3 * (v ^ 2 - 1) ≠ 0 := mul_ne_zero (by linarith) hv2m
  rw [div_eq_div_iff h2k h3v]
  set x := (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))
  have hx_mul : x * (3 * (v ^ 2 + v + 1)) = v ^ 2 - v + 1 :=
    div_mul_cancel₀ _ (mul_ne_zero (by linarith) hP)
  have hk_mul : k * (v ^ 3 + 1) = v ^ 3 - 1 := div_mul_cancel₀ _ hv3p
  have hscale : (3 * (v ^ 2 + v + 1)) ^ 2 * (v ^ 3 + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (by linarith) hP)) (pow_ne_zero 2 hv3p)
  apply mul_right_cancel₀ hscale
  calc (3 * k ^ 2 * x ^ 2 - 2 * k ^ 2 * x + 1) * (3 * (v ^ 2 - 1)) *
          ((3 * (v ^ 2 + v + 1)) ^ 2 * (v ^ 3 + 1) ^ 2)
      = (3 * (k * (v ^ 3 + 1)) ^ 2 * (x * (3 * (v ^ 2 + v + 1))) ^ 2 -
          2 * (k * (v ^ 3 + 1)) ^ 2 * (x * (3 * (v ^ 2 + v + 1))) * (3 * (v ^ 2 + v + 1)) +
          (v ^ 3 + 1) ^ 2 * (3 * (v ^ 2 + v + 1)) ^ 2) * (3 * (v ^ 2 - 1)) := by ring
    _ = (3 * (v ^ 3 - 1) ^ 2 * (v ^ 2 - v + 1) ^ 2 -
          2 * (v ^ 3 - 1) ^ 2 * (v ^ 2 - v + 1) * (3 * (v ^ 2 + v + 1)) +
          (v ^ 3 + 1) ^ 2 * (3 * (v ^ 2 + v + 1)) ^ 2) * (3 * (v ^ 2 - 1)) := by
        rw [hk_mul, hx_mul]
    _ = (v ^ 2 + 1) * (2 * (v ^ 3 - 1)) * ((3 * (v ^ 2 + v + 1)) ^ 2 * (v ^ 3 + 1)) := by ring
    _ = (v ^ 2 + 1) * (2 * (k * (v ^ 3 + 1))) * ((3 * (v ^ 2 + v + 1)) ^ 2 * (v ^ 3 + 1)) := by
        rw [← hk_mul]
    _ = (v ^ 2 + 1) * (2 * k) * ((3 * (v ^ 2 + v + 1)) ^ 2 * (v ^ 3 + 1) ^ 2) := by ring

/-- Exact three-stage endpoint: `H_k(x₀) = s(A / 3) / √A` (paper Section 5, after eq. (60)). -/
theorem curveH_xZero_eq_branchS_third_div_sqrt {A : ℝ} (hA : 0 < A) :
    let v := Real.exp (A / 6)
    let k := (v ^ 3 - 1) / (v ^ 3 + 1)
    curveH k (xZero v) = branchS (A / 3) / Real.sqrt A := by
  intro v k
  have hv_gt : 1 < v := by
    change 1 < Real.exp (A / 6); rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hv2 : v ^ 2 = Real.exp (A / 3) := by
    change Real.exp (A / 6) ^ 2 = Real.exp (A / 3)
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hv3_gt : 1 < v ^ 3 := by
    have hP_pos : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
    have : 0 < (v - 1) * (v ^ 2 + v + 1) := mul_pos (by linarith) hP_pos
    linarith [show v ^ 3 - 1 = (v - 1) * (v ^ 2 + v + 1) by ring]
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  have hk1 : k < 1 := by
    dsimp only [k]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hx0_pos : 0 < xZero v := xZero_pos hv_gt
  have hx0_lt : xZero v < 1 / 3 := xZero_lt_one_third hv_gt
  have hpos1 := curveH_pos hk0 hk1 hx0_pos.le hx0_lt.le
  have hpos2 : 0 < branchS (A / 3) / Real.sqrt A :=
    div_pos (branchS_pos (by linarith)) (Real.sqrt_pos.mpr hA)
  apply eq_of_sq_eq_sq_of_nonneg hpos1.le hpos2.le
  rw [curveH_sq_eq hk0 hk1]
  unfold curveHSq
  rw [polyN_at_xZero hv_gt, polyV_at_xZero hv_gt]
  have h2e : Real.exp (2 * (A / 3)) = (v ^ 2) ^ 2 := by
    rw [hv2, show 2 * (A / 3) = A / 3 + A / 3 by ring, Real.exp_add, sq]
  have hv2_gt : 1 < v ^ 2 := by
    have : 0 < (v - 1) * (v + 1) := mul_pos (by linarith) (by linarith)
    linarith [show v ^ 2 - 1 = (v - 1) * (v + 1) by ring]
  have hrad : 0 < (v ^ 2 - 1) * (1 + v ^ 2) ^ 3 :=
    mul_pos (by linarith) (pow_pos (by linarith) 3)
  have hden_r : 3 * (v ^ 2 - 1) * (1 + v ^ 2) ^ 3 ≠ 0 :=
    (mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos (by linarith) 3)).ne'
  have hrhs_sq : (branchS (A / 3) / Real.sqrt A) ^ 2 =
      4 * (1 + 4 * v ^ 2 + v ^ 4) ^ 2 / (3 * (v ^ 2 - 1) * (1 + v ^ 2) ^ 3) := by
    unfold branchS
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ A / 3),
      Real.sq_sqrt hA.le, ← hv2, h2e, Real.sq_sqrt hrad.le]
    rw [div_div, div_eq_div_iff (mul_ne_zero hrad.ne' hA.ne') hden_r]
    ring
  rw [hrhs_sq, div_pow, div_pow]
  have hden_v : ((v ^ 2 + 1) ^ 3 / (3 * (v ^ 2 - 1)) ^ 3) ≠ 0 :=
    (div_pos (pow_pos (by linarith) 3) (pow_pos (by linarith) 3)).ne'
  rw [div_eq_div_iff hden_v hden_r]
  have h9 : (9 * (v ^ 2 - 1) ^ 2) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))).ne'
  apply mul_right_cancel₀ h9
  have hc1 : (2 * (1 + 4 * v ^ 2 + v ^ 4)) ^ 2 / (9 * (v ^ 2 - 1) ^ 2) ^ 2 *
      (9 * (v ^ 2 - 1) ^ 2) ^ 2 = (2 * (1 + 4 * v ^ 2 + v ^ 4)) ^ 2 :=
    div_mul_cancel₀ _ h9
  have hc2 : (v ^ 2 + 1) ^ 3 / (3 * (v ^ 2 - 1)) ^ 3 * (3 * (v ^ 2 - 1)) ^ 3 = (v ^ 2 + 1) ^ 3 :=
    div_mul_cancel₀ _ (pow_pos (by linarith) 3).ne'
  calc (2 * (1 + 4 * v ^ 2 + v ^ 4)) ^ 2 / (9 * (v ^ 2 - 1) ^ 2) ^ 2 *
          (3 * (v ^ 2 - 1) * (1 + v ^ 2) ^ 3) * (9 * (v ^ 2 - 1) ^ 2) ^ 2
      = ((2 * (1 + 4 * v ^ 2 + v ^ 4)) ^ 2 / (9 * (v ^ 2 - 1) ^ 2) ^ 2 *
          (9 * (v ^ 2 - 1) ^ 2) ^ 2) * (3 * (v ^ 2 - 1) * (1 + v ^ 2) ^ 3) := by ring
    _ = (2 * (1 + 4 * v ^ 2 + v ^ 4)) ^ 2 * (3 * (v ^ 2 - 1) * (1 + v ^ 2) ^ 3) := by rw [hc1]
    _ = 4 * (1 + 4 * v ^ 2 + v ^ 4) ^ 2 * (v ^ 2 + 1) ^ 3 * (3 * (v ^ 2 - 1)) := by ring
    _ = 4 * (1 + 4 * v ^ 2 + v ^ 4) ^ 2 *
          ((v ^ 2 + 1) ^ 3 / (3 * (v ^ 2 - 1)) ^ 3 * (3 * (v ^ 2 - 1)) ^ 3) *
          (3 * (v ^ 2 - 1)) := by rw [hc2]
    _ = 4 * (1 + 4 * v ^ 2 + v ^ 4) ^ 2 *
          ((v ^ 2 + 1) ^ 3 / (3 * (v ^ 2 - 1)) ^ 3) * (9 * (v ^ 2 - 1) ^ 2) ^ 2 := by ring

/-! ### Main universal lower bound (Paper Theorem 1, eq. (7)) -/

/-- **Universal lower bound** (Paper Theorem 1, eq. (7)): for every positive finite
three-state ring rate matrix `Q` with positive affinity `A`,
`min {s(A), s(A/2), s(A/3)} ≤ S(Q)`. -/
theorem skewness_ge_envelope (Q : RingRates) :
    envelope Q.affinity ≤ Q.skewness := by
  have hA := Q.affinity_pos
  have hsA := Real.sqrt_pos.mpr hA
  have hk0 := Q.paramK_pos
  have hk1 := Q.paramK_lt_one
  have hv := Q.paramV_gt_one
  have hmem := Q.mem_outerRegion
  have hden_d : 0 < Q.paramC - 2 * Q.paramAlpha * deltaBound Q.paramK Q.paramX := by
    rw [Q.paramC_eq_of_paramK, Q.paramAlpha_eq_alphaOfX]
    exact (denom_lower_bound_pos hk0 hk1).trans_le (denom_ge_lower_bound hk0 Q.paramX_pos le_rfl)
  -- Step 1: First endpoint reduction in δ ∈ [0, d_k(x)]
  have hstep1 : min (objectiveF Q.paramC Q.paramAlpha 0)
      (objectiveF Q.paramC Q.paramAlpha (deltaBound Q.paramK Q.paramX)) ≤
      objectiveF Q.paramC Q.paramAlpha Q.paramDelta :=
    first_endpoint_reduction Q.paramC_pos Q.paramAlpha_pos Q.paramAlpha_sq_gt_three
      hmem.2.1.le hmem.2.2 hden_d
  -- Identify the δ = 0 endpoint and the δ = d_k(x) curve
  have h0_eq : objectiveF Q.paramC Q.paramAlpha 0 = branchS Q.affinity / Real.sqrt Q.affinity :=
    objectiveF_zero_eq_branchS_div_sqrt Q
  have hd_eq : objectiveF Q.paramC Q.paramAlpha (deltaBound Q.paramK Q.paramX) =
      curveH Q.paramK Q.paramX := by
    rw [Q.paramC_eq_of_paramK, Q.paramAlpha_eq_alphaOfX]
    exact objectiveF_at_deltaBound_eq_curveH hk0 Q.paramX_pos
  -- Step 2: Second endpoint reduction in x ∈ [0, x₀]
  have hstep2 : min (curveH Q.paramK 0) (curveH Q.paramK (xZero Q.paramV)) ≤
      curveH Q.paramK Q.paramX :=
    second_endpoint_reduction hk0 hk1 (xZero_lt_one_third hv).le hmem.1.1.le hmem.1.2
  -- Identify H_k(0) = s(A/2)/√A and H_k(x₀) = s(A/3)/√A
  have hH0 : curveH Q.paramK 0 = branchS (Q.affinity / 2) / Real.sqrt Q.affinity := by
    rw [Q.paramK_eq_paramV]
    exact curveH_zero_eq_branchS_half_div_sqrt hA
  have hHx0 : curveH Q.paramK (xZero Q.paramV) =
      branchS (Q.affinity / 3) / Real.sqrt Q.affinity := by
    rw [Q.paramK_eq_paramV]
    exact curveH_xZero_eq_branchS_third_div_sqrt hA
  -- Combine both reductions and multiply by √A > 0
  have hcomb :
      min (branchS Q.affinity / Real.sqrt Q.affinity)
        (min (branchS (Q.affinity / 2) / Real.sqrt Q.affinity)
             (branchS (Q.affinity / 3) / Real.sqrt Q.affinity)) ≤
      objectiveF Q.paramC Q.paramAlpha Q.paramDelta := by
    rw [h0_eq, hd_eq] at hstep1
    rw [hH0, hHx0] at hstep2
    exact (min_le_min_left _ hstep2).trans hstep1
  unfold envelope RingRates.skewness
  rcases min_le_iff.mp hcomb with h1 | h23
  · refine (min_le_left _ _).trans ?_
    have h := (div_le_iff₀ hsA).mp h1
    linarith [mul_comm (objectiveF Q.paramC Q.paramAlpha Q.paramDelta) (Real.sqrt Q.affinity)]
  · rcases min_le_iff.mp h23 with h2 | h3
    · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
      have h := (div_le_iff₀ hsA).mp h2
      linarith [mul_comm (objectiveF Q.paramC Q.paramAlpha Q.paramDelta) (Real.sqrt Q.affinity)]
    · refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
      have h := (div_le_iff₀ hsA).mp h3
      linarith [mul_comm (objectiveF Q.paramC Q.paramAlpha Q.paramDelta) (Real.sqrt Q.affinity)]

end FirstPassageSkewness

end
end

end Papers.first_passage_skewness_three_states
