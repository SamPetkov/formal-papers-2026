module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Quantitative Borsuk Partitions in Dimensions Six and Eight
via Contact-Point Covariance",
Hexagon 2612.02355v1 (2026), https://hexagonmath.org/2612.02355v1, CC BY 4.0.
Adapted from
https://github.com/SamPetkov/borsuk-d6-d8-lean/tree/ba2728ae552a4087ca613e52076ebb5a2dbf3526
-/

public import Papers.borsuk_d6_d8.CovarianceLemma
public import Papers.borsuk_d6_d8.LowerLayer
public import Papers.borsuk_d6_d8.Cones
public import Papers.borsuk_d6_d8.MainTheorems
public import Papers.borsuk_d6_d8.JungContact

/-!
Numerical conditions for one radius interval in Section 7.
The two cap alternatives are the simple lens estimate and the covariance estimate.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

/-- Sufficient inequalities for an interval with endpoints lo and R. -/
structure Regime (d : ℕ) (μ lo R t a0 b0 : ℝ) : Prop where
  hR_pos : 0 < R
  hμ_nonneg : 0 ≤ μ
  ht_pos : 0 < t
  ht_lt_R : t < R
  ha0_pos : 0 < a0
  ha0_le_t : a0 ≤ t
  hb0_pos : 0 < b0
  hR2_lt : 2 * R ^ 2 < 1
  hb_ge_b0 : b0 ≤ (1 - 2 * R ^ 2) / (2 * R)
  hb_lt_R : (1 - 2 * R ^ 2) / (2 * R) < R
  hss : 2 * R ^ 2 * (1 + μ) ≤ 1 - (1 / 1000000)
  hcrude_a : 2 * R ^ 2 * (1 + μ) + 2 * a0 * ((1 - 2 * R ^ 2) / (2 * R)) ≤ 1 - (1 / 1000000)
  hcrude_b : 2 * R ^ 2 * (1 + μ) + 2 * t * b0 ≤ 1 - (1 / 1000000)
  hderiv_a : b0 ^ 2 * (R ^ 2 - t ^ 2) ≥ μ ^ 2 * t ^ 2 * (R ^ 2 - b0 ^ 2)
  hderiv_b : a0 ^ 2 * (R ^ 2 - ((1 - 2 * R ^ 2) / (2 * R)) ^ 2) ≥
      μ ^ 2 * ((1 - 2 * R ^ 2) / (2 * R)) ^ 2 * (R ^ 2 - a0 ^ 2)
  hcorner_rhs : 0 ≤ (1 - (1 / 1000000)) - 2 * R ^ 2 - 2 * t * ((1 - 2 * R ^ 2) / (2 * R))
  hcorner_sq : 4 * μ ^ 2 * (R ^ 2 - t ^ 2) * (R ^ 2 - ((1 - 2 * R ^ 2) / (2 * R)) ^ 2) ≤
      ((1 - (1 / 1000000)) - 2 * R ^ 2 - 2 * t * ((1 - 2 * R ^ 2) / (2 * R))) ^ 2
  upper : 4 * (R ^ 2 - t ^ 2) ≤ 1 - 1 / 1000000 ∨
    (0 < lo ∧ 0 ≤ t - R + lo ∧
      ((1 / ((d : ℝ) + 1)) * (lo * (t - R + lo) + (1/2 - R ^ 2)) ^ 2 >
        (1/2 - lo^2) * (1/1000000) / 2 +
          (max 0 (2*R^2 - (1-1/1000000)/2 - 2*(t-R+lo)^2))^2 / 16 +
          ((d : ℝ)/2 - ((d : ℝ)+1)*lo^2)/4))

/-- The selected intervals provide a witness throughout the range of Jung radii. -/
def Sweep (d : ℕ) (μ : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r^2 ≤ (d : ℝ)/(2*((d : ℝ)+1)) →
    ∃ lo R t a0 b0 : ℝ, lo ≤ r ∧ r ≤ R ∧ Regime d μ lo R t a0 b0

end BorsukCov

end

end Papers.borsuk_d6_d8
