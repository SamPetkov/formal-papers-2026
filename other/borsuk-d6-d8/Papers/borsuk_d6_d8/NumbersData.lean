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

public import Papers.borsuk_d6_d8.Regime

/-!
# Exact margins for Section 7

The cut uses a tolerance increased by one hundred-thousandth.
For the first interval the lower endpoint is zero and the cap uses the lens estimate.
All later intervals use the improved covariance estimate.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

/-- Cut height at the right endpoint R, for the angular tolerance μ. -/
noncomputable def sweepCut (μ R : ℝ) : ℝ :=
  let b := (1 - 2 * R ^ 2) / (2 * R)
  let w := (μ + 1 / 100000) ^ 2 * (R ^ 2 - b ^ 2)
  R * (b ^ 2 - w) / (b ^ 2 + w)

/-- Difference of the two sides of the squared corner test. -/
noncomputable def cornerSlack (μ R t : ℝ) : ℝ :=
  let b := (1 - 2 * R ^ 2) / (2 * R)
  ((1 - 1 / 1000000) - 2 * R ^ 2 - 2 * t * b) ^ 2 -
    4 * μ ^ 2 * (R ^ 2 - t ^ 2) * (R ^ 2 - b ^ 2)

/-- Upper-cap slack from the appropriate one of the two estimates. -/
noncomputable def capSlack (d : ℕ) (lo R t : ℝ) : ℝ := by
  classical
  exact if lo = 0 then (1 - 1 / 1000000) - 4 * (R ^ 2 - t ^ 2)
    else
      let x := t - R + lo
      let S := 2 * R ^ 2 - (1 - 1 / 1000000) / 2 - 2 * x ^ 2
      let τ := (d : ℝ) / 2 - (d + 1) * lo ^ 2
      (lo * x + (1 / 2 - R ^ 2)) ^ 2 / (d + 1) -
        ((1 / 2 - lo ^ 2) * (1 / 1000000) / 2 + (max 0 S) ^ 2 / 16 + τ / 4)

/-- The corner test is tightest in the first interval of dimension nine. -/
noncomputable def minCornerSlack : ℝ :=
  cornerSlack (5594 / 100000) (667200 / 1000000)
    (sweepCut (5594 / 100000) (667200 / 1000000))

/-- The upper-cap test is tightest in the second interval of dimension five. -/
noncomputable def minCapSlack : ℝ :=
  capSlack 5 (635170 / 1000000) (635220 / 1000000)
    (sweepCut (12000 / 100000) (635220 / 1000000))

/-- Rational intervals certify the two lower bounds and rounding to four significant figures. -/
theorem sweep_margin_bounds :
    4 / 10000000 < minCornerSlack ∧ 1 / 100000 < minCapSlack ∧
    41615 / 100000000000 < minCornerSlack ∧ minCornerSlack < 41625 / 100000000000 ∧
    10715 / 1000000000 < minCapSlack ∧ minCapSlack < 10725 / 1000000000 := by
  norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

/-- One complete row of the dimension sweep, including the cut formulas and both slacks. -/
structure CertifiedInterval (d : ℕ) (μ lo R t a0 b0 : ℝ) : Prop where
  regime : Regime d μ lo R t a0 b0
  increasing : lo < R
  cut : t = sweepCut μ R
  halfCut : a0 = t / 2
  halfBase : b0 = ((1 - 2 * R ^ 2) / (2 * R)) / 2
  corner : minCornerSlack ≤ cornerSlack μ R t
  cap : minCapSlack ≤ capSlack d lo R t

end BorsukCov

end

end Papers.borsuk_d6_d8
