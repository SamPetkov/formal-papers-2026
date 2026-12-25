module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Rational 128-Gon Near Reinhardt's Perimeter Bound",
Hexagon 2612.02975v1 (16 December 2026), https://hexagonmath.org/2612.02975v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/rational-128-gon/tree/cefc7a6003db24ef96c36de44ccc2078009fed75
-/

public import Papers.rational_128_gon.Witness
public import Papers.rational_128_gon.Sine

/-!
# Perimeter gap theorem for the rational 128-gon

Combines the integer witness geometry and edge-length floor with the rational upper bound on
`256 sin (π / 256)` to prove the one-sided perimeter gap `< 3.942892261996575 × 10⁻⁴⁴`.
-/

namespace Papers.rational_128_gon

@[expose] public section

namespace SmallPolygon

/-- This particular cyclic list passes the strict diameter and supporting-line
tests and has perimeter within the stated one-sided tolerance. -/
theorem witness_gap : Geometry vertices ∧
    256 * Real.sin (Real.pi / 256) - perimeter vertices <
    (3942892261996575 : ℝ) / 10^59 := by
  refine ⟨geometry, lt_of_le_of_lt (sub_le_sub upper_sine length_floor) ?_⟩
  norm_num [B, L, D]

end SmallPolygon

end

end Papers.rational_128_gon
