module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Full-Sequence Quantitative Gap Between the Chromatic and
Cochromatic Numbers of a Random Graph", Hexagon 2611.00562v1 (2026),
https://hexagonmath.org/2611.00562v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos625-formalization
(commit e9035271c5ccffa3ee351412b0864ed7017e1904).
-/

public import Papers.erdos_625.ColoringProfileAggregationBounds
public import Papers.erdos_625.ColoringProfileLogBounds

/-!
# Finite uniform first-moment bound for bounded profiles

This module combines the per-profile exponential estimate with the exact
finite aggregation multiplicity.  It is the finite logical skeleton of
manuscript (4.3): the only remaining analytic input is a common real upper
bound for the explicit profile Stirling main term.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- A common real upper bound on every admissible profile's explicit
Stirling expression yields the coordinate-box first-moment estimate. -/
theorem boundedProfileColoringExpectation_le_box_mul_exp
    (n b parts : ℕ) (L : ℝ)
    (hL : ∀ k ∈ boundedColoringProfiles n b parts,
      profileStirlingUpperMain n k + factorialLogErrorBound n ≤ L) :
    boundedProfileColoringExpectation n b parts ≤
      (((n + 1) ^ b : ℕ) : ENNReal) * ENNReal.ofReal (Real.exp L) := by
  apply boundedProfileColoringExpectation_le_box_mul
  intro k hk
  have hMass : ColoringProfile.vertexMass k = n :=
    (mem_boundedColoringProfiles k).1 hk |>.1
  exact profileColoringExpectation_le_of_stirlingUpperMain_add_error_le
    n k L hMass (hL k hk)

end

end Erdos625

end

end Papers.erdos_625
