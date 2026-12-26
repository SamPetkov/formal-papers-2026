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

public import Papers.erdos_625.PhaseSignedFourSizeDerivativeRewrite
public import Papers.erdos_625.ColoringProfilePhaseDerivativeAffineCore
public import Mathlib.Tactic

/-!
# Finite lower envelope for the signed four-size derivative

This exact finite seam inserts the existing factorial-error lower bound for
the affine core into the signed four-size derivative rewrite.  It leaves the
finite entropy, logarithm, and tilt-linear terms explicit for later uniform
estimates and makes no asymptotic or root-existence claim.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section


/-- The signed finite-four derivative is bounded below by its quadratic
affine main term minus the exact factorial error, with every remaining
analytic term displayed unchanged. -/
theorem signedFourSizeObjectiveDerivative_quadratic_lower_envelope
    (n alpha : Nat) (parts : Real) (halpha : 0 < alpha) :
    q / 2 * (alpha : Real) ^ 2 + (alpha : Real) -
          factorialLogErrorBound alpha +
        fourSizeFiniteEntropy alpha (fourSizeTarget n alpha parts) + q -
        Real.log parts -
        ProfileEntropyS4.tilt (fourDeficitScore alpha)
            (fourSizeTarget n alpha parts) *
          (n : Real) / parts ≤
      signedFourSizeObjectiveDerivative n alpha parts := by
  rw [signedFourSizeObjectiveDerivative_eq_affineCore_sub_tiltTerm]
  have hcore := abs_profileDeficitAffineCore_sub_quadratic_le alpha halpha
  rw [abs_le] at hcore
  linarith

end


end Erdos625

end

end Papers.erdos_625
