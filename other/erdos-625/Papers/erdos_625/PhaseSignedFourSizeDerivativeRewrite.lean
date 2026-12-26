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

public import Papers.erdos_625.SignedFourSizeObjective
public import Mathlib.Tactic

/-!
# Exact affine-core rewrite for the signed finite-four derivative

This finite algebraic seam exposes the dominant affine core in the exact
signed four-size derivative.  It performs no asymptotic estimate and assumes
no derivative lower bound.
 -/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section


/-- The `profileDeficitAffineB` contributions from the target and chain-rule
terms combine exactly into `profileDeficitAffineB alpha * alpha`. -/
theorem signedFourSizeObjectiveDerivative_eq_affineCore_sub_tiltTerm
    (n alpha : Nat) (parts : Real) :
    signedFourSizeObjectiveDerivative n alpha parts =
      profileDeficitAffineA alpha +
          profileDeficitAffineB alpha * (alpha : Real) +
        fourSizeFiniteEntropy alpha (fourSizeTarget n alpha parts) + q -
        Real.log parts -
        ProfileEntropyS4.tilt (fourDeficitScore alpha)
            (fourSizeTarget n alpha parts) *
          (n : Real) / parts := by
  unfold signedFourSizeObjectiveDerivative fourSizeTarget
  ring

end

end Erdos625

end

end Papers.erdos_625
