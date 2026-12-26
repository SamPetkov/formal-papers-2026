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
public import Papers.erdos_625.SPlusEntropySupremumDualInterior
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- The finite four-size loss is the limiting four-size loss plus the exact
finite-score approximation error. -/
theorem finite_four_entropy_loss_eq_limiting_add_error
    (alpha : ℕ) (T : ℝ) :
    extendedGaussianEntropyValue T - fourSizeFiniteEntropy alpha T =
      fourEntropyLoss T +
        (ProfileEntropyS4.optimizedValue fourGaussianScore T -
          ProfileEntropyS4.optimizedValue (fourDeficitScore alpha) T) := by
  unfold fourSizeFiniteEntropy fourEntropyLoss
  ring

end

end Erdos625

end

end Papers.erdos_625
