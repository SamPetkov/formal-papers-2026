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

public import Papers.erdos_625.PhaseRootFiniteCommon
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section


/-- The selected partition/tilt contribution appearing in the derivative. -/
noncomputable def phaseRootDerivativeSelectedTerm (n : ℕ) : ℝ :=
  Real.log
      (profileDeficitPartition (phaseNat n)
        (profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n))) -
    profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n) *
      (phaseNat n : ℝ)

/--
Exact discrepancy between the derivative-selected term and the objective's
deficit-selected term.
-/
theorem phaseRootDerivativeSelectedTerm_eq :
    ∀ n : ℕ,
      phaseRootDerivativeSelectedTerm n =
        phaseRootSelectedDeficitTerm n -
          profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n) *
            ((n : ℝ) / phaseRootCenter n) := by
  intro n
  unfold phaseRootDerivativeSelectedTerm phaseRootSelectedDeficitTerm
    phaseRootDeficitTarget
  ring

end

end Erdos625

end

end Papers.erdos_625
