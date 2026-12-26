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

public import Papers.erdos_625.DerivativeAffineCoreError
public import Papers.erdos_625.PhaseRootFiniteCommon
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Set

noncomputable section


/--
Correct finite lower bound at the reference center, using the derivative's
actual affine coefficient `phaseNat n` in the selected tilt term.
-/
theorem unrestrictedPhaseObjective_deriv_center_lower_corrected
    {n : ℕ}
    (hT : profileDeficitTarget (phaseNat n) (n : ℝ)
        (phaseRootCenter n) ∈
      Ioo (-1 : ℝ) ((phaseNat n : ℝ) - 1)) :
    q / 2 * (phaseNat n : ℝ) ^ 2 + (phaseNat n : ℝ) -
          profileDeficitTilt (phaseNat n)
              (profileDeficitTarget (phaseNat n) (n : ℝ)
                (phaseRootCenter n)) *
            (phaseNat n : ℝ) +
          Real.log
            (profileDeficitPartition (phaseNat n)
              (profileDeficitTilt (phaseNat n)
                (profileDeficitTarget (phaseNat n) (n : ℝ)
                  (phaseRootCenter n)))) -
          Real.log (phaseRootCenter n) -
          factorialLogErrorBound (phaseNat n) ≤
      deriv (unrestrictedPhaseObjective n) (phaseRootCenter n) := by
  have h := abs_unrestrictedPhaseObjective_deriv_sub_deficitMain_le hT
  rw [abs_le] at h
  linarith [h.1]

end

end Erdos625

end

end Papers.erdos_625
