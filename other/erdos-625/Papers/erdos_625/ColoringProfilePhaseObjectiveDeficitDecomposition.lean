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

public import Papers.erdos_625.ColoringProfilePhaseRootCenter
public import Papers.erdos_625.ColoringProfileDeficitTilt
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


theorem unrestrictedPhaseObjective_div_eq_deficitCentered
    (n : ℕ) {parts : ℝ} (hparts : parts ≠ 0) :
    unrestrictedPhaseObjective n parts / parts =
      (n : ℝ) * Real.log (n : ℝ) / parts - (n : ℝ) / parts + 1 -
        Real.log parts +
        (profileDeficitAffineA (phaseNat n) +
          profileDeficitAffineB (phaseNat n) *
            profileDeficitTarget (phaseNat n) (n : ℝ) parts +
          Real.log
            (profileDeficitPartition (phaseNat n)
              (profileDeficitTilt (phaseNat n)
                (profileDeficitTarget (phaseNat n) (n : ℝ) parts))) -
          profileDeficitTilt (phaseNat n)
              (profileDeficitTarget (phaseNat n) (n : ℝ) parts) *
            profileDeficitTarget (phaseNat n) (n : ℝ) parts) := by
  rw [unrestrictedPhaseObjective,
    profileDualOptimalValue_eq_profileDualUpper (phaseNat n + 1) hparts]
  have htilt :
      profileDualTilt (phaseNat n + 1) ((n : ℝ) / parts) =
        profileDeficitAffineB (phaseNat n) -
          profileDeficitTilt (phaseNat n)
            (profileDeficitTarget (phaseNat n) (n : ℝ) parts) := by
    rw [profileDeficitAffineB_sub_profileDeficitTilt]
    congr 1
    unfold profileDeficitTarget
    ring
  rw [htilt, profileDualUpper_eq_deficitCentered (phaseNat n) hparts]
  field_simp

end

end Erdos625

end

end Papers.erdos_625
