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
public import Papers.erdos_625.ColoringProfilePhaseDerivative
public import Papers.erdos_625.ColoringProfileDeficitTilt
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Set

noncomputable section


/-- Once the size coordinate is in the admissible corridor, the derivative
of the unrestricted phase objective has the exact deficit-coordinate form. -/
theorem unrestrictedPhaseObjective_deriv_eq_deficitCoordinates_of_sizeTarget
    {n : ℕ} {k : ℝ} (hk : 0 < k)
    (hsize : (n : ℝ) / k ∈
      Ioo (1 : ℝ) ((((phaseNat n) + 1 : ℕ) : ℝ))) :
    deriv (unrestrictedPhaseObjective n) k =
      profileDeficitAffineA (phaseNat n) +
        profileDeficitAffineB (phaseNat n) * (phaseNat n : ℝ) -
        profileDeficitTilt (phaseNat n)
            (profileDeficitTarget (phaseNat n) (n : ℝ) k) *
          (phaseNat n : ℝ) +
        Real.log
          (profileDeficitPartition (phaseNat n)
            (profileDeficitTilt (phaseNat n)
              (profileDeficitTarget (phaseNat n) (n : ℝ) k))) -
        Real.log k := by
  have hbReal : (1 : ℝ) < (((phaseNat n) + 1 : ℕ) : ℝ) :=
    lt_trans hsize.1 hsize.2
  have hb : 2 ≤ phaseNat n + 1 := by exact_mod_cast hbReal
  have htilt :
      profileDeficitAffineB (phaseNat n) -
          profileDeficitTilt (phaseNat n)
            (profileDeficitTarget (phaseNat n) (n : ℝ) k) =
        profileDualTilt (phaseNat n + 1) ((n : ℝ) / k) := by
    rw [profileDeficitAffineB_sub_profileDeficitTilt]
    congr 1
    simp only [profileDeficitTarget]
    ring
  change deriv (fun k ↦ profileDualOptimalValue (phaseNat n + 1) (n : ℝ) k) k = _
  rw [deriv_profileDualOptimalValue_parts hb hk hsize, ← htilt,
    log_profileDualPartition_eq_deficitCentered]
  ring

end

end Erdos625

end

end Papers.erdos_625
