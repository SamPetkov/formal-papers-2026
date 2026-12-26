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

public import Papers.erdos_625.DeficitDerivativeComposition
public import Papers.erdos_625.ColoringProfilePhaseDerivativeAffineCore
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Set

noncomputable section


/--
After converting the unrestricted phase derivative to deficit coordinates,
the only error in replacing its affine factorial-log core by the quadratic
main term is the explicit `factorialLogErrorBound`.
-/
theorem abs_unrestrictedPhaseObjective_deriv_sub_deficitMain_le
    {n : ℕ} {k : ℝ}
    (hT : profileDeficitTarget (phaseNat n) (n : ℝ) k ∈
      Ioo (-1 : ℝ) ((phaseNat n : ℝ) - 1)) :
    |deriv (unrestrictedPhaseObjective n) k -
      (q / 2 * (phaseNat n : ℝ) ^ 2 + (phaseNat n : ℝ) -
        profileDeficitTilt (phaseNat n)
            (profileDeficitTarget (phaseNat n) (n : ℝ) k) *
          (phaseNat n : ℝ) +
        Real.log
          (profileDeficitPartition (phaseNat n)
            (profileDeficitTilt (phaseNat n)
              (profileDeficitTarget (phaseNat n) (n : ℝ) k))) -
        Real.log k)| ≤ factorialLogErrorBound (phaseNat n) := by
  rw [unrestrictedPhaseObjective_deriv_eq_deficitCoordinates_of_deficitTarget hT]
  obtain ⟨_, h2⟩ := phaseDeficitTarget_domain_coordinates hT
  have hpn : 0 < phaseNat n := by omega
  have key := abs_profileDeficitAffineCore_sub_quadratic_le (phaseNat n) hpn
  convert key using 2
  ring

end

end Erdos625

end

end Papers.erdos_625
