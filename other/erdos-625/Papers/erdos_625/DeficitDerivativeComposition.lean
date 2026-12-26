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

public import Papers.erdos_625.DerivativeCoordinateRewrite
public import Papers.erdos_625.DeficitTargetDomain
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Set

noncomputable section


/-- A deficit-target corridor alone supplies both the admissible size
coordinate and the positivity of the class-count variable, so the exact
deficit-coordinate derivative formula applies without a separate `0 < k`
hypothesis. -/
theorem unrestrictedPhaseObjective_deriv_eq_deficitCoordinates_of_deficitTarget
    {n : ℕ} {k : ℝ}
    (hT : profileDeficitTarget (phaseNat n) (n : ℝ) k ∈
      Ioo (-1 : ℝ) ((phaseNat n : ℝ) - 1)) :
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
  obtain ⟨hsize, _⟩ := phaseDeficitTarget_domain_coordinates hT
  have hk : 0 < k := by
    rw [Set.mem_Ioo] at hsize
    by_contra h
    have hkle : k ≤ 0 := not_lt.mp h
    have hle : (n : ℝ) / k ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hkle
    linarith [hsize.1]
  exact unrestrictedPhaseObjective_deriv_eq_deficitCoordinates_of_sizeTarget hk hsize

end

end Erdos625

end

end Papers.erdos_625
