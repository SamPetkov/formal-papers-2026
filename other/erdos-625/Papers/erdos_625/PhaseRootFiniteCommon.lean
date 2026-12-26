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
public import Papers.erdos_625.ColoringProfileDeficitPartitionBounds
public import Papers.erdos_625.PhaseAsymptotic
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


/-- Auxiliary definition `phaseRootDeficitTarget` (phase root deficit target). -/
noncomputable def phaseRootDeficitTarget (n : ℕ) : ℝ :=
  (phaseNat n : ℝ) - (n : ℝ) / phaseRootCenter n

/-- Auxiliary definition `phaseRootScalarTerm` (phase root scalar term). -/
noncomputable def phaseRootScalarTerm (n : ℕ) : ℝ :=
  ((n : ℝ) * Real.log (n : ℝ) - n) / phaseRootCenter n + 1 -
    Real.log (phaseRootCenter n) +
    profileDeficitAffineA (phaseNat n) +
    profileDeficitAffineB (phaseNat n) * phaseRootDeficitTarget n

/-- Auxiliary definition `phaseRootSelectedDeficitTerm` (phase root selected deficit term). -/
noncomputable def phaseRootSelectedDeficitTerm (n : ℕ) : ℝ :=
  Real.log
      (profileDeficitPartition (phaseNat n)
        (profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n))) -
    profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n) *
      phaseRootDeficitTarget n

/-- Auxiliary definition `phaseRootAlgebraicCore` (phase root algebraic core). -/
noncomputable def phaseRootAlgebraicCore (n : ℕ) : ℝ :=
  phaseExpansionMain n +
    phaseRootDeficitTarget n *
      (profileDeficitAffineB (phaseNat n) - logOrder n) -
    phaseRootS0 n + 1 - Real.log (phaseRootCenter n)

theorem phaseRootDeficitTarget_eq {n : ℕ} (hn : PhaseDomain n) :
    phaseRootDeficitTarget n = 1 + 2 / q - phaseDelta n := by
  simpa [phaseRootDeficitTarget] using phaseRoot_target_identity hn

theorem unrestrictedPhaseObjective_center_div_decomposition {n : ℕ}
    (hn : PhaseDomain n) (hs0 : 0 < phaseRootS0 n) :
    unrestrictedPhaseObjective n (phaseRootCenter n) / phaseRootCenter n =
      phaseRootScalarTerm n + phaseRootSelectedDeficitTerm n := by
  have hnPos : 0 < n := lt_trans Nat.zero_lt_one hn.1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnPos.ne'
  have hc : phaseRootCenter n ≠ 0 :=
    div_ne_zero hn0 hs0.ne'
  rw [unrestrictedPhaseObjective, profileDualOptimalValue]
  unfold profileDualEntropyValue
  have ht :
      profileDualTilt (phaseNat n + 1)
          ((n : ℝ) / phaseRootCenter n) =
        profileDeficitAffineB (phaseNat n) -
          profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n) := by
    simp [profileDeficitTilt, phaseRootDeficitTarget]
  rw [ht, log_profileDualPartition_eq_deficitCentered]
  unfold phaseRootScalarTerm phaseRootSelectedDeficitTerm
  unfold phaseRootDeficitTarget
  field_simp [hc]
  ring

end

end Erdos625

end

end Papers.erdos_625
