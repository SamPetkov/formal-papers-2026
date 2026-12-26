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

public import Papers.erdos_625.PhaseRootAlgebraicNoLogBound
public import Papers.erdos_625.PhaseRootCenterLogBound

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


theorem phaseRootAlgebraicCore_eq (n : ℕ) :
    phaseRootAlgebraicCore n =
      (phaseRootAlgebraicNoLog n - logOrder n) +
        (logOrder n - Real.log (phaseRootCenter n)) := by
  unfold phaseRootAlgebraicCore phaseRootAlgebraicNoLog
  ring

theorem phaseRootAlgebraicCore_isBigO :
    (fun n : ℕ ↦ phaseRootAlgebraicCore n)
      =O[atTop] (fun n : ℕ ↦ logLogOrder n) := by
  have h := phaseRootAlgebraicNoLog_sub_logOrder_isBigO.add
    logOrder_sub_log_phaseRootCenter_isBigO
  exact h.congr_left
    (fun n ↦ (phaseRootAlgebraicCore_eq n).symm)

end

end Erdos625

end

end Papers.erdos_625
