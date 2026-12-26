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

public import Papers.erdos_625.ColoringProfileDeficitPartitionBounds
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Set

noncomputable section


theorem log_profileDeficitPartition_mem_Icc_gaussianEnvelope
    (alpha : ℕ) (halpha : 0 < alpha) {lambda M : ℝ}
    (hlambda : |lambda| ≤ M) :
    Real.log (profileDeficitPartition alpha lambda) ∈
      Icc 0
        (Real.log
          (Real.exp M +
            Real.exp (M ^ 2 / q) *
              (1 / (1 - Real.exp (-q / 4))))) := by
  constructor
  · exact Real.log_nonneg
      (one_le_profileDeficitPartition alpha halpha lambda)
  · exact Real.log_le_log
      (profileDeficitPartition_pos alpha lambda)
      (profileDeficitPartition_le_gaussianEnvelope alpha halpha hlambda)

end

end Erdos625

end

end Papers.erdos_625
