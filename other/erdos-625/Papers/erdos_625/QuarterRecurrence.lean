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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The quarter-neighbourhood recurrence

This file isolates the elementary recurrence in manuscript display (10.3a).
It is deterministic: no random-graph or colouring assertion is made here.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

/-- If every step retains at least one quarter of the preceding value after
the additive loss of one, then the value after `t` steps is bounded below by
`4⁻ᵗ s₀ - 1/3`.  This is the exact real-valued recurrence used in (10.3a). -/
theorem quarterRecurrence_lowerBound (s : ℕ → ℝ)
    (hstep : ∀ t : ℕ, (s t - 1) / 4 ≤ s (t + 1)) :
    ∀ t : ℕ, (4 : ℝ)⁻¹ ^ t * s 0 - 1 / 3 ≤ s t := by
  intro t
  induction t with
  | zero => norm_num
  | succ t ih =>
      calc
        (4 : ℝ)⁻¹ ^ (t + 1) * s 0 - 1 / 3 =
            (((4 : ℝ)⁻¹ ^ t * s 0 - 1 / 3) - 1) / 4 := by
              ring
        _ ≤ (s t - 1) / 4 := by linarith
        _ ≤ s (t + 1) := hstep t


end Erdos625

end

end Papers.erdos_625
