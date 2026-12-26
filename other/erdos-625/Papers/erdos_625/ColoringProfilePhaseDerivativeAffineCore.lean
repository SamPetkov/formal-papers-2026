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

public import Papers.erdos_625.ColoringProfileDeficitDual
public import Papers.erdos_625.ColoringProfileFactorialBounds
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Set

noncomputable section


theorem abs_profileDeficitAffineCore_sub_quadratic_le
    (alpha : ℕ) (halpha : 0 < alpha) :
    |profileDeficitAffineA alpha +
          profileDeficitAffineB alpha * (alpha : ℝ) -
        (q / 2 * (alpha : ℝ) ^ 2 + (alpha : ℝ))| ≤
      factorialLogErrorBound alpha := by
  have hchoose : ((alpha.choose 2 : ℕ) : ℝ) =
      (alpha : ℝ) * ((alpha : ℝ) - 1) / 2 := by
    exact Nat.cast_choose_two ℝ alpha
  have hmain := abs_log_factorial_sub_factorialEntropyMain_le alpha
  rw [factorialEntropyMain_of_pos halpha] at hmain
  unfold profileDeficitAffineA profileDeficitAffineB coloringClassLogCost
  rw [show Real.log 2 = q from rfl, hchoose]
  rw [show
      -(Real.log (alpha.factorial : ℝ) +
          ((alpha : ℝ) * ((alpha : ℝ) - 1) / 2) * q) +
          (q * (alpha : ℝ) - q / 2 + Real.log (alpha : ℝ)) * (alpha : ℝ) -
          (q / 2 * (alpha : ℝ) ^ 2 + (alpha : ℝ)) =
        - (Real.log (alpha.factorial : ℝ) -
          ((alpha : ℝ) * Real.log (alpha : ℝ) - (alpha : ℝ))) by ring]
  simpa only [abs_neg] using hmain

end

end Erdos625

end

end Papers.erdos_625
