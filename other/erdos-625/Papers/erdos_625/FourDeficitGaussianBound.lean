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

public import Papers.erdos_625.FourDeficitScoreConvergence
public import Papers.erdos_625.ColoringProfileDeficitScoreBounds
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section


/-- Each exact finite four-deficit residual score is bounded above by its
limiting Gaussian score. -/
theorem fourDeficitScore_le_fourGaussianScore
    (alpha : ℕ) (hAlpha : 5 < alpha) (i : Fin 4) :
    fourDeficitScore alpha i ≤ fourGaussianScore i := by
  have hDeficit : fourDeficit i ≤ 5 := by
    simp [fourDeficit]
    omega
  have hDeficitAlpha : fourDeficit i ≤ alpha := by omega
  have hAlphaPos : 0 < alpha := by omega
  have hlog := log_descFactorial_le_mul_log alpha (fourDeficit i)
    hDeficitAlpha hAlphaPos
  rw [fourDeficitScore, fourGaussianScore, ← fourDeficit_cast_eq_support]
  linarith

end

end Erdos625

end

end Papers.erdos_625
