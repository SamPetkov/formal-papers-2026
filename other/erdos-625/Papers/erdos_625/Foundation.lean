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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalization foundation

This module establishes the namespace and records the manuscript constant and
target scale used throughout the formal proof.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

/-- The explicit constant in the Erdős 625 lower bound. -/
noncomputable def gapConstant : ℝ :=
  (Real.log 2) ^ 2 / 4 * Real.log (200 / 153 : ℝ)

/-- The explicit lower-bound constant is strictly positive. -/
theorem gapConstant_pos : 0 < gapConstant := by
  unfold gapConstant
  positivity

/-- The manuscript's asserted gap scale at `n`.  Its values at small `n` are
irrelevant to the eventual statement. -/
noncomputable def gapScale (n : ℕ) : ℝ :=
  gapConstant * (n : ℝ) / (Real.log (n : ℝ)) ^ 3

end Erdos625

end

end Papers.erdos_625
