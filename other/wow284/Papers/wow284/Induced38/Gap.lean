module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

public import Mathlib

/-! Exact scalar sign certificate for the 38-vertex counterexample. -/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced38

theorem sqrt_seven_lt_eight_thirds :
    Real.sqrt 7 < (8 : ℝ) / 3 := by
  have hsquare : (Real.sqrt 7) ^ 2 = (7 : ℝ) := by
    exact Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
  nlinarith

theorem exact_wow_gap_positive :
    0 < (17 : ℝ) / 3 + (-3 - Real.sqrt 7) := by
  have h := sqrt_seven_lt_eight_thirds
  nlinarith

theorem least_target_above_shift :
    (-17 : ℝ) / 3 < -3 - Real.sqrt 7 := by
  have h := sqrt_seven_lt_eight_thirds
  nlinarith

end Wow284.Induced38

end

end Papers.wow284
