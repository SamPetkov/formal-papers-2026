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

/-! Scalar endpoint of the 40-vertex certificate. -/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

theorem exact_wow_gap : (6 : ℚ) + (-5) = 1 := by
  norm_num

theorem exact_wow_gap_positive : (0 : ℚ) < (6 : ℚ) + (-5) := by
  norm_num

end Wow284.Induced40

end

end Papers.wow284
