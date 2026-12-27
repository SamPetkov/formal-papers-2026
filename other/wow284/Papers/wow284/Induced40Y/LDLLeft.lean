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

public import Papers.wow284.Induced40Y.LDLDefinitions

/-!
# Exact two-sided inverse of the unit lower-triangular Bareiss factor for Induced40Y
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40Y

open Matrix Wow284.FastEval

theorem lpad_left_inverse :
    LpadInv * Lpad = (1 : Matrix PadVertex PadVertex ℚ) :=
  bareissL_left_inv BpadIntTree.getLower dPadTree.get Bpad_lower Bpad_diag dPad_pos

theorem lpad_right_inverse :
    Lpad * LpadInv = (1 : Matrix PadVertex PadVertex ℚ) :=
  bareissL_right_inv BpadIntTree.getLower dPadTree.get Bpad_lower Bpad_diag dPad_pos

end Wow284.Induced40Y

end

end Papers.wow284
