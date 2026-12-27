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

public import Papers.wow284.Induced42.LDLDefinitions

/-!
# Exact Bareiss LDLᵀ identity certificate for Induced42

Verifies `Lpad * DeltaPad * Lpad.transpose = Mpad` using exact fraction-free
Bareiss remainders without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced42

open Matrix Wow284.FastEval

private lemma ldl_slice_0 :
    ∀ (i j : PadVertex), 0 ≤ i.val → i.val < 11 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 0 11 (by decide)

private lemma ldl_slice_1 :
    ∀ (i j : PadVertex), 11 ≤ i.val → i.val < 22 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 11 11 (by decide)

private lemma ldl_slice_2 :
    ∀ (i j : PadVertex), 22 ≤ i.val → i.val < 33 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 22 11 (by decide)

private lemma ldl_slice_3 :
    ∀ (i j : PadVertex), 33 ≤ i.val → i.val < 45 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 33 12 (by decide)

theorem ldl_identity :
    Lpad * DeltaPad * Lpad.transpose = Mpad := by
  apply bareiss_ldl_eq_of_le MpadIntFn BpadIntTree.getLower dPadTree.get MpadIntFn_symm
  intro i j hji
  by_cases h1 : i.val < 11
  · exact ldl_slice_0 i j (by omega) h1 hji
  · by_cases h2 : i.val < 22
    · exact ldl_slice_1 i j (by omega) h2 hji
    · by_cases h3 : i.val < 33
      · exact ldl_slice_2 i j (by omega) h3 hji
      · exact ldl_slice_3 i j (by omega) i.isLt hji

end Wow284.Induced42

end

end Papers.wow284
