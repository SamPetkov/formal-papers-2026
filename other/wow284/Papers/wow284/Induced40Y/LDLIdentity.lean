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
# Exact Bareiss LDLᵀ identity certificate for Induced40Y

Verifies `Lpad * DeltaPad * Lpad.transpose = Mpad` using exact fraction-free
Bareiss remainders without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40Y

open Matrix Wow284.FastEval

private lemma ldl_slice_0 :
    ∀ (i j : PadVertex), 0 ≤ i.val → i.val < 10 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 0 10 (by decide)

private lemma ldl_slice_1 :
    ∀ (i j : PadVertex), 10 ≤ i.val → i.val < 20 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 10 10 (by decide)

private lemma ldl_slice_2 :
    ∀ (i j : PadVertex), 20 ≤ i.val → i.val < 30 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 20 10 (by decide)

private lemma ldl_slice_3 :
    ∀ (i j : PadVertex), 30 ≤ i.val → i.val < 40 → j.val ≤ i.val →
      (Lpad * DeltaPad * Lpad.transpose) i j = (MpadIntFn i.val j.val : ℚ) :=
  bareiss_ldl_rows_le MpadIntFn BpadIntTree.getLower dPadTree.get
    dPad_zero dPad_pos Bpad_lower 30 10 (by decide)

theorem ldl_identity :
    Lpad * DeltaPad * Lpad.transpose = Mpad := by
  apply bareiss_ldl_eq_of_le MpadIntFn BpadIntTree.getLower dPadTree.get MpadIntFn_symm
  intro i j hji
  by_cases h1 : i.val < 10
  · exact ldl_slice_0 i j (by omega) h1 hji
  · by_cases h2 : i.val < 20
    · exact ldl_slice_1 i j (by omega) h2 hji
    · by_cases h3 : i.val < 30
      · exact ldl_slice_2 i j (by omega) h3 hji
      · exact ldl_slice_3 i j (by omega) i.isLt hji

end Wow284.Induced40Y

end

end Papers.wow284
