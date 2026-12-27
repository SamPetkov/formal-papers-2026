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

public import Papers.wow284.Induced38.LDLIdentity
public import Papers.wow284.Induced38.LDLLeft

/-!
# Public LDL positivity and submatrix embedding data for Induced38
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced38

open Matrix Wow284.FastEval

theorem pivotPad_positive (i : PadVertex) : 0 < pivotPad i :=
  bareissPivot_pos dPadTree.get dPad_zero dPad_pos i

/-- Inclusion of `Vertex` into `PadVertex`. -/
def embedPad (v : Vertex) : PadVertex := ⟨v.val, by omega⟩

lemma embedPad_injective : Function.Injective embedPad := by
  intro u v h
  apply Fin.ext
  simpa [embedPad] using congrArg Fin.val h

lemma Mpad_submatrix : Mpad.submatrix embedPad embedPad = M38q := by
  ext i j
  simp only [Matrix.submatrix_apply, Mpad, M38q, castPadMatrix, castMatrix38,
    Matrix.map_apply, Int.coe_castRingHom, MpadInt, M38Int, shiftedCert, Dcert,
    ofNatFun, MpadIntFn, embedPad, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Fin.ext_iff]
  have hi : i.val < 38 := i.isLt
  have hj : j.val < 38 := j.isLt
  simp [hi, hj]

theorem weightPadInt_positive : ∀ i : PadVertex, 0 < weightPadInt i :=
  dPad_pos

lemma M38Int_eq_shiftedCert : M38Int = shiftedCert := rfl

end Wow284.Induced38

end

end Papers.wow284
