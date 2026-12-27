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

public import Papers.wow284.Induced42.CertificateDefinitions
public import Papers.wow284.Induced42.LDLDataLowerA
public import Papers.wow284.Induced42.LDLDataLowerB

/-!
# Exact fraction-free Bareiss LDLᵀ definitions for Induced42

Stores the exact integer Bareiss leading minors `dPadTree` and lower-triangular
factor `BpadIntTree` (max entry ≤ 46 digits) and defines the unit lower-triangular
rational factor `Lpad`, its inverse `LpadInv`, and positive diagonal pivots `DeltaPad`.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced42

open Matrix Wow284.FastEval

/-- Padded matrix index type for the exact LDLᵀ certificate. -/
abbrev PadVertex := Fin 45

/-- Row-column coordinate map onto `PadVertex`. -/
def coordPad (r : Fin 9) (c : Fin 5) : PadVertex :=
  ⟨5 * r.val + c.val, by omega⟩

lemma coordPad_surj (v : PadVertex) :
    coordPad ⟨v.val / 5, by omega⟩ ⟨v.val % 5, Nat.mod_lt _ (by omega)⟩ = v := by
  apply Fin.ext
  simp [coordPad]
  omega

/-- Balanced tree of exact Bareiss leading principal minors `d_0, ..., d_n`. -/
def dPadTree : BTree ℤ :=
  .node 23
  (.node 11
    (.node 5
      (.node 2 (.b2 0 1 6) (.node 3 (.leaf 35) (.b2 3 170 825)))
      (.node 8
        (.node 6 (.leaf 3880) (.b2 6 17575 79420))
        (.node 9 (.leaf 300105) (.b2 9 1061100 3732480))))
    (.node 17
      (.node 14
        (.node 12 (.leaf 13122000) (.b2 12 42515280 152215200))
        (.node 15 (.leaf 499787820) (.b2 15 1624673700 5271076305)))
      (.node 20
        (.node 18 (.leaf 15171874190) (.b2 18 52693800555 166979939500))
        (.node 21 (.leaf 522457203125) (.b2 21 1629019218750 4432333984375)))))
  (.node 34
    (.node 28
      (.node 25
        (.b2 23 13183555000000 28550948250000)
        (.node 26 (.leaf 60765474000000) (.b2 26 163863735750000 385716656160000)))
      (.node 31
        (.node 29 (.leaf 770846297760000) (.b2 29 1450108915200000 3056053730400000))
        (.node 32 (.leaf 6621107733504000) (.b2 32 12916189186560000 23402649600000000))))
    (.node 40
      (.node 37
        (.node 35 (.leaf 44753687447040000) (.b2 35 92613187775692800 178415755724390400))
        (.node 38 (.leaf 317338101153792000) (.b2 38 575589138849792000 1156306776883200000)))
      (.node 43
        (.node 41
          (.leaf 2209869427507200000)
          (.b2 41 3886862539161600000 6817682276352000000))
        (.node 44
          (.leaf 6817682276352000000)
          (.b2 44 6817682276352000000 6817682276352000000)))))

/-- Balanced binary tree backing the lower-triangular Bareiss factor `B`. -/
def BpadIntTree : BTree (BTree ℤ) :=
  .node 22
  (.node 11
    (.node 5
      (.node 2
        (.b2 0 bpadRow0 bpadRow1)
        (.node 3 (.leaf bpadRow2) (.b2 3 bpadRow3 bpadRow4)))
      (.node 8
        (.node 6 (.leaf bpadRow5) (.b2 6 bpadRow6 bpadRow7))
        (.node 9 (.leaf bpadRow8) (.b2 9 bpadRow9 bpadRow10))))
    (.node 16
      (.node 13
        (.b2 11 bpadRow11 bpadRow12)
        (.node 14 (.leaf bpadRow13) (.b2 14 bpadRow14 bpadRow15)))
      (.node 19
        (.node 17 (.leaf bpadRow16) (.b2 17 bpadRow17 bpadRow18))
        (.node 20 (.leaf bpadRow19) (.b2 20 bpadRow20 bpadRow21)))))
  (.node 33
    (.node 27
      (.node 24
        (.b2 22 bpadRow22 bpadRow23)
        (.node 25 (.leaf bpadRow24) (.b2 25 bpadRow25 bpadRow26)))
      (.node 30
        (.node 28 (.leaf bpadRow27) (.b2 28 bpadRow28 bpadRow29))
        (.node 31 (.leaf bpadRow30) (.b2 31 bpadRow31 bpadRow32))))
    (.node 39
      (.node 36
        (.node 34 (.leaf bpadRow33) (.b2 34 bpadRow34 bpadRow35))
        (.node 37 (.leaf bpadRow36) (.b2 37 bpadRow37 bpadRow38)))
      (.node 42
        (.node 40 (.leaf bpadRow39) (.b2 40 bpadRow40 bpadRow41))
        (.node 43 (.leaf bpadRow42) (.b2 43 bpadRow43 bpadRow44)))))

/-- Pure `ℕ → ℕ → ℤ` entry function for the padded shifted matrix `MpadInt`. -/
def MpadIntFn (i j : ℕ) : ℤ :=
  if i < 42 ∧ j < 42 then
    (1 : ℤ) * DcertTree.get2 i j + (if i = j then 6 else 0)
  else
    if i = j then 1 else 0

/-- Padded integer shifted distance matrix. -/
def MpadInt : Matrix PadVertex PadVertex ℤ := ofNatFun MpadIntFn

/-- Cast a padded integer matrix to a rational matrix. -/
def castPadMatrix (M : Matrix PadVertex PadVertex ℤ) : Matrix PadVertex PadVertex ℚ :=
  M.map (Int.castRingHom ℚ)

lemma castPadMatrix_mul (M N : Matrix PadVertex PadVertex ℤ) :
    castPadMatrix (M * N) = castPadMatrix M * castPadMatrix N := Matrix.map_mul

lemma castPadMatrix_transpose (M : Matrix PadVertex PadVertex ℤ) :
    castPadMatrix M.transpose = (castPadMatrix M).transpose := rfl

lemma castPadMatrix_smul (a : ℤ) (M : Matrix PadVertex PadVertex ℤ) :
    castPadMatrix (a • M) = (a : ℚ) • castPadMatrix M := by
  ext i j
  change (((a * M i j : ℤ) : ℚ)) = (a : ℚ) * ((M i j : ℤ) : ℚ)
  rw [Int.cast_mul]

lemma castPadMatrix_one :
    castPadMatrix (1 : Matrix PadVertex PadVertex ℤ) =
      (1 : Matrix PadVertex PadVertex ℚ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [castPadMatrix]
  · simp [castPadMatrix, h]

/-- Integer shifted distance matrix `qD + pI`. -/
def McoreInt : Matrix Vertex Vertex ℤ :=
  fun i j => (1 : ℤ) * Dcert i j + (6 : ℤ) * (if i = j then 1 else 0)

/-- Rational shifted distance matrix `qD + pI`. -/
def Mcore : Matrix Vertex Vertex ℚ := McoreInt.map (Int.castRingHom ℚ)

/-- Padded rational shifted distance matrix. -/
def Mpad : Matrix PadVertex PadVertex ℚ := castPadMatrix MpadInt

/-- Unit lower-triangular rational Bareiss factor `L`. -/
def Lpad : Matrix PadVertex PadVertex ℚ :=
  bareissL (n := 45) BpadIntTree.getLower dPadTree.get

/-- Two-sided rational inverse `L⁻¹` of `Lpad`. -/
noncomputable def LpadInv : Matrix PadVertex PadVertex ℚ := Lpad⁻¹

/-- Positive rational Bareiss diagonal pivots `d_{k+1} / d_k`. -/
def pivotPad : PadVertex → ℚ := bareissPivot (n := 45) dPadTree.get

/-- Diagonal matrix of positive rational Bareiss pivots. -/
def DeltaPad : Matrix PadVertex PadVertex ℚ := bareissDelta (n := 45) dPadTree.get

lemma dPad_zero : dPadTree.get 0 = 1 := by decide

lemma dPad_pos : ∀ k : PadVertex, 0 < dPadTree.get (k.val + 1) := by
  refine forall_fin_of_allRange (fun k => decide (0 < dPadTree.get (k + 1))) _
    (fun _ h => of_decide_eq_true h) (by decide)

lemma Bpad_diag : ∀ k : PadVertex, BpadIntTree.getLower k.val k.val = dPadTree.get (k.val + 1) := by
  refine forall_fin_of_allRange
    (fun k => decide (BpadIntTree.getLower k k = dPadTree.get (k + 1))) _
    (fun _ h => of_decide_eq_true h) (by decide)

lemma Bpad_lower : ∀ i j : PadVertex, i < j → BpadIntTree.getLower i.val j.val = 0 := by
  intro i j hij
  exact BTree.getLower_eq_zero_of_lt BpadIntTree hij

lemma MpadIntFn_symm : ∀ i j : PadVertex, MpadIntFn i.val j.val = MpadIntFn j.val i.val := by
  refine forall_fin2_of_allRange
    (fun i j => decide (MpadIntFn i j = MpadIntFn j i)) _
    (fun _ _ h => of_decide_eq_true h) (by decide)

end Wow284.Induced42

end

end Papers.wow284
