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

public import Papers.wow284.Induced38.CertificateDefinitions
public import Papers.wow284.Induced38.LDLDataLowerA
public import Papers.wow284.Induced38.LDLDataLowerB

/-!
# Exact fraction-free Bareiss LDLᵀ definitions for Induced38

Stores the exact integer Bareiss leading minors `dPadTree` and lower-triangular
factor `BpadIntTree` (max entry ≤ 46 digits) and defines the unit lower-triangular
rational factor `Lpad`, its inverse `LpadInv`, and positive diagonal pivots `DeltaPad`.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced38

open Matrix Wow284.FastEval

/-- Padded matrix index type for the exact LDLᵀ certificate. -/
abbrev PadVertex := Fin 40

/-- Row-column coordinate map onto `PadVertex`. -/
def coordPad (r : Fin 8) (c : Fin 5) : PadVertex :=
  ⟨5 * r.val + c.val, by omega⟩

lemma coordPad_surj (v : PadVertex) :
    coordPad ⟨v.val / 5, by omega⟩ ⟨v.val % 5, Nat.mod_lt _ (by omega)⟩ = v := by
  apply Fin.ext
  simp [coordPad]
  omega

/-- Balanced tree of exact Bareiss leading principal minors `d_0, ..., d_n`. -/
def dPadTree : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 17) (.node 3 (.leaf 280) (.b2 3 4103 51931)))
      (.node 7 (.b2 5 649880 6708349) (.node 8 (.leaf 64644398) (.b2 8 621989290 6315560108))))
    (.node 15
      (.node 12
        (.b2 10 57916010152 498374071712)
        (.node 13 (.leaf 4192412642182) (.b2 13 30363221184524 291723579255520)))
      (.node 17
        (.b2 15 2474961211275344 20049708930908608)
        (.node 18 (.leaf 160097440232774960) (.b2 18 1047594230145534232 9981220740991798544)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 68006622222154384264 554298079228561470032)
        (.node 23
          (.leaf 4717051234212470910616)
          (.b2 23 41151675665758048367588 233001239773827000378736)))
      (.node 27
        (.b2 25 802526134812712344636848 2865577892866438844966752)
        (.node 28
          (.leaf 4588090995026657661354368)
          (.b2 28 14783093051923840802267008 58481121415847593690285568))))
    (.node 35
      (.node 32
        (.b2 30 244490040817288272302477824 677107292442530659398563840)
        (.node 33
          (.leaf 220227846762979185865776640)
          (.b2 33 193648082445156247817732864 272140927659248162109174784)))
      (.node 38
        (.node 36
          (.leaf 710205234407153111554039808)
          (.b2 36 1804993570243155097822191616 3431234882204094556417605632))
        (.node 39
          (.leaf 833745980336435889631068160)
          (.b2 39 833745980336435889631068160 833745980336435889631068160)))))

/-- Balanced binary tree backing the lower-triangular Bareiss factor `B`. -/
def BpadIntTree : BTree (BTree ℤ) :=
  .node 20
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 bpadRow0 bpadRow1)
        (.node 3 (.leaf bpadRow2) (.b2 3 bpadRow3 bpadRow4)))
      (.node 7
        (.b2 5 bpadRow5 bpadRow6)
        (.node 8 (.leaf bpadRow7) (.b2 8 bpadRow8 bpadRow9))))
    (.node 15
      (.node 12
        (.b2 10 bpadRow10 bpadRow11)
        (.node 13 (.leaf bpadRow12) (.b2 13 bpadRow13 bpadRow14)))
      (.node 17
        (.b2 15 bpadRow15 bpadRow16)
        (.node 18 (.leaf bpadRow17) (.b2 18 bpadRow18 bpadRow19)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 bpadRow20 bpadRow21)
        (.node 23 (.leaf bpadRow22) (.b2 23 bpadRow23 bpadRow24)))
      (.node 27
        (.b2 25 bpadRow25 bpadRow26)
        (.node 28 (.leaf bpadRow27) (.b2 28 bpadRow28 bpadRow29))))
    (.node 35
      (.node 32
        (.b2 30 bpadRow30 bpadRow31)
        (.node 33 (.leaf bpadRow32) (.b2 33 bpadRow33 bpadRow34)))
      (.node 37
        (.b2 35 bpadRow35 bpadRow36)
        (.node 38 (.leaf bpadRow37) (.b2 38 bpadRow38 bpadRow39)))))

/-- Pure `ℕ → ℕ → ℤ` entry function for the padded shifted matrix `MpadInt`. -/
def MpadIntFn (i j : ℕ) : ℤ :=
  if i < 38 ∧ j < 38 then
    (3 : ℤ) * DcertTree.get2 i j + (if i = j then 17 else 0)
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

/-- Integer shifted distance matrix `3D + 17I` for order 38. -/
def M38Int : Matrix Vertex Vertex ℤ := shiftedCert

/-- Cast a 38×38 integer matrix to a rational matrix. -/
def castMatrix38 (M : Matrix Vertex Vertex ℤ) : Matrix Vertex Vertex ℚ :=
  M.map (Int.castRingHom ℚ)

/-- Rational shifted distance matrix `3D + 17I` for order 38. -/
def M38q : Matrix Vertex Vertex ℚ := castMatrix38 M38Int

/-- Positive integer Bareiss leading minors for the padded matrix. -/
def weightPadInt (i : PadVertex) : ℤ := dPadTree.get (i.val + 1)

/-- Padded rational shifted distance matrix. -/
def Mpad : Matrix PadVertex PadVertex ℚ := castPadMatrix MpadInt

/-- Unit lower-triangular rational Bareiss factor `L`. -/
def Lpad : Matrix PadVertex PadVertex ℚ :=
  bareissL (n := 40) BpadIntTree.getLower dPadTree.get

/-- Two-sided rational inverse `L⁻¹` of `Lpad`. -/
noncomputable def LpadInv : Matrix PadVertex PadVertex ℚ := Lpad⁻¹

/-- Positive rational Bareiss diagonal pivots `d_{k+1} / d_k`. -/
def pivotPad : PadVertex → ℚ := bareissPivot (n := 40) dPadTree.get

/-- Diagonal matrix of positive rational Bareiss pivots. -/
def DeltaPad : Matrix PadVertex PadVertex ℚ := bareissDelta (n := 40) dPadTree.get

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

end Wow284.Induced38

end

end Papers.wow284
