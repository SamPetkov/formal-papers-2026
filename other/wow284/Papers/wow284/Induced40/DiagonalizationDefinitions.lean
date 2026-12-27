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

public import Papers.wow284.Induced40.Basic
public import Papers.wow284.Induced40.DiagonalizationDcertData
public import Papers.wow284.Induced40.DiagonalizationEigenbasisData
public import Papers.wow284.Induced40.DiagonalizationInverseData

/-!
# Exact integer and rational diagonalization definitions for the 40-vertex graph

Exposes the exact integer and rational matrices for the 40-vertex `(6,5)`-cage
distance spectrum using balanced binary-tree lookup tables.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

open Matrix Wow284.FastEval

/-- Exact BFS integer distance matrix certificate. -/
def Dcert : Matrix Vertex Vertex ℤ := ofNatFun DcertTree.get2

/-- Exact integer eigenbasis matrix. -/
def eigenbasisInt : Matrix Vertex Vertex ℤ := ofNatFun eigenbasisIntTree.get2

/-- Exact integer numerator of the inverse eigenbasis matrix. -/
def eigenbasisInvNumerator : Matrix Vertex Vertex ℤ :=
  ofNatFun eigenbasisInvNumeratorTree.get2

/-- Balanced tree storing diagonal distance eigenvalues. -/
def distanceDiagVecTree : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 75 (-5)) (.node 3 (.leaf (-5)) (.b2 3 (-5) (-5))))
      (.node 7 (.b2 5 (-5) (-5)) (.node 8 (.leaf (-5)) (.b2 8 (-5) (-5)))))
    (.node 15
      (.node 12 (.b2 10 (-5) (-5)) (.node 13 (.leaf (-5)) (.b2 13 (-5) (-5))))
      (.node 17 (.b2 15 (-5) (-5)) (.node 18 (.leaf (-5)) (.b2 18 (-5) 3)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 3 3) (.node 23 (.leaf 3) (.b2 23 3 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Pure `ℕ → ℕ → ℤ` entry function for `distanceDiagonalInt`. -/
def distanceDiagonalIntFn (i j : ℕ) : ℤ :=
  if i = j then distanceDiagVecTree.get i else 0

/-- Integer diagonal matrix of distance eigenvalues. -/
def distanceDiagonalInt : Matrix Vertex Vertex ℤ :=
  ofNatFun distanceDiagonalIntFn

/-- Cast an integer matrix to a rational matrix. -/
def castMatrix (M : Matrix Vertex Vertex ℤ) : Matrix Vertex Vertex ℚ :=
  M.map (Int.castRingHom ℚ)

lemma castMatrix_mul (M N : Matrix Vertex Vertex ℤ) :
    castMatrix (M * N) = castMatrix M * castMatrix N := by
  exact Matrix.map_mul

/-- Exact rational eigenbasis matrix. -/
def eigenbasis : Matrix Vertex Vertex ℚ := castMatrix eigenbasisInt

/-- Exact rational inverse of `eigenbasis`. -/
def eigenbasisInv : Matrix Vertex Vertex ℚ :=
  ((1 : ℚ) / 600) • castMatrix eigenbasisInvNumerator

/-- Rational distance matrix of the graph. -/
def Dq : Matrix Vertex Vertex ℚ := castMatrix Dcert

/-- Rational diagonal matrix of distance eigenvalues. -/
def distanceDiagonal : Matrix Vertex Vertex ℚ := castMatrix distanceDiagonalInt

/-- Pure integer entry function for the scaled identity matrix. -/
def scaledIdentityFn (i j : ℕ) : ℤ :=
  if i = j then 600 else 0

/-- Integer scalar multiple of the identity matrix. -/
def scaledIdentityInt : Matrix Vertex Vertex ℤ :=
  fun i j => if i = j then 600 else 0

lemma scaledIdentityInt_eq_ofNatFun :
    scaledIdentityInt = ofNatFun (n := 40) scaledIdentityFn := by
  ext i j
  simp only [scaledIdentityInt, ofNatFun, scaledIdentityFn, Fin.ext_iff]

end Wow284.Induced40

end

end Papers.wow284
