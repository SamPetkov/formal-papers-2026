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

public import Papers.wow284.Basic
public import Papers.wow284.DiagonalizationEigenbasisData
public import Papers.wow284.DiagonalizationInverseData

/-!
# Exact integer and rational eigenbasis definitions for the 50-vertex graph

This module exposes the exact rational diagonalization data for the 50-vertex
Hoffman-Singleton distance matrix using balanced binary-tree lookup tables.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284

open Matrix Wow284.FastEval

/-- Exact integer eigenbasis matrix. -/
def eigenbasisInt : Matrix Vertex Vertex ℤ :=
  ofNatFun eigenbasisIntTree.get2

/-- Exact integer numerator of the inverse eigenbasis matrix. -/
def eigenbasisInvNumerator : Matrix Vertex Vertex ℤ :=
  ofNatFun eigenbasisInvNumeratorTree.get2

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
  ((1 : ℚ) / 250) • castMatrix eigenbasisInvNumerator

/-- Pure integer entry function for the scaled identity matrix. -/
def scaledIdentityFn (i j : ℕ) : ℤ :=
  if i = j then 250 else 0

/-- Integer scalar multiple of the identity matrix. -/
def scaledIdentityInt : Matrix Vertex Vertex ℤ :=
  fun i j => if i = j then 250 else 0

/-- Integer diagonal eigenvalue at index `j`. -/
def distanceDiagonalEntryInt (j : Vertex) : ℤ :=
  if j.val = 0 then 91 else if j.val < 29 then -4 else 1

/-- Pure `ℕ → ℤ` diagonal eigenvalue entry function. -/
def distanceDiagonalEntryFn (j : ℕ) : ℤ :=
  if j = 0 then 91 else if j < 29 then -4 else 1

/-- Integer diagonal matrix of distance eigenvalues. -/
def distanceDiagonalInt : Matrix Vertex Vertex ℤ :=
  diagonal distanceDiagonalEntryInt

/-- Rational diagonal eigenvalue at index `j`. -/
def distanceDiagonalEntry (j : Vertex) : ℚ := distanceDiagonalEntryInt j

/-- Rational diagonal matrix of distance eigenvalues. -/
def distanceDiagonal : Matrix Vertex Vertex ℚ := castMatrix distanceDiagonalInt

/-- Rational distance matrix of the graph. -/
def Dq : Matrix Vertex Vertex ℚ := castMatrix D

/-- Pure `ℕ → ℕ → ℤ` distance entry function for `D`. -/
def Dfn (u v : ℕ) : ℤ :=
  if u = v then 0 else if adjacentBool u v then 1 else 2

lemma D_eq_ofNatFun : D = ofNatFun (n := 50) Dfn := by
  ext u v
  simp only [D, ofNatFun, Dfn]
  by_cases huv : u = v
  · subst huv
    simp
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    by_cases hadj : Adjacent u v
    · have hb : adjacentBool u.val v.val = true := (adjacent_iff_bool u v).mp hadj
      simp [huv, hne, hadj, hb]
    · have hb : adjacentBool u.val v.val = false := by
        cases hc : adjacentBool u.val v.val
        · rfl
        · exact False.elim (hadj ((adjacent_iff_bool u v).mpr hc))
      simp [huv, hne, hadj, hb]

lemma scaledIdentityInt_eq_ofNatFun :
    scaledIdentityInt = ofNatFun (n := 50) scaledIdentityFn := by
  ext i j
  simp only [scaledIdentityInt, ofNatFun, scaledIdentityFn, Fin.ext_iff]

end Wow284

end

end Papers.wow284
