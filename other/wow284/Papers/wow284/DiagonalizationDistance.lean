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

public import Papers.wow284.DiagonalizationDefinitions

/-!
# Exact distance-matrix diagonalization certificate for the 50-vertex graph

Verifies `D * eigenbasisInt = eigenbasisInt * distanceDiagonalInt` via
balanced-tree matrix evaluation without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284

open Matrix Wow284.FastEval

private def rhsFn (i j : ℕ) : ℤ :=
  eigenbasisIntTree.get2 i j * distanceDiagonalEntryFn j

private lemma rhs_eq_ofNatFun :
    eigenbasisInt * distanceDiagonalInt = ofNatFun (n := 50) rhsFn := by
  ext i j
  simp only [Matrix.mul_apply, distanceDiagonalInt, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    eigenbasisInt, ofNatFun, rhsFn, distanceDiagonalEntryInt, distanceDiagonalEntryFn]

private lemma distance_diag_slice (lo len : ℕ)
    (h : allRange (fun i => allRange (fun j =>
      decide (sumRangeInt (fun k =>
        Dfn i k * eigenbasisIntTree.get2 k j) 0 50 = rhsFn i j)) 0 50) lo len = true) :
    ∀ (i j : Vertex), lo ≤ i.val → i.val < lo + len →
      (D * eigenbasisInt) i j = (eigenbasisInt * distanceDiagonalInt) i j := by
  rw [D_eq_ofNatFun, rhs_eq_ofNatFun, eigenbasisInt]
  exact matrix_mul_rows_of_allRange Dfn eigenbasisIntTree.get2 rhsFn lo len h

private lemma distance_diag_0 :
    ∀ (i j : Vertex), 0 ≤ i.val → i.val < 10 →
      (D * eigenbasisInt) i j = (eigenbasisInt * distanceDiagonalInt) i j :=
  distance_diag_slice 0 10 (by decide)

private lemma distance_diag_1 :
    ∀ (i j : Vertex), 10 ≤ i.val → i.val < 20 →
      (D * eigenbasisInt) i j = (eigenbasisInt * distanceDiagonalInt) i j :=
  distance_diag_slice 10 10 (by decide)

private lemma distance_diag_2 :
    ∀ (i j : Vertex), 20 ≤ i.val → i.val < 30 →
      (D * eigenbasisInt) i j = (eigenbasisInt * distanceDiagonalInt) i j :=
  distance_diag_slice 20 10 (by decide)

private lemma distance_diag_3 :
    ∀ (i j : Vertex), 30 ≤ i.val → i.val < 40 →
      (D * eigenbasisInt) i j = (eigenbasisInt * distanceDiagonalInt) i j :=
  distance_diag_slice 30 10 (by decide)

private lemma distance_diag_4 :
    ∀ (i j : Vertex), 40 ≤ i.val → i.val < 50 →
      (D * eigenbasisInt) i j = (eigenbasisInt * distanceDiagonalInt) i j :=
  distance_diag_slice 40 10 (by decide)

theorem distance_diagonalization_int :
    D * eigenbasisInt = eigenbasisInt * distanceDiagonalInt := by
  ext i j
  by_cases h1 : i.val < 10
  · exact distance_diag_0 i j (by omega) h1
  · by_cases h2 : i.val < 20
    · exact distance_diag_1 i j (by omega) h2
    · by_cases h3 : i.val < 30
      · exact distance_diag_2 i j (by omega) h3
      · by_cases h4 : i.val < 40
        · exact distance_diag_3 i j (by omega) h4
        · exact distance_diag_4 i j (by omega) i.isLt

theorem distance_diagonalization :
    Dq * eigenbasis = eigenbasis * distanceDiagonal := by
  change castMatrix D * castMatrix eigenbasisInt =
    castMatrix eigenbasisInt * castMatrix distanceDiagonalInt
  simpa only [← castMatrix_mul] using congrArg castMatrix distance_diagonalization_int

end Wow284

end

end Papers.wow284
