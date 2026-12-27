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
# Exact left and right inverse certificates for the 50-vertex eigenbasis

Verifies `eigenbasisInvNumerator * eigenbasisInt = 250 • I` via balanced-tree
matrix evaluation without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284

open Matrix Wow284.FastEval

private lemma eigenbasis_left_slice (lo len : ℕ)
    (h : allRange (fun i => allRange (fun j =>
      decide (sumRangeInt (fun k =>
        eigenbasisInvNumeratorTree.get2 i k * eigenbasisIntTree.get2 k j) 0 50 =
        scaledIdentityFn i j)) 0 50) lo len = true) :
    ∀ (i j : Vertex), lo ≤ i.val → i.val < lo + len →
      (eigenbasisInvNumerator * eigenbasisInt) i j = scaledIdentityInt i j := by
  rw [eigenbasisInvNumerator, eigenbasisInt, scaledIdentityInt_eq_ofNatFun]
  exact matrix_mul_rows_of_allRange eigenbasisInvNumeratorTree.get2 eigenbasisIntTree.get2
    scaledIdentityFn lo len h

private lemma eigenbasis_left_0 :
    ∀ (i j : Vertex), 0 ≤ i.val → i.val < 10 →
      (eigenbasisInvNumerator * eigenbasisInt) i j = scaledIdentityInt i j :=
  eigenbasis_left_slice 0 10 (by decide)

private lemma eigenbasis_left_1 :
    ∀ (i j : Vertex), 10 ≤ i.val → i.val < 20 →
      (eigenbasisInvNumerator * eigenbasisInt) i j = scaledIdentityInt i j :=
  eigenbasis_left_slice 10 10 (by decide)

private lemma eigenbasis_left_2 :
    ∀ (i j : Vertex), 20 ≤ i.val → i.val < 30 →
      (eigenbasisInvNumerator * eigenbasisInt) i j = scaledIdentityInt i j :=
  eigenbasis_left_slice 20 10 (by decide)

private lemma eigenbasis_left_3 :
    ∀ (i j : Vertex), 30 ≤ i.val → i.val < 40 →
      (eigenbasisInvNumerator * eigenbasisInt) i j = scaledIdentityInt i j :=
  eigenbasis_left_slice 30 10 (by decide)

private lemma eigenbasis_left_4 :
    ∀ (i j : Vertex), 40 ≤ i.val → i.val < 50 →
      (eigenbasisInvNumerator * eigenbasisInt) i j = scaledIdentityInt i j :=
  eigenbasis_left_slice 40 10 (by decide)

theorem eigenbasis_left_inverse_scaled :
    eigenbasisInvNumerator * eigenbasisInt = scaledIdentityInt := by
  ext i j
  by_cases h1 : i.val < 10
  · exact eigenbasis_left_0 i j (by omega) h1
  · by_cases h2 : i.val < 20
    · exact eigenbasis_left_1 i j (by omega) h2
    · by_cases h3 : i.val < 30
      · exact eigenbasis_left_2 i j (by omega) h3
      · by_cases h4 : i.val < 40
        · exact eigenbasis_left_3 i j (by omega) h4
        · exact eigenbasis_left_4 i j (by omega) i.isLt

theorem eigenbasis_left_inverse :
    eigenbasisInv * eigenbasis = (1 : Matrix Vertex Vertex ℚ) := by
  change (((1 : ℚ) / 250) • castMatrix eigenbasisInvNumerator) *
    castMatrix eigenbasisInt = 1
  rw [Matrix.smul_mul, ← castMatrix_mul, eigenbasis_left_inverse_scaled]
  ext i j
  by_cases h : i = j
  · subst j
    simp [castMatrix, scaledIdentityInt]
  · simp [castMatrix, scaledIdentityInt, h]

theorem eigenbasis_right_inverse :
    eigenbasis * eigenbasisInv = (1 : Matrix Vertex Vertex ℚ) := by
  exact mul_eq_one_comm.mp eigenbasis_left_inverse

end Wow284

end

end Papers.wow284
