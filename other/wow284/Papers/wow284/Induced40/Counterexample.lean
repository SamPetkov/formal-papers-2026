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

public import Papers.wow284.Induced40.SpectralEndpoint

/-!
# Scoped exact counterexample certificate for the 40-vertex graph

This module pairs the two-sided invertible diagonalization of the semantic
distance matrix with a direct kernel proof that `-5` is the attained minimum
entry of the diagonal form, yielding the strict WOW-284 gap `6 + (-5) = 1`.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

open Matrix Wow284.FastEval

/-- Every diagonal entry of the exact rational diagonal form lies in the four
certified eigenspace values `{-5, 0, 3, 75}`. -/
theorem distance_diagonal_entry_cases (j : Vertex) :
    distanceDiagonalInt j j = -5 ∨
    distanceDiagonalInt j j = 0 ∨
    distanceDiagonalInt j j = 3 ∨
    distanceDiagonalInt j j = 75 := by
  have hall : ∀ j : Vertex,
      distanceDiagonalInt j j = -5 ∨ distanceDiagonalInt j j = 0 ∨
      distanceDiagonalInt j j = 3 ∨ distanceDiagonalInt j j = 75 := by
    refine forall_fin_of_allRange
      (fun j => decide (distanceDiagVecTree.get j = -5 ∨ distanceDiagVecTree.get j = 0 ∨
        distanceDiagVecTree.get j = 3 ∨ distanceDiagVecTree.get j = 75))
      _ ?_ (by decide)
    intro k hk
    simpa [distanceDiagonalInt, ofNatFun, distanceDiagonalIntFn] using of_decide_eq_true hk
  exact hall j

/-- The minimum entry of the exact diagonal form is `-5`, and it is attained. -/
theorem distance_diagonal_minimum_certificate :
    (∀ j : Vertex, (-5 : ℤ) ≤ distanceDiagonalInt j j) ∧
      ∃ j : Vertex, distanceDiagonalInt j j = -5 := by
  constructor
  · intro j
    rcases distance_diagonal_entry_cases j with h | h | h | h <;> omega
  · have hcard : (Finset.univ.filter fun j : Vertex =>
        distanceDiagonalInt j j = -5).card = 18 :=
      distance_diagonal_counts.1
    have hpos : 0 < (Finset.univ.filter fun j : Vertex =>
        distanceDiagonalInt j j = -5).card := by
      rw [hcard]
      norm_num
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- Precisely scoped spectral certificate: the semantic distance matrix is
similar, through a two-sided invertible rational change of basis, to the
displayed diagonal matrix, whose least diagonal entry is the attained value
`-5`.  This theorem deliberately states the exact finite diagonalization
certificate rather than invoking a separate generic `λ_min` API. -/
theorem exact_distance_diagonalization_minimum_certificate :
    eigenbasisInv * eigenbasis = (1 : Matrix Vertex Vertex ℚ) ∧
    eigenbasis * eigenbasisInv = (1 : Matrix Vertex Vertex ℚ) ∧
    eigenbasisInv * castMatrix D * eigenbasis = distanceDiagonal ∧
    (∀ j : Vertex, (-5 : ℤ) ≤ distanceDiagonalInt j j) ∧
    ∃ j : Vertex, distanceDiagonalInt j j = -5 := by
  exact ⟨eigenbasis_left_inverse, eigenbasis_right_inverse,
    semantic_distance_exact_diagonal_form,
    distance_diagonal_minimum_certificate.1,
    distance_diagonal_minimum_certificate.2⟩

/-- Public finite spectral certificate for the order-40 construction. It records
both inverse identities for the change of basis, the exact minimum of the
resulting diagonal form, and the previously assembled structural/spectral
endpoint with strict gap `6 + (-5) = 1`. -/
theorem exact_counterexample_certificate :
    eigenbasisInv * eigenbasis = (1 : Matrix Vertex Vertex ℚ) ∧
    eigenbasis * eigenbasisInv = (1 : Matrix Vertex Vertex ℚ) ∧
    (∀ j : Vertex, (-5 : ℤ) ≤ distanceDiagonalInt j j) ∧
    (∃ j : Vertex, distanceDiagonalInt j j = -5) ∧
    ((∀ v : Vertex, degree v = 6 ∧ dualDegree v = 6) ∧
      eigenbasisInv * castMatrix D * eigenbasis = distanceDiagonal ∧
      (Finset.univ.filter fun j : Vertex =>
        distanceDiagonalInt j j = -5).card = 18 ∧
      (Finset.univ.filter fun j : Vertex =>
        distanceDiagonalInt j j = 3).card = 5 ∧
      (Finset.univ.filter fun j : Vertex =>
        distanceDiagonalInt j j = 0).card = 16 ∧
      (Finset.univ.filter fun j : Vertex =>
        distanceDiagonalInt j j = 75).card = 1 ∧
      (0 : ℚ) < (6 : ℚ) + (-5)) := by
  exact ⟨eigenbasis_left_inverse, eigenbasis_right_inverse,
    distance_diagonal_minimum_certificate.1,
    distance_diagonal_minimum_certificate.2,
    counterexample_spectral_endpoint⟩

end Wow284.Induced40

end

end Papers.wow284
