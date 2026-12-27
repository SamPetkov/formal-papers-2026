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

public import Papers.wow284.Induced40.DiagonalizationLeft
public import Papers.wow284.Induced40.DiagonalizationDistance

/-!
# Exact distance eigenvalue multiplicities for the 40-vertex graph

Verifies the multiplicities `{-5^18, 3^5, 0^16, 75^1}` of `distanceDiagonalInt`
via balanced-tree counting without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

open Wow284.FastEval

private lemma diag_eq_iff (v : ℤ) (j : Vertex) :
    distanceDiagonalInt j j = v ↔ decide (distanceDiagVecTree.get j.val = v) = true := by
  simp [distanceDiagonalInt, ofNatFun, distanceDiagonalIntFn]

theorem distance_diagonal_counts :
    (Finset.univ.filter fun j : Vertex => distanceDiagonalInt j j = -5).card = 18 ∧
    (Finset.univ.filter fun j : Vertex => distanceDiagonalInt j j = 3).card = 5 ∧
    (Finset.univ.filter fun j : Vertex => distanceDiagonalInt j j = 0).card = 16 ∧
    (Finset.univ.filter fun j : Vertex => distanceDiagonalInt j j = 75).card = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_filter_fin_eq_sumRangeNat _ (fun j => decide (distanceDiagVecTree.get j = (-5)))
      (diag_eq_iff (-5))]
    decide
  · rw [card_filter_fin_eq_sumRangeNat _ (fun j => decide (distanceDiagVecTree.get j = 3))
      (diag_eq_iff 3)]
    decide
  · rw [card_filter_fin_eq_sumRangeNat _ (fun j => decide (distanceDiagVecTree.get j = 0))
      (diag_eq_iff 0)]
    decide
  · rw [card_filter_fin_eq_sumRangeNat _ (fun j => decide (distanceDiagVecTree.get j = 75))
      (diag_eq_iff 75)]
    decide

end Wow284.Induced40

end

end Papers.wow284
