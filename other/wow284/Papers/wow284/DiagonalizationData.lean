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

public import Papers.wow284.DiagonalizationLeft
public import Papers.wow284.DiagonalizationDistance

/-!
# Exact distance eigenvalue multiplicities for the 50-vertex graph

Exposes the exact rational diagonalization used by the WOW-284 formalization
and checks its eigenvalue multiplicities `{91^1, (-4)^28, 1^21}`.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284

theorem distance_diagonal_counts :
    (Finset.univ.filter fun j : Vertex => distanceDiagonalEntry j = -4).card = 28 ∧
    (Finset.univ.filter fun j : Vertex => distanceDiagonalEntry j = 1).card = 21 ∧
    (Finset.univ.filter fun j : Vertex => distanceDiagonalEntry j = 91).card = 1 := by
  decide

end Wow284

end

end Papers.wow284
