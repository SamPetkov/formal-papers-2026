module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Full-Sequence Quantitative Gap Between the Chromatic and
Cochromatic Numbers of a Random Graph", Hexagon 2611.00562v1 (2026),
https://hexagonmath.org/2611.00562v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos625-formalization
(commit e9035271c5ccffa3ee351412b0864ed7017e1904).
-/

public import Papers.erdos_625.Section10QuarterDenseChain

/-!
# Section X: quarter-chain graph adapters

Small deterministic adapters connect the proved complement quarter-density
chain to the established greedy-colouring interface.

For exact-start subset selection, Mathlib already provides the exact statement
needed downstream:
`Finset.exists_subset_card_eq : s ≤ U.card -> ∃ S ⊆ U, S.card = s`.
This module deliberately does not duplicate that declaration.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

/-- A clique in the complement graph is an independent set in the original
graph, with the same vertex-set and pairwise quantifiers. -/
theorem isIndepSet_of_compl_isClique
    {V : Type*}
    (G : SimpleGraph V) (C : Finset V)
    (hClique : Gᶜ.IsClique (C : Set V)) :
    G.IsIndepSet (C : Set V) :=
  by simpa using hClique


end Erdos625

end

end Papers.erdos_625
