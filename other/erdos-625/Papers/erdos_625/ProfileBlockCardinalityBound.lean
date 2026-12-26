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

public import Papers.erdos_625.ProfileOverlapCanonicalTable
public import Mathlib.Tactic

/-!
# Realized-profile block cardinality

This module proves the finite block-cardinality estimate used downstream.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625


/-- Any actually realized ordered profile has at most one block slot per
ambient vertex. -/
theorem card_profileBlockIndex_le_vertex_count_of_orderedProfilePartition
    {b n : ℕ} {k : ColoringProfile b}
    (row₀ : OrderedProfilePartition n k) :
    Fintype.card (ProfileBlockIndex k) ≤ n := by
  calc
    Fintype.card (ProfileBlockIndex k) =
        ∑ _q : ProfileBlockIndex k, 1 := by simp
    _ ≤ ∑ q : ProfileBlockIndex k, profileBlockMargin k q := by
      apply Finset.sum_le_sum
      intro q _hq
      change 1 ≤ (q.1 : ℕ)
      exact pos_of_mem_profileSizes (Multiset.mem_toFinset.mp q.1.property)
    _ = ColoringProfile.vertexMass k :=
      sum_profileBlockMargin_eq_vertexMass k
    _ = n := row₀.vertexMass_eq

end Erdos625

end

end Papers.erdos_625
