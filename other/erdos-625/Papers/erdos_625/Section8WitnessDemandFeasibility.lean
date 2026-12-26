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

public import Papers.erdos_625.ConfigurationModelProbability

/-!
# Section 8: prescribed-demand feasibility

A labelled prescribed-demand witness chooses pairwise disjoint row stubs in
every row class.  Consequently its total demand cannot exceed the ambient
row-stub mass.  This is the finite feasibility condition needed before
factorial cancellation in the canonical-event count.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

/-- Existence of a labelled prescribed-demand witness forces total demand not
to exceed the ambient row-stub mass. -/
theorem totalDemand_le_rowTotal_of_witness
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {demand : A → B → ℕ} {row : A → ℕ} {col : B → ℕ}
    (witness : PrescribedDemandWitness demand row col) :
    totalDemand demand ≤ ∑ a, row a := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hcard := card_iUnion_stubAllocation (witness.1 a)
  calc
    ∑ b, demand a b =
        (Finset.univ.biUnion (witness.1 a).val).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin (row a))).card := Finset.card_le_univ _
    _ = row a := by simp


end Erdos625

end

end Papers.erdos_625
