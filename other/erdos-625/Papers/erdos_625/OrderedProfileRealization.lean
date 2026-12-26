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

public import Papers.erdos_625.OrderedSignedProfileBridge

/-!
# Ordered realization of a finite coloring profile

This module supplies the deterministic feasibility direction for an ordered
profile partition.  It includes the empty vertex set and profiles with no
block slots: the sigma type may be empty, and the finite-cardinality
equivalence still gives the required realization exactly when the displayed
mass identity holds.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section


/-- A profile whose vertex mass is exactly `n` admits an ordered partition of
`Fin n` with the prescribed block-slot margins. -/
theorem nonempty_orderedProfilePartition_of_vertexMass
    {b n : Nat} (k : ColoringProfile b)
    (hmass : ColoringProfile.vertexMass k = n) :
    Nonempty (OrderedProfilePartition n k) := by
  refine ⟨(fixedFiberLabelingWithOrdersEquiv (profileBlockMargin k)
    (Fintype.equivOfCardEq ?_)).1⟩
  rw [Fintype.card_fin, Fintype.card_sigma]
  simpa using (hmass.symm.trans (sum_profileBlockMargin_eq_vertexMass k).symm)

end

end Erdos625

end

end Papers.erdos_625
