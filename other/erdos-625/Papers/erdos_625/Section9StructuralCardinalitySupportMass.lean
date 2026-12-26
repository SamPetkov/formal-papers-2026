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

public import Papers.erdos_625.Section8ProfileSkeletonWeight
public import Papers.erdos_625.ProfileBlockCardinalityBound
public import Papers.erdos_625.Section9PositiveSupportMassBound
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section


theorem profileHighSkeleton_cardinality_and_support_mass_bounds
    {b n : ℕ} {k : ColoringProfile b}
    (row₀ : OrderedProfilePartition n k) (U : ℕ)
    (demand : ProfileCanonicalHighSkeleton k U) :
    Fintype.card (ProfileBlockIndex k) ≤ n ∧
      (positiveDemandSupport demand.val).card * U ≤ 2 * n := by
  constructor
  · exact card_profileBlockIndex_le_vertex_count_of_orderedProfilePartition row₀
  · calc
      (positiveDemandSupport demand.val).card * U ≤ 2 * totalDemand demand.val :=
        positiveDemandSupport_card_mul_cap_le_two_total demand.val U
          (canonicalDemandImage_high (profileBlockMargin k) (profileBlockMargin k) U demand)
      _ ≤ 2 * n := by
        apply Nat.mul_le_mul_left 2
        calc
          totalDemand demand.val ≤ ∑ q, profileBlockMargin k q :=
            profileHighSkeleton_totalDemand_le k U demand
          _ = ColoringProfile.vertexMass k := sum_profileBlockMargin_eq_vertexMass k
          _ = n := row₀.vertexMass_eq

end

end Erdos625

end

end Papers.erdos_625
