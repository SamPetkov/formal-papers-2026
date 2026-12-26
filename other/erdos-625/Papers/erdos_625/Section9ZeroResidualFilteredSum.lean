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

public import Papers.erdos_625.Section9ZeroResidualMatchingAttachment
public import Papers.erdos_625.Section9CanonicalRawTwoRegimeSplit
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section


theorem sum_zeroResidual_canonicalDemandRawAttachmentTerm_eq_bare
    {b n : ℕ} {k : ColoringProfile b}
    (row₀ : OrderedProfilePartition n k) (U : ℕ)
    (hcap : ∀ a : ProfileBlockIndex k, profileBlockMargin k a ≤ U) :
    (∑ demand ∈ (Finset.univ.filter fun demand :
        ProfileCanonicalHighSkeleton k U =>
          canonicalDemandResidualTotal (profileBlockMargin k)
            (profileBlockMargin k) U demand = 0),
      canonicalDemandRawAttachmentTerm (profileBlockMargin k)
        (profileBlockMargin k) U (profileBlockMargin_total_eq_self row₀) demand) =
    ∑ demand ∈ (Finset.univ.filter fun demand :
        ProfileCanonicalHighSkeleton k U =>
          canonicalDemandResidualTotal (profileBlockMargin k)
            (profileBlockMargin k) U demand = 0),
      (canonicalDemandLocalReward demand : ENNReal) *
        labelledWitnessIncidence demand.val (profileBlockMargin k)
          (profileBlockMargin k) := by
  apply Finset.sum_congr rfl
  intro demand hdemand
  exact canonicalDemandRawAttachmentTerm_eq_bare_of_residualTotal_zero_of_matching
    (profileBlockMargin k) (profileBlockMargin k) U
    (profileBlockMargin_total_eq_self row₀) demand
    (Finset.mem_filter.mp hdemand).2
    (profileHighSkeleton_positiveSupport_isBipartiteMatching k U hcap demand)

end

end Erdos625

end

end Papers.erdos_625
