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

public import Papers.erdos_625.Section8ProfilePartialAggregateWeight
public import Papers.erdos_625.Section8AttainedAllDeficitReindexing
public import Papers.erdos_625.Section8PartialCellPhysicalFibre
public import Mathlib.Tactic

/-!
# Section VIII: attained four-endpoint partial aggregate weight

This file contains the exact finite bridge from one attained canonical
four-endpoint high demand to the native support/deficit aggregate weight.
It does not state a global skeleton sum, endpoint transport estimate, or
asymptotic conclusion.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section


/-- The positive actual-block support and its transported abstract
four-endpoint support are exactly equivalent. -/
private noncomputable def fourEndpointDemandSupportEquiv
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha)) :
    {e // e ∈ positiveDemandSupport demand.val} ≃
      {e // e ∈ (fourEndpointDemandBlockPairing
        alpha hAlpha k hcover slotIndex demand).val.edges} where
  toFun e := by
    refine ⟨(fourEndpointAtomOfProfileBlock
        alpha hAlpha k hcover slotIndex e.val.1,
      fourEndpointAtomOfProfileBlock
        alpha hAlpha k hcover slotIndex e.val.2), ?_⟩
    change
      (fourEndpointAtomOfProfileBlock
          alpha hAlpha k hcover slotIndex e.val.1,
        fourEndpointAtomOfProfileBlock
          alpha hAlpha k hcover slotIndex e.val.2) ∈
        fourEndpointDemandBlockEdges
          alpha hAlpha k hcover slotIndex demand
    rw [fourEndpointDemandBlockEdges, Finset.mem_image]
    exact ⟨e.val, e.property, rfl⟩
  invFun e := by
    refine ⟨(fourEndpointActualBlockOfAtom
        alpha hAlpha k slotIndex e.val.1,
      fourEndpointActualBlockOfAtom
        alpha hAlpha k slotIndex e.val.2), ?_⟩
    apply (mem_fourEndpointDemandBlockEdges_iff
      alpha hAlpha k hcover slotIndex demand e.val).mp
    change e.val ∈ fourEndpointDemandBlockEdges
      alpha hAlpha k hcover slotIndex demand
    exact e.property
  left_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · exact fourEndpointActualBlock_atomOfProfileBlock
        alpha hAlpha k hcover slotIndex e.val.1
    · exact fourEndpointActualBlock_atomOfProfileBlock
        alpha hAlpha k hcover slotIndex e.val.2
  right_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · exact fourEndpointAtomOfProfileBlock_actualBlock
        alpha hAlpha k hcover slotIndex e.val.1
    · exact fourEndpointAtomOfProfileBlock_actualBlock
        alpha hAlpha k hcover slotIndex e.val.2

private theorem supportEquiv_actualBlock_fst
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha))
    (e : {e // e ∈ positiveDemandSupport demand.val}) :
    fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex
        ((fourEndpointDemandSupportEquiv
          alpha hAlpha k hcover slotIndex demand e).val.1) =
      e.val.1 := by
  change
    fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex
        (fourEndpointAtomOfProfileBlock
          alpha hAlpha k hcover slotIndex e.val.1) =
      e.val.1
  exact fourEndpointActualBlock_atomOfProfileBlock
    alpha hAlpha k hcover slotIndex e.val.1

private theorem supportEquiv_actualBlock_snd
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha))
    (e : {e // e ∈ positiveDemandSupport demand.val}) :
    fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex
        ((fourEndpointDemandSupportEquiv
          alpha hAlpha k hcover slotIndex demand e).val.2) =
      e.val.2 := by
  change
    fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex
        (fourEndpointAtomOfProfileBlock
          alpha hAlpha k hcover slotIndex e.val.2) =
      e.val.2
  exact fourEndpointActualBlock_atomOfProfileBlock
    alpha hAlpha k hcover slotIndex e.val.2

private theorem supportEquiv_rowMargin
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha))
    (e : {e // e ∈ positiveDemandSupport demand.val}) :
    profileBlockMargin k e.val.1 =
      fourEndpointSize alpha hAlpha
        ((fourEndpointDemandSupportEquiv
          alpha hAlpha k hcover slotIndex demand e).val.1).1 := by
  have h := profileBlockMargin_fourEndpointActualBlockOfAtom
    alpha hAlpha k slotIndex
      ((fourEndpointDemandSupportEquiv
        alpha hAlpha k hcover slotIndex demand e).val.1)
  rw [supportEquiv_actualBlock_fst
    alpha hAlpha k hcover slotIndex demand e] at h
  exact h

private theorem supportEquiv_columnMargin
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha))
    (e : {e // e ∈ positiveDemandSupport demand.val}) :
    profileBlockMargin k e.val.2 =
      fourEndpointSize alpha hAlpha
        ((fourEndpointDemandSupportEquiv
          alpha hAlpha k hcover slotIndex demand e).val.2).1 := by
  have h := profileBlockMargin_fourEndpointActualBlockOfAtom
    alpha hAlpha k slotIndex
      ((fourEndpointDemandSupportEquiv
        alpha hAlpha k hcover slotIndex demand e).val.2)
  rw [supportEquiv_actualBlock_snd
    alpha hAlpha k hcover slotIndex demand e] at h
  exact h

private theorem supportEquiv_cellMultiplicity
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha))
    (e : {e // e ∈ positiveDemandSupport demand.val}) :
    fourEndpointCellMultiplicityOfDeficit alpha hAlpha
        (fourEndpointDemandBlockPairing
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandDeficit
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandSupportEquiv
          alpha hAlpha k hcover slotIndex demand e) =
      demand.val e.val.1 e.val.2 := by
  have h := fourEndpointCellMultiplicity_demandDeficit_eq
    alpha hAlpha k hcover slotIndex demand
      (fourEndpointDemandSupportEquiv
        alpha hAlpha k hcover slotIndex demand e)
  rw [supportEquiv_actualBlock_fst
      alpha hAlpha k hcover slotIndex demand e,
    supportEquiv_actualBlock_snd
      alpha hAlpha k hcover slotIndex demand e] at h
  exact h

private theorem matchingDemandCellSelectionProduct_eq_fourEndpoint
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha)) :
    matchingDemandCellSelectionProduct demand.val
        (profileBlockMargin k) (profileBlockMargin k) =
      fourEndpointPartialCellSelectionProduct alpha hAlpha
        (fourEndpointDemandBlockPairing
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandDeficit
          alpha hAlpha k hcover slotIndex demand) := by
  classical
  unfold matchingDemandCellSelectionProduct
    fourEndpointPartialCellSelectionProduct
  apply Fintype.prod_equiv
    (fourEndpointDemandSupportEquiv
      alpha hAlpha k hcover slotIndex demand)
  intro e
  rw [supportEquiv_rowMargin
      alpha hAlpha k hcover slotIndex demand e,
    supportEquiv_columnMargin
      alpha hAlpha k hcover slotIndex demand e,
    supportEquiv_cellMultiplicity
      alpha hAlpha k hcover slotIndex demand e]

private theorem matchingDemandCellFactorialProduct_eq_fourEndpoint
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha)) :
    matchingDemandCellFactorialProduct demand.val =
      fourEndpointPartialCellFactorialProduct alpha hAlpha
        (fourEndpointDemandBlockPairing
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandDeficit
          alpha hAlpha k hcover slotIndex demand) := by
  classical
  unfold matchingDemandCellFactorialProduct
    fourEndpointPartialCellFactorialProduct
  apply Fintype.prod_equiv
    (fourEndpointDemandSupportEquiv
      alpha hAlpha k hcover slotIndex demand)
  intro e
  rw [supportEquiv_cellMultiplicity
    alpha hAlpha k hcover slotIndex demand e]

private theorem canonicalDemandLocalReward_eq_fourEndpoint
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha)) :
    (canonicalDemandLocalReward demand : ENNReal) =
      fourEndpointPartialRewardProduct alpha hAlpha
        (fourEndpointDemandBlockPairing
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandDeficit
          alpha hAlpha k hcover slotIndex demand) := by
  classical
  unfold canonicalDemandLocalReward fourEndpointPartialRewardProduct
  rw [Nat.cast_prod]
  calc
    (∏ e ∈ positiveDemandSupport demand.val,
        (localSignRewardNat (demand.val e.1 e.2) : ENNReal)) =
        ∏ e : {e // e ∈ positiveDemandSupport demand.val},
          (localSignRewardNat (demand.val e.val.1 e.val.2) : ENNReal) := by
      symm
      rw [show
        (Finset.univ :
          Finset {e // e ∈ positiveDemandSupport demand.val}) =
            (positiveDemandSupport demand.val).attach by
        ext e
        simp]
      rw [Finset.prod_attach
        (s := positiveDemandSupport demand.val)
        (f := fun e =>
          (localSignRewardNat (demand.val e.1 e.2) : ENNReal))]
    _ = ∏ e :
          {e // e ∈ (fourEndpointDemandBlockPairing
            alpha hAlpha k hcover slotIndex demand).val.edges},
          (localSignRewardNat
            (fourEndpointCellMultiplicityOfDeficit alpha hAlpha
              (fourEndpointDemandBlockPairing
                alpha hAlpha k hcover slotIndex demand)
              (fourEndpointDemandDeficit
                alpha hAlpha k hcover slotIndex demand) e) : ENNReal) := by
      apply Fintype.prod_equiv
        (fourEndpointDemandSupportEquiv
          alpha hAlpha k hcover slotIndex demand)
      intro e
      rw [supportEquiv_cellMultiplicity
        alpha hAlpha k hcover slotIndex demand e]

private theorem totalDemand_eq_fourEndpointPartialTotalMultiplicity
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha)) :
    totalDemand demand.val =
      fourEndpointPartialTotalMultiplicity alpha hAlpha
        (fourEndpointDemandBlockPairing
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandDeficit
          alpha hAlpha k hcover slotIndex demand) := by
  classical
  have hsupport :
      totalDemand demand.val =
        ∑ e : {e // e ∈ positiveDemandSupport demand.val},
          demand.val e.val.1 e.val.2 := by
    unfold totalDemand
    rw [show
      (Finset.univ :
        Finset {e // e ∈ positiveDemandSupport demand.val}) =
          (positiveDemandSupport demand.val).attach by
      ext e
      simp]
    rw [Finset.sum_attach
      (s := positiveDemandSupport demand.val)
      (f := fun e => demand.val e.1 e.2)]
    rw [← Fintype.sum_prod_type']
    unfold positiveDemandSupport
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _he hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact not_ne_iff.mp hnot
  rw [hsupport]
  unfold fourEndpointPartialTotalMultiplicity
  apply Fintype.sum_equiv
    (fourEndpointDemandSupportEquiv
      alpha hAlpha k hcover slotIndex demand)
  intro e
  rw [supportEquiv_cellMultiplicity
    alpha hAlpha k hcover slotIndex demand e]

private theorem profileHighSkeletonWitnessWeight_eq_fourEndpointPartialAtomWeight
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha)) :
    profileHighSkeletonWitnessWeight k
        (fourEndpointLargestSize alpha hAlpha) demand =
      fourEndpointPartialAtomWeight
        (Finset.univ.sum (profileBlockMargin k))
        alpha hAlpha
        (fourEndpointDemandBlockPairing
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandDeficit
          alpha hAlpha k hcover slotIndex demand) := by
  unfold profileHighSkeletonWitnessWeight
    fourEndpointPartialAtomWeight
  rw [canonicalDemandLocalReward_eq_fourEndpoint
      alpha hAlpha k hcover slotIndex demand,
    totalDemand_eq_fourEndpointPartialTotalMultiplicity
      alpha hAlpha k hcover slotIndex demand]

/-- The bare weight of one attained four-endpoint demand is exactly the
aggregate weight of its literal partial-cell fibre, indexed by its transported
block pairing and canonical deficit vector. -/
theorem profileHighSkeletonWeight_eq_fourEndpointPartialAggregateWeight
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (demand : ProfileCanonicalHighSkeleton k
      (fourEndpointLargestSize alpha hAlpha)) :
    profileHighSkeletonWeight k
        (fourEndpointLargestSize alpha hAlpha) demand =
      fourEndpointPartialAggregateWeight
        (Finset.univ.sum (profileBlockMargin k))
        alpha hAlpha
        (fourEndpointDemandBlockPairing
          alpha hAlpha k hcover slotIndex demand)
        (fourEndpointDemandDeficit
          alpha hAlpha k hcover slotIndex demand) := by
  rw [profileHighSkeletonWeight_eq_matchingDemandCellAggregateWeight_of_cap
    k (fourEndpointLargestSize alpha hAlpha)
      (profileBlockMargin_le_fourEndpointLargest_of_cover
        alpha hAlpha k hcover) demand]
  unfold matchingDemandCellAggregateWeight
    fourEndpointPartialAggregateWeight
  rw [matchingDemandCellSelectionProduct_eq_fourEndpoint
      alpha hAlpha k hcover slotIndex demand,
    matchingDemandCellFactorialProduct_eq_fourEndpoint
      alpha hAlpha k hcover slotIndex demand,
    profileHighSkeletonWitnessWeight_eq_fourEndpointPartialAtomWeight
      alpha hAlpha k hcover slotIndex demand]

end

end Erdos625

end

end Papers.erdos_625
