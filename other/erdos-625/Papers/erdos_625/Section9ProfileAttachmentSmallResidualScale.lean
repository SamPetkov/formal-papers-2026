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

public import Papers.erdos_625.Section9ResidualRegimeScaleAdapters
public import Papers.erdos_625.Section8ProfileSkeletonWeight

/-!
# Section IX: attained-profile small-residual attachment scale

This module applies the deterministic small-mass numerator estimate directly
to the literal capped/no-return attachment of one attained profile skeleton.
It deliberately does not replace that attachment by the unrestricted polymer
majorant and does not cancel any skeleton prefactor.

The estimate is specialized directly to the attained-profile attachment.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section


/-- For one attained profile high skeleton, the literal capped/no-return
attachment is at most the manuscript small-residual exponential scale. -/
theorem profileHighSkeletonAttachment_le_smallResidualExpScale
    {b n : ℕ} {k : ColoringProfile b}
    (row0 : OrderedProfilePartition n k)
    (U : ℕ)
    (hcap : ∀ a : ProfileBlockIndex k, profileBlockMargin k a ≤ U)
    (demand : ProfileCanonicalHighSkeleton k U)
    (L C : ℝ)
    (hL : 0 < L)
    (hC : 0 ≤ C)
    (hU : (U : ℝ) ≤ C * L)
    (hm :
      (canonicalDemandResidualTotal
        (profileBlockMargin k) (profileBlockMargin k) U demand : ℝ) ≤
        (n : ℝ) / L ^ 6) :
    profileHighSkeletonAttachment row0 U demand ≤
      ENNReal.ofReal
        (Real.exp ((C * Real.log 2 / 2) * ((n : ℝ) / L ^ 5))) := by
  let witness := canonicalDemandReferenceWitness
    (profileBlockMargin k) (profileBlockMargin k) U demand
  have hmatching :
      IsBipartiteMatching (positiveDemandSupport demand.val) :=
    profileHighSkeleton_positiveSupport_isBipartiteMatching k U hcap demand
  have htotal :
      (∑ a, residualRowDegree witness a) =
        ∑ a, residualColumnDegree witness a :=
    sum_residualRowDegree_eq_sum_residualColumnDegree
      (profileBlockMargin_total_eq_self row0) witness
  have hsmall :
      residualActualAttachmentNumerator
          (positiveDemandSupport demand.val) (U / 2)
          (residualRowDegree witness) (residualColumnDegree witness) htotal ≤
        (2 : ENNReal) ^
          (U * canonicalDemandResidualTotal
            (profileBlockMargin k) (profileBlockMargin k) U demand / 2) :=
    residualActualAttachmentNumerator_le_two_pow_of_small_mass
      (positiveDemandSupport demand.val) (U / 2) U
      (canonicalDemandResidualTotal
        (profileBlockMargin k) (profileBlockMargin k) U demand)
      (residualRowDegree witness) (residualColumnDegree witness)
      htotal hmatching rfl (by
        simp only [canonicalDemandResidualTotal, witness])
  have hscale := smallResidual_two_pow_le_exp_scale
    (n : ℝ) L C U
    (canonicalDemandResidualTotal
      (profileBlockMargin k) (profileBlockMargin k) U demand)
    (Nat.cast_nonneg n) hL hC hU hm
  unfold profileHighSkeletonAttachment
  exact hsmall.trans hscale

end

end Erdos625

end

end Papers.erdos_625
