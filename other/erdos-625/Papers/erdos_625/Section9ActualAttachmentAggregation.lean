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

public import Papers.erdos_625.Section9CanonicalPolymerAggregation
public import Mathlib.Tactic

/-!
# Section IX: literal attachment aggregation

This factors a uniform pointwise bound out of the exact attained-demand
attachment sum.  The left side remains the literal event-restricted
attachment sum, not the unrestricted polymer majorant.

The aggregation is kept at the literal event-restricted level.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section


/-- A uniform pointwise bound on the literal residual attachment factors out
of the exact attained-demand attachment sum. -/
theorem midpointCanonicalAttachmentSum_le_bare_mul
    {b n : ℕ} {k : ColoringProfile b}
    (row₀ : OrderedProfilePartition n k) (U : ℕ) (K : ENNReal)
    (hK : ∀ demand : ProfileCanonicalHighSkeleton k U,
      profileHighSkeletonAttachment row₀ U demand ≤ K) :
    midpointCanonicalAttachmentSum row₀ U ≤
      canonicalBareSkeletonSum k U * K := by
  unfold midpointCanonicalAttachmentSum canonicalBareSkeletonSum
  simp only [profileHighSkeletonContribution, profileHighSkeletonWeight]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro demand _
  exact mul_le_mul_right (hK demand) _

end

end Erdos625

end

end Papers.erdos_625
