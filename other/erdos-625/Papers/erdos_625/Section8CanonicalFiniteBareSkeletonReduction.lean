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

public import Papers.erdos_625.Section8CanonicalThreeQuarterRho
public import Papers.erdos_625.Section8EncodedFullSupportCharge
public import Papers.erdos_625.Section8FiniteBareSkeletonReduction
public import Mathlib.Tactic

/-!
# Section VIII: canonical finite bare-skeleton reduction

This module specializes the proof-complete finite common-factor wrapper to the
actual profile high-skeleton weight and the canonical sum of all sixteen
three-quarter endpoint bases. It contains no endpoint transport or asymptotic
estimate.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section


/-- The actual profile high-skeleton weight is bounded by the realized-table
reference sum times the single canonical optional-deficit factor. -/
theorem sum_profileHighSkeletonWeight_le_canonicalDeficitFactor_mul_sum_W
    (alpha : Nat) (hAlpha : 5 < alpha) (hHigh : 8 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hcover : IsFourEndpointProfileCover alpha hAlpha k)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (hrho : fourEndpointThreeQuarterRho
      (Finset.univ.sum (profileBlockMargin k)) alpha hAlpha ≤ 1) :
    (∑ demand : ProfileCanonicalHighSkeleton k
        (fourEndpointLargestSize alpha hAlpha),
      profileHighSkeletonWeight k
        (fourEndpointLargestSize alpha hAlpha) demand) ≤
      (∑ L : ↥(fourEndpointRealizedFullTables alpha hAlpha k),
        fourEndpointW
          (Finset.univ.sum (profileBlockMargin k))
          alpha hAlpha k L.val) *
      (1 + ((alpha + 1 : Nat) : ENNReal) *
        fourEndpointThreeQuarterRho
          (Finset.univ.sum (profileBlockMargin k)) alpha hAlpha) ^
        fourEndpointTotalBlockCount alpha hAlpha k := by
  exact sum_profileCanonicalHighSkeleton_le_commonDeficitFactor_mul_sum_W
    (Finset.univ.sum (profileBlockMargin k)) alpha hAlpha k hcover slotIndex
    (profileHighSkeletonWeight k (fourEndpointLargestSize alpha hAlpha))
    (fourEndpointThreeQuarterRho
      (Finset.univ.sum (profileBlockMargin k)) alpha hAlpha)
    hrho
    (fun demand =>
      profileHighSkeletonWeight_le_fourEndpointEncodedFullSupportCharge
        alpha hAlpha hHigh k hcover slotIndex demand)
    (fun P cell =>
      threeQuarterCellBase_le_fourEndpointThreeQuarterRho
        (Finset.univ.sum (profileBlockMargin k)) alpha hAlpha
        cell.val.1.1 cell.val.2.1)


end

end Erdos625

end

end Papers.erdos_625
