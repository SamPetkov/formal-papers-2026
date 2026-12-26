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

public import Papers.erdos_625.Section8UnlabelledTypedSkeleton
public import Mathlib.Tactic

/-!
# Section VIII: weighted reindexing through the physical skeleton fibre

This is only a finite-equivalence reindexing statement. It makes no probability
claim and introduces no quotient multiplicity beyond the already constructed
equivalence.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section

/-- Reindex a physical-skeleton weight from literal typed partial matchings
through the exact equivalence with the prescribed type-table fibre. -/
theorem sum_typedPartialMatching_skeletonWeight_eq_sum_unlabelledSkeletonFibre
    {I J R : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [AddCommMonoid R]
    (L : I -> J -> Nat) (k : I -> Nat) (ell : J -> Nat)
    (w : UnlabelledTypedSkeleton k ell -> R) :
    (∑ matching : TypedPartialMatching L k ell,
      w (typedPartialMatchingToUnlabelledSkeletonFibre L k ell matching).val) =
      ∑ S : {S : UnlabelledTypedSkeleton k ell // S.typeTable = L}, w S.val := by
  exact (typedPartialMatchingEquivUnlabelledSkeletonFibre L k ell).sum_comp
    (fun S => w S.val)

end

end Erdos625

end

end Papers.erdos_625
