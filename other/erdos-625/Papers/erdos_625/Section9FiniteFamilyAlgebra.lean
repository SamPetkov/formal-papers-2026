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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
# Finite family product-to-exponential algebra for Section IX

This module isolates the algebra used after an injective finite decomposition
and its pointwise weight estimate have already been supplied.  It asserts no
graph-cycle decomposition and no configuration-model probability estimate.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

/-- An injectively encoded finite family whose weights are bounded by products
of nonnegative atom weights is bounded first by the full subset product and
then by the exponential of the total atom weight. -/
theorem finiteInjectiveFamily_product_exp_bound
    {F C : Type*}
    [Fintype F] [Fintype C]
    (wF : F → ℝ) (wC : C → ℝ)
    (cycles : F → Finset C)
    (hcycles : Function.Injective cycles)
    (hwF : ∀ f, wF f ≤ ∏ c ∈ cycles f, wC c)
    (hwC : ∀ c, 0 ≤ wC c) :
    (∑ f, wF f) ≤ ∏ c, (1 + wC c) ∧
      (∏ c, (1 + wC c)) ≤ Real.exp (∑ c, wC c) := by
  classical
  constructor
  · refine le_trans (Finset.sum_le_sum fun f _ => hwF f) ?_
    have h_sum_subset :
        (∑ f : F, ∏ c ∈ cycles f, wC c) ≤
          ∑ t ∈ Finset.powerset (Finset.univ : Finset C),
            ∏ c ∈ t, wC c := by
      have h_sum_image :
          (∑ f : F, ∏ c ∈ cycles f, wC c) ≤
            ∑ t ∈ Finset.image cycles Finset.univ,
              ∏ c ∈ t, wC c := by
        rw [Finset.sum_image <| by tauto]
      exact h_sum_image.trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun f _ =>
            Finset.mem_powerset.mpr <| Finset.subset_univ _)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => hwC _)
    simpa only [Finset.prod_add, Finset.prod_const_one, mul_one, add_comm] using
      h_sum_subset
  · rw [Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun c _ => by linarith [hwC c])
      (fun c _ => by
        rw [add_comm]
        exact Real.add_one_le_exp (wC c))


end Erdos625

end

end Papers.erdos_625
