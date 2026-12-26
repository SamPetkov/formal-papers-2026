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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Uniform probability mass function on a nonempty `Fintype`

Provides the `PMF`-valued uniform distribution on a nonempty `Fintype`,
replacing the deprecated `PMF.uniformOfFintype` alias in Mathlib `v4.37.0`.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

open scoped ENNReal

/-- The uniform probability mass function on a nonempty finite type. -/
def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

@[simp]
theorem uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  rfl

theorem mem_support_uniformPMF {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    a ∈ (uniformPMF α).support := by
  simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]

theorem toOuterMeasure_uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [Fintype s] :
    (uniformPMF α).toOuterMeasure s = (Fintype.card s : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum :
      (∑ x : α, s.indicator (uniformPMF α) x) =
        ∑ x ∈ Finset.univ.filter (· ∈ s), (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  exact_mod_cast (Fintype.card_of_subtype (Finset.univ.filter (· ∈ s)) (by simp)).symm

end

end Erdos625

end

end Papers.erdos_625
