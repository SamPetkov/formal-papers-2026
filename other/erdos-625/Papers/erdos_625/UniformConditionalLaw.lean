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

public import Papers.erdos_625.UniformPMF
public import Papers.erdos_625.UniformEquivTransport
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic

/-!
# Conditioning a finite uniform law

This module proves the generic probability statement needed after exposing a
fixed skeleton: conditioning a uniform law on a nonempty finite event is the
pushforward of the uniform law on the event subtype.  It does not identify any
particular configuration-model event with a residual matching space.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- A nonempty subset of a finite uniform sample space meets its support. -/
theorem uniformFilterWitness
    {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [Nonempty s] :
    ∃ a ∈ s, a ∈ (uniformPMF α).support := by
  let x : s := Classical.choice inferInstance
  exact ⟨x.val, x.property, mem_support_uniformPMF x.val⟩

/-- Conditioning a uniform law on a nonempty finite subset is exactly the
pushforward of the uniform law on that subtype. -/
theorem uniform_filter_eq_uniformSubtype_map
    {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [Fintype s] [Nonempty s] :
    (uniformPMF α).filter s (uniformFilterWitness s) =
      (uniformPMF s).map (fun x : s => x.val) := by
  classical
  ext a
  rw [PMF.filter_apply, PMF.map_apply]
  have hsum :
      (∑' a' : α,
        s.indicator (uniformPMF α : α → ENNReal) a') =
        (Fintype.card s : ENNReal) / (Fintype.card α : ENNReal) := by
    rw [← PMF.toOuterMeasure_apply,
      toOuterMeasure_uniformPMF_apply]
  by_cases ha : a ∈ s
  · let x : s := ⟨a, ha⟩
    have hmap :
        (∑' y : s,
          if a = (y : α) then uniformPMF s y else 0) =
          (Fintype.card s : ENNReal)⁻¹ := by
      rw [tsum_eq_single x]
      · simp [x, uniformPMF_apply]
      · intro y hy
        rw [ite_eq_right]
        intro hay
        apply hy
        apply Subtype.ext
        exact hay.symm
    rw [Set.indicator_of_mem ha, uniformPMF_apply, hsum, hmap]
    have hcardα : (Fintype.card α : ENNReal) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hcardαtop : (Fintype.card α : ENNReal) ≠ (⊤ : ENNReal) :=
      ENNReal.natCast_ne_top _
    rw [ENNReal.inv_div (Or.inl hcardαtop) (Or.inl hcardα),
      div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel hcardα hcardαtop, one_mul]
  · rw [Set.indicator_of_notMem ha, zero_mul]
    symm
    rw [tsum_eq_zero_iff]
    intro x
    rw [ite_eq_right]
    intro hax
    exact ha (hax ▸ x.property)

end

end Erdos625

end

end Papers.erdos_625
