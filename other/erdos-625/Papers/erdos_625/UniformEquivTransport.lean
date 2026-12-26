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
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

/-!
# Uniform finite probability under equivalence

This finite transport lemma is an atomic ingredient for identifying the law
of the unused-stub matching after the deterministic residual equivalence.  It
does not assert that the original conditional law is uniform; that pushforward
statement remains a separate proof obligation.
-/

theorem uniformOfFintype_map_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniformPMF α).map e = uniformPMF β := by
  ext b
  rw [PMF.map_apply, uniformPMF_apply]
  rw [tsum_eq_single (e.symm b)]
  · simp [uniformPMF_apply, Fintype.card_congr e]
  · intro a ha
    rw [ite_eq_right]
    intro h
    apply ha
    rw [h, Equiv.symm_apply_apply]

end Erdos625

end

end Papers.erdos_625
