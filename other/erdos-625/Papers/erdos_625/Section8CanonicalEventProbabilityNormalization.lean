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
public import Papers.erdos_625.Section8CanonicalEventResidual
public import Papers.erdos_625.ConfigurationModelProbability

/-!
# Section 8: canonical-event probability normalization

This module evaluates the literal canonical-demand event under the ambient
uniform configuration law. It is intentionally only a finite normalization
identity: it makes no claim about a conditional law, event nonemptiness,
high-demand separation, labelled witnesses, or asymptotics.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped ENNReal

noncomputable section

/-! The event subtype is finite, but the project deliberately avoids a global
instance-search change for canonical event subtypes. -/
/-- Auxiliary declaration `instFintypeCanonicalDemandEventProbabilityNormalization`. -/
local instance instFintypeCanonicalDemandEventProbabilityNormalization
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (demand : A -> B -> Nat) (row : A -> Nat) (col : B -> Nat) (U : Nat) :
    Fintype (canonicalDemandEvent demand row col U) :=
  Fintype.ofFinite _

/-- Under the uniform law on all configuration matchings, the literal
canonical-demand event has its exact finite-cardinality probability. -/
theorem uniformConfigurationMatching_canonicalDemandEvent_apply
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (demand : A -> B -> Nat) (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (htotal : Finset.univ.sum row = Finset.univ.sum col) :
    (uniformConfigurationMatching row col htotal).toOuterMeasure
        (canonicalDemandEvent demand row col U) =
      (Fintype.card ↑(canonicalDemandEvent demand row col U) : ℝ≥0∞) /
        ((Finset.univ.sum row).factorial : ℝ≥0∞) := by
  let : Nonempty (ConfigurationMatching row col) :=
    ⟨configurationMatchingEquiv row col htotal⟩
  change (uniformPMF (ConfigurationMatching row col)).toOuterMeasure
      (canonicalDemandEvent demand row col U) = _
  rw [toOuterMeasure_uniformPMF_apply,
    card_configurationMatching row col htotal]


end

end Erdos625

end

end Papers.erdos_625
