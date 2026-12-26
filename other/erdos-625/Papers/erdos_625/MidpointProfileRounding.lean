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

public import Papers.erdos_625.TangentNatConservationDisplacement
public import Papers.erdos_625.TangentCorrectedCountNonnegativity
public import Papers.erdos_625.MidpointProfileCoordinates
public import Papers.erdos_625.ProfileOptimizerUniformS4
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section


/-- Auxiliary definition `midpointDeficit` (midpoint deficit). -/
def midpointDeficit (n alpha K : Nat) : Nat :=
  alpha * K - n

/-- Auxiliary definition `midpointOptimizer` (midpoint optimizer). -/
noncomputable def midpointOptimizer
    (n alpha K : Nat) : Fin 4 → Real :=
  ProfileEntropyS4.optimizer (fourDeficitScore alpha)
    (fourSizeTarget n alpha (K : Real))

/-- Auxiliary definition `midpointMultiplicity` (midpoint multiplicity). -/
noncomputable def midpointMultiplicity
    (n alpha K : Nat) : Fin 4 → Nat :=
  tangentCorrectedNat K (midpointDeficit n alpha K)
    (midpointOptimizer n alpha K)

/-- Auxiliary definition `MidpointRoundingAdmissible` (midpoint rounding admissible). -/
def MidpointRoundingAdmissible
    (n alpha K : Nat) : Prop :=
  5 < alpha ∧
  0 < K ∧
  n ≤ alpha * K ∧
  fourSizeTarget n alpha (K : Real) ∈ Set.Ioo (2 : Real) 5 ∧
  ∀ i : Fin 4,
    (14 : Real) ≤
      (K : Real) * midpointOptimizer n alpha K i

theorem midpointOptimizer_count_and_moment
    (n alpha K : Nat)
    (hK : 0 < K)
    (hn : n ≤ alpha * K)
    (hTarget :
      fourSizeTarget n alpha (K : Real) ∈ Set.Ioo (2 : Real) 5) :
    (∑ i : Fin 4,
        (K : Real) * midpointOptimizer n alpha K i) =
          (K : Real) ∧
    (∑ i : Fin 4,
        (tangentDeficit i : Real) *
          ((K : Real) * midpointOptimizer n alpha K i)) =
          (midpointDeficit n alpha K : Real) := by
  constructor
  · unfold midpointOptimizer
    rw [← Finset.mul_sum, ProfileEntropyS4.sum_optimizer]
    ring
  · have hMean :=
      ProfileEntropyS4.sum_optimizer_mul_support
        (fourDeficitScore alpha) hTarget
    have hDeficit := deficit_cast_eq_parts_mul_fourSizeTarget n alpha K hK hn
    unfold midpointOptimizer
    change (∑ i : Fin 4,
        (tangentDeficit i : Real) *
          ((K : Real) * ProfileEntropyS4.optimizer (fourDeficitScore alpha)
            (fourSizeTarget n alpha (K : Real)) i)) =
      (alpha * K - n : Nat)
    calc
      _ = (K : Real) *
          (∑ i : Fin 4,
            ProfileEntropyS4.optimizer (fourDeficitScore alpha)
              (fourSizeTarget n alpha (K : Real)) i *
                ProfileEntropyS4.support i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [tangentDeficit, ProfileEntropyS4.support]
        push_cast
        ring
      _ = (K : Real) * fourSizeTarget n alpha (K : Real) := by rw [hMean]
      _ = (alpha * K - n : Nat) := hDeficit.symm

end

end Erdos625

end

end Papers.erdos_625
