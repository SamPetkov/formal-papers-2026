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

public import Papers.erdos_625.Section9FixedFFubiniBridge
public import Mathlib.Tactic

/-!
# Section IX: raw attachment numerator from a pointwise event bound

This module proves the elementary finite-PMF step.  It keeps
the cap/no-return indicator inside the numerator and never divides by the
event probability.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section

/-- A pointwise upper bound for the literal actual attachment integrand on
the cap/no-return event bounds the raw (not conditional) residual numerator. -/
theorem residualActualAttachmentNumerator_le_of_forall_event_integrand_le
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Finset (A × B)) (R : Nat) (row : A → Nat) (col : B → Nat)
    (htotal : Finset.univ.sum row = Finset.univ.sum col) (K : ENNReal)
    (hK : ∀ matching : ConfigurationMatching row col,
      matching ∈ ResidualCapNoReturnEvent M R row col →
        (∏ a : A, ∏ b : B,
          (residualReward (configurationCellCount matching a b) : ENNReal)) *
          ((actualResidualEvenEdgeSets M matching).card : ENNReal) ≤ K) :
    residualActualAttachmentNumerator M R row col htotal ≤ K := by
  classical
  unfold residualActualAttachmentNumerator
  calc
    _ ≤ ∑ matching : ConfigurationMatching row col,
        uniformConfigurationMatching row col htotal matching * K := by
      apply Finset.sum_le_sum
      intro matching _
      by_cases hevent : matching ∈ ResidualCapNoReturnEvent M R row col
      · simp only [hevent, ite_eq_left, mul_one]
        rw [mul_assoc]
        exact mul_le_mul_right (hK matching hevent) _
      · simp [hevent]
    _ = (∑ matching : ConfigurationMatching row col,
        uniformConfigurationMatching row col htotal matching) * K := by
      rw [Finset.sum_mul]
    _ = K := by
      rw [show (∑ matching : ConfigurationMatching row col,
          uniformConfigurationMatching row col htotal matching) = 1 by
        rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        exact (uniformConfigurationMatching row col htotal).tsum_coe,
        one_mul]

end

end Erdos625

end

end Papers.erdos_625
