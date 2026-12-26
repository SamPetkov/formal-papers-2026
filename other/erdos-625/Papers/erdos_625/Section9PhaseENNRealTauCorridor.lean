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

public import Papers.erdos_625.PhaseEstimates
public import Papers.erdos_625.Section9AttachmentAsymptotics
public import Mathlib.Tactic

/-!
# Section IX: phase-controlled `ENNReal` tau corridor

This is only the numerical bridge needed to supply the strict tau hypothesis
of the proved actual-attachment large-residual envelope.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter
open scoped ENNReal Topology

noncomputable section

/-- Any finite `ENNReal` coefficient, a cap bounded by the concrete phase,
and the manuscript large-residual cutoff eventually give the strict
`ENNReal` tau corridor used by the attachment envelope. -/
theorem eventually_phaseControlled_ennreal_tau_lt_one_third
    (kappaQ : ENNReal) (hkappaQ : kappaQ ≠ ∞) :
    ∀ᶠ n : Nat in atTop,
      ∀ (U m : Nat),
        U ≤ phaseNat n →
        0 < m →
        (n : Real) / Real.log (n : Real) ^ 6 ≤ (m : Real) →
        kappaQ * (U : ENNReal) ^ 3 / (m : ENNReal) <
          (1 / 3 : ENNReal) := by
  obtain ⟨C, hC⟩ :
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ U m : ℕ, U ≤ phaseNat n → 0 < m →
        (n : ℝ) / Real.log n ^ 6 ≤ m →
        (kappaQ.toReal * U ^ 3 : ℝ) / m < 1 / 3 := by
    have h_logOrder :
        ∀ᶠ n in atTop, ∀ U : ℕ, U ≤ phaseNat n → U ≤ 4 * Real.log n := by
      filter_upwards
        [eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder]
        with n hn U hU using le_trans (Nat.cast_le.mpr hU) hn.2
    refine ⟨0, ?_⟩
    filter_upwards
      [h_logOrder,
        eventually_tau_lt_one_third kappaQ.toReal ENNReal.toReal_nonneg,
        Filter.eventually_gt_atTop 1] with n hn hn' hn'' U m hU hm hmn
    have hUbound : (U : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2) := by
      have h1 := hn U hU
      rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos one_lt_two)]
      have hlogn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      nlinarith [Real.log_le_sub_one_of_pos zero_lt_two,
        Real.log_pos one_lt_two]
    exact hn' U m hm hmn hUbound
  filter_upwards [hC] with n hn U m hU hm hmn
  convert (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 3)).2
    (hn U m hU hm hmn) using 1
  · rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp [ENNReal.ofReal_toReal hkappaQ]
  · rw [ENNReal.ofReal_div_of_pos] <;> norm_num


end

end Erdos625

end

end Papers.erdos_625
