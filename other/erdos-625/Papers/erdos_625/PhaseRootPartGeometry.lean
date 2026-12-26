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

public import Papers.erdos_625.ColoringProfilePhaseRootCenter
public import Papers.erdos_625.PhaseAsymptotic
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


theorem phaseRootS0_isEquivalent_scaled_logOrder :
    phaseRootS0 ~[atTop] (fun n : ℕ ↦ (2 / q) * logOrder n) := by
  have hScaleNe : (2 / q : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) q_ne_zero
  have hScaled :
      (fun n : ℕ ↦ (2 / q) * phaseS n) ~[atTop]
        (fun n : ℕ ↦ (2 / q) * logOrder n) :=
    (IsEquivalent.refl : (fun _n : ℕ ↦ (2 / q : ℝ)) ~[atTop]
      (fun _n : ℕ ↦ (2 / q : ℝ))).mul phaseS_isEquivalent_logOrder
  have hConstant :
      (fun _n : ℕ ↦ (-2 / q : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (2 / q) * logOrder n) := by
    have h :
        (fun _n : ℕ ↦ (-2 / q : ℝ)) =o[atTop]
          (fun n : ℕ ↦ logOrder n) := by
      simpa only [Function.comp_def, id_eq] using
        (isLittleO_const_id_atTop (-2 / q : ℝ)).comp_tendsto
          tendsto_logOrder_atTop
    exact h.const_mul_right hScaleNe
  have hSum := hScaled.add_isLittleO hConstant
  apply hSum.congr'
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    change (2 / q * phaseS n + (-2 / q) - 2 / q * logOrder n) =
      phaseRootS0 n - 2 / q * logOrder n
    rw [phaseRootS0, alphaZero_eq_two_phaseS_div_q_add_one hn]
    ring
  · exact EventuallyEq.rfl

end

end Erdos625

end

end Papers.erdos_625
