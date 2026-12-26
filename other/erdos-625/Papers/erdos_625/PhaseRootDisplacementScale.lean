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

public import Papers.erdos_625.PhaseRootPartGeometry
public import Papers.erdos_625.PhaseEstimates
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


/-- The natural manuscript-scale radius around the reference phase center. -/
noncomputable def phaseRootGapRadius (n : ℕ) : ℝ :=
  phaseRootCenter n / (phaseNat n : ℝ) ^ 2

/--
The inverse quadratic slope scale at the reference center has exactly the
manuscript order `n / (logOrder n)^3`.
-/
theorem phaseRootCenter_div_phaseNat_sq_isTheta_gapScale :
    (fun n : ℕ ↦
      phaseRootCenter n / (phaseNat n : ℝ) ^ 2) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ) / (logOrder n) ^ 3) := by
  have hS0 : phaseRootS0 =Θ[atTop] logOrder :=
    (IsEquivalent.isTheta phaseRootS0_isEquivalent_scaled_logOrder).of_const_mul_right
      (div_ne_zero (by norm_num) q_ne_zero)
  have hPhase : (fun n : ℕ ↦ (phaseNat n : ℝ)) =Θ[atTop] logOrder :=
    phaseNat_isTheta_logOrder
  have hCenter : (fun n : ℕ ↦ (n : ℝ) / phaseRootS0 n) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) / logOrder n) :=
    (isTheta_refl (fun n : ℕ ↦ (n : ℝ)) atTop).div hS0
  have hSq : (fun n : ℕ ↦ (phaseNat n : ℝ) ^ 2) =Θ[atTop]
      (fun n : ℕ ↦ (logOrder n) ^ 2) := hPhase.pow 2
  have hDiv := hCenter.div hSq
  have hEq : (fun n : ℕ ↦ ((n : ℝ) / logOrder n) / (logOrder n) ^ 2) =
      (fun n : ℕ ↦ (n : ℝ) / (logOrder n) ^ 3) := by
    funext n; ring
  rw [hEq] at hDiv
  simpa only [phaseRootCenter] using hDiv

/-- The named phase-root corridor radius has order `n / (logOrder n)^3`. -/
theorem phaseRootGapRadius_isTheta_gapScale :
    phaseRootGapRadius =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (logOrder n) ^ 3) := by
  change (fun n : ℕ ↦ phaseRootCenter n / (phaseNat n : ℝ) ^ 2) =Θ[atTop] _
  exact phaseRootCenter_div_phaseNat_sq_isTheta_gapScale

end

end Erdos625

end

end Papers.erdos_625
