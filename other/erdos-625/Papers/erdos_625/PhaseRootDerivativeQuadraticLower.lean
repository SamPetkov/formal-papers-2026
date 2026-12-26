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

public import Papers.erdos_625.PhaseRootCenterOpenCorridor
public import Papers.erdos_625.PhaseRootCenterDerivativeLowerCorrected
public import Papers.erdos_625.PhaseRootDerivativeSelectedQuadratic
public import Papers.erdos_625.PhaseRootCenterLogQuadratic
public import Papers.erdos_625.PhaseFactorialErrorQuadratic
public import Papers.erdos_625.QuadraticSlopeAssemblyArithmetic
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter

noncomputable section


/--
At the reference center, the unrestricted phase objective eventually has a
strictly positive derivative of explicit quadratic size.
-/
theorem eventually_unrestrictedPhaseObjective_deriv_center_ge_quadratic :
    ∀ᶠ n : ℕ in atTop,
      q / 4 * (phaseNat n : ℝ) ^ 2 ≤
        deriv (unrestrictedPhaseObjective n) (phaseRootCenter n) := by
  filter_upwards [eventually_phaseRootCenter_deficitTarget_mem_open,
    eventually_abs_phaseRootDerivativeSelectedTerm_le_quadratic,
    eventually_abs_log_phaseRootCenter_le_quadratic,
    eventually_factorialLogErrorBound_phaseNat_le_quadratic] with n hT hsel hcen hfac
  have hlb := unrestrictedPhaseObjective_deriv_center_lower_corrected hT
  have heq : profileDeficitTarget (phaseNat n) (n : ℝ) (phaseRootCenter n)
      = phaseRootDeficitTarget n := rfl
  rw [heq] at hlb
  have hkey := quadraticMain_sub_three_errors_ge_quarter
    (a := (phaseNat n : ℝ))
    (selected := Real.log
        (profileDeficitPartition (phaseNat n)
          (profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n))) -
      profileDeficitTilt (phaseNat n) (phaseRootDeficitTarget n) *
        (phaseNat n : ℝ))
    (centerLog := Real.log (phaseRootCenter n))
    (factorialError := factorialLogErrorBound (phaseNat n))
    (Nat.cast_nonneg _) hsel hcen
    (factorialLogErrorBound_nonneg _) hfac
  linarith [hkey, hlb]

end

end Erdos625

end

end Papers.erdos_625
