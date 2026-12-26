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

public import Papers.erdos_625.PhaseSignedFourSizeLogLogCorridorLog
public import Papers.erdos_625.PhaseSignedFourSizeLogLogCorridorTiltLinear
public import Papers.erdos_625.PhaseFactorialErrorQuadratic
public import Mathlib.Tactic

/-!
# Positive signed derivative on the logarithmic-logarithmic root corridor

This module combines the exact derivative lower envelope with the separately
proved finite-entropy, logarithm, tilt-linear, and factorial-error bounds on
the enlarged corridor.  It proves no endpoint sign or root-existence claim.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Set

noncomputable section


/-- The exact signed four-size objective has a uniform positive quadratic
derivative throughout every fixed nonnegative logarithmic-logarithmic
root-search corridor. -/
theorem eventually_signedFourSizeObjectiveDerivative_logLogCorridor_lower
    (C : Real) (hC : 0 ≤ C) :
    ∀ᶠ n : Nat in atTop,
      ∀ s ∈ Icc
          (phaseRootCenter n -
            C * logLogOrder n * phaseRootGapRadius n)
          (phaseRootCenter n +
            C * logLogOrder n * phaseRootGapRadius n),
        q / 8 * (phaseNat n : Real) ^ 2 ≤
          signedFourSizeObjectiveDerivative n (phaseNat n) s := by
  have hphaseReal :
      Tendsto (fun n : Nat ↦ (phaseNat n : Real)) atTop atTop :=
    tendsto_atTop_mono' atTop
      (show (logOrder : Nat → Real) ≤ᶠ[atTop]
        fun n : Nat ↦ (phaseNat n : Real) by
        filter_upwards
          [eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder] with n hn
        exact hn.1)
      tendsto_logOrder_atTop
  have hphaseNat : Tendsto phaseNat atTop atTop := by
    rwa [tendsto_natCast_atTop_iff] at hphaseReal
  have hentropyN :=
    hphaseNat.eventually
      eventually_fourSizeFiniteEntropy_ge_neg_twenty_five_q_div_two_sub_one
  have hphaseHundred : ∀ᶠ n : Nat in atTop, 100 ≤ phaseNat n :=
    hphaseNat.eventually_ge_atTop 100
  filter_upwards
    [eventually_factorialLogErrorBound_phaseNat_le_quadratic,
      hentropyN,
      eventually_abs_phaseRootLogLogCorridor_log_le_quadratic C hC,
      eventually_abs_phaseRootLogLogCorridor_fourSize_tilt_linear_le_quadratic
        C hC,
      eventually_phaseRootLogLogCorridor_fourSize_target_mem_Icc C hC,
      hphaseHundred] with n hfactorial hentropy hlog htilt htarget hhundred
  intro s hs
  have halpha : 0 < phaseNat n := by omega
  have hbase :=
    signedFourSizeObjectiveDerivative_quadratic_lower_envelope
      n (phaseNat n) s halpha
  have hEntropy :=
    hentropy (fourSizeTarget n (phaseNat n) s) (htarget s hs)
  have hLog := hlog s hs
  have hTilt := htilt s hs
  rw [abs_le] at hLog hTilt
  have haHundred : (100 : Real) ≤ (phaseNat n : Real) := by
    exact_mod_cast hhundred
  have haSq : (10000 : Real) ≤ (phaseNat n : Real) ^ 2 := by
    nlinarith
  have hqLower : (0.6931471803 : Real) < q := Real.log_two_gt_d9
  have hproduct :
      0 ≤ (q - 0.6931471803) *
        ((phaseNat n : Real) ^ 2 - 10000) :=
    mul_nonneg (by linarith) (by linarith)
  have hconstant :
      25 * q / 2 + 1 ≤
        5 * q / 32 * (phaseNat n : Real) ^ 2 := by
    nlinarith
  have halphaNonneg : (0 : Real) ≤ (phaseNat n : Real) :=
    Nat.cast_nonneg _
  nlinarith [hbase, hEntropy, hfactorial, hLog.1, hLog.2,
    hTilt.1, hTilt.2, hconstant, q_pos]

end


end Erdos625

end

end Papers.erdos_625
