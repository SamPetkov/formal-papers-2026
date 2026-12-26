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

public import Papers.erdos_625.PhaseRootSelectedDeficitBound
public import Papers.erdos_625.PhaseEstimates
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter

noncomputable section


/--
The selected deficit contribution is eventually negligible compared with the
positive quadratic phase scale, in the explicit form needed by later
assemblies.
-/
theorem eventually_abs_phaseRootSelectedDeficitTerm_le_quadratic :
    ∀ᶠ n : ℕ in atTop,
      |phaseRootSelectedDeficitTerm n| ≤
        q / 16 * (phaseNat n : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := (phaseRootSelectedDeficitTerm_isBigO_one).bound
  have hPhaseTop : Tendsto (fun n : ℕ ↦ (phaseNat n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_logOrder_atTop
    filter_upwards [eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder]
      with n hn
    exact hn.1
  have hQuadTop :
      Tendsto (fun n : ℕ ↦ q / 16 * (phaseNat n : ℝ) ^ 2) atTop atTop := by
    apply Tendsto.const_mul_atTop (div_pos q_pos (by norm_num))
    exact (tendsto_pow_atTop (by norm_num)).comp hPhaseTop
  filter_upwards [hC, hQuadTop.eventually_ge_atTop C] with n hn hge
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hn
  exact hn.trans hge

end

end Erdos625

end

end Papers.erdos_625
