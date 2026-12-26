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

public import Papers.erdos_625.PhaseRootScalarCore
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


theorem phaseStirlingResidual_isBigO_logLogOrder :
    phaseStirlingResidual =O[atTop] logLogOrder := by
  refine phaseStirlingResidual_isBigO_inv_logOrder.trans ?_
  apply IsBigO.of_bound 1
  have hLog : ∀ᶠ n : ℕ in atTop, 1 ≤ logOrder n :=
    tendsto_logOrder_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hLogLog : ∀ᶠ n : ℕ in atTop, 1 ≤ logLogOrder n :=
    tendsto_logLogOrder_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hLog, hLogLog] with n hn hhn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one hn)),
    abs_of_nonneg (le_trans zero_le_one hhn), one_mul]
  exact le_trans ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hn)).2 hn) hhn

end

end Erdos625

end

end Papers.erdos_625
