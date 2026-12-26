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

public import Papers.erdos_625.PhaseRootScalarBound
public import Papers.erdos_625.PhaseRootSelectedDeficitBound

/-!
# The unrestricted phase objective at the reference center

This module combines the exact finite center decomposition with the two
independently established bounds for its scalar and selected-deficit terms.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


/-- A constant error is eventually dominated by `logLogOrder`. -/
theorem one_isBigO_logLogOrder :
    (fun _n : ℕ ↦ (1 : ℝ)) =O[atTop] logLogOrder := by
  apply IsBigO.of_bound 1
  filter_upwards
    [tendsto_logLogOrder_atTop.eventually_ge_atTop (1 : ℝ)] with n hn
  rw [norm_one, Real.norm_eq_abs,
    abs_of_nonneg (le_trans zero_le_one hn), one_mul]
  exact hn

/-- At the manuscript reference center, the attained unrestricted-profile
objective divided by the center is at most logarithmic in the logarithmic
order.  This is the direct asymptotic consequence of the exact center
decomposition: its scalar contribution is `O(log log n)`, while its
selected-deficit contribution is uniformly bounded. -/
theorem unrestrictedPhaseObjective_center_div_isBigO_logLogOrder :
    (fun n : ℕ ↦
        unrestrictedPhaseObjective n (phaseRootCenter n) /
          phaseRootCenter n) =O[atTop] logLogOrder := by
  have hSelected : phaseRootSelectedDeficitTerm =O[atTop] logLogOrder :=
    phaseRootSelectedDeficitTerm_isBigO_one.trans one_isBigO_logLogOrder
  have hSum :
      (fun n : ℕ ↦ phaseRootScalarTerm n + phaseRootSelectedDeficitTerm n)
        =O[atTop] logLogOrder :=
    phaseRootScalarTerm_isBigO_logLogOrder.add hSelected
  refine hSum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_phaseRoot_domain_pos_and_target_corridor] with n hn
  exact (unrestrictedPhaseObjective_center_div_decomposition hn.1 hn.2.1).symm

end

end Erdos625

end

end Papers.erdos_625
