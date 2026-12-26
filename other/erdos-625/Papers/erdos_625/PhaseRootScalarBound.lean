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

public import Papers.erdos_625.PhaseRootAlgebraicCoreBound
public import Papers.erdos_625.PhaseRootExpansionResidualBound
public import Papers.erdos_625.PhaseRootScalarResidualRemainderBound
public import Papers.erdos_625.PhaseRootStirlingResidualBound
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Asymptotics

noncomputable section


theorem phaseRootScalarTerm_isBigO_logLogOrder :
    phaseRootScalarTerm =O[atTop] logLogOrder := by
  have hBound :
      (fun n : ℕ ↦
          phaseRootAlgebraicCore n + phaseExpansionResidual n -
            phaseStirlingResidual n - stirlingLogRemainder (phaseNat n))
        =O[atTop] logLogOrder :=
    ((phaseRootAlgebraicCore_isBigO.add
        phaseExpansionResidual_isBigO_logLogOrder).sub
      phaseStirlingResidual_isBigO_logLogOrder).sub
        phaseNat_stirlingLogRemainder_isBigO_logLogOrder
  refine hBound.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_phaseRoot_domain_pos_and_target_corridor,
    eventually_two_le_phaseNat] with n hn hphase
  exact (phaseRootScalarTerm_eq_core hn.1 hn.2.1 (by omega)).symm

end

end Erdos625

end

end Papers.erdos_625
