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

public import Papers.erdos_625.Section9CappedFixedFExpansion
public import Papers.erdos_625.Section9FiniteAnalyticEndpoint
public import Mathlib.Tactic

/-!
# Section IX: universal residual-q quadratic bound

This module transports the proved finite real endpoint estimate to the
literal `ENNReal` residual kernel. It is a pointwise analytic bridge only: it
does not identify a conditioned residual event, prove an attachment estimate,
or assemble Lemma 9.1.
-/

namespace Papers.erdos_625

@[expose] public section

universe u v

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section

/-- One finite positive `ENNReal` constant bounds the literal Section IX
`residualQ` quadratically in the literal configuration-cell parameter,
simultaneously for all finite row/column type families. -/
theorem existsAbsoluteResidualQQuadraticBound :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ∞ ∧
      ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B]
          [DecidableEq A] [DecidableEq B]
          (M : Finset (A × B)) (U R m : ℕ)
          (row : A → ℕ) (col : B → ℕ),
        0 < m →
        (∑ a, row a) = m →
        R = U / 2 →
        (∀ a b, (a, b) ∉ M →
          (configurationCellTheta row col m a b).toReal ≤
            Real.exp 1 * (U : ℝ) ^ 2 / (m : ℝ)) →
        2 ^ U ≤ m ^ 3 →
        ∀ a b,
          residualQ M R row col a b ≤
            κ * configurationCellTheta row col m a b ^ 2 := by
  obtain ⟨C, hC₀, hC⟩ := existsAbsoluteFiniteEndpointConstant
  use ENNReal.ofReal C
  refine ⟨ENNReal.ofReal_pos.mpr hC₀, ENNReal.ofReal_ne_top, ?_⟩
  intro A B _ _ _ _ M U R m row col hm hsum hR hbound hpow a b
  by_cases hab : (a, b) ∈ M
  · simp [residualQ, hab]
  have htheta_ne_top : configurationCellTheta row col m a b ≠ ⊤ := by
    unfold configurationCellTheta eulerENNReal
    exact ENNReal.div_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) (by simp))
      (Nat.cast_ne_zero.mpr hm.ne')
  have hinc_eq : ∀ x ∈ Finset.Icc 3 R,
      endpointIncrement x = (residualRewardIncrement x : ℝ) := by
    intro x hx
    unfold endpointIncrement residualRewardIncrement
    have hx3 : 3 ≤ x := (Finset.mem_Icc.mp hx).1
    rcases x with _ | _ | _ | _ | x
    · omega
    · omega
    · omega
    · norm_num [endpointRewardNat, residualReward]
    · simp only [endpointRewardNat, residualReward, show 3 ≤ x + 4 by omega,
        show 3 ≤ x + 3 by omega, ite_true, Nat.add_sub_cancel]
      rw [Nat.cast_sub]
      · push_cast; rfl
      · exact Nat.pow_le_pow_right (by norm_num)
          (Nat.sub_le_sub_right (Nat.choose_le_succ (x + 3) 2) 1)
  have hnonneg : ∀ x ∈ Finset.Icc 3 R,
      0 ≤ endpointIncrement x *
        (configurationCellTheta row col m a b).toReal ^ x / (x.factorial : ℝ) := by
    intro x hx
    rw [hinc_eq x hx]
    positivity
  have h_residLambda :
      residualLambda M R row col a b =
        ENNReal.ofReal
          (endpointLambda R (configurationCellTheta row col m a b).toReal) := by
    unfold residualLambda endpointLambda
    simp only [hab, ite_false]
    rw [hsum, ENNReal.ofReal_sum_of_nonneg hnonneg]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hinc_eq x hx, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal htheta_ne_top]
  have h_residQ :
      residualQ M R row col a b =
        ENNReal.ofReal
          (endpointQ R (configurationCellTheta row col m a b).toReal) := by
    unfold residualQ endpointQ
    simp only [hab, ite_false, h_residLambda]
    rw [hsum,
      ENNReal.ofReal_add (by positivity)
        (by unfold endpointLambda; exact Finset.sum_nonneg hnonneg),
      ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htheta_ne_top, ENNReal.ofReal_ofNat]
  rw [h_residQ]
  calc
    _ ≤ ENNReal.ofReal
        (C * (configurationCellTheta row col m a b).toReal ^ 2) :=
      ENNReal.ofReal_le_ofReal
        (hC U m R (configurationCellTheta row col m a b).toReal hm hR
          ENNReal.toReal_nonneg (hbound a b hab) hpow).2
    _ = ENNReal.ofReal C * configurationCellTheta row col m a b ^ 2 := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_toReal htheta_ne_top]


end

end Erdos625

end

end Papers.erdos_625
