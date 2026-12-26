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

public import Papers.erdos_625.Section9CanonicalDemandProductEstimate
public import Mathlib.Tactic

/-!
# Section IX: large-residual exponent envelope

This module gives the coarse deterministic envelope used in the
large-residual branch.  It controls both geometric denominators when the
normalized residual scale is at most one third and substitutes those bounds
into `residualProductExponentMajorant`.

It does not choose the manuscript parameters or prove that the resulting
envelope is asymptotically negligible.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped ENNReal

noncomputable section

/-- The two geometric denominators in the residual product exponent have
uniform coarse bounds throughout the one-third corridor. -/
theorem residual_geometric_denominators_le
    (tau : ENNReal) (htau : tau ≤ (1 / 3 : ENNReal)) :
    tau ^ 4 * (1 - tau ^ 2)⁻¹ ≤ 2 * tau ^ 4 ∧
      let beta := tau * (1 - tau)⁻¹
      beta * (1 - beta)⁻¹ ≤ 3 * tau := by
  have hthird_ne_top : (1 / 3 : ENNReal) ≠ ⊤ := by norm_num
  have htau_ne_top : tau ≠ ⊤ := ne_top_of_le_ne_top hthird_ne_top htau
  set t : ℝ := tau.toReal
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have ht : t ≤ 1 / 3 := by
    have h := ENNReal.toReal_mono hthird_ne_top htau
    simpa [t, ENNReal.toReal_div] using h
  have htau_eq : tau = ENNReal.ofReal t := (ENNReal.ofReal_toReal htau_ne_top).symm
  rw [htau_eq]
  constructor
  · have h1 : (1 : ENNReal) - ENNReal.ofReal t ^ 2 = ENNReal.ofReal (1 - t ^ 2) := by
      rw [← ENNReal.ofReal_pow ht0, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (sq_nonneg t)]
    rw [h1, ← ENNReal.ofReal_inv_of_pos (by nlinarith : 0 < 1 - t ^ 2),
      ← ENNReal.ofReal_pow ht0,
      ← ENNReal.ofReal_mul (pow_nonneg ht0 4),
      ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv, div_le_iff₀ (by nlinarith : 0 < 1 - t ^ 2)]
    have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
    have h12 : (0 : ℝ) ≤ 1 - 2 * t ^ 2 := by nlinarith
    nlinarith [mul_nonneg ht4 h12]
  · dsimp only
    have h1t : (1 : ENNReal) - ENNReal.ofReal t = ENNReal.ofReal (1 - t) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ht0]
    have hbeta : ENNReal.ofReal t * ((1 : ENNReal) - ENNReal.ofReal t)⁻¹ =
        ENNReal.ofReal (t * (1 - t)⁻¹) := by
      rw [h1t, ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 1 - t),
        ← ENNReal.ofReal_mul ht0]
    have hbeta_nonneg : 0 ≤ t * (1 - t)⁻¹ :=
      mul_nonneg ht0 (inv_nonneg.mpr (by linarith))
    have h1beta_pos : 0 < 1 - t * (1 - t)⁻¹ := by
      rw [sub_pos, ← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    rw [hbeta, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ hbeta_nonneg,
      ← ENNReal.ofReal_inv_of_pos h1beta_pos,
      ← ENNReal.ofReal_mul hbeta_nonneg,
      ← ENNReal.ofReal_ofNat (n := 3),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    apply ENNReal.ofReal_le_ofReal
    have h1t_ne : (1 - t) ≠ 0 := by linarith
    have h12t_pos : 0 < 1 - 2 * t := by linarith
    have hsimp : t * (1 - t)⁻¹ * (1 - t * (1 - t)⁻¹)⁻¹ = t / (1 - 2 * t) := by
      field_simp [h1t_ne, h12t_pos.ne']
      ring
    rw [hsimp, div_le_iff₀ h12t_pos]
    nlinarith

/-- Coarse explicit envelope for the large-residual product exponent. -/
theorem residualProductExponentMajorant_le_largeResidualEnvelope
    (kappaLambda kappaQ : ENNReal) (cardA matchingCard U m : ℕ)
    (htau : let tau : ENNReal :=
        kappaQ * (U : ENNReal) ^ 3 / (m : ENNReal)
      tau ≤ (1 / 3 : ENNReal)) :
    let tau : ENNReal :=
      kappaQ * (U : ENNReal) ^ 3 / (m : ENNReal)
    residualProductExponentMajorant kappaLambda kappaQ
        cardA matchingCard U m ≤
      kappaLambda * (U : ENNReal) ^ 4 / (m : ENNReal) +
        2 * (cardA : ENNReal) * tau ^ 4 +
        (((6 * matchingCard : ℕ) : ENNReal) * tau) := by
  let tau : ENNReal := kappaQ * (U : ENNReal) ^ 3 / (m : ENNReal)
  let beta : ENNReal := tau * (1 - tau)⁻¹
  have hgeometric := residual_geometric_denominators_le tau htau
  change
    kappaLambda * (U : ENNReal) ^ 4 / (m : ENNReal) +
        (cardA : ENNReal) * (tau ^ 4 * (1 - tau ^ 2)⁻¹) +
        (((2 * matchingCard : ℕ) : ENNReal) *
          (beta * (1 - beta)⁻¹)) ≤
      kappaLambda * (U : ENNReal) ^ 4 / (m : ENNReal) +
        2 * (cardA : ENNReal) * tau ^ 4 +
        (((6 * matchingCard : ℕ) : ENNReal) * tau)
  calc
    _ ≤ kappaLambda * (U : ENNReal) ^ 4 / (m : ENNReal) +
          (cardA : ENNReal) * (2 * tau ^ 4) +
          (((2 * matchingCard : ℕ) : ENNReal) * (3 * tau)) :=
      add_le_add_three le_rfl
        (mul_le_mul_right hgeometric.1 _)
        (mul_le_mul_right hgeometric.2 _)
    _ = _ := by
      push_cast
      ring


end

end Erdos625

end

end Papers.erdos_625
