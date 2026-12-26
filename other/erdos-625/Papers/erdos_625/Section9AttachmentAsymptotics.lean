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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# Analytic attachment bridges for Section IX

This module contains two asymptotic consequences of the explicit finite
estimates in Section IX.  The first converts the large-residual profile bounds
into eventual smallness of the traversal parameter.  The second combines the
large- and small-residual attachment estimates into one deterministic error
sequence tending to zero.  Neither theorem proves the upstream finite
probability, cycle, or row/column estimates supplied in its hypotheses.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter
open scoped Topology

/-- The large-residual inequalities force `C U^3 / m₀` below the fixed
geometric-series threshold `1/3`, uniformly over all admissible `U` and `m₀`.
-/
theorem eventually_tau_lt_one_third
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (U m₀ : ℕ),
        0 < m₀ →
        (n : ℝ) / Real.log (n : ℝ) ^ 6 ≤ (m₀ : ℝ) →
        (U : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2) →
        C * (U : ℝ) ^ 3 / (m₀ : ℝ) < (1 : ℝ) / 3 := by
  have h_bound : ∀ᶠ n : ℕ in atTop,
      ∀ (U m₀ : ℕ),
        0 < m₀ →
        (n : ℝ) / Real.log (n : ℝ) ^ 6 ≤ (m₀ : ℝ) →
        (U : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2) →
        C * (U : ℝ) ^ 3 / (m₀ : ℝ) ≤
          (64 * C / Real.log 2 ^ 3) *
            (Real.log (n : ℝ) ^ 9 / (n : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
    intro U m₀ hm₀ hmass hU
    have hUcube :
        (U : ℝ) ^ 3 ≤
          (4 * (Real.log (n : ℝ) / Real.log 2)) ^ 3 := by
      gcongr
    have hinv :
        (1 : ℝ) / (m₀ : ℝ) ≤
          Real.log (n : ℝ) ^ 6 / (n : ℝ) := by
      simpa using inv_anti₀
        (by
          exact div_pos (by positivity)
            (pow_pos (Real.log_pos (by norm_cast)) _))
        hmass
    have hraw :
        C * (U : ℝ) ^ 3 / (m₀ : ℝ) ≤
          C * (4 * (Real.log (n : ℝ) / Real.log 2)) ^ 3 *
            Real.log (n : ℝ) ^ 6 / (n : ℝ) := by
      calc
        C * (U : ℝ) ^ 3 / (m₀ : ℝ) =
            C * ((U : ℝ) ^ 3 * ((1 : ℝ) / (m₀ : ℝ))) := by ring
        _ ≤ C *
            ((4 * (Real.log (n : ℝ) / Real.log 2)) ^ 3 *
              (Real.log (n : ℝ) ^ 6 / (n : ℝ))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hUcube hinv (by positivity) (by positivity)) hC
        _ = C * (4 * (Real.log (n : ℝ) / Real.log 2)) ^ 3 *
              Real.log (n : ℝ) ^ 6 / (n : ℝ) := by ring
    have hsimplify :
        C * (4 * (Real.log (n : ℝ) / Real.log 2)) ^ 3 *
            Real.log (n : ℝ) ^ 6 / (n : ℝ) ≤
          (64 * C / Real.log 2 ^ 3) *
            (Real.log (n : ℝ) ^ 9 / (n : ℝ)) := by
      ring_nf
      norm_num
    exact hraw.trans hsimplify
  have h_limit :
      Tendsto
        (fun n : ℕ => Real.log (n : ℝ) ^ 9 / (n : ℝ))
        atTop (nhds 0) := by
    suffices h_log :
        Tendsto (fun y : ℝ => y ^ 9 / Real.exp y) atTop (nhds 0) by
      have hcomp := h_log.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact hcomp.congr' (by
        filter_upwards [Filter.eventually_gt_atTop 0] with n hn
        simp +decide [Real.exp_log (Nat.cast_pos.mpr hn)])
    simpa only [Real.exp_neg, div_eq_mul_inv] using
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9
  have hscaled := h_limit.const_mul (64 * C / Real.log 2 ^ 3)
  filter_upwards
    [hscaled.eventually
      (gt_mem_nhds <| show
        64 * C / Real.log 2 ^ 3 * 0 < (1 : ℝ) / 3 by norm_num),
      h_bound] with n hn hmajorant
  exact fun U m₀ hm₀ hmass hU =>
    lt_of_le_of_lt (hmajorant U m₀ hm₀ hmass hU) hn

/-- The bounds `exp(C log(n)^8)` and `exp(C n/log(n)^5)` are uniformly
`exp(o(n/log(n)^4))`, even when the applicable residual regime varies with
the finite index. -/
theorem exists_uniform_twoRegime_error
    (S : ℕ → Type*)
    (attachment : ∀ n, S n → ℝ)
    (m₀ : ∀ n, S n → ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hlarge : ∀ᶠ n : ℕ in atTop,
      ∀ s : S n,
        (n : ℝ) / Real.log (n : ℝ) ^ 6 ≤ (m₀ n s : ℝ) →
        attachment n s ≤ Real.exp (C * Real.log (n : ℝ) ^ 8))
    (hsmall : ∀ᶠ n : ℕ in atTop,
      ∀ s : S n,
        (m₀ n s : ℝ) < (n : ℝ) / Real.log (n : ℝ) ^ 6 →
        attachment n s ≤
          Real.exp (C * (n : ℝ) / Real.log (n : ℝ) ^ 5)) :
    ∃ εAtt : ℕ → ℝ,
      Tendsto εAtt atTop (nhds 0) ∧
        ∀ᶠ n : ℕ in atTop,
          0 ≤ εAtt n ∧
            ∀ s : S n,
              attachment n s ≤
                Real.exp
                  (εAtt n * (n : ℝ) / Real.log (n : ℝ) ^ 4) := by
  refine ⟨fun n =>
    C * (Real.log (n : ℝ) ^ 12 / (n : ℝ) +
      1 / Real.log (n : ℝ)), ?_, ?_⟩ <;>
    norm_num at *
  · have h_log_div_n :
        Tendsto
          (fun n : ℕ => Real.log (n : ℝ) ^ 12 / (n : ℝ))
          atTop (nhds 0) := by
      suffices h_log :
          Tendsto (fun y : ℝ => y ^ 12 / Real.exp y) atTop (nhds 0) by
        have hcomp := h_log.comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        exact hcomp.congr' (by
          filter_upwards [Filter.eventually_gt_atTop 0] with n hn
          simp +decide [Real.exp_log (Nat.cast_pos.mpr hn)])
      simpa only [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12
    simpa using tendsto_const_nhds.mul
      (h_log_div_n.add
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  · obtain ⟨a₁, ha₁⟩ := hlarge
    obtain ⟨a₂, ha₂⟩ := hsmall
    use Nat.max (Nat.max a₁ a₂) 3
    intro b hb
    refine ⟨?_, ?_⟩
    · exact mul_nonneg hC
        (add_nonneg
          (div_nonneg
            (pow_nonneg (Real.log_natCast_nonneg _) _)
            (Nat.cast_nonneg _))
          (inv_nonneg.mpr (Real.log_natCast_nonneg _)))
    · intro s
      have hb₁ : a₁ ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
      have hb₂ : a₂ ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
      have hb₃ : 3 ≤ b := le_trans (le_max_right _ _) hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hlogpos : 0 < Real.log (b : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < b))
      by_cases hmass :
          (m₀ b s : ℝ) <
            (b : ℝ) / Real.log (b : ℝ) ^ 6
      · refine (ha₂ b hb₂ s hmass).trans (Real.exp_le_exp.mpr ?_)
        have h1 : C * (b : ℝ) / Real.log (b : ℝ) ^ 5 =
            C * (Real.log (b : ℝ))⁻¹ * (b : ℝ) / Real.log (b : ℝ) ^ 4 := by
          field_simp [hlogpos.ne']
        rw [h1]
        have hnonneg : 0 ≤ C * (Real.log (b : ℝ) ^ 12 / (b : ℝ)) * (b : ℝ) /
            Real.log (b : ℝ) ^ 4 := by positivity
        have hexp :
            C * (Real.log (b : ℝ) ^ 12 / (b : ℝ) + (Real.log (b : ℝ))⁻¹) *
              (b : ℝ) / Real.log (b : ℝ) ^ 4 =
            C * (Real.log (b : ℝ) ^ 12 / (b : ℝ)) * (b : ℝ) / Real.log (b : ℝ) ^ 4 +
            C * (Real.log (b : ℝ))⁻¹ * (b : ℝ) / Real.log (b : ℝ) ^ 4 := by ring
        linarith
      · push Not at hmass
        refine (ha₁ b hb₁ s hmass).trans (Real.exp_le_exp.mpr ?_)
        have h1 : C * Real.log (b : ℝ) ^ 8 =
            C * (Real.log (b : ℝ) ^ 12 / (b : ℝ)) * (b : ℝ) / Real.log (b : ℝ) ^ 4 := by
          field_simp [hbpos.ne', hlogpos.ne']
        rw [h1]
        have hnonneg : 0 ≤ C * (Real.log (b : ℝ))⁻¹ * (b : ℝ) /
            Real.log (b : ℝ) ^ 4 := by positivity
        have hexp :
            C * (Real.log (b : ℝ) ^ 12 / (b : ℝ) + (Real.log (b : ℝ))⁻¹) *
              (b : ℝ) / Real.log (b : ℝ) ^ 4 =
            C * (Real.log (b : ℝ) ^ 12 / (b : ℝ)) * (b : ℝ) / Real.log (b : ℝ) ^ 4 +
            C * (Real.log (b : ℝ))⁻¹ * (b : ℝ) / Real.log (b : ℝ) ^ 4 := by ring
        linarith


end Erdos625

end

end Papers.erdos_625
