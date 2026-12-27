module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Papers.adaptive_minimax_testing.Part11

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 12)

Part 12 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section IsotropicNoncompact

/-- **Lemma L7.3 (Part 3): Sharp 3-case bootstrap on `ℤ^d` (including tiny-`s` `O_{α,β,d}(1)`
collapse).** -/
lemma telescoping_test_zd_bootstrap {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_iso : ℝ, 1 < C_iso ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        ∀ s : ℝ, 0 < s → ∀ θ ∈ H1Centered (fun j => rpow (isoSeq d hd j) s) L
            (C_iso *
              rpow (1 +
              rlog (1 +
              (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)))) (s / (4 * s + (d : ℝ))) *
              minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)),
          seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β := by
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hc1_pos : 0 < Real.sqrt (2 * leCamDelta α β) := Real.sqrt_pos.mpr (by linarith)
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hct_pos : 0 < cTele α β := by unfold cTele; positivity
  have hempty_small : ∀ {n L s c : ℝ} {a : ℕ → ℝ}, 0 < n → 0 < L → 0 < s →
      a 0 = 1 → Monotone a → Tendsto a atTop atTop →
      n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) → 1 < c →
      ∀ θ ∈ H1Centered (fun j =>
        rpow (a j) s) L (c * minimaxRadius n L α β (fun j => rpow (a j) s)),
        seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β :=
    fun hn hL hs ha0 hamono hatop hlt hc θ hθ =>
      tele_empty_small hα0 hα1 hβ0 hβ1 hαβ hn hL hs ha0 hamono hatop hlt hc θ hθ
  have htele_ub : ∀ m : ℕ, teleThresh α m ≤ rlog (1 / α) + 2 * rlog ((m : ℝ) + 2) :=
    teleThresh_le_log hα0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let Cd' : ℝ := (5 * (d : ℝ)) ^ d
  have hCd'_ge5 : (5 : ℝ) ≤ Cd' := by
    dsimp only [Cd']
    calc (5 : ℝ) = 5 ^ 1 := (pow_one 5).symm
      _ ≤ (5 * (d : ℝ)) ^ 1 := by rw [pow_one]; linarith
      _ ≤ (5 * (d : ℝ)) ^ d := pow_le_pow_right₀ (by linarith) hd
  let Ud : ℝ := 3 + rlog2 (Cd' * (d : ℝ) ^ d)
  have hUd_pos : 3 ≤ Ud := by
    have h1 : 1 ≤ Cd' * (d : ℝ) ^ d := by nlinarith [one_le_pow₀ hd1 (n := d)]
    dsimp only [Ud]; unfold rlog2; linarith [div_nonneg (rlog_nonneg h1) rlog_two_pos.le]
  let Tboot : ℝ := 2 * rlog (1 / α) + 4 * rlog (Ud + 2 * (d : ℝ) + 2) + 8 * rlog 2
  have hTboot_ge1 : 1 ≤ Tboot := by
    have h1 : 1 ≤ Ud + 2 * (d : ℝ) + 2 := by linarith
    have hlog2_half : (1 / 2 : ℝ) ≤ rlog 2 := by
      have := rlog_one_add_ge_half zero_le_one le_rfl; norm_num at this; exact this
    dsimp only [Tboot]; linarith [rlog_nonneg h1]
  let B_m : ℝ :=
    5 + (d : ℝ) * rlog2 3 + 2 / rlog 2 + 2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β)))
  have hBm_ge1 : 1 ≤ B_m := by
    have : 0 ≤ rlog2 3 := div_nonneg (rlog_nonneg (by norm_num)) rlog_two_pos.le
    dsimp only [B_m]
    linarith [mul_nonneg hd_pos.le this, div_pos (by norm_num : (0 : ℝ) < 2) rlog_two_pos,
      le_max_left 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β)))]
  let C1_d : ℝ := rlog (1 / α) + 2 * rlog B_m + 2
  have hC1d_ge1 : 1 ≤ C1_d := by dsimp only [C1_d]; linarith [rlog_nonneg hBm_ge1]
  let M_base : ℝ :=
    max (Real.sqrt 2 * rexp 2 + Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β))
    (max ((Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max (rexp 1) Tboot))
         ((Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * rexp (1 / 8)))
  let C_iso : ℝ := max 2 (Real.sqrt (M_base * Real.sqrt C1_d))
  refine ⟨C_iso, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro n L hn hL s hs θ hθ
  let W : ℝ := 1 + rlog (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)))
  have hW1 : 1 ≤ W := by
    dsimp only [W]
    have hnn : 0 ≤ (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)) :=
      div_nonneg (mul_nonneg hd_pos.le (le_max_left _ _)) (by linarith)
    linarith [rlog_nonneg (show 1 ≤
      1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)) by linarith)]
  have hWpow1 : 1 ≤ rpow W (s / (4 * s + (d : ℝ))) := by
    calc (1 : ℝ) = rpow 1 (s / (4 * s + (d : ℝ))) := (one_rpow _).symm
      _ ≤ rpow W (s / (4 * s + (d : ℝ))) := rpow_le_rpow zero_lt_one hW1 (by positivity)
  by_cases hsmall : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β)
  · exact hempty_small hn hL hs (isoSeq_zero d hd) (isoSeq_mono d hd) (isoSeq_tendsto d hd) hsmall
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by
        have h2 : 2 ≤ C_iso := le_max_left _ _
        exact h2.trans (le_mul_of_one_le_right (by linarith) hWpow1)))
      θ hθ
  · push Not at hsmall
    obtain ⟨D0, hD0_1, hD0_le, hD0_next, hD0_lb⟩ :=
      nonAdapt_oracle_exists hn hL hα0 hβ0 hαβ hs (isoSeq_zero d hd) (isoSeq_mono d hd)
        (isoSeq_tendsto d hd) hsmall
    have hD0_pos : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast hD0_1
    have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j =>
      lt_of_lt_of_le zero_lt_one (by
        rw [← isoSeq_zero d hd]; exact isoSeq_mono d hd (Nat.zero_le j))
    let m0 : ℕ := Nat.ceil (rlog2 (D0 : ℝ))
    have hD0_le_2m : D0 ≤ 2 ^ m0 := by
      have h1 : (D0 : ℝ) ≤ rpow 2 (m0 : ℝ) := by
        rw [← rpow_two_rlog2 hD0_pos]; exact rpow_le_rpow_of_exponent_le (by
          norm_num) (Nat.le_ceil _)
      rw [rpow_natCast (by norm_num) m0] at h1; exact_mod_cast h1
    have h2m_lt : ((2 ^ m0 : ℕ) : ℝ) ≤ 2 * (D0 : ℝ) := by
      have hD0_ge1R : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0_1
      have hm0_le : (m0 : ℝ) ≤ rlog2 (D0 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (rlog_nonneg hD0_ge1R) rlog_two_pos.le)).le
      calc ((2 ^ m0 : ℕ) : ℝ) = (2 : ℝ) ^ m0 := by push_cast; rfl
        _ = rpow 2 (m0 : ℝ) := (rpow_natCast (by norm_num : (0 : ℝ) < 2) m0).symm
        _ ≤ rpow 2 (rlog2 (D0 : ℝ) + 1) := rpow_le_rpow_of_exponent_le (by norm_num) hm0_le
        _ = 2 * (D0 : ℝ) := by
          rw [rpow_add (by norm_num), rpow_two_rlog2 hD0_pos, rpow_one (by norm_num)]; ring
    let t : ℝ := teleThresh α m0
    have ht_pos : 0 < t := lt_trans rlog_two_pos (teleThresh_ge_log2 hα0 hα1 m0)
    -- Step A: Zero-`s`-blow-up bound on `D0` and `t = teleThresh α m0 ≤ C1_d * W`
    have ht_le_W : t ≤ C1_d * W :=
      zd_bootstrap_stepA hα0 hα1 hαβ hd hn hL hs hD0_1 hD0_le
    -- Step B: Helper proving evaluation at `m0` gives `≤ (√2 + cTele / √δ) * √t * (minimaxRadius)²`
    have heval_m0 : L ^ 2 * rpow (isoSeq d hd (2 ^ m0)) (-s) +
        cTele α β * (Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * t) / n) ≤
        (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t) *
          (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
      have ha_le : rpow (isoSeq d hd (2 ^ m0)) (-s) ≤ rpow (isoSeq d hd D0) (-s) := by
        rw [rpow_neg (ha_pos _), rpow_neg (ha_pos _)]
        exact inv_anti₀ (rpow_pos (ha_pos _) _)
          (rpow_le_rpow (ha_pos _) (isoSeq_mono d hd hD0_le_2m) hs.le)
      have hD0_sq : Real.sqrt ((D0 + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (D0 : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; apply Real.sqrt_le_sqrt;
          exact_mod_cast (show D0 + 1 ≤ 2 * D0 by omega)
      have htail : L ^ 2 * rpow (isoSeq d hd (2 ^ m0)) (-s) ≤
          Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
        calc L ^ 2 * rpow (isoSeq d hd (2 ^ m0)) (-s)
            ≤ L ^ 2 * rpow (isoSeq d hd D0) (-s) := mul_le_mul_of_nonneg_left ha_le (sq_nonneg L)
          _ ≤ Real.sqrt (2 * leCamDelta α β) * Real.sqrt ((D0 + 1 : ℕ) : ℝ) / n := hD0_next.le
          _ ≤ Real.sqrt (2 * leCamDelta α β) * (Real.sqrt 2 * Real.sqrt (D0 : ℝ)) / n := by gcongr
          _ = Real.sqrt 2 * (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n) := by ring
          _ ≤ Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 :=
              mul_le_mul_of_nonneg_left hD0_lb (Real.sqrt_nonneg _)
      have hnoise : cTele α β * (Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * t) / n) ≤
          (cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t) *
            (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
        have hsq : Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * t) ≤
            Real.sqrt (max 1 t) / Real.sqrt (leCamDelta α β) *
              (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) := by
          have h1 : ((2 ^ m0 : ℕ) : ℝ) * t ≤
            (max 1 t / leCamDelta α β) * ((2 * leCamDelta α β) * (D0 : ℝ)) := by
            have : (max 1 t / leCamDelta α β) * ((2 * leCamDelta α β) * (D0 : ℝ)) =
              2 * (D0 : ℝ) * max 1 t := by
              field_simp [hδ.ne']
            rw [this]; exact mul_le_mul h2m_lt (le_max_right 1 t) ht_pos.le (by positivity)
          calc Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * t)
              ≤ Real.sqrt ((max 1 t / leCamDelta α β) * ((2 * leCamDelta α β) * (D0 : ℝ))) :=
                Real.sqrt_le_sqrt h1
            _ = Real.sqrt (max 1 t) / Real.sqrt (leCamDelta α β) *
              (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul (by
                  positivity)]
        calc cTele α β * (Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * t) / n)
            ≤ cTele α β * (Real.sqrt (max 1 t) / Real.sqrt (leCamDelta α β) *
                (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) / n) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hn.le) hct_pos.le
          _ = (cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t) *
                (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n) := by ring
          _ ≤ (cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t) *
                (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 :=
              mul_le_mul_of_nonneg_left hD0_lb (by positivity)
      have h1sq : 1 ≤ Real.sqrt (max 1 t) := by rw [Real.one_le_sqrt]; exact le_max_left 1 t
      have htail2 : L ^ 2 * rpow (isoSeq d hd (2 ^ m0)) (-s) ≤
          Real.sqrt 2 * Real.sqrt (max 1 t) *
            (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
        calc L ^ 2 * rpow (isoSeq d hd (2 ^ m0)) (-s)
            ≤ Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := htail
          _ ≤ Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 *
            Real.sqrt (max 1 t) :=
              le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) h1sq
          _ = Real.sqrt 2 * Real.sqrt (max 1 t) *
            (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by ring
      linarith [htail2, hnoise,
        show (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t) *
            (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 =
          Real.sqrt 2 * Real.sqrt (max 1 t) *
            (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 +
          cTele α β / Real.sqrt (leCamDelta α β) * Real.sqrt (max 1 t) *
            (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 by ring]
    -- Step C: Show `M_base * rpow (max 1 t) (2 s / (4 s + d)) ≤ C_iso^2 * rpow W (2 s / (4 s + d))`
    have hM_nn : 0 ≤ M_base := by
      dsimp only [M_base]
      exact le_trans (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rexp_nonneg 2))
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hct_pos.le) (Real.sqrt_nonneg _)))
          (le_max_left _ _)
    have hcoef_nn : 0 ≤ Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β) :=
      add_nonneg (Real.sqrt_nonneg _) (div_nonneg hct_pos.le (Real.sqrt_nonneg _))
    have htarget_ge : M_base * rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) ≤
        C_iso ^ 2 * rpow W (2 * s / (4 * s + (d : ℝ))) := by
      have hC_sq : M_base * Real.sqrt C1_d ≤ C_iso ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 2 (Real.sqrt (M_base *
          Real.sqrt C1_d))) 2
        rwa [Real.sq_sqrt (mul_nonneg hM_nn (Real.sqrt_nonneg _))] at this
      have hmax_le : max 1 t ≤ C1_d * W :=
        max_le (le_mul_of_one_le_right (by linarith) hW1 |>.trans' hC1d_ge1) ht_le_W
      have hexp_le : 2 * s / (4 * s + (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hr_le : rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) ≤
        Real.sqrt C1_d * rpow W (2 * s / (4 * s + (d : ℝ))) := by
        calc rpow (max 1 t) (2 * s / (4 * s + (d : ℝ)))
            ≤ rpow (C1_d * W) (2 * s / (4 * s + (d : ℝ))) :=
              rpow_le_rpow (lt_of_lt_of_le zero_lt_one (le_max_left 1 t)) hmax_le (div_nonneg (by
                linarith) (by linarith))
          _ = rpow C1_d (2 * s / (4 * s + (d : ℝ))) * rpow W (2 * s / (4 * s + (d : ℝ))) :=
              mul_rpow (by linarith) (by linarith) _
          _ ≤ rpow C1_d (1 / 2) * rpow W (2 * s / (4 * s + (d : ℝ))) :=
              mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hC1d_ge1 hexp_le)
                (rpow_nonneg (by linarith) _)
          _ = Real.sqrt C1_d * rpow W (2 * s / (4 * s + (d : ℝ))) := by
            rw [rpow_half_eq_sqrt (by linarith)]
      calc M_base * rpow (max 1 t) (2 * s / (4 * s + (d : ℝ)))
          ≤ (M_base * Real.sqrt C1_d) * rpow W (2 * s / (4 * s + (d : ℝ))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr_le hM_nn
        _ ≤ C_iso ^ 2 * rpow W (2 * s / (4 * s + (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hC_sq (rpow_nonneg (by linarith) _)
    have hρ_sq_eq :
      (C_iso * rpow W (s / (4 * s + (d : ℝ))) *
      minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 =
        C_iso ^ 2 * rpow W (2 * s / (4 * s + (d : ℝ))) *
          (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
      rw [mul_pow, mul_pow, ← rpow_two (rpow_pos (by linarith) _), rpow_mul (by linarith)]
      congr 3; ring
    -- Step D: Exhaustive 3-Case Bootstrap!
    let D1 : ℕ := Nat.ceil ((D0 : ℝ) * rpow (max 1 t) (-(d : ℝ) / (4 * s + (d : ℝ))))
    by_cases hcase1 : t ≤ rexp 1 ∨ (d : ℝ) * rlog t ≤ s
    · -- **Case 1 (`t ≤ e` or `s ≥ d log t`):** evaluate at `m = m0`
      refine teleRegion_typeII_at hn hα0 hα1 hβ0 hs (isoSeq_zero d hd) (isoSeq_mono d hd) m0 ?_ hθ
      rw [hρ_sq_eq]
      refine heval_m0.trans (mul_le_mul_of_nonneg_right (le_trans ?_ htarget_ge) (sq_nonneg _))
      rcases hcase1 with hte | hsd
      · have h1 : Real.sqrt (max 1 t) ≤ Real.sqrt (max (rexp 1) Tboot) :=
          Real.sqrt_le_sqrt
            (max_le (le_trans (one_le_rexp zero_le_one) (le_max_left _ _))
            (hte.trans (le_max_left _ _)))
        have h2 : 1 ≤ rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) := by
          calc (1 : ℝ) = rpow 1 (2 * s / (4 * s + (d : ℝ))) := (one_rpow _).symm
            _ ≤ rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) :=
                rpow_le_rpow zero_lt_one (le_max_left 1 t) (div_nonneg (by linarith) (by linarith))
        have hM1 : (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) *
          Real.sqrt (max (rexp 1) Tboot) ≤ M_base :=
          (le_max_left _ _).trans (le_max_right _ _)
        calc (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t)
            ≤ (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) *
              Real.sqrt (max (rexp 1) Tboot) :=
              mul_le_mul_of_nonneg_left h1 hcoef_nn
          _ ≤ M_base := hM1
          _ ≤ M_base * rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) := le_mul_of_one_le_right hM_nn h2
      · by_cases hte : t ≤ rexp 1
        · have h1 : Real.sqrt (max 1 t) ≤ Real.sqrt (max (rexp 1) Tboot) :=
            Real.sqrt_le_sqrt
              (max_le (le_trans (one_le_rexp zero_le_one) (le_max_left _ _))
              (hte.trans (le_max_left _ _)))
          have h2 : 1 ≤ rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) := by
            calc (1 : ℝ) = rpow 1 (2 * s / (4 * s + (d : ℝ))) := (one_rpow _).symm
              _ ≤ rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) :=
                  rpow_le_rpow zero_lt_one (le_max_left 1 t) (div_nonneg (by linarith) (by
                    linarith))
          have hM1 : (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) *
            Real.sqrt (max (rexp 1) Tboot) ≤ M_base :=
            (le_max_left _ _).trans (le_max_right _ _)
          calc (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t)
              ≤ M_base := (mul_le_mul_of_nonneg_left h1 hcoef_nn).trans hM1
            _ ≤ M_base * rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) :=
              le_mul_of_one_le_right hM_nn h2
        · push Not at hte
          have ht1 : 1 < t := lt_trans (lt_trans (by norm_num : (1 : ℝ) < 2) two_lt_rexp_one) hte
          have hmaxt : max 1 t = t := max_eq_right ht1.le
          rw [hmaxt]
          have hratio_le : Real.sqrt t ≤ rexp (1 / 8) * rpow t (2 * s / (4 * s + (d : ℝ))) := by
            rw [← rpow_half_eq_sqrt ht_pos, rpow_of_pos ht_pos, rpow_of_pos ht_pos, ← rexp_add]
            apply rexp_mono
            have hdiff : 1 / 2 * rlog t - 2 * s / (4 * s + (d : ℝ)) * rlog t =
                (d : ℝ) * rlog t / (2 * (4 * s + (d : ℝ))) := by
              field_simp [(by linarith : 4 * s + (d : ℝ) ≠ 0)]; ring
            have hle_18 : (d : ℝ) * rlog t / (2 * (4 * s + (d : ℝ))) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            linarith
          have hM2 : (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * rexp (1 / 8) ≤
            M_base :=
            (le_max_right _ _).trans (le_max_right _ _)
          calc (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt t
              ≤ ((Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * rexp (1 / 8)) *
                rpow t (2 * s / (4 * s + (d : ℝ))) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hratio_le hcoef_nn
            _ ≤ M_base * rpow t (2 * s / (4 * s + (d : ℝ))) :=
                mul_le_mul_of_nonneg_right hM2 (rpow_nonneg ht_pos _)
    · push Not at hcase1
      rcases hcase1 with ⟨hte, hsd_lt⟩
      have ht1 : 1 < t := lt_trans (lt_trans (by norm_num : (1 : ℝ) < 2) two_lt_rexp_one) hte
      have hlogt_gt1 : 1 < rlog t := by rw [← rlog_rexp 1]; exact rlog_lt_rlog (rexp_pos 1) hte
      have hmaxt : max 1 t = t := max_eq_right ht1.le
      by_cases hcase2 : (D1 : ℝ) < Cd' * (max 1 s) ^ d
      -- **Case 2 (`t > e`, `s < d log t`, `D1 < Cd' * max(1, s)^d`):** self-bounding bootstrap `t
      -- ≤ Tboot`!
      · have ht_boot : t ≤ Tboot := zd_bootstrap_case2_tboot hα0 hd hs hD0_1 hte hsd_lt hcase2
        refine teleRegion_typeII_at hn hα0 hα1 hβ0 hs (isoSeq_zero d hd) (isoSeq_mono d hd) m0 ?_ hθ
        rw [hρ_sq_eq]
        refine heval_m0.trans (mul_le_mul_of_nonneg_right (le_trans ?_ htarget_ge) (sq_nonneg _))
        have h1 : Real.sqrt (max 1 t) ≤ Real.sqrt (max (rexp 1) Tboot) :=
          Real.sqrt_le_sqrt
            (max_le (le_trans (one_le_rexp zero_le_one) (le_max_left _ _))
            (ht_boot.trans (le_max_right _ _)))
        have h2 : 1 ≤ rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) := by
          calc (1 : ℝ) = rpow 1 (2 * s / (4 * s + (d : ℝ))) := (one_rpow _).symm
            _ ≤ rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) :=
                rpow_le_rpow zero_lt_one (le_max_left 1 t) (div_nonneg (by linarith only [hs]) (by
                  linarith only [hs, hd_pos]))
        have hM1 : (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) *
          Real.sqrt (max (rexp 1) Tboot) ≤ M_base :=
          (le_max_left _ _).trans (le_max_right _ _)
        calc (Real.sqrt 2 + cTele α β / Real.sqrt (leCamDelta α β)) * Real.sqrt (max 1 t)
            ≤ M_base := (mul_le_mul_of_nonneg_left h1 hcoef_nn).trans hM1
          _ ≤ M_base * rpow (max 1 t) (2 * s / (4 * s + (d : ℝ))) := le_mul_of_one_le_right hM_nn h2
      -- **Case 3 (`t > e`, `0 < s < d log t`, `D1 ≥ Cd' * max(1, s)^d`):** re-balance at `m1 =
      -- ⌈log2 D1⌉`!
      · push Not at hcase2
        have hD1_ge5 : 5 ≤ D1 := by
          have : (5 : ℝ) ≤ (D1 : ℝ) := by
            have hms : (1 : ℝ) ≤ (max 1 s) ^ d := one_le_pow₀ (le_max_left 1 s)
            exact hCd'_ge5.trans ((le_mul_of_one_le_right (by
              linarith only [hCd'_ge5]) hms).trans hcase2)
          exact_mod_cast this
        have hD1_le_D0 : D1 ≤ D0 := by
          have hle1 : rpow t (-(d : ℝ) / (4 * s + (d : ℝ))) ≤ 1 := by
            rw [← rpow_zero ht_pos]
            have hneg_le : -(d : ℝ) / (4 * s + (d : ℝ)) ≤ 0 := by
              rw [neg_div];
                exact neg_nonpos.mpr (div_nonneg hd_pos.le (by linarith only [hs, hd_pos]))
            exact rpow_le_rpow_of_exponent_le ht1.le hneg_le
          have hprod : (D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ))) ≤ (D0 : ℝ) :=
            mul_le_of_le_one_right hD0_pos.le hle1
          dsimp only [D1]; rw [hmaxt]; exact Nat.ceil_le.mpr hprod
        have hD1_ge_t : (D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ))) ≤ (D1 : ℝ) := by
          dsimp only [D1]; rw [hmaxt]; exact Nat.le_ceil _
        have hD1_lt_2 : (D1 : ℝ) < 2 * ((D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ)))) := by
          have hlt :=
            Nat.ceil_lt_add_one
            (mul_nonneg hD0_pos.le
            (rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 t)) (-(d : ℝ) /
            (4 * s + (d : ℝ)))))
          rw [hmaxt] at hlt
          have hge2 : (2 : ℝ) ≤ (D1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ D1)
          dsimp only [D1] at hge2 ⊢; rw [hmaxt] at hge2 ⊢; linarith only [hlt, hge2]
        let m1 : ℕ := Nat.ceil (rlog2 (D1 : ℝ))
        have hm1_le_m0 : m1 ≤ m0 :=
          Nat.ceil_mono (rlog2_mono (by exact_mod_cast (by omega : 0 < D1)) (by
            exact_mod_cast hD1_le_D0))
        have htm1_le : teleThresh α m1 ≤ t := by
          dsimp only [t, teleThresh]
          apply rlog_le_rlog (div_pos (by positivity) hα0)
          apply div_le_div_of_nonneg_right _ hα0.le
          have hm10 : (m1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm1_le_m0
          push_cast
          exact mul_le_mul (by linarith only [hm10]) (by linarith only [hm10]) (by positivity) (by
            positivity)
        have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast (by omega : 0 < D1)
        have hD1_le_2m1 : D1 ≤ 2 ^ m1 := by
          have h1 : (D1 : ℝ) ≤ rpow 2 (m1 : ℝ) := by
            rw [← rpow_two_rlog2 hD1_pos]
            exact rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          rw [rpow_natCast (by norm_num) m1] at h1; exact_mod_cast h1
        have h2m1_lt : ((2 ^ m1 : ℕ) : ℝ) < 4 * (D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ))) :=
          by
          have hD1_ge1R : (1 : ℝ) ≤ (D1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ D1)
          have hm1_le : (m1 : ℝ) ≤ rlog2 (D1 : ℝ) + 1 :=
            (Nat.ceil_lt_add_one (div_nonneg (rlog_nonneg hD1_ge1R) rlog_two_pos.le)).le
          have h2m1_le : ((2 ^ m1 : ℕ) : ℝ) ≤ 2 * (D1 : ℝ) := by
            calc ((2 ^ m1 : ℕ) : ℝ) = (2 : ℝ) ^ m1 := by push_cast; rfl
              _ = rpow 2 (m1 : ℝ) := (rpow_natCast (by norm_num : (0 : ℝ) < 2) m1).symm
              _ ≤ rpow 2 (rlog2 (D1 : ℝ) + 1) := rpow_le_rpow_of_exponent_le (by norm_num) hm1_le
              _ = 2 * (D1 : ℝ) := by
                rw [rpow_add (by norm_num), rpow_two_rlog2 hD1_pos, rpow_one (by norm_num)]; ring
          linarith only [h2m1_le, hD1_lt_2]
        have hspec_ratio : rpow (isoSeq d hd D0 / isoSeq d hd D1) s ≤
          rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) :=
          zd_bootstrap_case3_spec_ratio hd hs ht1 hD0_1 hD1_ge5 hD1_le_D0 hcase2 hD1_ge_t
        -- Evaluate `teleRegion_typeII_at` at `m = m1`!
        refine teleRegion_typeII_at hn hα0 hα1 hβ0 hs (isoSeq_zero d hd) (isoSeq_mono d hd) m1 ?_ hθ
        rw [hρ_sq_eq]
        have htail : L ^ 2 * rpow (isoSeq d hd (2 ^ m1)) (-s) ≤
            Real.sqrt 2 * rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) *
              (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
          have ha_le : rpow (isoSeq d hd (2 ^ m1)) (-s) ≤ rpow (isoSeq d hd D1) (-s) := by
            rw [rpow_neg (ha_pos _), rpow_neg (ha_pos _)]
            exact inv_anti₀ (rpow_pos (ha_pos _) _)
              (rpow_le_rpow (ha_pos _) (isoSeq_mono d hd hD1_le_2m1) hs.le)
          have hD0_sq : Real.sqrt ((D0 + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (D0 : ℝ) := by
            rw [← Real.sqrt_mul (by norm_num)]; apply Real.sqrt_le_sqrt;
              exact_mod_cast (show D0 + 1 ≤ 2 * D0 by omega)
          have hsplit : rpow (isoSeq d hd D1) (-s) =
              rpow (isoSeq d hd D0 / isoSeq d hd D1) s * rpow (isoSeq d hd D0) (-s) := by
            rw [div_rpow (ha_pos D0) (ha_pos D1) s, rpow_neg (ha_pos D0), rpow_neg (ha_pos D1)]
            field_simp [(rpow_pos (ha_pos D0) s).ne', (rpow_pos (ha_pos D1) s).ne']
          calc L ^ 2 * rpow (isoSeq d hd (2 ^ m1)) (-s)
              ≤ L ^ 2 * rpow (isoSeq d hd D1) (-s) := mul_le_mul_of_nonneg_left ha_le (sq_nonneg L)
            _ = rpow (isoSeq d hd D0 / isoSeq d hd D1) s * (L ^ 2 * rpow (isoSeq d hd D0) (-s)) :=
              by rw [hsplit]; ring
            _ ≤ (rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ)))) *
                  (Real.sqrt 2 * (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n)) := by
                refine mul_le_mul hspec_ratio ?_
                  (mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos D0) (-s)))
                  (mul_nonneg (rexp_nonneg 2) (rpow_nonneg ht_pos _))
                calc L ^ 2 * rpow (isoSeq d hd D0) (-s)
                    ≤ Real.sqrt (2 * leCamDelta α β) * Real.sqrt ((D0 + 1 : ℕ) : ℝ) / n :=
                      hD0_next.le
                  _ ≤ Real.sqrt (2 * leCamDelta α β) * (Real.sqrt 2 * Real.sqrt (D0 : ℝ)) / n := by
                    gcongr
                  _ = Real.sqrt 2 * (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n) := by
                    ring
            _ = Real.sqrt 2 * rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) *
                  (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n) := by ring
            _ ≤ Real.sqrt 2 * rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) *
                  (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 :=
                mul_le_mul_of_nonneg_left hD0_lb
                  (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rexp_nonneg 2))
                  (rpow_nonneg ht_pos _))
        have hnoise : cTele α β * (Real.sqrt (((2 ^ m1 : ℕ) : ℝ) * teleThresh α m1) / n) ≤
            (Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β)) *
              rpow t (2 * s / (4 * s + (d : ℝ))) *
              (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
          have hprod : ((2 ^ m1 : ℕ) : ℝ) * teleThresh α m1 ≤
              (4 * (D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ)))) * t :=
            mul_le_mul h2m1_lt.le htm1_le (lt_trans rlog_two_pos (teleThresh_ge_log2 hα0 hα1 m1)).le
              (mul_nonneg (mul_nonneg (by norm_num) hD0_pos.le) (rpow_nonneg ht_pos _))
          have ht_combine : rpow t (-(d : ℝ) / (4 * s + (d : ℝ))) * t =
            rpow t (4 * s / (4 * s + (d : ℝ))) := by
            conv_lhs => rhs; rw [← rpow_one ht_pos]
            rw [← rpow_add ht_pos]; congr 1
            field_simp [(by linarith : 4 * s + (d : ℝ) ≠ 0)]; ring
          have hsq : Real.sqrt (((2 ^ m1 : ℕ) : ℝ) * teleThresh α m1) ≤
              (Real.sqrt 2 / Real.sqrt (leCamDelta α β)) * rpow t (2 * s / (4 * s + (d : ℝ))) *
                (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) := by
            have heq : (4 * (D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ)))) * t =
                (2 / leCamDelta α β) * rpow t (4 * s / (4 * s + (d : ℝ))) *
                  ((2 * leCamDelta α β) * (D0 : ℝ)) := by
              rw [mul_assoc, ht_combine]
              have hne : leCamDelta α β ≠ 0 := hδ.ne'
              field_simp; ring
            rw [heq] at hprod
            have hrt : Real.sqrt (rpow t (4 * s / (4 * s + (d : ℝ)))) =
              rpow t (2 * s / (4 * s + (d : ℝ))) := by
              rw [← rpow_half_eq_sqrt (rpow_pos ht_pos _), rpow_mul ht_pos]; congr 1; ring
            calc Real.sqrt (((2 ^ m1 : ℕ) : ℝ) * teleThresh α m1)
                ≤ Real.sqrt ((2 / leCamDelta α β) * rpow t (4 * s / (4 * s + (d : ℝ))) *
                  ((2 * leCamDelta α β) * (D0 : ℝ))) :=
                  Real.sqrt_le_sqrt hprod
              _ = (Real.sqrt 2 / Real.sqrt (leCamDelta α β)) * rpow t (2 * s / (4 * s + (d : ℝ))) *
                    (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) := by
                  rw [Real.sqrt_mul (mul_nonneg (div_nonneg (by
                    norm_num) hδ.le) (rpow_nonneg ht_pos _)),
                    Real.sqrt_mul (div_nonneg (by norm_num) hδ.le), Real.sqrt_div (by norm_num),
                    hrt, Real.sqrt_mul (mul_nonneg (by norm_num) hδ.le)]
          calc cTele α β * (Real.sqrt (((2 ^ m1 : ℕ) : ℝ) * teleThresh α m1) / n)
              ≤ cTele α β *
                ((Real.sqrt 2 / Real.sqrt (leCamDelta α β)) * rpow t (2 * s / (4 * s + (d : ℝ))) *
                  (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) / n) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hn.le) hct_pos.le
            _ = (Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β)) *
              rpow t (2 * s / (4 * s + (d : ℝ))) *
                  (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n) := by ring
            _ ≤ (Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β)) *
              rpow t (2 * s / (4 * s + (d : ℝ))) *
                  (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 :=
                mul_le_mul_of_nonneg_left hD0_lb
                  (mul_nonneg
                  (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hct_pos.le) (Real.sqrt_nonneg _))
                  (rpow_nonneg ht_pos _))
        have hM0 : Real.sqrt 2 * rexp 2 + Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β) ≤
          M_base :=
          le_max_left _ _
        have hsum_le :
          (Real.sqrt 2 * rexp 2 + Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β)) *
            rpow t (2 * s / (4 * s + (d : ℝ))) ≤ C_iso ^ 2 * rpow W (2 * s / (4 * s + (d : ℝ))) :=
              by
          rw [← hmaxt]
          exact (mul_le_mul_of_nonneg_right hM0
            (rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 t)) _)).trans htarget_ge
        have hadd := add_le_add htail hnoise
        have hfac : Real.sqrt 2 * rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) *
              (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 +
            Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β) *
              rpow t (2 * s / (4 * s + (d : ℝ))) *
              (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 =
            (Real.sqrt 2 * rexp 2 + Real.sqrt 2 * cTele α β / Real.sqrt (leCamDelta α β)) *
              rpow t (2 * s / (4 * s + (d : ℝ))) *
              (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by ring
        exact hadd.trans (hfac ▸ mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _))

/-- **Lemma L7.3 (Single Infinite-Horizon Telescoping Test on `𝒮 = (0, ∞)` + 3-Case Bootstrap +
Both-End Collapse).** -/
theorem telescoping_test_noncompact {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    (∃ C_unif C_large : ℝ, 1 < C_unif ∧ 1 < C_large ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        ∀ (a : ℕ → ℝ), a 0 = 1 → Monotone a → Tendsto a atTop atTop →
          MeasurableSet (teleRegion n α) ∧
          (seqMeasure n 0 (teleRegion n α) ≤ ENNReal.ofReal α) ∧
          (∀ s : ℝ, 0 < s → ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
              (C_unif * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
                minimaxRadius n L α β (fun j => rpow (a j) s)),
            seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β) ∧
          (2 ≤ a 1 → ∀ s : ℝ, 0 < s →
            (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) ∨
              rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s) →
            ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
              (C_large * minimaxRadius n L α β (fun j => rpow (a j) s)),
            seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β)) ∧
    (∀ (d : ℕ) (hd : 1 ≤ d), ∃ C_iso : ℝ, 1 < C_iso ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        ∀ s : ℝ, 0 < s → ∀ θ ∈ H1Centered (fun j => rpow (isoSeq d hd j) s) L
            (C_iso *
              rpow (1 +
              rlog (1 +
              (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)))) (s / (4 * s + (d : ℝ))) *
              minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)),
          seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β) := by
  refine ⟨?_, fun d hd => telescoping_test_zd_bootstrap hα0 hα1 hβ0 hβ1 hαβ d hd⟩
  obtain ⟨C_unif, C_large, hCu, hCl, hgen⟩ := telescoping_test_general hα0 hα1 hβ0 hβ1 hαβ
  exact ⟨C_unif, C_large, hCu, hCl, fun n L hn hL a ha0 hamono hatop =>
    ⟨measurableSet_teleRegion n α, hgen n L hn hL a ha0 hamono hatop⟩⟩

/-! ### Lemma L7.4: Kraft Pareto Frontier & Sharp Lower Bounds on `(0, ∞)` and `[s_-, s_+]` -/

/-- Helper for L7.4(1): level-`α/2` deterministic oracle test at a single smoothness `s0 > 0`. -/
lemma oracle_test_exists {d : ℕ} (hd : 1 ≤ d) {α β n L s0 : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1)
    (hn : 0 < n) (hL : 0 < L) (hs0 : 0 < s0) :
    let cOr : ℝ := Real.sqrt (cUp (α / 2) β / cLow α β) + 1
    ∃ A_or : Set (ℕ → ℝ), MeasurableSet A_or ∧
      seqMeasure n 0 A_or ≤ ENNReal.ofReal (α / 2) ∧
      ∀ θ ∈ H1Centered (fun j =>
        rpow (isoSeq d hd j) s0) L (cOr * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)),
        seqMeasure n θ A_orᶜ ≤ ENNReal.ofReal β := by
  classical
  intro cOr
  have ha0 : isoSeq d hd 0 = 1 := isoSeq_zero d hd
  have hamono : Monotone (isoSeq d hd) := isoSeq_mono d hd
  have hatop : Tendsto (isoSeq d hd) atTop atTop := isoSeq_tendsto d hd
  have ha1 : ∀ j, 1 ≤ isoSeq d hd j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  have hα2_0 : 0 < α / 2 := by linarith
  have hα2_1 : α / 2 < 1 := by linarith
  have hlα2 : 0 < rlog (1 / (α / 2)) := rlog_pos (by rw [one_lt_div hα2_0]; exact hα2_1)
  have hcUp2_gt1 : 1 < cUp (α / 2) β := one_lt_cUp hα2_0 hα2_1 hβ0 hβ1
  have hcUp2_pos : 0 < cUp (α / 2) β := lt_trans zero_lt_one hcUp2_gt1
  have hcLow_pos : 0 < cLow α β := cLow_pos hαβ
  have hmr_lb := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs0 ha0 hamono hatop).2.1
  have hcOr_gt1 : 1 < cOr := by
    dsimp only [cOr]; linarith [Real.sqrt_pos.mpr (div_pos hcUp2_pos hcLow_pos)]
  have hcOr_sq : cUp (α / 2) β / cLow α β < cOr ^ 2 := by
    dsimp only [cOr]; rw [add_sq, Real.sq_sqrt (div_nonneg hcUp2_pos.le hcLow_pos.le)]
    have hsqnn := Real.sqrt_nonneg (cUp (α / 2) β / cLow α β)
    linarith
  by_cases hL_ge : L < cOr * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)
  · refine ⟨∅, MeasurableSet.empty, by simp, fun θ hθ => ?_⟩
    exfalso
    have hw1 : ∀ j, 1 ≤ rpow (isoSeq d hd j) s0 := fun j => by
      calc (1 : ℝ) = rpow 1 s0 := (one_rpow s0).symm
        _ ≤ rpow (isoSeq d hd j) s0 := rpow_le_rpow zero_lt_one (ha1 j) hs0.le
    have hle := hθ.2.trans (l2Sq_le_of_mem_ellipsoid hw1 hθ.1)
    have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp hle
    have hlt2 := pow_lt_pow_left₀ hL_ge hL.le (by norm_num : 2 ≠ 0)
    linarith
  · push Not at hL_ge
    have hmr_pos : 0 < minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0) := by
      by_contra hle; push Not at hle
      have hmr0 : minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0) = 0 :=
        le_antisymm hle (minimaxRadius_nonneg _ _ _ _ _)
      rw [hmr0, zero_pow (by norm_num)] at hmr_lb
      have hpr_pos : 0 < nonAdaptProxy n L (isoSeq d hd) s0 := by
        unfold nonAdaptProxy
        refine lt_min (sq_pos_of_pos hL) ?_
        refine lt_of_lt_of_le (div_pos zero_lt_one hn) (le_ciInf fun k => ?_)
        have h1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
        have h2 := div_le_div_of_nonneg_right h1 hn.le
        linarith [mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos (k + 1)) (-s0))]
      have := mul_pos hcLow_pos hpr_pos
      linarith
    have hlt_inf :
      (⨅ k : ℕ, L ^ 2 * rpow (isoSeq d hd (k + 1)) (-s0) + Real.sqrt ((k + 1 : ℕ) : ℝ) / n) <
        (cOr * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 / cUp (α / 2) β := by
      have hlt_proxy : nonAdaptProxy n L (isoSeq d hd) s0 <
          (cOr * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 / cUp (α / 2) β := by
        rw [lt_div_iff₀ hcUp2_pos, mul_pow]
        have h1 : cUp (α / 2) β * nonAdaptProxy n L (isoSeq d hd) s0 ≤
            (cUp (α / 2) β / cLow α β) *
              (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hcLow_pos]
          have := mul_le_mul_of_nonneg_left hmr_lb hcUp2_pos.le; linarith
        have h2 : (cUp (α / 2) β / cLow α β) *
          (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 <
            cOr ^ 2 * (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 :=
          mul_lt_mul_of_pos_right hcOr_sq (sq_pos_of_pos hmr_pos)
        linarith
      have hL_not :
        ¬ (L ^ 2 <
        (cOr * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 / cUp (α / 2) β) := by
        push Not
        have h1 : (cOr * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) hmr_pos.le) hL_ge 2
        exact (div_le_iff₀ hcUp2_pos).mpr
          (h1.trans (le_mul_of_one_le_right (sq_nonneg L) hcUp2_gt1.le))
      unfold nonAdaptProxy at hlt_proxy
      rcases lt_or_ge (L ^ 2) (⨅ k : ℕ,
        L ^ 2 * rpow (isoSeq d hd (k + 1)) (-s0) + Real.sqrt ((k + 1 : ℕ) : ℝ) / n) with h | h
      · rw [min_eq_left h.le] at hlt_proxy; exact absurd hlt_proxy hL_not
      · rwa [min_eq_right h] at hlt_proxy
    obtain ⟨k, hk⟩ :=
      (ciInf_lt_iff ⟨0, (by
        rintro _ ⟨j, rfl⟩
        exact add_nonneg (mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos _) _))
          (div_nonneg (Real.sqrt_nonneg _) hn.le))⟩).mp hlt_inf
    let D : ℕ := k + 1
    let B : Finset ℕ := Finset.range D
    have hB_card : B.card = D := Finset.card_range D
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
    let τ : ℝ := (2 / n) * (Real.sqrt ((D : ℝ) * rlog (1 / (α / 2))) + rlog (1 / (α / 2)))
    let A_or : Set (ℕ → ℝ) := {y | τ < quadStat n B y}
    refine ⟨A_or, (measurable_quadStat n B) (measurableSet_Ioi_real τ), ?_, ?_⟩
    · have ht := laurent_massart_block_tail hn hB_ne hlα2.le
      have hsub :
        A_or ⊆ {y | (2 / n) *
        (Real.sqrt ((B.card : ℝ) * rlog (1 / (α / 2))) + rlog (1 / (α / 2))) ≤ quadStat n B y} := by
        intro y hy; dsimp only [A_or, Set.mem_ofPred_eq] at hy
        change (2 / n) * (Real.sqrt ((B.card : ℝ) * rlog (1 / (α / 2))) + rlog (1 / (α / 2))) ≤
          quadStat n B y
        rw [hB_card]; exact hy.le
      have hval : rexp (-rlog (1 / (α / 2))) = α / 2 := by
        rw [one_div, rlog_inv hα2_0, neg_neg, rexp_rlog hα2_0]
      rw [hval] at ht; exact ((seqMeasure n 0).mono hsub).trans ht
    · intro θ hθ
      have houter : ∀ j ∉ B, rpow (isoSeq d hd D) s0 ≤ rpow (isoSeq d hd j) s0 := fun j hj => by
        simp only [B, Finset.mem_range, not_lt] at hj
        exact rpow_le_rpow (ha_pos D) (hamono hj) hs0.le
      have hμ := sum_sq_block_ge_of_mem_H1 (fun j => rpow_nonneg (ha_pos j) s0)
        (rpow_pos (ha_pos D) s0) houter hθ
      rw [div_eq_mul_inv, ← rpow_neg (ha_pos D)] at hμ
      have hk' := (lt_div_iff₀ hcUp2_pos).mp hk
      have hμ_ge : cUp (α / 2) β * (Real.sqrt (D : ℝ) / n) ≤ ∑ j ∈ B, (θ j) ^ 2 := by
        have h1 : L ^ 2 * rpow (isoSeq d hd D) (-s0) ≤
          (L ^ 2 * rpow (isoSeq d hd D) (-s0)) * cUp (α / 2) β :=
          le_mul_of_one_le_right (mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos D) (-s0)))
            hcUp2_gt1.le
        have h2 : L ^ 2 * rpow (isoSeq d hd D) (-s0) + cUp (α / 2) β * (Real.sqrt (D : ℝ) / n) ≤
            (cOr * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s0)) ^ 2 := by
          linarith [show (L ^ 2 * rpow (isoSeq d hd D) (-s0) + Real.sqrt (D : ℝ) / n) *
            cUp (α / 2) β =
            L ^ 2 * rpow (isoSeq d hd D) (-s0) * cUp (α / 2) β +
              cUp (α / 2) β * (Real.sqrt (D : ℝ) / n) by ring]
        linarith
      have hD1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
      have h1 : 2 * τ ≤
        (4 * Real.sqrt (rlog (1 / (α / 2))) + 4 * rlog (1 / (α / 2))) * (Real.sqrt (D : ℝ) / n) :=
        by
        dsimp only [τ]; rw [Real.sqrt_mul (Nat.cast_nonneg D)]
        have hle_l : rlog (1 / (α / 2)) ≤ rlog (1 / (α / 2)) * Real.sqrt (D : ℝ) :=
          le_mul_of_one_le_right hlα2.le hD1
        have := mul_le_mul_of_nonneg_left (show Real.sqrt (D : ℝ) *
          Real.sqrt (rlog (1 / (α / 2))) + rlog (1 / (α / 2)) ≤
            Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / (α / 2))) +
              rlog (1 / (α / 2)) * Real.sqrt (D : ℝ) by linarith)
          (by positivity : 0 ≤ 4 / n)
        linarith [show 2 *
          ((2 / n) * (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / (α / 2))) + rlog (1 / (α / 2)))) =
            (4 / n) *
              (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / (α / 2))) + rlog (1 / (α / 2))) by ring,
          show (4 / n) *
            (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / (α / 2))) +
            rlog (1 / (α / 2)) * Real.sqrt (D : ℝ)) =
            (4 * Real.sqrt (rlog (1 / (α / 2))) + 4 * rlog (1 / (α / 2))) *
              (Real.sqrt (D : ℝ) / n) by ring]
      have h2 : 32 / (β * n) ≤ (32 / β) * (Real.sqrt (D : ℝ) / n) := by
        rw [show 32 / (β * n) = (32 / β) * (1 / n) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD1 hn.le) (by positivity)
      have h3 : 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) =
        (4 / Real.sqrt β) * (Real.sqrt (D : ℝ) / n) := by
        rw [hB_card]; ring
      have hsum : 2 * τ + 32 / (β * n) + 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) ≤ ∑ j ∈ B,
        (θ j) ^ 2 := by
        have : cUp (α / 2) β * (Real.sqrt (D : ℝ) / n) =
            (4 * Real.sqrt (rlog (1 / (α / 2))) + 4 * rlog (1 / (α / 2))) *
              (Real.sqrt (D : ℝ) / n) +
            (4 / Real.sqrt β) * (Real.sqrt (D : ℝ) / n) +
            (32 / β) * (Real.sqrt (D : ℝ) / n) := by unfold cUp; ring
        linarith
      have hAc : A_orᶜ = {y | quadStat n B y ≤ τ} := by ext y; simp [A_or]
      rw [hAc]
      have hτ_nn : 0 ≤ τ :=
        mul_nonneg (div_nonneg (by norm_num) hn.le) (add_nonneg (Real.sqrt_nonneg _) hlα2.le)
      exact noncentral_chi2_typeII hn θ hB_ne hβ0 hτ_nn
        (by linarith [show 0 ≤ 32 / (β * n) by positivity,
              show 0 ≤ 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) by positivity])
        (by linarith [show 0 ≤ 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) by positivity])
        (by linarith [show 0 ≤ 32 / (β * n) by positivity])

/-- **Lemma L7.4 (Part 1): Pointwise `O_{α,β}(1)` at any `s₀ > 0` with `d`-independent `C_unif(α,
β)`.** -/
lemma pareto_frontier_pointwise {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    ∃ C_unif : ℝ, 1 < C_unif ∧
      ∀ (d : ℕ) (hd : 1 ≤ d) (n L s0 : ℝ), 0 < n → 0 < L → 0 < s0 →
        AchievableDet n L α β (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s}
          (fun s => (if s = s0 then Real.sqrt (cUp (α / 2) β / cLow α β) + 1
                     else C_unif * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4)) *
            minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) := by
  classical
  have hα2_0 : 0 < α / 2 := by linarith
  have hα2_1 : α / 2 < 1 := by linarith
  obtain ⟨C_unif0, _, hCu01, _, htele⟩ := telescoping_test_general hα2_0 hα2_1 hβ0 hβ1 (by linarith)
  let ratioScale : ℝ := max 1 (Real.sqrt (cUp (α / 2) β / cLow α β))
  have hratio1 : 1 ≤ ratioScale := le_max_left _ _
  refine ⟨C_unif0 * ratioScale,
    lt_of_lt_of_le hCu01 (le_mul_of_one_le_right (by linarith) hratio1), ?_⟩
  intro d hd n L s0 hn hL hs0
  have ha0 : isoSeq d hd 0 = 1 := isoSeq_zero d hd
  have hamono : Monotone (isoSeq d hd) := isoSeq_mono d hd
  have hatop : Tendsto (isoSeq d hd) atTop atTop := isoSeq_tendsto d hd
  obtain ⟨A_or, hAor_m, hAor_I, hAor_II⟩ := oracle_test_exists hd hα0 hα1 hβ0 hβ1 hαβ hn hL hs0
  have htele_n := htele n L hn hL (isoSeq d hd) ha0 hamono hatop
  refine ⟨A_or ∪ teleRegion n (α / 2), hAor_m.union (measurableSet_teleRegion n (α / 2)), ?_, ?_⟩
  · calc seqMeasure n 0 (A_or ∪ teleRegion n (α / 2))
        ≤ seqMeasure n 0 A_or + seqMeasure n 0 (teleRegion n (α / 2)) :=
          (seqMeasure n 0).union_le _ _
      _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add hAor_I htele_n.1
      _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  · intro s hs θ hθ
    change 0 < s at hs
    by_cases hss0 : s = s0
    · subst hss0
      simp only [↓reduceIte] at hθ
      exact ((seqMeasure n θ).mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
        (hAor_II θ hθ)
    · simp only [ite_eq_right hss0] at hθ
      have hmr_comp : minimaxRadius n L (α / 2) β (fun j => rpow (isoSeq d hd j) s) ≤
          ratioScale * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s) := by
        have h1 :=
          (nonAdaptive_minimax_exact hn hL hα2_0 hα2_1 hβ0 hβ1 (by
          linarith) hs ha0 hamono hatop).2.2
        have h2 := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs ha0 hamono hatop).2.1
        have hsq : (minimaxRadius n L (α / 2) β (fun j => rpow (isoSeq d hd j) s)) ^ 2 ≤
            (ratioScale * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
          have hcUp2_pos : 0 < cUp (α / 2) β :=
            lt_trans zero_lt_one (one_lt_cUp hα2_0 hα2_1 hβ0 hβ1)
          have hrat_sq : cUp (α / 2) β / cLow α β ≤ ratioScale ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 (Real.sqrt (cUp (α /
              2) β / cLow α β))) 2
            rwa [Real.sq_sqrt (div_nonneg hcUp2_pos.le (cLow_pos hαβ).le)] at this
          have hdiv : cUp (α / 2) β * nonAdaptProxy n L (isoSeq d hd) s ≤
              (cUp (α / 2) β / cLow α β) *
                (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (cLow_pos hαβ)]
            have := mul_le_mul_of_nonneg_left h2 hcUp2_pos.le; linarith
          rw [mul_pow]
          exact h1.trans (hdiv.trans (mul_le_mul_of_nonneg_right hrat_sq (sq_nonneg _)))
        have hnn1 := minimaxRadius_nonneg n L (α / 2) β (fun j => rpow (isoSeq d hd j) s)
        have hnn2 :=
          mul_nonneg (zero_le_one.trans hratio1) (minimaxRadius_nonneg n L α β (fun j =>
          rpow (isoSeq d hd j) s))
        nlinarith
      have hθ' : θ ∈ H1Centered (fun j => rpow (isoSeq d hd j) s) L
          (C_unif0 * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
            minimaxRadius n L (α / 2) β (fun j => rpow (isoSeq d hd j) s)) := by
        refine ⟨hθ.1, (ENNReal.ofReal_le_ofReal ?_).trans hθ.2⟩
        have hW_pos : 0 < 1 + rlog (1 + max 0 (rlog (n * L ^ 2))) := by
          linarith [rlog_nonneg (show 1 ≤
            1 + max 0 (rlog (n * L ^ 2)) by linarith [le_max_left 0 (rlog (n * L ^ 2))])]
        have hfac : C_unif0 * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
              minimaxRadius n L (α / 2) β (fun j => rpow (isoSeq d hd j) s) ≤
            C_unif0 * ratioScale * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
              minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s) := by
          have hnn : 0 ≤ C_unif0 * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) :=
            mul_nonneg (by linarith) (rpow_nonneg hW_pos _)
          have := mul_le_mul_of_nonneg_left hmr_comp hnn
          linarith [show C_unif0 * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
            (ratioScale * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) =
            C_unif0 * ratioScale * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
              minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s) by ring]
        exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by
          linarith) (rpow_nonneg hW_pos _)) (minimaxRadius_nonneg _ _ _ _ _)) hfac 2
      exact ((seqMeasure n θ).mono (Set.compl_subset_compl.mpr Set.subset_union_right)).trans
        (htele_n.2.1 s hs θ hθ')

/-- Helper for L7.4(2): given a feasible shell `m ≥ mMinIso d`, construct `s_m > 0` in `activeSet`
with
`blockExponent ≤ 8 * (cUp α β)² * C⁴`. -/
lemma noncompact_shell_witness {d : ℕ} (hd : 1 ≤ d) {α β n L C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1)
    (hn : 0 < n) (hL : 0 < L) (hC_ge1 : 1 ≤ C)
    {m : ℕ} (hm_lo : mMinIso d ≤ m)
    (hfeas : (2 * Real.sqrt 2 * C ^ 2 * cUp α β) * Real.sqrt ((2 : ℝ) ^ m) *
      rpow (isoSeq d hd (2 ^ m -
        1)) (max 1 (rlog (2 * Real.sqrt 2 * C ^ 2 * cUp α β) /
        rlog (1 + rlog 2 / (2 * (d : ℝ))))) ≤ n * L ^ 2) :
    let ρ : ℝ → ℝ := fun s => C * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)
    ∃ s > 0,
      s ∈ activeSet L (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s} (isoBlockR m) ρ ∧
      blockExponent n (isoBlockR m).card (ρ s) ≤ 8 * (cUp α β) ^ 2 * C ^ 4 := by
  intro ρ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcUp1 : 1 < cUp α β := one_lt_cUp hα0 hα1 hβ0 hβ1
  have ha0 : isoSeq d hd 0 = 1 := isoSeq_zero d hd
  have hamono : Monotone (isoSeq d hd) := isoSeq_mono d hd
  have hatop : Tendsto (isoSeq d hd) atTop atTop := isoSeq_tendsto d hd
  have ha1 : ∀ j, 1 ≤ isoSeq d hd j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  let lamd : ℝ := 1 + rlog 2 / (2 * (d : ℝ))
  have hlam_pos : 0 < lamd :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg rlog_two_pos.le (by positivity))
  have hloglam_pos : 0 < rlog lamd := rlog_pos (by
    dsimp only [lamd]; linarith [div_pos rlog_two_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hd_pos)])
  let Bc : ℝ := 2 * Real.sqrt 2 * C ^ 2 * cUp α β
  have hBc_gt1 : 1 < Bc := by
    have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC_ge1
    have h1 : 1 < 2 * Real.sqrt 2 := by linarith
    have h2 : 1 < 2 * Real.sqrt 2 * C ^ 2 :=
      lt_of_lt_of_le h1 (le_mul_of_one_le_right (by linarith) hC2)
    dsimp only [Bc]; exact lt_of_lt_of_le h2 (le_mul_of_one_le_right (by linarith) hcUp1.le)
  let S0 : ℝ := max 1 (rlog Bc / rlog lamd)
  have hS0_ge1 : 1 ≤ S0 := le_max_left _ _
  have hm_ge1 : 1 ≤ m := le_trans (by unfold mMinIso; omega) hm_lo
  have ha_ge2 : 2 ≤ isoSeq d hd (2 ^ m - 1) := by
    rw [← isoSeq_one d hd]; exact hamono (by
      have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; omega)
  have hloga_pos : 0 < rlog (isoSeq d hd (2 ^ m - 1)) := rlog_pos (by linarith)
  let X : ℝ := n * L ^ 2
  let sm : ℝ := rlog (X / (Bc * Real.sqrt ((2 : ℝ) ^ m))) / rlog (isoSeq d hd (2 ^ m - 1))
  have hsm_ge : S0 ≤ sm := by
    dsimp only [sm]; rw [le_div_iff₀ hloga_pos]
    have h1 : rpow (isoSeq d hd (2 ^ m - 1)) S0 ≤ X / (Bc * Real.sqrt ((2 : ℝ) ^ m)) := by
      rw [le_div_iff₀ (mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity)))]; linarith
    have h2 := rlog_le_rlog (rpow_pos (by linarith) _) h1
    rwa [rlog_rpow (by linarith)] at h2
  have hsm_pos : 0 < sm := lt_of_lt_of_le zero_lt_one (hS0_ge1.trans hsm_ge)
  have ha_sm_eq : rpow (isoSeq d hd (2 ^ m - 1)) sm = X / (Bc * Real.sqrt ((2 : ℝ) ^ m)) := by
    rw [rpow_of_pos (by linarith)]
    have hmul : sm * rlog (isoSeq d hd (2 ^ m - 1)) = rlog (X / (Bc * Real.sqrt ((2 : ℝ) ^ m))) :=
      div_mul_cancel₀ _ hloga_pos.ne'
    rw [hmul,
      rexp_rlog (div_pos (mul_pos hn (sq_pos_of_pos hL)) (mul_pos (by
      linarith) (Real.sqrt_pos.mpr (by positivity))))]
  have hL2_am : L ^ 2 * rpow (isoSeq d hd (2 ^ m - 1)) (-sm) = Bc * Real.sqrt ((2 : ℝ) ^ m) / n :=
    by
    rw [rpow_neg (by linarith), ha_sm_eq, inv_div]
    dsimp only [X]; field_simp [hn.ne', (sq_pos_of_pos hL).ne']
  have hdoub := isoSeq_doubling hd hm_lo
  have hnext_le : L ^ 2 * rpow (isoSeq d hd (2 ^ (m + 1))) (-sm) ≤ Real.sqrt ((2 : ℝ) ^ m) / n := by
    have h1 : lamd * isoSeq d hd (2 ^ m - 1) ≤ isoSeq d hd (2 ^ (m + 1)) :=
      hdoub.le.trans (hamono (Nat.sub_le _ _))
    have h2 : rpow lamd sm * rpow (isoSeq d hd (2 ^ m - 1)) sm ≤
      rpow (isoSeq d hd (2 ^ (m + 1))) sm := by
      rw [← mul_rpow hlam_pos (by linarith)]
      exact rpow_le_rpow (mul_pos hlam_pos (by linarith)) h1 hsm_pos.le
    have hBc_le_lam : Bc ≤ rpow lamd sm := by
      have hle : rlog Bc / rlog lamd ≤ sm := (le_max_right _ _).trans hsm_ge
      have hmul := (div_le_iff₀ hloglam_pos).mp hle
      rw [rpow_of_pos hlam_pos, ← rexp_rlog (by linarith : 0 < Bc)]
      exact rexp_mono hmul
    have h3 : Bc * rpow (isoSeq d hd (2 ^ m - 1)) sm ≤ rpow (isoSeq d hd (2 ^ (m + 1))) sm :=
      (mul_le_mul_of_nonneg_right hBc_le_lam (rpow_nonneg (by linarith) _)).trans h2
    have h4 : rpow (isoSeq d hd (2 ^ (m + 1))) (-sm) ≤
      Bc⁻¹ * rpow (isoSeq d hd (2 ^ m - 1)) (-sm) := by
      rw [rpow_neg (ha_pos _), rpow_neg (by linarith), ← mul_inv]
      exact inv_anti₀ (mul_pos (by linarith) (rpow_pos (by linarith) _)) h3
    calc L ^ 2 * rpow (isoSeq d hd (2 ^ (m + 1))) (-sm)
        ≤ L ^ 2 * (Bc⁻¹ * rpow (isoSeq d hd (2 ^ m - 1)) (-sm)) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg L)
      _ = Bc⁻¹ * (Bc * Real.sqrt ((2 : ℝ) ^ m) / n) := by rw [← hL2_am]; ring
      _ = Real.sqrt ((2 : ℝ) ^ m) / n := by field_simp [(by linarith : Bc ≠ 0)]
  have hproxy_le : nonAdaptProxy n L (isoSeq d hd) sm ≤
    2 * Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) / n := by
    have h1 :=
      nonAdaptProxy_le_at hn (L := L) (isoSeq d hd) ha_pos sm (2 ^ (m + 1)) (Nat.one_le_pow _ _ (by
      norm_num))
    have hsq : Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) := by
      push_cast; rw [pow_succ, mul_comm _ (2 : ℝ), Real.sqrt_mul (by norm_num)]
    rw [hsq] at h1
    have hs2_ge1 : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    have h2 : Real.sqrt ((2 : ℝ) ^ m) / n + Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) / n ≤
        2 * Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) / n := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hn.le
      have := mul_le_mul_of_nonneg_right hs2_ge1 (Real.sqrt_nonneg ((2 : ℝ) ^ m))
      linarith [show 2 * Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) =
        Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) + Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) by ring]
    linarith
  have hρsm_sq : (ρ sm) ^ 2 ≤ Bc * Real.sqrt ((2 : ℝ) ^ m) / n := by
    have hub := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hsm_pos ha0 hamono hatop).2.2
    dsimp only [ρ]; rw [mul_pow]
    calc C ^ 2 * (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) sm)) ^ 2
        ≤ C ^ 2 * (cUp α β * nonAdaptProxy n L (isoSeq d hd) sm) :=
          mul_le_mul_of_nonneg_left hub (sq_nonneg C)
      _ ≤ C ^ 2 * (cUp α β * (2 * Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ m) / n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hproxy_le (by
            linarith)) (sq_nonneg C)
      _ = Bc * Real.sqrt ((2 : ℝ) ^ m) / n := by dsimp only [Bc]; ring
  refine ⟨sm, hsm_pos, ⟨hsm_pos, fun j hj => ?_⟩, ?_⟩
  · have hj_le := isoBlockR_le_max m hj
    have h1 : rpow (isoSeq d hd j) sm ≤ rpow (isoSeq d hd (2 ^ m - 1)) sm :=
      rpow_le_rpow (ha_pos j) (hamono hj_le) hsm_pos.le
    calc rpow (isoSeq d hd j) sm * (ρ sm) ^ 2
        ≤ rpow (isoSeq d hd (2 ^ m - 1)) sm * (L ^ 2 * rpow (isoSeq d hd (2 ^ m - 1)) (-sm)) :=
          mul_le_mul h1 (hρsm_sq.trans_eq hL2_am.symm) (sq_nonneg _) (rpow_nonneg (by linarith) _)
      _ = L ^ 2 * (rpow (isoSeq d hd (2 ^ m - 1)) sm * rpow (isoSeq d hd (2 ^ m - 1)) (-sm)) := by
        ring
      _ = L ^ 2 := by
        rw [← rpow_add (by linarith), add_neg_cancel, rpow_zero (by linarith), mul_one]
  · refine (min_le_left _ _).trans ?_
    have hK_eq : 2 * ((isoBlockR m).card : ℝ) = (2 : ℝ) ^ m := by
      rw [isoBlockR_card, ite_eq_right (by omega : m ≠ 0)]
      have : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [hK_eq]
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hρsm_sq 2
    rw [div_pow, mul_pow Bc, Real.sq_sqrt (by positivity)] at hsq
    have h1 : n ^ 2 * (ρ sm) ^ 4 ≤ Bc ^ 2 * (2 : ℝ) ^ m := by
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg n)
      have hl : n ^ 2 * ((ρ sm) ^ 2) ^ 2 = n ^ 2 * (ρ sm) ^ 4 := by ring
      have hr : n ^ 2 * (Bc ^ 2 * (2 : ℝ) ^ m / n ^ 2) = Bc ^ 2 * (2 : ℝ) ^ m := by
        field_simp [hn.ne']
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hBc2 : Bc ^ 2 = 8 * (cUp α β) ^ 2 * C ^ 4 := by
      dsimp only [Bc]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hBc2] at h1
    exact h1

/-- Helper for L7.4(2): elementary parameter bounds for the active shell interval `[mMinIso d,
M_max]`. -/
lemma noncompact_params_bounds {d : ℕ} (hd : 1 ≤ d) {α β X C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (_hαβ : α + β < 1)
    (_hX_pos : 0 < X) (hC_ge1 : 1 ≤ C)
    (hy_ge :
      let K_B : ℝ := max 1 (2 * Real.sqrt 2 * cUp α β)
      let K_S : ℝ := (8 / rlog 2) * (rlog K_B + 4) + 3
      let K_d : ℝ :=
        (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) + rlog2 K_B +
        4 / rlog 2 + 1
      max (rexp 2) (max (rpow (2 * K_S) 8)
        (max (rpow (4 * rlog 2 * K_d) 4)
          (max (rpow (4 * rlog 2 * ((mMinIso d : ℝ) + 2)) (4 / 3))
            (rpow (8 * leCamC0 α β) 4)))) ≤ rlog X)
    (hC_lt_ly : C < rpow (rlog (rlog X)) (1 / 4)) :
    let y : ℝ := rlog X
    let lamd : ℝ := 1 + rlog 2 / (2 * (d : ℝ))
    let Bc : ℝ := 2 * Real.sqrt 2 * C ^ 2 * cUp α β
    let S0 : ℝ := max 1 (rlog Bc / rlog lamd)
    let M_max : ℕ := Nat.floor ((rlog2 X / 2) / rpow y (1 / 4))
    (2 * S0 / (d : ℝ) + 1 / 2 ≤ rpow y (1 / 4)) ∧
    (rlog2 Bc + S0 * max 0 (rlog2 (5 * (d : ℝ))) ≤ (1 / 2) * rlog2 X) ∧
    ((1 / 4 : ℝ) * rpow y (3 / 4) ≤ ((M_max + 1 - mMinIso d : ℕ) : ℝ)) := by
  intro y lamd Bc S0 M_max
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcUp1 : 1 < cUp α β := one_lt_cUp hα0 hα1 hβ0 hβ1
  let K_B : ℝ := max 1 (2 * Real.sqrt 2 * cUp α β)
  let K_S : ℝ := (8 / rlog 2) * (rlog K_B + 4) + 3
  let K_d : ℝ :=
    (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) + rlog2 K_B +
    4 / rlog 2 + 1
  have hy_gt_e2 : rexp 2 ≤ y := (le_max_left _ _).trans hy_ge
  have hy_pos : 0 < y := lt_of_lt_of_le (rexp_pos 2) hy_gt_e2
  have hlogy_ge2 : 2 ≤ rlog y := by
    have := rlog_le_rlog (rexp_pos 2) hy_gt_e2; rwa [rlog_rexp] at this
  have hlogy_pos : 0 < rlog y := by linarith only [hlogy_ge2]
  have hloglam : rlog 2 / (4 * (d : ℝ)) ≤ rlog lamd := by
    have hx0 : 0 ≤ rlog 2 / (2 * (d : ℝ)) := div_nonneg rlog_two_pos.le (by positivity)
    have hx1 : rlog 2 / (2 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [rlog_two_lt_one, hd1]
    have h1 := rlog_one_add_ge_half hx0 hx1
    linarith only [h1, show rlog 2 / (2 * (d : ℝ)) / 2 = rlog 2 / (4 * (d : ℝ)) by ring]
  have hBc_gt1 : 1 < Bc := by
    have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC_ge1
    have h1 : 1 < 2 * Real.sqrt 2 := by linarith only [hs2]
    have h2 : 1 < 2 * Real.sqrt 2 * C ^ 2 :=
      lt_of_lt_of_le h1 (le_mul_of_one_le_right (by linarith only [h1]) hC2)
    dsimp only [Bc];
      exact lt_of_lt_of_le h2 (le_mul_of_one_le_right (by linarith only [h2]) hcUp1.le)
  have hy18 : 1 ≤ rpow y (1 / 8) := by
    calc (1 : ℝ) = rpow 1 (1 / 8) := (one_rpow _).symm
      _ ≤ rpow y (1 / 8) := rpow_le_rpow zero_lt_one (by
        linarith only [hy_gt_e2, one_le_rexp (by norm_num : (0 : ℝ) ≤ 2)]) (by norm_num)
  have hlogBc_le : rlog Bc ≤ rlog K_B + 4 * rpow y (1 / 8) := by
    have hBc_le : Bc ≤ K_B * Real.sqrt (rlog y) := by
      have hC2 : C ^ 2 ≤ Real.sqrt (rlog y) := by
        have := pow_le_pow_left₀ (by linarith only [hC_ge1]) hC_lt_ly.le 2
        rwa [← rpow_two (rpow_pos hlogy_pos _), rpow_mul hlogy_pos,
          show (1 / 4 : ℝ) * 2 = 1 / 2 by ring,
          rpow_half_eq_sqrt hlogy_pos] at this
      have hK : 2 * Real.sqrt 2 * cUp α β ≤ K_B := le_max_right _ _
      calc Bc = (2 * Real.sqrt 2 * cUp α β) * C ^ 2 := by dsimp only [Bc]; ring
        _ ≤ K_B * Real.sqrt (rlog y) :=
            mul_le_mul hK hC2 (sq_nonneg C) (zero_le_one.trans (le_max_left _ _))
    have h1 := rlog_le_rlog (by linarith only [hBc_gt1]) hBc_le
    rw [rlog_mul (by
      linarith only [le_max_left 1 (2 * Real.sqrt 2 * cUp α β)]) (Real.sqrt_pos.mpr hlogy_pos),
      rlog_sqrt hlogy_pos] at h1
    have h2 : rlog (rlog y) ≤ 8 * rpow y (1 / 8) := by
      have hly_le : rlog y ≤ y := by linarith only [rlog_le_sub_one hy_pos]
      exact (rlog_le_rlog hlogy_pos hly_le).trans (rlog_le_mul_rpow hy_pos (by
        norm_num : (0 : ℝ) < 8))
    linarith only [h1, h2]
  have hKB_nn : 0 ≤ rlog K_B := rlog_nonneg (le_max_left _ _)
  have h4dr_nn : 0 ≤ 4 * (d : ℝ) / rlog 2 :=
    div_nonneg (mul_nonneg (by norm_num) hd_pos.le) rlog_two_pos.le
  have hS0_div_d : 2 * S0 / (d : ℝ) + 1 / 2 ≤ rpow y (1 / 4) := by
    have hS0_le : 2 * S0 / (d : ℝ) ≤ (8 / rlog 2) * (rlog K_B + 4 * rpow y (1 / 8)) + 2 := by
      dsimp only [S0]
      rcases le_total 1 (rlog Bc / rlog lamd) with h | h
      · rw [max_eq_right h]
        have h1 : rlog Bc / rlog lamd ≤ rlog Bc / (rlog 2 / (4 * (d : ℝ))) :=
          div_le_div_of_nonneg_left (rlog_nonneg hBc_gt1.le) (div_pos rlog_two_pos (by
            positivity)) hloglam
        have h2 : 2 * (rlog Bc / (rlog 2 / (4 * (d : ℝ)))) / (d : ℝ) = (8 / rlog 2) * rlog Bc := by
          field_simp [rlog_two_pos.ne', hd_pos.ne']; ring
        have h3 : 2 * (rlog Bc / rlog lamd) / (d : ℝ) ≤ (8 / rlog 2) * rlog Bc := by
          rw [← h2]; gcongr
        have h4 :=
          mul_le_mul_of_nonneg_left hlogBc_le (div_nonneg (by
          norm_num : (0 : ℝ) ≤ 8) rlog_two_pos.le)
        linarith only [h3, h4]
      · rw [max_eq_left h]
        have h2d : 2 * (1 : ℝ) / (d : ℝ) ≤ 2 := by rw [div_le_iff₀ hd_pos]; linarith only [hd1]
        have hnn : 0 ≤ (8 / rlog 2) * (rlog K_B + 4 * rpow y (1 / 8)) :=
          mul_nonneg (div_nonneg (by
            norm_num) rlog_two_pos.le) (add_nonneg hKB_nn (mul_nonneg (by
            norm_num) (rpow_nonneg hy_pos (1 / 8))))
        linarith only [h2d, hnn]
    have hKS_le : 2 * S0 / (d : ℝ) + 1 / 2 ≤ K_S * rpow y (1 / 8) := by
      have h8r : 0 ≤ 8 / rlog 2 := div_nonneg (by norm_num) rlog_two_pos.le
      have h1 : (8 / rlog 2) * rlog K_B ≤ (8 / rlog 2) * rlog K_B * rpow y (1 / 8) :=
        le_mul_of_one_le_right (mul_nonneg h8r hKB_nn) hy18
      dsimp only [K_S]
      have hr1 : (8 / rlog 2 * (rlog K_B + 4) + 3) * rpow y (1 / 8) =
          (8 / rlog 2) * rlog K_B * rpow y (1 / 8) + (8 / rlog 2) * (4 * rpow y (1 / 8)) +
            3 * rpow y (1 / 8) := by ring
      have hr2 : (8 / rlog 2) * (rlog K_B + 4 * rpow y (1 / 8)) =
        (8 / rlog 2) * rlog K_B + (8 / rlog 2) * (4 * rpow y (1 / 8)) := by ring
      linarith only [hS0_le, h1, hy18, hr1, hr2]
    have hKS_pos : 0 < K_S := by
      have h1 : 0 ≤ (8 / rlog 2) * (rlog K_B + 4) :=
        mul_nonneg (div_nonneg (by norm_num) rlog_two_pos.le) (by linarith only [hKB_nn])
      dsimp only [K_S]; linarith only [h1]
    have hKS_y : K_S ≤ rpow y (1 / 8) := by
      have h1 : rpow (2 * K_S) 8 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge
      have h2 := rpow_le_rpow (rpow_pos (by linarith only [hKS_pos]) 8) h1 (by
        norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [rpow_mul (by linarith only [hKS_pos]), show (8 : ℝ) * (1 / 8) = 1 by ring, rpow_one (by
        linarith only [hKS_pos])] at h2
      linarith only [h2, hKS_pos]
    have hprod : rpow y (1 / 8) * rpow y (1 / 8) = rpow y (1 / 4) := by
      rw [← rpow_add hy_pos]; congr 1; norm_num
    exact hKS_le.trans ((mul_le_mul_of_nonneg_right hKS_y (rpow_nonneg hy_pos (1 /
      8))).trans_eq hprod)
  have hshift_le : rlog2 Bc + S0 * max 0 (rlog2 (5 * (d : ℝ))) ≤ (1 / 2) * rlog2 X := by
    have hS0_le_Kd : S0 ≤ (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * rpow y (1 / 8) + 1 := by
      dsimp only [S0]
      rcases le_total 1 (rlog Bc / rlog lamd) with h | h
      · rw [max_eq_right h]
        have h1 : rlog Bc / rlog lamd ≤ (4 * (d : ℝ) / rlog 2) * rlog Bc := by
          have h1a :=
            div_le_div_of_nonneg_left (rlog_nonneg hBc_gt1.le) (div_pos rlog_two_pos (by
            positivity)) hloglam
          have heq : rlog Bc / (rlog 2 / (4 * (d : ℝ))) = (4 * (d : ℝ) / rlog 2) * rlog Bc := by
            field_simp [rlog_two_pos.ne', hd_pos.ne']
          linarith only [h1a, heq]
        have h2 : rlog Bc ≤ (rlog K_B + 4) * rpow y (1 / 8) := by
          have hkb := le_mul_of_one_le_right hKB_nn hy18
          have hr : (rlog K_B + 4) * rpow y (1 / 8) =
            rlog K_B * rpow y (1 / 8) + 4 * rpow y (1 / 8) := by ring
          linarith only [hlogBc_le, hkb, hr]
        have h3 := mul_le_mul_of_nonneg_left h2 h4dr_nn
        have hr : (4 * (d : ℝ) / rlog 2) * ((rlog K_B + 4) * rpow y (1 / 8)) =
          (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * rpow y (1 / 8) := by ring
        linarith only [h1, h3, hr]
      · rw [max_eq_left h]
        have hnn : 0 ≤ (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * rpow y (1 / 8) :=
          mul_nonneg (mul_nonneg h4dr_nn (by linarith only [hKB_nn])) (rpow_nonneg hy_pos _)
        linarith only [hnn]
    have hlog2Bc : rlog2 Bc ≤ rlog2 K_B + (4 / rlog 2) * rpow y (1 / 8) := by
      unfold rlog2; have h1 := div_le_div_of_nonneg_right hlogBc_le rlog_two_pos.le
      rw [add_div, mul_div_right_comm] at h1; exact h1
    have hKd_le : rlog2 Bc + S0 * max 0 (rlog2 (5 * (d : ℝ))) ≤ K_d * rpow y (1 / 8) := by
      have hmax_nn : 0 ≤ max 0 (rlog2 (5 * (d : ℝ))) := le_max_left _ _
      have hKB2_nn : 0 ≤ rlog2 K_B := div_nonneg hKB_nn rlog_two_pos.le
      have hS0_bound : S0 ≤
        (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * rpow y (1 / 8) + rpow y (1 / 8) := by
        linarith only [hS0_le_Kd, hy18]
      have hM_mul : S0 * max 0 (rlog2 (5 * (d : ℝ))) ≤
          ((4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ))))) *
            rpow y (1 / 8) := by
        have h1 : S0 * max 0 (rlog2 (5 * (d : ℝ))) ≤
            ((4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) + 1) * max 0 (rlog2 (5 * (d : ℝ))) *
              rpow y (1 / 8) := by
          have hmul := mul_le_mul_of_nonneg_right hS0_bound hmax_nn
          have hr : ((4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * rpow y (1 / 8) + rpow y (1 / 8)) *
            max 0 (rlog2 (5 * (d : ℝ))) =
              ((4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) + 1) * max 0 (rlog2 (5 * (d : ℝ))) *
                rpow y (1 / 8) := by ring
          linarith only [hmul, hr]
        have h5d : rlog2 (5 * (d : ℝ)) ≤ 4 * (d : ℝ) / rlog 2 := by
          unfold rlog2; apply div_le_div_of_nonneg_right _ rlog_two_pos.le
          rw [rlog_mul (by norm_num) hd_pos]
          have h5 : rlog 5 ≤ 3 := by
            have h1' := rlog_le_sub_one (div_pos (by norm_num : (0 : ℝ) < 5) (rexp_pos 2))
            rw [rlog_div (by norm_num) (rexp_pos 2), rlog_rexp] at h1'
            have he2 : (4 : ℝ) ≤ rexp 2 := by
              have hp := pow_le_pow_left₀ (by norm_num) two_lt_rexp_one.le 2
              rw [show (rexp 1) ^ 2 = rexp 2 by rw [← rexp_nat_mul]; norm_num] at hp;
                linarith only [hp]
            have hdiv : 5 / rexp 2 ≤ 5 / 4 := div_le_div_of_nonneg_left (by
              norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) < 4) he2
            linarith only [h1', hdiv]
          have hd_log : rlog (d : ℝ) ≤ (d : ℝ) - 1 := rlog_le_sub_one hd_pos
          linarith only [h5, hd_log, hd1]
        have hA_ge : max 0 (rlog2 (5 * (d : ℝ))) ≤ (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) := by
          have hA1 : 4 * (d : ℝ) / rlog 2 ≤ (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) :=
            le_mul_of_one_le_right h4dr_nn (by linarith only [hKB_nn])
          exact max_le (by linarith only [h4dr_nn, hA1]) (h5d.trans hA1)
        have h3 : ((4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) + 1) * max 0 (rlog2 (5 * (d : ℝ))) ≤
            (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) := by
          have hr : (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) -
              ((4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) + 1) * max 0 (rlog2 (5 * (d : ℝ))) =
              (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) - max 0 (rlog2 (5 * (d : ℝ))) := by ring
          linarith only [hA_ge, hr]
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (rpow_nonneg hy_pos (1 / 8)))
      have hKB_y : rlog2 K_B ≤ rlog2 K_B * rpow y (1 / 8) := le_mul_of_one_le_right hKB2_nn hy18
      dsimp only [K_d]
      have hr :
        ((4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) + rlog2 K_B +
        4 / rlog 2 + 1) * rpow y (1 / 8) =
          (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) *
            rpow y (1 / 8) +
          rlog2 K_B * rpow y (1 / 8) + (4 / rlog 2) * rpow y (1 / 8) + rpow y (1 / 8) := by ring
      linarith only [hlog2Bc, hM_mul, hKB_y, hr, rpow_nonneg hy_pos (1 / 8)]
    have hKd_pos : 0 < K_d := by
      dsimp only [K_d]
      have h1 : 0 ≤ (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) :=
        mul_nonneg (mul_nonneg h4dr_nn (by linarith only [hKB_nn])) (by
          linarith only [le_max_left 0 (rlog2 (5 * (d : ℝ)))])
      have h2 : 0 ≤ rlog2 K_B := div_nonneg hKB_nn rlog_two_pos.le
      have h3 : 0 < 4 / rlog 2 := div_pos (by norm_num) rlog_two_pos
      linarith only [h1, h2, h3]
    have h4Kd_pos : 0 < 4 * rlog 2 * K_d := mul_pos (mul_pos (by norm_num) rlog_two_pos) hKd_pos
    have hKd_y : 4 * rlog 2 * K_d ≤ rpow y (1 / 4) := by
      have h1 : rpow (4 * rlog 2 * K_d) 4 ≤ y :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge
      have h2 := rpow_le_rpow (rpow_pos h4Kd_pos 4) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [rpow_mul h4Kd_pos, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one h4Kd_pos] at h2
    have hpow_le : rpow y (1 / 4) * rpow y (1 / 8) ≤ y := by
      rw [← rpow_add hy_pos, show (1 / 4 : ℝ) + 1 / 8 = 3 / 8 by ring]
      exact (rpow_le_rpow_of_exponent_le (by
        linarith only [hy_gt_e2, one_le_rexp (by norm_num : (0 : ℝ) ≤ 2)]) (by
        norm_num)).trans_eq (rpow_one hy_pos)
    have hfinal : K_d * rpow y (1 / 8) ≤ (1 / 2) * (y / rlog 2) := by
      have h1 := (mul_le_mul_of_nonneg_right hKd_y (rpow_nonneg hy_pos (1 / 8))).trans hpow_le
      have h2 : K_d * rpow y (1 / 8) ≤ y / (4 * rlog 2) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) rlog_two_pos)]
        have hrew : K_d * rpow y (1 / 8) * (4 * rlog 2) = 4 * rlog 2 * K_d * rpow y (1 / 8) := by
          ring
        linarith only [h1, hrew]
      have h3 : y / (4 * rlog 2) ≤ (1 / 2) * (y / rlog 2) := by
        have hdiff : (1 / 2) * (y / rlog 2) - y / (4 * rlog 2) = y / (4 * rlog 2) := by
          field_simp [rlog_two_pos.ne']; ring
        have hpos : 0 < y / (4 * rlog 2) :=
          div_pos hy_pos (mul_pos (by norm_num : (0 : ℝ) < 4) rlog_two_pos)
        linarith only [hdiff, hpos]
      exact h2.trans h3
    exact hKd_le.trans (by unfold rlog2; exact hfinal)
  have hM_sub_ge : (1 / 4 : ℝ) * rpow y (3 / 4) ≤ ((M_max + 1 - mMinIso d : ℕ) : ℝ) := by
    have hM_ge : (rlog2 X / 2) / rpow y (1 / 4) - 1 ≤ (M_max : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((rlog2 X / 2) / rpow y (1 / 4)); linarith only [h1]
    have hmmin_pos : 0 < 4 * rlog 2 * ((mMinIso d : ℝ) + 2) :=
      mul_pos (mul_pos (by
        norm_num) rlog_two_pos) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num))
    have h3 : y / rpow y (1 / 4) = rpow y (3 / 4) := by
      conv_lhs => lhs; rw [← rpow_one hy_pos]
      rw [← rpow_sub hy_pos]; congr 1; norm_num
    have hmmin_le : (mMinIso d : ℝ) + 2 ≤ (1 / 4) * (y / rlog 2) / rpow y (1 / 4) := by
      have h1 : rpow (4 * rlog 2 * ((mMinIso d : ℝ) + 2)) (4 / 3) ≤ y :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hy_ge
      have h2 := rpow_le_rpow (rpow_pos hmmin_pos (4 / 3)) h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [rpow_mul hmmin_pos, show (4 / 3 : ℝ) * (3 / 4) = 1 by ring, rpow_one hmmin_pos] at h2
      have h4 : (1 / 4 : ℝ) * (y / rlog 2) / rpow y (1 / 4) = rpow y (3 / 4) / (4 * rlog 2) := by
        rw [← h3]; field_simp [rlog_two_pos.ne', (rpow_pos hy_pos (1 / 4)).ne']
      rw [h4, le_div_iff₀ (mul_pos (by norm_num) rlog_two_pos)]
      have hrew : ((mMinIso d : ℝ) + 2) * (4 * rlog 2) = 4 * rlog 2 * ((mMinIso d : ℝ) + 2) := by
        ring
      linarith only [h2, hrew]
    have h34 : (1 / 4 : ℝ) * rpow y (3 / 4) ≤ (1 / 4) * (y / rlog 2) / rpow y (1 / 4) := by
      have h4 : (1 / 4 : ℝ) * (y / rlog 2) / rpow y (1 / 4) =
        ((1 / 4 : ℝ) * rpow y (3 / 4)) / rlog 2 := by
        rw [← h3]; field_simp [rlog_two_pos.ne', (rpow_pos hy_pos (1 / 4)).ne']
      rw [h4, le_div_iff₀ rlog_two_pos]
      exact mul_le_of_le_one_right (mul_nonneg (by
        norm_num) (rpow_nonneg hy_pos (3 / 4))) rlog_two_lt_one.le
    have hM_ge' : (1 / 2) * (y / rlog 2) / rpow y (1 / 4) - 1 ≤ (M_max : ℝ) := by
      have hrew : (rlog2 X / 2) / rpow y (1 / 4) = (1 / 2) * (y / rlog 2) / rpow y (1 / 4) := by
        unfold rlog2; dsimp only [y]; ring
      linarith only [hM_ge, hrew]
    have hhalf_eq : (1 / 2) * (y / rlog 2) / rpow y (1 / 4) =
        (1 / 4) * (y / rlog 2) / rpow y (1 / 4) + (1 / 4) * (y / rlog 2) / rpow y (1 / 4) := by ring
    have hnat_ge : mMinIso d ≤ M_max + 1 := by
      have hnn : 0 ≤ (1 / 4 : ℝ) * rpow y (3 / 4) := mul_nonneg (by norm_num) (rpow_nonneg hy_pos _)
      have : (mMinIso d : ℝ) ≤ (M_max : ℝ) + 1 := by
        linarith only [hM_ge', hhalf_eq, hmmin_le, h34, hnn]
      exact_mod_cast this
    rw [Nat.cast_sub hnat_ge, Nat.cast_add, Nat.cast_one]
    linarith only [hM_ge', hhalf_eq, hmmin_le, h34]
  exact ⟨hS0_div_d, hshift_le, hM_sub_ge⟩


end IsotropicNoncompact
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
