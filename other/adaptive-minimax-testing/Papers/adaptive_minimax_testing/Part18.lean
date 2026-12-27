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

public import Papers.adaptive_minimax_testing.Part17

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 18)

Part 18 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section AnisotropicAndGrowingD

/-- Unified **Lemma L8.4(3) (Compact anisotropic box lower bound on `∏ r, [s_lo r, s_hi r]`)**. -/
lemma aniso_packing_compact_box_lower_general {d : ℕ} (hd : 1 ≤ d) {α β Btail : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) (hBtail : 1 ≤ Btail)
    {w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ}
    (hw_ge : ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → ∀ k, anisoMaxWeight s k ≤ w s k)
    (hw_le : ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → ∀ k, w s k ≤ Btail * anisoMaxWeight s k)
    (hmr_ub : ∀ (n L : ℝ), 0 < n → 0 < L → 1 ≤ n * L ^ 2 →
      ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
        (minimaxRadius n L α β (w s)) ^ 2 ≤
          cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) *
            (rpow L (2 * (d : ℝ) / (4 * harmonicMean s + (d : ℝ))) *
              rpow n (-(4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))))
    (s_lo s_hi : Fin d → ℝ) (hs_lo : ∀ r, 0 < s_lo r) (hs_lt : ∀ r, s_lo r < s_hi r) :
    let Box : Set (Fin d → ℝ) := {s | ∀ r, s_lo r ≤ s r ∧ s r ≤ s_hi r}
    let sbar_hi := harmonicMean s_hi
    ∃ (c_box N2 : ℝ), 0 < c_box ∧ rexp 2 ≤ N2 ∧
      ∀ (n L : ℝ), 0 < n → 0 < L → N2 ≤ n * L ^ 2 →
        ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ),
          (∀ s ∈ Box, 0 < cn s ∧ cn s ≤ C) →
          Achievable n L α β w Box (fun s => cn s * minimaxRadius n L α β (w s)) →
          c_box * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (sbar_hi / (4 * sbar_hi + (d : ℝ))) ≤
            C := by
  intro Box sbar_hi
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  have hs_hi_pos : ∀ r, 0 < s_hi r := fun r => lt_trans (hs_lo r) (hs_lt r)
  let sbar_lo := harmonicMean s_lo
  have hsbar_lo_pos : 0 < sbar_lo := harmonicMean_pos hd0 hs_lo
  have hsbar_hi_pos : 0 < sbar_hi := harmonicMean_pos hd0 hs_hi_pos
  have hden_hi_pos : 0 < 4 * sbar_hi + (d : ℝ) := by linarith only [hsbar_hi_pos, hd_pos]
  let U_d : ℝ := cUp α β * (1 + rpow 3 ((d : ℝ) / 2))
  let U_tilde : ℝ := Btail * U_d
  have hUd_gt2 : 2 < U_d := by
    dsimp only [U_d]
    have h3 : 1 ≤ rpow 3 ((d : ℝ) / 2) := by
      rw [← one_rpow ((d : ℝ) / 2)]; exact rpow_le_rpow zero_lt_one (by norm_num) (by
        linarith only [hd_pos])
    nlinarith only [one_lt_cUp hα0 hα1 hβ0 hβ1, h3]
  have hUd_gt1 : 1 < U_d := by linarith only [hUd_gt2]
  have hUd_pos : 0 < U_d := lt_trans zero_lt_one hUd_gt1
  have hUt_gt2 : 2 < U_tilde := by dsimp only [U_tilde]; nlinarith only [hBtail, hUd_gt2]
  have hUt_pos : 0 < U_tilde := by linarith only [hUt_gt2]
  let p_B : ℝ := 1 + (d : ℝ) / (4 * sbar_lo)
  have hpB_ge1 : 1 ≤ p_B := by
    dsimp only [p_B];
    linarith only [div_pos hd_pos (by linarith only [hsbar_lo_pos] : 0 < 4 * sbar_lo)]
  let E_coef : ℝ := (U_d ^ 2 / 2) * rpow U_tilde (2 * p_B)
  have hEcoef_pos : 0 < E_coef :=
    mul_pos (div_pos (sq_pos_of_pos (by linarith only [hUd_gt1])) (by
    norm_num)) (rpow_pos hUt_pos _)
  have hEcoef_gt1 : 1 < E_coef := by
    have hUt_p : 1 ≤ rpow U_tilde (2 * p_B) := by
      rw [← one_rpow (2 * p_B)]; exact rpow_le_rpow zero_lt_one (by linarith only [hUt_gt2]) (by
        linarith only [hpB_ge1])
    dsimp only [E_coef]; nlinarith only [hUd_gt2, hUt_p]
  let c_box : ℝ := rpow (1 / (2 * rexp 1 * E_coef)) (sbar_hi / (4 * sbar_hi + (d : ℝ)))
  have hcbox_pos : 0 < c_box :=
    rpow_pos (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (rexp_pos 1)) hEcoef_pos)) _
  have hcbox_le1 : c_box ≤ 1 := by
    dsimp only [c_box]
    have hden : 1 ≤ 2 * rexp 1 * E_coef := by nlinarith only [two_lt_rexp_one, hEcoef_gt1]
    conv_rhs => rw [← one_rpow (sbar_hi / (4 * sbar_hi + (d : ℝ)))]
    exact rpow_le_rpow (div_pos zero_lt_one (by
      linarith only [hden])) ((div_le_one (by linarith only [hden])).mpr hden)
      (div_nonneg hsbar_hi_pos.le hden_hi_pos.le)
  let A_B : ℝ := rpow U_tilde p_B * Real.sqrt (rexp 1 * (d : ℝ))
  have hAB_pos : 0 < A_B :=
    mul_pos (rpow_pos hUt_pos _) (Real.sqrt_pos.mpr (mul_pos (rexp_pos 1) hd_pos))
  let δ_gap : ℝ := Finset.univ.inf' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ (fun r => 1 - s_lo r / s_hi r)
  have hδgap_pos : 0 < δ_gap := by
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' (H := ⟨⟨0, hd0⟩, Finset.mem_univ _⟩)
      (fun r => 1 - s_lo r / s_hi r)
    dsimp only [δ_gap]; rw [hr]
    linarith only [(div_lt_one (hs_hi_pos r)).mpr (hs_lt r)]
  let α_min : ℝ := 2 * sbar_hi / (4 * sbar_hi + (d : ℝ))
  have hαmin_pos : 0 < α_min := div_pos (by linarith only [hsbar_hi_pos]) hden_hi_pos
  let s_max : ℝ := Finset.univ.sup' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ s_hi
  have hsmax_pos : 0 < s_max :=
    lt_of_lt_of_le (hs_hi_pos ⟨0, hd0⟩) (Finset.le_sup' s_hi (Finset.mem_univ ⟨0, hd0⟩))
  let K_box : ℝ := 64 * s_max * rlog 2 / α_min ^ 2
  have hKbox_pos : 0 < K_box :=
    div_pos (mul_pos (mul_pos (by norm_num) hsmax_pos) rlog_two_pos) (sq_pos_of_pos hαmin_pos)
  let K_log : ℝ := 32 * (d : ℝ) / sbar_lo
  have hKlog_pos : 0 < K_log := div_pos (by linarith only [hd_pos]) hsbar_lo_pos
  let Y2 : ℝ := max (rexp 2)
    (max (rexp (rpow (2 / c_box) ((4 * sbar_hi + (d : ℝ)) / sbar_hi)))
      (max (rpow (max 1 (leCamC0 α β)) 4)
        (max (8 * rlog (max 1 A_B) + 64)
          (max (rexp (max (K_log * rlog (d : ℝ) + 4) (4 * K_log ^ 2)))
            (max (rpow (max 1 (4 * K_box / δ_gap)) 4) (rpow (max 1 (8 * K_box)) 8))))))
  refine ⟨c_box, rexp Y2, hcbox_pos,
    rexp_mono ((by linarith only [five_lt_rexp_two] : (2 : ℝ) ≤ rexp 2).trans (le_max_left _ _)),
      ?_⟩
  intro n L hn hL hnL_ge cn C hcn hach
  let y : ℝ := rlog (n * L ^ 2)
  have hy_ge_Y2 : Y2 ≤ y := by
    have h1 := rlog_le_rlog (rexp_pos Y2) hnL_ge; rwa [rlog_rexp] at h1
  have hy_ge_e2 : rexp 2 ≤ y := (le_max_left _ _).trans hy_ge_Y2
  have hy_pos : 0 < y := lt_of_lt_of_le (rexp_pos 2) hy_ge_e2
  have hnL_ge1 : 1 ≤ n * L ^ 2 :=
    (one_le_rexp (lt_of_lt_of_le (rexp_pos 2) (le_max_left _ _)).le).trans hnL_ge
  have hnL_pos : 0 < n * L ^ 2 := lt_of_lt_of_le zero_lt_one hnL_ge1
  have hlogy_ge2 : 2 ≤ rlog y := by
    have h1 := rlog_le_rlog (rexp_pos 2) hy_ge_e2; rwa [rlog_rexp] at h1
  have hlogy_pos : 0 < rlog y := by linarith only [hlogy_ge2]
  let C' : ℝ := max 1 C
  have hC'1 : 1 ≤ C' := le_max_left 1 C
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'1
  have hach' : Achievable n L α β w Box (fun s => C' * minimaxRadius n L α β (w s)) :=
    hach.mono_radius fun s hs => ⟨mul_nonneg (hcn s hs).1.le (minimaxRadius_nonneg _ _ _ _ _),
      mul_le_mul_of_nonneg_right ((hcn s hs).2.trans (le_max_right 1 C))
        (minimaxRadius_nonneg _ _ _ _ _)⟩
  have htarget_ge2 : 2 ≤ c_box * rpow ((d : ℝ) * rlog y) (sbar_hi / (4 * sbar_hi + (d : ℝ))) := by
    have hY_cb : rexp (rpow (2 / c_box) ((4 * sbar_hi + (d : ℝ)) / sbar_hi)) ≤ y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge_Y2
    have h1 : rpow (2 / c_box) ((4 * sbar_hi + (d : ℝ)) / sbar_hi) ≤ rlog y := by
      have := rlog_le_rlog (rexp_pos _) hY_cb; rwa [rlog_rexp] at this
    have h2 : rpow (2 / c_box) ((4 * sbar_hi + (d : ℝ)) / sbar_hi) ≤ (d : ℝ) * rlog y := by
      nlinarith only [h1, hd1, hlogy_pos]
    have h3 := rpow_le_rpow (rpow_pos (div_pos (by norm_num : (0 : ℝ) < 2) hcbox_pos) _) h2
      (div_nonneg hsbar_hi_pos.le hden_hi_pos.le)
    rw [rpow_mul (div_pos (by norm_num : (0 : ℝ) < 2) hcbox_pos),
      show (4 * sbar_hi + (d : ℝ)) / sbar_hi * (sbar_hi / (4 * sbar_hi + (d : ℝ))) = 1 by
        field_simp [hsbar_hi_pos.ne', hden_hi_pos.ne'],
      rpow_one (div_pos (by norm_num : (0 : ℝ) < 2) hcbox_pos)] at h3
    have hmul := mul_le_mul_of_nonneg_left h3 hcbox_pos.le
    have hrew : c_box * (2 / c_box) = 2 := by field_simp [hcbox_pos.ne']
    linarith only [hmul, hrew]
  suffices hgoal : c_box * rpow ((d : ℝ) * rlog y) (sbar_hi / (4 * sbar_hi + (d : ℝ))) ≤ C' by
    by_cases hC1 : 1 ≤ C
    · rwa [show C' = C from max_eq_right hC1] at hgoal
    · push Not at hC1
      rw [show C' = 1 from max_eq_left hC1.le] at hgoal
      linarith only [htarget_ge2, hgoal]
  by_cases hC_big : rpow ((d : ℝ) * rlog y) (sbar_hi / (4 * sbar_hi + (d : ℝ))) ≤ C'
  · have hmul := mul_le_mul_of_nonneg_right hcbox_le1
      (rpow_nonneg (mul_pos hd_pos hlogy_pos) (sbar_hi / (4 * sbar_hi + (d : ℝ))))
    linarith only [hmul, hC_big]
  · push Not at hC_big
    let τ : ℝ := rexp 1 * rpow C' ((4 * sbar_hi + (d : ℝ)) / sbar_hi)
    have hτ_ge1 : 1 ≤ τ := by
      have h1 : 1 ≤ rpow C' ((4 * sbar_hi + (d : ℝ)) / sbar_hi) := by
        rw [← one_rpow _];
          exact rpow_le_rpow zero_lt_one hC'1 (div_nonneg hden_hi_pos.le hsbar_hi_pos.le)
      dsimp only [τ]; nlinarith only [two_lt_rexp_one, h1]
    have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
    have hτ_lt : τ < rexp 1 * ((d : ℝ) * rlog y) := by
      have h1 := rpow_lt_rpow hC'_pos hC_big (div_pos hden_hi_pos hsbar_hi_pos)
      rw [rpow_mul (mul_pos hd_pos hlogy_pos),
        show sbar_hi / (4 * sbar_hi + (d : ℝ)) * ((4 * sbar_hi + (d : ℝ)) / sbar_hi) = 1 by
          field_simp [hsbar_hi_pos.ne', hden_hi_pos.ne'],
        rpow_one (mul_pos hd_pos hlogy_pos)] at h1
      exact mul_lt_mul_of_pos_left h1 (rexp_pos 1)
    let B : ℝ := rpow U_tilde p_B * Real.sqrt τ
    have hB_ge1 : 1 ≤ B := by
      have h1 : 1 ≤ rpow U_tilde p_B := by
        rw [← one_rpow p_B]; exact rpow_le_rpow zero_lt_one (by linarith only [hUt_gt2]) (by
          linarith only [hpB_ge1])
      have h2 : 1 ≤ Real.sqrt τ := by rw [Real.one_le_sqrt]; exact hτ_ge1
      dsimp only [B]; nlinarith only [h1, h2]
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
    have hB_le : B ≤ rpow (n * L ^ 2) (1 / 4) := by
      have hB_le_A : B ≤ A_B * Real.sqrt (rlog y) := by
        dsimp only [B, A_B]
        have hrt := Real.sqrt_le_sqrt hτ_lt.le
        rw [← mul_assoc, Real.sqrt_mul (mul_pos (rexp_pos 1) hd_pos).le] at hrt
        have hmul := mul_le_mul_of_nonneg_left hrt (rpow_nonneg hUt_pos p_B)
        linarith only [hmul]
      have hlogB : rlog B ≤ y / 4 := by
        have h1 := rlog_le_rlog hB_pos hB_le_A
        rw [rlog_mul hAB_pos (Real.sqrt_pos.mpr hlogy_pos), rlog_sqrt hlogy_pos] at h1
        have hY_AB : 8 * rlog (max 1 A_B) + 64 ≤ y :=
          ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans hy_ge_Y2
        have hy64 : 64 ≤ y := by
          have hnn : 0 ≤ rlog (max 1 A_B) := rlog_nonneg (le_max_left _ _)
          linarith only [hY_AB, hnn]
        have hll : rlog (rlog y) ≤ y / 8 := by
          have h2 : rlog (rlog y) ≤ rlog y := rlog_le_rlog hlogy_pos (by
            linarith only [rlog_le_sub_one hy_pos])
          have h4 := rlog_le_sub_one (div_pos hy_pos (by norm_num : (0 : ℝ) < 16))
          have h5 : rlog (y / 16) = rlog y - rlog 16 := rlog_div hy_pos (by norm_num)
          have h16 : rlog 16 ≤ 4 := by
            have h16eq : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            rw [h16eq, rlog_pow (by norm_num : (0 : ℝ) < 2) 4]; push_cast;
              linarith only [rlog_two_lt_one]
          linarith only [h2, h4, h5, h16, hy64]
        have hlogA : rlog A_B ≤ rlog (max 1 A_B) := rlog_le_rlog hAB_pos (le_max_right _ _)
        linarith only [h1, hll, hY_AB, hlogA, hy_pos]
      have hexp := rexp_mono hlogB
      rw [rexp_rlog hB_pos] at hexp
      have hrhs : rexp (y / 4) = rpow (n * L ^ 2) (1 / 4) := by
        rw [rpow_of_pos hnL_pos]; dsimp only [y]; congr 1; ring
      rwa [hrhs] at hexp
    -- Verify the two `hY_large` side conditions of `aniso_compact_box_packing`
    have hY_large1 : 16 * (d : ℝ) * (rlog (d : ℝ) + rlog (rlog y)) / sbar_lo ≤ rlog y := by
      have hY_kl : rexp (max (K_log * rlog (d : ℝ) + 4) (4 * K_log ^ 2)) ≤ y :=
        (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y2
      have hly_ge : max (K_log * rlog (d : ℝ) + 4) (4 * K_log ^ 2) ≤ rlog y := by
        have := rlog_le_rlog (rexp_pos _) hY_kl; rwa [rlog_rexp] at this
      have h1 : (K_log / 2) * rlog (d : ℝ) ≤ rlog y / 2 := by
        have := (le_max_left _ _).trans hly_ge; linarith only [this]
      have h2 : (K_log / 2) * rlog (rlog y) ≤ rlog y / 2 := by
        have hsqrt : rlog (rlog y) ≤ 2 * Real.sqrt (rlog y) := by
          have := rlog_le_div_rpow (p := 1 / 2) (by norm_num) hlogy_pos
          rw [rpow_half_eq_sqrt hlogy_pos] at this
          linarith only [this,
            show Real.sqrt (rlog y) / (1 / 2 : ℝ) = 2 * Real.sqrt (rlog y) by ring]
        have hK_le : K_log ≤ Real.sqrt (rlog y) / 2 := by
          have h4K : (2 * K_log) ^ 2 ≤ rlog y := by
            have := (le_max_right _ _).trans hly_ge; nlinarith only [this]
          have hrt := Real.sqrt_le_sqrt h4K
          rw [Real.sqrt_sq (by linarith only [hKlog_pos])] at hrt
          linarith only [hrt]
        have h3 : (K_log / 2) * rlog (rlog y) ≤
          (Real.sqrt (rlog y) / 4) * (2 * Real.sqrt (rlog y)) :=
          mul_le_mul (by
            linarith only [hK_le]) hsqrt (rlog_nonneg (by linarith only [hlogy_ge2])) (by
            linarith only [Real.sqrt_nonneg (rlog y)])
        have hrew : (Real.sqrt (rlog y) / 4) * (2 * Real.sqrt (rlog y)) = rlog y / 2 := by
          have hsq : Real.sqrt (rlog y) * Real.sqrt (rlog y) = rlog y :=
            Real.mul_self_sqrt hlogy_pos.le
          linarith only [hsq, show (Real.sqrt (rlog y) / 4) * (2 * Real.sqrt (rlog y)) =
            (Real.sqrt (rlog y) * Real.sqrt (rlog y)) / 2 by ring]
        linarith only [h3, hrew]
      have hrew : 16 * (d : ℝ) * (rlog (d : ℝ) + rlog (rlog y)) / sbar_lo =
          (K_log / 2) * rlog (d : ℝ) + (K_log / 2) * rlog (rlog y) := by dsimp only [K_log]; ring
      linarith only [h1, h2, hrew]
    have hY_large2 : 64 * s_max * rlog 2 / (α_min ^ 2 * min (δ_gap / 4) (1 / rlog y)) ≤
      rpow y (1 / 4) := by
      have hrew : 64 * s_max * rlog 2 / (α_min ^ 2 * min (δ_gap / 4) (1 / rlog y)) =
          K_box / min (δ_gap / 4) (1 / rlog y) := by dsimp only [K_box]; ring
      rw [hrew]
      by_cases hmin : δ_gap / 4 ≤ 1 / rlog y
      · rw [min_eq_left hmin]
        have hY_gap : rpow (max 1 (4 * K_box / δ_gap)) 4 ≤ y :=
          ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y2
        have hm1 : 0 < max 1 (4 * K_box / δ_gap) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h1 := rpow_le_rpow (rpow_pos hm1 4) hY_gap (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [rpow_mul hm1, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hm1] at h1
        have h2 : K_box / (δ_gap / 4) = 4 * K_box / δ_gap := by ring
        rw [h2]; exact (le_max_right _ _).trans h1
      · push Not at hmin
        rw [min_eq_right hmin.le,
          show K_box / (1 / rlog y) = K_box * rlog y by field_simp [hlogy_pos.ne']]
        have hY_8K : rpow (max 1 (8 * K_box)) 8 ≤ y :=
          ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y2
        have hm1 : 0 < max 1 (8 * K_box) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h1 := rpow_le_rpow (rpow_pos hm1 8) hY_8K (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [rpow_mul hm1, show (8 : ℝ) * (1 / 8) = 1 by ring, rpow_one hm1] at h1
        have hlogy_le : rlog y ≤ 8 * rpow y (1 / 8) := by
          have := rlog_le_div_rpow (p := 1 / 8) (by norm_num) hy_pos
          linarith only [this, show rpow y (1 / 8) / (1 / 8 : ℝ) = 8 * rpow y (1 / 8) by ring]
        have hprod : rpow y (1 / 8) * rpow y (1 / 8) = rpow y (1 / 4) := by
          rw [← rpow_add hy_pos]; congr 1; norm_num
        have hmul :=
          mul_le_mul ((le_max_right _ _).trans h1) hlogy_le hlogy_pos.le (rpow_nonneg hy_pos (1 /
          8))
        rw [show rpow y (1 / 8) * (8 * rpow y (1 / 8)) =
          8 * (rpow y (1 / 8) * rpow y (1 / 8)) by ring, hprod] at hmul
        linarith only [hmul]
    obtain ⟨ℬ, hℬ_card, hℬ_mem⟩ :=
      aniso_compact_box_packing hd hs_lo hs_lt hn hL hB_ge1 hC'1 hy_ge_e2 hB_le hC_big ⟨hY_large1,
      hY_large2⟩
    let E : ℝ := E_coef * τ
    have hE_pos : 0 < E := mul_pos hEcoef_pos hτ_pos
    have hact : ∀ m ∈ ℬ,
        ∃ s ∈ activeSet L w Box (anisoR m) (fun s => C' * minimaxRadius n L α β (w s)),
          blockExponent n (anisoR m).card (C' * minimaxRadius n L α β (w s)) ≤ E := by
      intro m hm
      obtain ⟨hm_ge1, hPm_lt, hsm_in, hsbar_ge_lo, hC'_le_τ⟩ := hℬ_mem m hm
      have hwit := aniso_packing_block_witness hd hn hL hBtail hUd_gt1 hB_ge1 hτ_ge1 hm_ge1 hPm_lt
      let Pm : ℝ := ∏ r : Fin d, Real.sqrt (dyadicB (m r))
      let Λm : ℝ := n * L ^ 2 / (B * Real.sqrt Pm)
      let sm : Fin d → ℝ := fun r => rlog Λm / rlog (dyadicB (m r))
      let sbar : ℝ := harmonicMean sm
      have hsm_pos : ∀ r, 0 < sm r := hwit.2.1.2
      have hsbar_pos : 0 < sbar := harmonicMean_pos hd0 hsm_pos
      have hden_pos : 0 < 4 * sbar + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
      have hcond : Btail * U_d * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ))) ≤ 1 := by
        have hratio_eq : Real.sqrt τ / B = rpow U_tilde (-p_B) := by
          dsimp only [B]; rw [rpow_neg hUt_pos];
            field_simp [(Real.sqrt_pos.mpr hτ_pos).ne', (rpow_pos hUt_pos _).ne']
        rw [hratio_eq, rpow_mul hUt_pos]
        change U_tilde * rpow U_tilde (-p_B * (4 * sbar / (4 * sbar + (d : ℝ)))) ≤ 1
        conv_lhs => arg 1; rw [← rpow_one hUt_pos]
        rw [← rpow_add hUt_pos]
        conv_rhs => rw [← rpow_zero hUt_pos]
        refine rpow_le_rpow_of_exponent_le (by linarith only [hUt_gt2]) ?_
        have h1 : 1 ≤ p_B * (4 * sbar / (4 * sbar + (d : ℝ))) := by
          have hp_ge : 1 + (d : ℝ) / (4 * sbar) ≤ p_B := by
            dsimp only [p_B]
            have := div_le_div_of_nonneg_left hd_pos.le (by
              linarith only [hsbar_lo_pos] : 0 < 4 * sbar_lo)
              (by linarith only [hsbar_ge_lo] : 4 * sbar_lo ≤ 4 * sbar)
            linarith only [this]
          have hmul := mul_le_mul_of_nonneg_right hp_ge
            (div_nonneg (by linarith only [hsbar_pos] : (0 : ℝ) ≤ 4 * sbar) hden_pos.le)
          have hrew : (1 + (d : ℝ) / (4 * sbar)) * (4 * sbar / (4 * sbar + (d : ℝ))) = 1 := by
            field_simp [hsbar_pos.ne', hden_pos.ne']
          linarith only [hmul, hrew]
        linarith only [h1]
      have hmr_pos : 0 < minimaxRadius n L α β (w sm) := by
        have hmono := minimaxRadius_mono_weight (n := n) (β := β) hL hα0.le
          (fun k =>
            (one_le_anisoMaxWeight hd0 (fun r => (hsm_pos r).le) k).trans (hw_ge sm hsm_pos k))
          (fun k =>
            by nlinarith only [hBtail, one_le_anisoMaxWeight hd0 (fun r => (hsm_pos r).le) k])
          (hw_le sm hsm_pos)
        have hB0 : 0 < Btail := lt_of_lt_of_le zero_lt_one hBtail
        rw [minimaxRadius_scale_weight hB0 (anisoMaxWeight sm)] at hmono
        have hL'_pos : 0 < L / Real.sqrt Btail :=
          div_pos hL (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hBtail))
        have hrate' := aniso_nonAdaptive_rate_max hd hn hL'_pos hα0 hα1 hβ0 hβ1 hαβ sm hsm_pos
        have hpos' : 0 < (minimaxRadius n (L / Real.sqrt Btail) α β (anisoMaxWeight sm)) ^ 2 := by
          by_cases h1 : 1 ≤ n * (L / Real.sqrt Btail) ^ 2
          · exact lt_of_lt_of_le (mul_pos (mul_pos (cLow_pos hαβ) (rpow_pos (by norm_num) _))
              (mul_pos (rpow_pos hL'_pos _) (rpow_pos hn _))) (hrate'.1 h1).1
          · push Not at h1
            exact lt_of_lt_of_le (mul_pos (cLow_pos hαβ) (sq_pos_of_pos hL'_pos)) (hrate'.2 h1).1
        have hmr'_pos : 0 < minimaxRadius n (L / Real.sqrt Btail) α β (anisoMaxWeight sm) := by
          by_contra hle; push Not at hle
          have h0 : minimaxRadius n (L / Real.sqrt Btail) α β (anisoMaxWeight sm) = 0 :=
            le_antisymm hle (minimaxRadius_nonneg _ _ _ _ _)
          rw [h0] at hpos'; norm_num at hpos'
        exact lt_of_lt_of_le hmr'_pos hmono
      have hρ_ub : (C' * minimaxRadius n L α β (w sm)) ^ 2 ≤
          rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) * U_d *
            (rpow L (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
              rpow n (-(4 * sbar / (4 * sbar + (d : ℝ))))) := by
        have hC'2 : C' ^ 2 ≤ rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) := by
          calc C' ^ 2 ≤ (rpow τ (sbar / (4 * sbar + (d : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ hC'_pos.le hC'_le_τ 2
            _ = rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) := by
                rw [← rpow_two (rpow_pos hτ_pos _), rpow_mul hτ_pos]; congr 1; ring
        rw [mul_pow, mul_assoc]
        exact mul_le_mul hC'2 (hmr_ub n L hn hL hnL_ge1 sm hsm_pos) (sq_nonneg _)
          (rpow_nonneg hτ_pos _)
      have hres := hwit.2.2.2.2.2.2 w (fun s => C' * minimaxRadius n L α β (w s))
        (hw_le sm hsm_pos) (mul_pos hC'_pos hmr_pos) hρ_ub hcond
      refine ⟨sm, ⟨hsm_in, hres.1⟩, hres.2.trans ?_⟩
      have hB_exp : rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
        rpow τ (4 * sbar / (4 * sbar + (d : ℝ))) =
          rpow U_tilde (p_B * (2 * (d : ℝ) / (4 * sbar + (d : ℝ)))) * τ := by
        dsimp only [B]
        rw [mul_rpow (rpow_pos hUt_pos _) (Real.sqrt_pos.mpr hτ_pos), rpow_mul hUt_pos,
          ← rpow_half_eq_sqrt hτ_pos, rpow_mul hτ_pos, mul_assoc, ← rpow_add hτ_pos,
          show (1 / 2 : ℝ) * (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) +
            4 * sbar / (4 * sbar + (d : ℝ)) = 1 by
            field_simp [hden_pos.ne']; ring,
          rpow_one hτ_pos]
      have hUt_le : rpow U_tilde (p_B * (2 * (d : ℝ) / (4 * sbar + (d : ℝ)))) ≤
        rpow U_tilde (2 * p_B) := by
        refine rpow_le_rpow_of_exponent_le (by linarith only [hUt_gt2]) ?_
        have hfrac : (d : ℝ) / (4 * sbar + (d : ℝ)) ≤ 1 := (div_le_one hden_pos).mpr (by
          linarith only [hsbar_pos])
        have hfrac2 : 2 * (d : ℝ) / (4 * sbar + (d : ℝ)) ≤ 2 := by
          have hrew : 2 * (d : ℝ) / (4 * sbar + (d : ℝ)) = 2 * ((d : ℝ) / (4 * sbar + (d : ℝ))) :=
            by ring
          linarith only [hfrac, hrew]
        nlinarith only [hpB_ge1, hfrac2]
      rw [mul_assoc, hB_exp]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUt_le hτ_pos.le)
        (div_nonneg (sq_nonneg U_d) (by norm_num : (0 : ℝ) ≤ 2))
      dsimp only [E, E_coef]; linarith only [hmul]
    have hρ_all_pos : ∀ s ∈ Box, 0 < C' * minimaxRadius n L α β (w s) := by
      intro s hs
      have hs_pos : ∀ r, 0 < s r := fun r => lt_of_lt_of_le (hs_lo r) (hs r).1
      refine mul_pos hC'_pos ?_
      have hmono := minimaxRadius_mono_weight (n := n) (β := β) hL hα0.le
        (fun k => (one_le_anisoMaxWeight hd0 (fun r => (hs_pos r).le) k).trans (hw_ge s hs_pos k))
        (fun k => by nlinarith only [hBtail, one_le_anisoMaxWeight hd0 (fun r => (hs_pos r).le) k])
        (hw_le s hs_pos)
      have hB0 : 0 < Btail := lt_of_lt_of_le zero_lt_one hBtail
      rw [minimaxRadius_scale_weight hB0 (anisoMaxWeight s)] at hmono
      have hL'_pos : 0 < L / Real.sqrt Btail :=
        div_pos hL (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hBtail))
      have hrate' := aniso_nonAdaptive_rate_max hd hn hL'_pos hα0 hα1 hβ0 hβ1 hαβ s hs_pos
      have hpos' : 0 < (minimaxRadius n (L / Real.sqrt Btail) α β (anisoMaxWeight s)) ^ 2 := by
        by_cases h1 : 1 ≤ n * (L / Real.sqrt Btail) ^ 2
        · exact lt_of_lt_of_le (mul_pos (mul_pos (cLow_pos hαβ) (rpow_pos (by norm_num) _))
            (mul_pos (rpow_pos hL'_pos _) (rpow_pos hn _))) (hrate'.1 h1).1
        · push Not at h1
          exact lt_of_lt_of_le (mul_pos (cLow_pos hαβ) (sq_pos_of_pos hL'_pos)) (hrate'.2 h1).1
      have hmr'_pos : 0 < minimaxRadius n (L / Real.sqrt Btail) α β (anisoMaxWeight s) := by
        by_contra hle; push Not at hle
        have h0 : minimaxRadius n (L / Real.sqrt Btail) α β (anisoMaxWeight s) = 0 :=
          le_antisymm hle (minimaxRadius_nonneg _ _ _ _ _)
        rw [h0] at hpos'; norm_num at hpos'
      exact lt_of_lt_of_le hmr'_pos hmono
    have hkraft_lb := kraft_card_lower_of_active_blocks hn hαβ hE_pos
      (fun s hs k =>
        zero_le_one.trans ((one_le_anisoMaxWeight hd0 (fun r =>
        (lt_of_lt_of_le (hs_lo r) (hs r).1).le) k).trans
        (hw_ge s (fun r => lt_of_lt_of_le (hs_lo r) (hs r).1) k)))
      hρ_all_pos hach' ℬ hact
    have hC0_le : leCamC0 α β ≤ rpow y ((1 / 4 : ℝ) * (d : ℝ)) := by
      have hY_C0 : rpow (max 1 (leCamC0 α β)) 4 ≤ y :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y2
      have hm1 : 0 < max 1 (leCamC0 α β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := rpow_le_rpow (rpow_pos hm1 4) hY_C0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [rpow_mul hm1, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hm1] at h1
      have h2 : rpow y (1 / 4) ≤ rpow y ((1 / 4 : ℝ) * (d : ℝ)) :=
        rpow_le_rpow_of_exponent_le (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by
          nlinarith only [hd1])
      exact ((le_max_right _ _).trans h1).trans h2
    have hdiv_ge : rpow y ((1 / 2 : ℝ) * (d : ℝ)) ≤ (ℬ.card : ℝ) / leCamC0 α β := by
      rw [le_div_iff₀ hC0]
      have hprod : rpow y ((1 / 2 : ℝ) * (d : ℝ)) * rpow y ((1 / 4 : ℝ) * (d : ℝ)) =
        rpow y ((3 / 4 : ℝ) * (d : ℝ)) := by
        rw [← rpow_add hy_pos]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hC0_le (rpow_nonneg hy_pos ((1 / 2 : ℝ) * (d : ℝ)))
      linarith only [hmul, hprod, hℬ_card]
    have hlog_ge : (1 / 2 : ℝ) * ((d : ℝ) * rlog y) ≤ E := by
      have h1 := rlog_le_rlog (rpow_pos hy_pos ((1 / 2 : ℝ) * (d : ℝ)))
        (by linarith only [hdiv_ge] : rpow y ((1 / 2 : ℝ) * (d : ℝ)) ≤
              1 + (ℬ.card : ℝ) / leCamC0 α β)
      rw [rlog_rpow hy_pos] at h1
      linarith only [h1.trans hkraft_lb]
    have hC'_pow_ge : (1 / (2 * rexp 1 * E_coef)) * ((d : ℝ) * rlog y) ≤
        rpow C' ((4 * sbar_hi + (d : ℝ)) / sbar_hi) := by
      have hden_pos : 0 < 2 * rexp 1 * E_coef :=
        mul_pos (mul_pos (by norm_num) (rexp_pos 1)) hEcoef_pos
      have hE_eq : E = (E_coef * rexp 1) * rpow C' ((4 * sbar_hi + (d : ℝ)) / sbar_hi) := by
        dsimp only [E, τ]; ring
      rw [hE_eq] at hlog_ge
      have hmul :=
        mul_le_mul_of_nonneg_left hlog_ge
        (div_nonneg zero_le_one (mul_pos hEcoef_pos (rexp_pos 1)).le)
      have hrew1 : 1 / (E_coef * rexp 1) * ((1 / 2 : ℝ) * ((d : ℝ) * rlog y)) =
          (1 / (2 * rexp 1 * E_coef)) * ((d : ℝ) * rlog y) := by ring
      have hrew2 : 1 / (E_coef * rexp 1) *
        (E_coef * rexp 1 * rpow C' ((4 * sbar_hi + (d : ℝ)) / sbar_hi)) =
          rpow C' ((4 * sbar_hi + (d : ℝ)) / sbar_hi) := by
            field_simp [hEcoef_pos.ne', (rexp_pos 1).ne']
      linarith only [hmul, hrew1, hrew2]
    have hrt := rpow_le_rpow
      (mul_pos (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (rexp_pos 1)) hEcoef_pos))
        (mul_pos hd_pos hlogy_pos))
      hC'_pow_ge (div_nonneg hsbar_hi_pos.le hden_hi_pos.le)
    rw [mul_rpow (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (rexp_pos 1)) hEcoef_pos))
        (mul_pos hd_pos hlogy_pos),
      rpow_mul hC'_pos,
      show (4 * sbar_hi + (d : ℝ)) / sbar_hi * (sbar_hi / (4 * sbar_hi + (d : ℝ))) = 1 by
        field_simp [hsbar_hi_pos.ne', hden_hi_pos.ne'],
      rpow_one hC'_pos] at hrt
    exact hrt

/-- **Lemma L8.4 (Anisotropic Stars-and-Bars Packing Lower Bounds — BOTH Def (Max) and Def (B)):**
1. Smoothness-indexed threshold-scaled lower bound on `(0, ∞)^d`.
2. Worst-case uniform `(d log log(n L²))^{1/4}` penalty lower bound on `(0, ∞)^d`.
3. Compact anisotropic box `(d log log(n L²))^{s̄_+ / (4 s̄_+ + d)}` lower bound on `∏ r,
[s_{r,-}, s_{r,+}]`. -/
theorem aniso_packing_lower_bounds {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    let U_d : ℝ := cUp α β * (1 + rpow 3 ((d : ℝ) / 2))
    -- Part 1: Threshold-scaled lower bound (Def Max & Def B)
    ((∃ N0 : ℝ, rexp 2 ≤ N0 ∧
        ∀ (n L τ : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 → 1 ≤ τ →
          Achievable n L α β anisoMaxWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
            (fun s =>
              rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              minimaxRadius n L α β (anisoMaxWeight s)) →
          (2 / (U_d ^ 2 * U_d)) *
            rlog (1 +
              (((Nat.floor ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))).choose d : ℕ) : ℝ) / leCamC0 α β) ≤
              τ ∧
          (1 / (2 * U_d ^ 2 * U_d)) * ((d : ℝ) * rlog (rlog (n * L ^ 2))) ≤ τ) ∧
     (∃ N0 : ℝ, rexp 2 ≤ N0 ∧
        ∀ (n L τ : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 → 1 ≤ τ →
          Achievable n L α β anisoAddWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
            (fun s =>
              rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              minimaxRadius n L α β (anisoAddWeight s)) →
          (2 / (U_d ^ 2 * ((d : ℝ) * U_d))) *
            rlog (1 +
              (((Nat.floor ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))).choose d : ℕ) : ℝ) / leCamC0 α β) ≤
              τ ∧
          (1 / (2 * U_d ^ 2 * ((d : ℝ) * U_d))) * ((d : ℝ) * rlog (rlog (n * L ^ 2))) ≤ τ)) ∧
    -- Part 2: Worst-case uniform `(d log log(n L²))^{1/4}` lower bound (Def Max & Def B)
    ((∃ (c_w N1 : ℝ), 0 < c_w ∧ rexp 2 ≤ N1 ∧
        ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
          ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s, (∀ r, 0 < s r) → 0 < cn s ∧ cn s ≤ C) →
            Achievable n L α β anisoMaxWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
              (fun s => cn s * minimaxRadius n L α β (anisoMaxWeight s)) →
            c_w * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (1 / 4) ≤ C) ∧
     (∃ (c_w N1 : ℝ), 0 < c_w ∧ rexp 2 ≤ N1 ∧
        ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
          ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s, (∀ r, 0 < s r) → 0 < cn s ∧ cn s ≤ C) →
            Achievable n L α β anisoAddWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
              (fun s => cn s * minimaxRadius n L α β (anisoAddWeight s)) →
            c_w * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (1 / 4) ≤ C)) ∧
    -- Part 3: Compact anisotropic box lower bound (Def Max & Def B)
    (∀ (s_lo s_hi : Fin d → ℝ), (∀ r, 0 < s_lo r) → (∀ r, s_lo r < s_hi r) →
      let Box : Set (Fin d → ℝ) := {s | ∀ r, s_lo r ≤ s r ∧ s r ≤ s_hi r}
      let sbar_hi := harmonicMean s_hi
      (∃ (c_box N2 : ℝ), 0 < c_box ∧ rexp 2 ≤ N2 ∧
        ∀ (n L : ℝ), 0 < n → 0 < L → N2 ≤ n * L ^ 2 →
          ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s ∈ Box, 0 < cn s ∧ cn s ≤ C) →
            Achievable n L α β anisoMaxWeight Box (fun s =>
              cn s * minimaxRadius n L α β (anisoMaxWeight s)) →
            c_box * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (sbar_hi / (4 * sbar_hi + (d : ℝ))) ≤
              C) ∧
      (∃ (c_box N2 : ℝ), 0 < c_box ∧ rexp 2 ≤ N2 ∧
        ∀ (n L : ℝ), 0 < n → 0 < L → N2 ≤ n * L ^ 2 →
          ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s ∈ Box, 0 < cn s ∧ cn s ≤ C) →
            Achievable n L α β anisoAddWeight Box (fun s =>
              cn s * minimaxRadius n L α β (anisoAddWeight s)) →
            c_box * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (sbar_hi / (4 * sbar_hi + (d : ℝ))) ≤
              C)) := by
  have hd0 : 0 < d := by omega
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmax_ub : ∀ (n L : ℝ), 0 < n → 0 < L → 1 ≤ n * L ^ 2 →
      ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
        (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ≤
          cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) *
            (rpow L (2 * (d : ℝ) / (4 * harmonicMean s + (d : ℝ))) *
              rpow n (-(4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))) :=
    fun n L hn hL hnL s hs => ((aniso_nonAdaptive_rate hd hn hL hα0 hα1 hβ0 hβ1 hαβ s hs).1 hnL).1.2
  have hadd_ub : ∀ (n L : ℝ), 0 < n → 0 < L → 1 ≤ n * L ^ 2 →
      ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
        (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ≤
          cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) *
            (rpow L (2 * (d : ℝ) / (4 * harmonicMean s + (d : ℝ))) *
              rpow n (-(4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))) :=
    fun n L hn hL hnL s hs => ((aniso_nonAdaptive_rate hd hn hL hα0 hα1 hβ0 hβ1 hαβ s hs).1 hnL).2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun s_lo s_hi hs_lo hs_lt => ⟨?_, ?_⟩⟩
  · simpa only [one_mul] using
      aniso_packing_threshold_lower_general hd hα0 hα1 hβ0 hβ1 hαβ le_rfl
        (fun _ _ _ => le_rfl) (fun _ _ _ => by rw [one_mul]) hmax_ub
  · exact aniso_packing_threshold_lower_general hd hα0 hα1 hβ0 hβ1 hαβ hd1
      (fun s hs => anisoMaxWeight_le_anisoAddWeight hd0 (fun r => (hs r).le))
      (fun s hs => anisoAddWeight_le_mul_anisoMaxWeight hd0 (fun r => (hs r).le)) hadd_ub
  · exact aniso_packing_worstcase_lower_general hd hα0 hα1 hβ0 hβ1 hαβ le_rfl
      (fun _ _ _ => le_rfl) (fun _ _ _ => by rw [one_mul]) hmax_ub
  · exact aniso_packing_worstcase_lower_general hd hα0 hα1 hβ0 hβ1 hαβ hd1
      (fun s hs => anisoMaxWeight_le_anisoAddWeight hd0 (fun r => (hs r).le))
      (fun s hs => anisoAddWeight_le_mul_anisoMaxWeight hd0 (fun r => (hs r).le)) hadd_ub
  · exact aniso_packing_compact_box_lower_general hd hα0 hα1 hβ0 hβ1 hαβ le_rfl
      (fun _ _ _ => le_rfl) (fun _ _ _ => by rw [one_mul]) hmax_ub s_lo s_hi hs_lo hs_lt
  · exact aniso_packing_compact_box_lower_general hd hα0 hα1 hβ0 hβ1 hαβ hd1
      (fun s hs => anisoMaxWeight_le_anisoAddWeight hd0 (fun r => (hs r).le))
      (fun s hs =>
        anisoAddWeight_le_mul_anisoMaxWeight hd0 (fun r => (hs r).le)) hadd_ub s_lo s_hi hs_lo hs_lt

/-! ### Lemma L8.5: Growing-`d` Kraft-Threshold Phase Transition Across Regimes I, II, III -/

/-- **Lemma L8.5 (Growing-`d` Kraft-Threshold Phase Transition Across Regimes I, II, III):**
Fix `α, β ∈ (0, 1)` with `α + β < 1`, `n L² ≥ 2`, ANY dimension `d ≥ 1` (possibly growing with `n`),
and either Def (Max) or Def (B) (`anisoMaxWeight ≤ w ≤ anisoAddWeight`).
Set `M₁ := ⌊log₂(n L²)⌋ ≥ 1` and `M₀ := ⌈2 log₂(n L²)⌉ ≥ 2`. Then:
1. *(Shell-Stratified Upper Budget):* For every `m` with `S(m) ≤ M₀`,
   `shellThresh d α m ≤ log((M₀+1)(M₀+2)/α) + log C(M₀ + d - 1, M₀)`,
   and `shellThresh d α 0 = log(2/α)` independently of `d`.
2. *(Unconditional Matching Lower Bound — Full `ℕ₀^d` Disjoint-Rectangle Packing):*
   Any achievable `ρ` attaining uniform block-threshold budget `t > 0` across active shells
   `1 ≤ S(m) ≤ M₁` satisfies unconditionally for ALL `d ≥ 1` and `n L² ≥ 2`:
   `min(n L² / (8 M₀²), log(1 + (C(M₁ + d, d) - 1) / C₀(α, β))) ≤ t`.
3. *(Exact 3-Regime Phase Transition):*
   - Under `2 + M₀ (1 + log(1 + d)) ≤ n L² / (8 M₀²)` (in particular whenever `n L² ≥ 32 M₀³`
     and `log(1 + d) ≤ n L² / (16 M₀³)`), the combinatorial term dominates the `min` in (2);
   - **Regime I (`1 ≤ d ≤ M₁`):** `d log((M₁ + d)/d) ≤ log C(M₁ + d, d)` and `log C(M₀ + d - 1,
     M₀) ≤ d log(e (M₀ + d)/d)`;
   - **Regime II (`M₁ ≤ d ≤ M₀`):** `M₁ log 2 ≤ log C(M₁ + d, d)` and `log C(M₀ + d - 1, M₀) ≤ M₀
     log(2 e)`;
   - **Regime III (`M₀ ≤ d`):** `M₁ log((M₁ + d)/M₁) ≤ log C(M₁ + d, d)` and `log C(M₀ + d - 1,
     M₀) ≤ M₀ log(e (M₀ + d)/M₀)`. -/
theorem growing_d_phase_transition {α β : ℝ}
    (hα0 : 0 < α) (_hα1 : α < 1) (hβ0 : 0 < β) (_hβ1 : β < 1) (hαβ : α + β < 1)
    {d : ℕ} (hd : 1 ≤ d) {n L : ℝ} (hn : 0 < n) (hL : 0 < L) (hnL2 : 2 ≤ n * L ^ 2) :
    let M1 : ℕ := Nat.floor (rlog2 (n * L ^ 2))
    let M0 : ℕ := Nat.ceil (2 * rlog2 (n * L ^ 2))
    (1 ≤ M1 ∧ M1 ≤ M0) ∧
    -- Part 1: Shell-stratified upper threshold budget + `d`-independent `m = 0` threshold
    (shellThresh d α 0 = rlog (2 / α) ∧
      ∀ m : Fin d → ℕ, anisoS m ≤ M0 →
        shellThresh d α m ≤ rlog ((((M0 + 1 : ℕ) : ℝ) * ((M0 + 2 : ℕ) : ℝ)) / α) +
          rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ)) ∧
    -- Part 2: Unconditional matching lower bound (both Def Max and Def B)
    (∀ (w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ),
      (∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
        ∀ k, anisoMaxWeight s k ≤ w s k ∧ w s k ≤ anisoAddWeight s k) →
      ∀ (ρ : (Fin d → ℝ) → ℝ), (∀ s, (∀ r, 0 < s r) → 0 < ρ s) →
        Achievable n L α β w {s : Fin d → ℝ | ∀ r, 0 < s r} ρ →
        ∀ t : ℝ, 0 < t →
          (∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → ∀ m ∈ fullActiveSimplex d M1,
            let ρm : ℝ := Real.sqrt (Real.sqrt (2 * (2 : ℝ) ^ (anisoS m) * t) / n)
            (∀ k ∈ anisoR m, w s k * ρm ^ 2 ≤ L ^ 2) → ρ s ≤ ρm) →
          min (n * L ^ 2 / (8 * (M0 : ℝ) ^ 2))
            (rlog (1 + (((M1 + d).choose d - 1 : ℕ) : ℝ) / leCamC0 α β)) ≤ t) ∧
    -- Part 3: Exact 3-regime phase transition bounds
    ((2 + (M0 : ℝ) * (1 + rlog (1 + (d : ℝ))) ≤ n * L ^ 2 / (8 * (M0 : ℝ) ^ 2) →
        rlog (1 + (((M1 + d).choose d - 1 : ℕ) : ℝ) / leCamC0 α β) ≤
          n * L ^ 2 / (8 * (M0 : ℝ) ^ 2)) ∧
     (d ≤ M1 →
        (d : ℝ) * rlog (((M1 + d : ℕ) : ℝ) / (d : ℝ)) ≤ rlog (((M1 + d).choose d : ℕ) : ℝ) ∧
        rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤
          (d : ℝ) * rlog (rexp 1 * ((M0 + d : ℕ) : ℝ) / (d : ℝ))) ∧
     (M1 ≤ d → d ≤ M0 →
        (M1 : ℝ) * rlog 2 ≤ rlog (((M1 + d).choose d : ℕ) : ℝ) ∧
        rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤ (M0 : ℝ) * rlog (2 * rexp 1)) ∧
     (M0 ≤ d →
        (M1 : ℝ) * rlog (((M1 + d : ℕ) : ℝ) / (M1 : ℝ)) ≤ rlog (((M1 + d).choose d : ℕ) : ℝ) ∧
        rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤
          (M0 : ℝ) * rlog (rexp 1 * ((M0 + d : ℕ) : ℝ) / (M0 : ℝ)))) := by
  intro M1 M0
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hnL_pos : 0 < n * L ^ 2 := by linarith only [hnL2]
  have hlog2_ge1 : 1 ≤ rlog2 (n * L ^ 2) := by
    unfold rlog2
    rw [one_le_div rlog_two_pos]
    exact rlog_le_rlog (by norm_num) hnL2
  have hM1_ge1 : 1 ≤ M1 := by
    dsimp only [M1]; exact Nat.le_floor (by norm_num; exact hlog2_ge1)
  have hM1_le_M0 : M1 ≤ M0 := by
    have h1 : (M1 : ℝ) ≤ rlog2 (n * L ^ 2) := Nat.floor_le (by linarith only [hlog2_ge1])
    have h2 : 2 * rlog2 (n * L ^ 2) ≤ (M0 : ℝ) := Nat.le_ceil _
    have h3 : (M1 : ℝ) ≤ (M0 : ℝ) := by linarith only [h1, h2, hlog2_ge1]
    exact_mod_cast h3
  have hM1_pos : (0 : ℝ) < (M1 : ℝ) := by exact_mod_cast hM1_ge1
  have hM0_ge1 : 1 ≤ M0 := le_trans hM1_ge1 hM1_le_M0
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_ge1
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  refine ⟨⟨hM1_ge1, hM1_le_M0⟩, ⟨shellThresh_zero hd hα0, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Shell-stratified upper threshold for `anisoS m ≤ M0`
    intro m hm
    have h1 := shellThresh_mono_S hd hα0 hm
    have hsymm : (M0 + d - 1).choose (d - 1) = (M0 + d - 1).choose M0 := by
      have hsub : M0 + d - 1 - (d - 1) = M0 := by omega
      have h := Nat.choose_symm (by omega : d - 1 ≤ M0 + d - 1)
      rw [hsub] at h; exact h.symm
    rw [hsymm] at h1
    have hpos1 : (0 : ℝ) < (((M0 + 1 : ℕ) : ℝ) * ((M0 + 2 : ℕ) : ℝ)) / α :=
      div_pos (mul_pos (by exact_mod_cast Nat.succ_pos M0) (by
        exact_mod_cast Nat.succ_pos (M0 + 1))) hα0
    have hpos2 : (0 : ℝ) < (((M0 + d - 1).choose M0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : M0 ≤ M0 + d - 1)
    have hrew : ((((M0 + 1 : ℕ) : ℝ) * ((M0 + 2 : ℕ) : ℝ)) * (((M0 + d - 1).choose M0 : ℕ) : ℝ)) /
      α =
        ((((M0 + 1 : ℕ) : ℝ) * ((M0 + 2 : ℕ) : ℝ)) / α) * (((M0 + d - 1).choose M0 : ℕ) : ℝ) := by
          ring
    rw [hrew, rlog_mul hpos1 hpos2] at h1
    exact h1
  · -- Part 2: Unconditional matching lower bound over `fullActiveSimplex d M1`
    intro w hw ρ hρ hach t ht hbudget
    by_cases ht_big : n * L ^ 2 / (8 * (M0 : ℝ) ^ 2) ≤ t
    · exact (min_le_left _ _).trans ht_big
    · push Not at ht_big
      refine (min_le_right _ _).trans ?_
      have hact : ∀ m ∈ fullActiveSimplex d M1,
          ∃ s ∈ activeSet L w {s : Fin d → ℝ | ∀ r, 0 < s r} (anisoR m) ρ,
            blockExponent n (anisoR m).card (ρ s) ≤ t := by
        intro m hm
        have hm_filt := (Finset.mem_filter.mp hm).2
        have hS1 : 1 ≤ anisoS m := hm_filt.1
        have hS_le : anisoS m ≤ M1 := hm_filt.2
        let A : Finset (Fin d) := Finset.univ.filter (fun r => 1 ≤ m r)
        let kact : ℕ := A.card
        have hkact_ge1 : 1 ≤ kact := by
          have hne : A.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have h0 : ∀ r : Fin d, m r = 0 := fun r => by
              by_contra hne0
              have hr : r ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
              rw [hemp] at hr; exact Finset.notMem_empty r hr
            have hsum0 : anisoS m = 0 := by unfold anisoS; simp [h0]
            omega
          exact hne.card_pos
        have hkact_le_S : kact ≤ anisoS m := by
          calc kact = ∑ _r ∈ A, 1 := by simp [kact]
            _ ≤ ∑ r ∈ A, m r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
            _ ≤ ∑ r : Fin d, m r := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hkact_le_M0 : (kact : ℝ) ≤ (M0 : ℝ) := by
          exact_mod_cast (hkact_le_S.trans (hS_le.trans hM1_le_M0))
        have hkact_pos : (0 : ℝ) < (kact : ℝ) := by exact_mod_cast hkact_ge1
        have h2S_le : (2 : ℝ) ^ (anisoS m) ≤ n * L ^ 2 := by
          have hS_le_log : (anisoS m : ℝ) ≤ rlog2 (n * L ^ 2) :=
            (by exact_mod_cast hS_le : (anisoS m : ℝ) ≤ (M1 : ℝ)).trans (Nat.floor_le (by
                  linarith only [hlog2_ge1]))
          unfold rlog2 at hS_le_log
          have h1 := (le_div_iff₀ rlog_two_pos).mp hS_le_log
          have h2 := rexp_mono h1
          rw [rexp_rlog hnL_pos, ← rpow_of_pos (by norm_num : (0 : ℝ) < 2),
            rpow_natCast (by norm_num : (0 : ℝ) < 2)] at h2
          exact h2
        have hprod_lt : (kact : ℝ) ^ 2 * (2 * (2 : ℝ) ^ (anisoS m) * t) < (n * L ^ 2) ^ 2 / 4 := by
          have hk2 : (kact : ℝ) ^ 2 ≤ (M0 : ℝ) ^ 2 := pow_le_pow_left₀ hkact_pos.le hkact_le_M0 2
          have h2S_nn : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (anisoS m) := by positivity
          have h1 : (kact : ℝ) ^ 2 * (2 * (2 : ℝ) ^ (anisoS m) * t) <
              (M0 : ℝ) ^ 2 * (2 * (n * L ^ 2) * (n * L ^ 2 / (8 * (M0 : ℝ) ^ 2))) := by
            have ha : (kact : ℝ) ^ 2 * (2 * (2 : ℝ) ^ (anisoS m)) ≤
              (M0 : ℝ) ^ 2 * (2 * (n * L ^ 2)) :=
              mul_le_mul hk2 (by linarith only [h2S_le]) h2S_nn (sq_nonneg _)
            have hb : (kact : ℝ) ^ 2 * (2 * (2 : ℝ) ^ (anisoS m)) * t <
                (M0 : ℝ) ^ 2 * (2 * (n * L ^ 2)) * (n * L ^ 2 / (8 * (M0 : ℝ) ^ 2)) :=
              (mul_le_mul_of_nonneg_right ha ht.le).trans_lt
                (mul_lt_mul_of_pos_left ht_big (mul_pos (sq_pos_of_pos hM0_pos) (by
                  linarith only [hnL_pos])))
            linarith only [hb]
          have hrew : (M0 : ℝ) ^ 2 * (2 * (n * L ^ 2) * (n * L ^ 2 / (8 * (M0 : ℝ) ^ 2))) =
            (n * L ^ 2) ^ 2 / 4 := by
            field_simp [hM0_pos.ne']; ring
          linarith only [h1, hrew]
        let ρm : ℝ := Real.sqrt (Real.sqrt (2 * (2 : ℝ) ^ (anisoS m) * t) / n)
        have hρm_pos : 0 < ρm :=
          Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) ht)) hn)
        have hρm_sq : ρm ^ 2 = Real.sqrt (2 * (2 : ℝ) ^ (anisoS m) * t) / n :=
          Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) hn.le)
        let Λm : ℝ := n * L ^ 2 / ((kact : ℝ) * Real.sqrt (2 * (2 : ℝ) ^ (anisoS m) * t))
        have hΛ_gt2 : 2 < Λm := by
          dsimp only [Λm]
          rw [lt_div_iff₀ (mul_pos hkact_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) ht)))]
          have hsq : (2 * ((kact : ℝ) * Real.sqrt (2 * (2 : ℝ) ^ (anisoS m) * t))) ^ 2 <
            (n * L ^ 2) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) ht.le)]
            linarith only [hprod_lt]
          have hnn : 0 ≤ 2 * ((kact : ℝ) * Real.sqrt (2 * (2 : ℝ) ^ (anisoS m) * t)) :=
            mul_nonneg (by norm_num) (mul_nonneg hkact_pos.le (Real.sqrt_nonneg _))
          nlinarith only [hsq, hnn, hnL_pos]
        have hΛ_gt1 : 1 < Λm := by linarith only [hΛ_gt2]
        have hΛ_pos : 0 < Λm := lt_trans zero_lt_one hΛ_gt1
        let sm : Fin d → ℝ := fun r => if 1 ≤ m r then rlog Λm / rlog (dyadicB (m r)) else 1
        have hsm_pos : ∀ r, 0 < sm r := fun r => by
          dsimp only [sm]; split_ifs with hr
          · exact div_pos (rlog_pos hΛ_gt1) (rlog_pos (by linarith only [dyadicB_ge_two hr]))
          · exact zero_lt_one
        have hwt_bd : ∀ k ∈ anisoR m, w sm k * ρm ^ 2 ≤ L ^ 2 := by
          intro k hk
          have hadd_le : anisoAddWeight sm k ≤ (kact : ℝ) * Λm := by
            unfold anisoAddWeight
            have hsum_A : ∑ r : Fin d, (rpow (1 + ((k r).natAbs : ℝ) ^ 2) (sm r) - 1) =
                ∑ r ∈ A, (rpow (1 + ((k r).natAbs : ℝ) ^ 2) (sm r) - 1) := by
              symm; refine Finset.sum_subset (Finset.subset_univ A) fun r _ hrA => ?_
              have hm0 : m r = 0 := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrA; omega
              have hkr0 : k r = 0 :=
                (mem_dyadicJ_zero (k r)).mp (hm0 ▸ Fintype.mem_piFinset.mp hk r)
              simp [hkr0, one_rpow]
            rw [hsum_A]
            have hterm : ∀ r ∈ A, rpow (1 + ((k r).natAbs : ℝ) ^ 2) (sm r) - 1 ≤ Λm - 1 :=
              fun r hrA => by
              have hmr1 : 1 ≤ m r := (Finset.mem_filter.mp hrA).2
              have hkr := Fintype.mem_piFinset.mp hk r
              have hbase := dyadicJ_weight_le_dyadicB (m r) hkr
              have hpow := rpow_le_rpow (by
                linarith only [sq_nonneg ((k r).natAbs : ℝ)] : (0 : ℝ) < 1 + ((k r).natAbs : ℝ) ^ 2)
                hbase (hsm_pos r).le
              have hcap : rpow (dyadicB (m r)) (sm r) = Λm := by
                rw [rpow_of_pos (dyadicB_pos (m r))]
                dsimp only [sm];
                  rw [ite_eq_left hmr1,
                  div_mul_cancel₀ _ (rlog_pos (by linarith only [dyadicB_ge_two hmr1])).ne',
                  rexp_rlog hΛ_pos]
              linarith only [hpow, hcap]
            have hsum_le : ∑ r ∈ A,
              (rpow (1 + ((k r).natAbs : ℝ) ^ 2) (sm r) - 1) ≤ (kact : ℝ) * (Λm - 1) := by
              calc ∑ r ∈ A, (rpow (1 + ((k r).natAbs : ℝ) ^ 2) (sm r) - 1)
                  ≤ ∑ _r ∈ A, (Λm - 1) := Finset.sum_le_sum hterm
                _ = (kact : ℝ) * (Λm - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            have hk1 : (1 : ℝ) ≤ (kact : ℝ) := by exact_mod_cast hkact_ge1
            linarith only [hsum_le, hk1]
          have hwk : w sm k ≤ (kact : ℝ) * Λm := ((hw sm hsm_pos k).2).trans hadd_le
          have hprod_eq : (kact : ℝ) * Λm * ρm ^ 2 = L ^ 2 := by
            rw [hρm_sq]; dsimp only [Λm]
            field_simp [hkact_pos.ne', (Real.sqrt_pos.mpr (mul_pos (by positivity) ht)).ne', hn.ne']
          have hmul := mul_le_mul_of_nonneg_right hwk (sq_nonneg ρm)
          linarith only [hmul, hprod_eq]
        have hρ_le : ρ sm ≤ ρm := hbudget sm hsm_pos m hm hwt_bd
        have hρ_pos_sm : 0 < ρ sm := hρ sm hsm_pos
        refine ⟨sm, ⟨hsm_pos, fun k hk => ?_⟩, ?_⟩
        · have hsq : (ρ sm) ^ 2 ≤ ρm ^ 2 := pow_le_pow_left₀ hρ_pos_sm.le hρ_le 2
          have hw_nn : 0 ≤ w sm k :=
            zero_le_one.trans ((one_le_anisoMaxWeight hd0 (fun r =>
            (hsm_pos r).le) k).trans (hw sm hsm_pos k).1)
          exact (mul_le_mul_of_nonneg_left hsq hw_nn).trans (hwt_bd k hk)
        · unfold blockExponent
          refine (min_le_left _ _).trans ?_
          rw [card_anisoR m]
          have h2S_cast : (((2 ^ anisoS m : ℕ) : ℝ)) = (2 : ℝ) ^ (anisoS m) := by push_cast; rfl
          rw [h2S_cast]
          have hρ4 : (ρ sm) ^ 4 ≤ ρm ^ 4 := pow_le_pow_left₀ hρ_pos_sm.le hρ_le 4
          have hρm4 : ρm ^ 4 = 2 * (2 : ℝ) ^ (anisoS m) * t / n ^ 2 := by
            rw [show ρm ^ 4 = (ρm ^ 2) ^ 2 by ring, hρm_sq, div_pow,
              Real.sq_sqrt (mul_nonneg (by positivity) ht.le)]
          have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ4 (sq_nonneg n))
            (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (anisoS m))
          rw [hρm4] at h1
          have hrew : n ^ 2 * (2 * (2 : ℝ) ^ (anisoS m) * t / n ^ 2) / (2 * (2 : ℝ) ^ (anisoS m)) =
            t := by
            field_simp [hn.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) (anisoS m)).ne']
          linarith only [h1, hrew]
      have hkraft_lb := kraft_card_lower_of_active_blocks hn hαβ ht
        (fun s hs k =>
          zero_le_one.trans ((one_le_anisoMaxWeight hd0 (fun r =>
          (hs r).le) k).trans (hw s hs k).1))
        hρ hach (fullActiveSimplex d M1) hact
      rwa [card_fullActiveSimplex d hd M1] at hkraft_lb
  · -- Part 3a: Side condition implying combinatorial branch dominates `n L² / (8 M0²)`
    intro hside
    have hC0_gt : (1 / 4 : ℝ) < leCamC0 α β := by
      unfold leCamC0
      have h1 : 0 < 1 - α - β := by linarith only [hαβ]
      have h2 : 1 - α - β < 1 := by linarith only [hα0, hβ0]
      have hsq : (1 - α - β) ^ 2 < 1 := by nlinarith only [h1, h2]
      have h4 : 4 * (1 - α - β) ^ 2 < 4 := by linarith only [hsq]
      have hinv := inv_strictAnti₀ (mul_pos (by norm_num) (sq_pos_of_pos h1)) h4
      linarith only [hinv]
    have hch_pos : 1 ≤ (M1 + d).choose d := Nat.choose_pos (by omega : d ≤ M1 + d)
    have h1_le : 1 + (((M1 + d).choose d - 1 : ℕ) : ℝ) / leCamC0 α β ≤
      4 * (((M1 + d).choose d : ℕ) : ℝ) := by
      have hsub : (((M1 + d).choose d - 1 : ℕ) : ℝ) = (((M1 + d).choose d : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hch_pos, Nat.cast_one]
      have hge1 : (1 : ℝ) ≤ (((M1 + d).choose d : ℕ) : ℝ) := by exact_mod_cast hch_pos
      have hdiv : (((M1 + d).choose d - 1 : ℕ) : ℝ) / leCamC0 α β ≤
        4 * ((((M1 + d).choose d : ℕ) : ℝ) - 1) := by
        rw [hsub]
        have hinv : (leCamC0 α β)⁻¹ ≤ 4 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hC0_gt.le; norm_num at this; exact this
        have hmul := mul_le_mul_of_nonneg_left hinv (by
          linarith only [hge1] : 0 ≤ (((M1 + d).choose d : ℕ) : ℝ) - 1)
        rw [div_eq_mul_inv]; linarith only [hmul]
      linarith only [hdiv, hge1]
    have hch_ub : (((M1 + d).choose d : ℕ) : ℝ) ≤ (rexp 1 * (1 + (d : ℝ))) ^ M1 := by
      rw [show (M1 + d).choose d = (M1 + d).choose M1 by
        have hsub : M1 + d - d = M1 := by omega
        have h := Nat.choose_symm (by omega : d ≤ M1 + d)
        rw [hsub] at h; exact h.symm]
      have h1 := nat_choose_upper_bound (M := M1 + d) hM1_ge1
      have hratio : rexp 1 * ((M1 + d : ℕ) : ℝ) / (M1 : ℝ) ≤ rexp 1 * (1 + (d : ℝ)) := by
        rw [Nat.cast_add, div_le_iff₀ hM1_pos]
        have hM1_1 : (1 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1_ge1
        have hnum : (M1 : ℝ) + (d : ℝ) ≤ (1 + (d : ℝ)) * (M1 : ℝ) := by
          nlinarith only [hM1_1, hd_pos]
        have hmul := mul_le_mul_of_nonneg_left hnum (rexp_nonneg 1)
        linarith only [hmul]
      exact h1.trans
        (pow_le_pow_left₀ (div_nonneg (mul_nonneg (rexp_nonneg 1) (Nat.cast_nonneg _)) hM1_pos.le)
        hratio M1)
    have h4_le : 4 * (((M1 + d).choose d : ℕ) : ℝ) ≤ 4 * (rexp 1 * (1 + (d : ℝ))) ^ M1 :=
      mul_le_mul_of_nonneg_left hch_ub (by norm_num)
    have hlog :=
      rlog_le_rlog (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg _) hC0.le))
      (h1_le.trans h4_le)
    rw [rlog_mul (by
      norm_num : (0 : ℝ) < 4) (pow_pos (mul_pos (rexp_pos 1) (by linarith only [hd_pos])) M1),
      rlog_pow (mul_pos (rexp_pos 1) (by linarith only [hd_pos])) M1,
      rlog_mul (rexp_pos 1) (by linarith only [hd_pos]), rlog_rexp] at hlog
    have hr4 : rlog 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, rlog_pow (by norm_num : (0 : ℝ) < 2) 2]
      push_cast; linarith only [rlog_two_lt_one]
    have hM1_le_R : (M1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM1_le_M0
    have hnn : 0 ≤ 1 + rlog (1 + (d : ℝ)) :=
      add_nonneg zero_le_one (rlog_nonneg (by linarith only [hd_pos]))
    have hstep : (M1 : ℝ) * (1 + rlog (1 + (d : ℝ))) ≤ (M0 : ℝ) * (1 + rlog (1 + (d : ℝ))) :=
      mul_le_mul_of_nonneg_right hM1_le_R hnn
    linarith only [hlog, hr4, hstep, hside]
  · -- Part 3b: Regime I (`1 ≤ d ≤ M1`)
    intro hd_le
    constructor
    · have h1 := nat_choose_lower_bound (M := M1 + d) hd (by omega)
      have hpos : 0 < (((M1 + d : ℕ) : ℝ) / (d : ℝ)) ^ d :=
        pow_pos (div_pos (by exact_mod_cast (by omega : 0 < M1 + d)) hd_pos) d
      have hlog := rlog_le_rlog hpos h1
      rwa [rlog_pow (div_pos (by exact_mod_cast (by omega : 0 < M1 + d)) hd_pos) d] at hlog
    · have hch_le : (M0 + d - 1).choose M0 ≤ (M0 + d).choose d := by
        rw [show (M0 + d - 1).choose M0 = (M0 + d - 1).choose (d - 1) by
          have hsub : M0 + d - 1 - M0 = d - 1 := by omega
          rw [← hsub, Nat.choose_symm (by omega : M0 ≤ M0 + d - 1)]]
        have hstep1 : (M0 + d - 1).choose (d - 1) ≤ (M0 + d - 1 + 1).choose (d - 1 + 1) := by
          rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
        have heq1 : M0 + d - 1 + 1 = M0 + d := by omega
        have heq2 : d - 1 + 1 = d := by omega
        rwa [heq1, heq2] at hstep1
      have hub := (by
        exact_mod_cast hch_le : (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤
        (((M0 + d).choose d : ℕ) : ℝ)).trans
        (nat_choose_upper_bound (M := M0 + d) hd)
      have hpos : (0 : ℝ) < (((M0 + d - 1).choose M0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : M0 ≤ M0 + d - 1)
      have hlog := rlog_le_rlog hpos hub
      rwa [rlog_pow (div_pos (mul_pos (rexp_pos 1) (by
        exact_mod_cast (by omega : 0 < M0 + d))) hd_pos) d] at hlog
  · -- Part 3c: Regime II (`M1 ≤ d ≤ M0`)
    intro hM1_le hd_le_M0
    constructor
    · rw [show (M1 + d).choose d = (M1 + d).choose M1 by
        have hsub : M1 + d - d = M1 := by omega
        have h := Nat.choose_symm (by omega : d ≤ M1 + d)
        rw [hsub] at h; exact h.symm]
      have h1 := nat_choose_lower_bound (M := M1 + d) hM1_ge1 (by omega)
      have h2 : (2 : ℝ) ≤ ((M1 + d : ℕ) : ℝ) / (M1 : ℝ) := by
        rw [le_div_iff₀ hM1_pos, Nat.cast_add]
        have hleR : (M1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hM1_le
        linarith only [hleR]
      have hpow := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 M1).trans h1
      have hlog := rlog_le_rlog (pow_pos (by norm_num : (0 : ℝ) < 2) M1) hpow
      rwa [rlog_pow (by norm_num : (0 : ℝ) < 2) M1] at hlog
    · have h1 := nat_choose_upper_bound (M := M0 + d - 1) hM0_ge1
      have hratio : rexp 1 * ((M0 + d - 1 : ℕ) : ℝ) / (M0 : ℝ) ≤ 2 * rexp 1 := by
        rw [div_le_iff₀ hM0_pos]
        have hle : ((M0 + d - 1 : ℕ) : ℝ) ≤ 2 * (M0 : ℝ) := by
          have : M0 + d - 1 ≤ 2 * M0 := by omega
          exact_mod_cast this
        have hmul := mul_le_mul_of_nonneg_left hle (rexp_nonneg 1)
        linarith only [hmul]
      have hpow :=
        h1.trans
        (pow_le_pow_left₀ (div_nonneg (mul_nonneg (rexp_nonneg 1) (Nat.cast_nonneg _)) hM0_pos.le)
        hratio M0)
      have hpos : (0 : ℝ) < (((M0 + d - 1).choose M0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : M0 ≤ M0 + d - 1)
      have hlog := rlog_le_rlog hpos hpow
      rwa [rlog_pow (mul_pos (by norm_num) (rexp_pos 1)) M0] at hlog
  · -- Part 3d: Regime III (`M0 ≤ d`)
    intro hM0_le_d
    constructor
    · rw [show (M1 + d).choose d = (M1 + d).choose M1 by
        have hsub : M1 + d - d = M1 := by omega
        have h := Nat.choose_symm (by omega : d ≤ M1 + d)
        rw [hsub] at h; exact h.symm]
      have h1 := nat_choose_lower_bound (M := M1 + d) hM1_ge1 (by omega)
      have hpos : 0 < (((M1 + d : ℕ) : ℝ) / (M1 : ℝ)) ^ M1 :=
        pow_pos (div_pos (by exact_mod_cast (by omega : 0 < M1 + d)) hM1_pos) M1
      have hlog := rlog_le_rlog hpos h1
      rwa [rlog_pow (div_pos (by exact_mod_cast (by omega : 0 < M1 + d)) hM1_pos) M1] at hlog
    · have hch_le : (M0 + d - 1).choose M0 ≤ (M0 + d).choose M0 :=
        Nat.choose_le_choose M0 (by omega)
      have hub := (by
        exact_mod_cast hch_le : (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤
        (((M0 + d).choose M0 : ℕ) : ℝ)).trans
        (nat_choose_upper_bound (M := M0 + d) hM0_ge1)
      have hpos : (0 : ℝ) < (((M0 + d - 1).choose M0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : M0 ≤ M0 + d - 1)
      have hlog := rlog_le_rlog hpos hub
      rwa [rlog_pow (div_pos (mul_pos (rexp_pos 1) (by
        exact_mod_cast (by omega : 0 < M0 + d))) hM0_pos) M0] at hlog

end AnisotropicAndGrowingD

end SolveAll.AdaptiveMinimaxNonparametricTesting

/-!
=============================================================================
SECTION 9: MASTER RESOLUTION THEOREM (`SolveAll.AdaptiveMinimaxNonparametricTesting`)
=============================================================================
-/

namespace SolveAll

open SolveAll.AdaptiveMinimaxNonparametricTesting


end SolveAll

end

end Papers.adaptive_minimax_testing
