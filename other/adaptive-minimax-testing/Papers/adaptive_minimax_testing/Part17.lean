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

public import Papers.adaptive_minimax_testing.Part16

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 17)

Part 17 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section AnisotropicAndGrowingD

/-- Unified **Lemma L8.4(2) (Worst-case uniform penalty lower bound on `(0, ∞)^d`)**. -/
lemma aniso_packing_worstcase_lower_general {d : ℕ} (hd : 1 ≤ d) {α β Btail : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) (hBtail : 1 ≤ Btail)
    {w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ}
    (hw_ge : ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → ∀ k, anisoMaxWeight s k ≤ w s k)
    (hw_le : ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → ∀ k, w s k ≤ Btail * anisoMaxWeight s k)
    (hmr_ub : ∀ (n L : ℝ), 0 < n → 0 < L → 1 ≤ n * L ^ 2 →
      ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
        (minimaxRadius n L α β (w s)) ^ 2 ≤
          cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) *
            (rpow L (2 * (d : ℝ) / (4 * harmonicMean s + (d : ℝ))) *
              rpow n (-(4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))))) :
    ∃ (c_w N1 : ℝ), 0 < c_w ∧ rexp 2 ≤ N1 ∧
      ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
        ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ),
          (∀ s, (∀ r, 0 < s r) → 0 < cn s ∧ cn s ≤ C) →
          Achievable n L α β w {s : Fin d → ℝ | ∀ r, 0 < s r}
            (fun s => cn s * minimaxRadius n L α β (w s)) →
          c_w * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (1 / 4) ≤ C := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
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
  let c_w : ℝ := rpow (1 / (U_d ^ 2 * U_tilde * rexp 1)) (1 / 4)
  have hcw_pos : 0 < c_w :=
    rpow_pos (div_pos zero_lt_one (mul_pos (mul_pos (sq_pos_of_pos (by
    linarith only [hUd_gt1])) hUt_pos) (rexp_pos 1))) _
  have hcw_le1 : c_w ≤ 1 := by
    dsimp only [c_w]
    have h1 : 1 ≤ U_d ^ 2 * U_tilde := by nlinarith only [hUd_gt2, hUt_gt2]
    have hden : 1 ≤ U_d ^ 2 * U_tilde * rexp 1 := by nlinarith only [h1, two_lt_rexp_one]
    have hle1 : 1 / (U_d ^ 2 * U_tilde * rexp 1) ≤ 1 :=
      (div_le_one (by linarith only [hden])).mpr hden
    conv_rhs => rw [← one_rpow (1 / 4)]
    exact rpow_le_rpow (div_pos zero_lt_one (by linarith only [hden])) hle1 (by
      norm_num : (0 : ℝ) ≤ 1 / 4)
  let A_B : ℝ := rpow U_tilde (3 / 2) * Real.sqrt (rexp 1 * (d : ℝ))
  have hAB_pos : 0 < A_B :=
    mul_pos (rpow_pos hUt_pos _) (Real.sqrt_pos.mpr (mul_pos (rexp_pos 1) hd_pos))
  -- Choose `Y1` so `y = rlog (n L²)` makes `c_w * (d * rlog y)^{1/4} ≥ 2`, `B ≤ (n L²)^{1/4}`,
  -- and `M' ≥ d * y^{3/4}`
  let K_M : ℝ := 32 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog 2 + 4 * (d : ℝ)
  have hKM_pos : 0 < K_M :=
    add_pos (mul_pos (mul_pos (mul_pos (by norm_num) hd_pos) (by
      linarith only [rlog_nonneg hd1])) rlog_two_pos)
      (mul_pos (by norm_num) hd_pos)
  let Y1 : ℝ := max (rexp 2) (max (rexp ((2 / c_w) ^ 4))
    (max (rpow (max 1 (leCamC0 α β)) 4)
      (max (8 * rlog (max 1 A_B) + 64) (rpow (max 1 (16 * K_M)) 8))))
  refine ⟨c_w, rexp Y1, hcw_pos,
    rexp_mono ((by linarith only [five_lt_rexp_two] : (2 : ℝ) ≤ rexp 2).trans (le_max_left _ _)),
      ?_⟩
  intro n L hn hL hnL_ge cn C hcn hach
  let y : ℝ := rlog (n * L ^ 2)
  have hy_ge_Y1 : Y1 ≤ y := by
    have h1 := rlog_le_rlog (rexp_pos Y1) hnL_ge; rwa [rlog_rexp] at h1
  have hy_ge_e2 : rexp 2 ≤ y := (le_max_left _ _).trans hy_ge_Y1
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
  have hach' : Achievable n L α β w {s : Fin d → ℝ | ∀ r, 0 < s r}
      (fun s => C' * minimaxRadius n L α β (w s)) :=
    hach.mono_radius fun s hs => ⟨mul_nonneg (hcn s hs).1.le (minimaxRadius_nonneg _ _ _ _ _),
      mul_le_mul_of_nonneg_right ((hcn s hs).2.trans (le_max_right 1 C))
        (minimaxRadius_nonneg _ _ _ _ _)⟩
  have htarget_ge2 : 2 ≤ c_w * rpow ((d : ℝ) * rlog y) (1 / 4) := by
    have hY_cw : rexp ((2 / c_w) ^ 4) ≤ y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge_Y1
    have h1 : (2 / c_w) ^ 4 ≤ rlog y := by
      have := rlog_le_rlog (rexp_pos _) hY_cw; rwa [rlog_rexp] at this
    have h2 : (2 / c_w) ^ 4 ≤ (d : ℝ) * rlog y := by nlinarith only [h1, hd1, hlogy_pos]
    have h3 := rpow_le_rpow (pow_pos (div_pos (by norm_num : (0 : ℝ) < 2) hcw_pos) 4) h2 (by
      norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← rpow_natCast (div_pos (by norm_num : (0 : ℝ) < 2) hcw_pos) 4,
      rpow_mul (div_pos (by norm_num : (0 : ℝ) < 2) hcw_pos),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      rpow_one (div_pos (by norm_num : (0 : ℝ) < 2) hcw_pos)] at h3
    have hmul := mul_le_mul_of_nonneg_left h3 hcw_pos.le
    have hrew : c_w * (2 / c_w) = 2 := by field_simp [hcw_pos.ne']
    linarith only [hmul, hrew]
  suffices hgoal : c_w * rpow ((d : ℝ) * rlog y) (1 / 4) ≤ C' by
    by_cases hC1 : 1 ≤ C
    · rwa [show C' = C from max_eq_right hC1] at hgoal
    · push Not at hC1
      rw [show C' = 1 from max_eq_left hC1.le] at hgoal
      linarith only [htarget_ge2, hgoal]
  by_cases hC_big : rpow ((d : ℝ) * rlog y) (1 / 4) ≤ C'
  · have hmul := mul_le_mul_of_nonneg_right hcw_le1 (rpow_nonneg (mul_pos hd_pos hlogy_pos) (1 / 4))
    linarith only [hmul, hC_big]
  · push Not at hC_big
    let τ : ℝ := rexp 1 * C' ^ 4
    have hτ_ge1 : 1 ≤ τ := by
      have hC4 : 1 ≤ C' ^ 4 := one_le_pow₀ hC'1
      dsimp only [τ]; nlinarith only [two_lt_rexp_one, hC4]
    have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
    have hτ_lt : τ < rexp 1 * ((d : ℝ) * rlog y) := by
      have h4 := pow_lt_pow_left₀ hC_big hC'_pos.le (by norm_num : 4 ≠ 0)
      rw [← rpow_natCast (rpow_pos (mul_pos hd_pos hlogy_pos) (1 / 4)) 4,
        rpow_mul (mul_pos hd_pos hlogy_pos), show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num,
        rpow_one (mul_pos hd_pos hlogy_pos)] at h4
      exact mul_lt_mul_of_pos_left h4 (rexp_pos 1)
    let B : ℝ := rpow U_tilde (3 / 2) * Real.sqrt τ
    have hB_ge1 : 1 ≤ B := by
      have h1 : 1 ≤ rpow U_tilde (3 / 2) := by
        rw [← one_rpow (3 / 2)]; exact rpow_le_rpow zero_lt_one (by linarith only [hUt_gt2]) (by
          norm_num)
      have h2 : 1 ≤ Real.sqrt τ := by rw [Real.one_le_sqrt]; exact hτ_ge1
      dsimp only [B]; nlinarith only [h1, h2]
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
    have hB_le : B ≤ rpow (n * L ^ 2) (1 / 4) := by
      have hB_le_A : B ≤ A_B * Real.sqrt (rlog y) := by
        dsimp only [B, A_B]
        have hrt := Real.sqrt_le_sqrt hτ_lt.le
        rw [← mul_assoc, Real.sqrt_mul (mul_pos (rexp_pos 1) hd_pos).le] at hrt
        have hmul := mul_le_mul_of_nonneg_left hrt (rpow_nonneg hUt_pos (3 / 2))
        linarith only [hmul]
      have hlogB : rlog B ≤ y / 4 := by
        have h1 := rlog_le_rlog hB_pos hB_le_A
        rw [rlog_mul hAB_pos (Real.sqrt_pos.mpr hlogy_pos), rlog_sqrt hlogy_pos] at h1
        have hY_AB : 8 * rlog (max 1 A_B) + 64 ≤ y :=
          ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans hy_ge_Y1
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
    have hlog_div : (3 / 4 : ℝ) * y ≤ rlog (n * L ^ 2 / B) := by
      rw [rlog_div hnL_pos hB_pos]
      have hlogB := rlog_le_rlog hB_pos hB_le
      rw [rlog_rpow hnL_pos] at hlogB; dsimp only [y]; linarith only [hlogB]
    let S0 : ℝ := max ((d : ℝ) / 2) ((d : ℝ) * rlog C')
    have hS0_ge_d2 : (d : ℝ) / 2 ≤ S0 := le_max_left _ _
    have hS0_ge_dlog : (d : ℝ) * rlog C' ≤ S0 := le_max_right _ _
    have hS0_pos : 0 < S0 := lt_of_lt_of_le (by linarith only [hd_pos]) hS0_ge_d2
    let M' : ℕ := Nat.floor ((d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog2 (n * L ^ 2 / B))
    -- Lower bound `M' / d ≥ y^{3/4}` (hence `M' ≥ d`)
    have hM'_div_d : rpow y (3 / 4) ≤ (M' : ℝ) / (d : ℝ) := by
      have hS0_ub : 2 * S0 + (d : ℝ) / 2 ≤ 2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog y := by
        have hlC' : rlog C' ≤ rlog (d : ℝ) + rlog y := by
          have h1 := rlog_le_rlog hC'_pos hC_big.le
          rw [rlog_rpow (mul_pos hd_pos hlogy_pos), rlog_mul hd_pos hlogy_pos] at h1
          have hll : rlog (rlog y) ≤ rlog y := rlog_le_rlog hlogy_pos (by
            linarith only [rlog_le_sub_one hy_pos])
          have hld : 0 ≤ rlog (d : ℝ) := rlog_nonneg hd1
          linarith only [h1, hll, hld, hlogy_pos]
        have hS0_le : S0 ≤ (d : ℝ) * (rlog (d : ℝ) + rlog y + 1) := by
          refine max_le ?_ ?_
          · have hld : 0 ≤ rlog (d : ℝ) := rlog_nonneg hd1
            nlinarith only [hd_pos, hld, hlogy_pos]
          · have := mul_le_mul_of_nonneg_left hlC' hd_pos.le
            nlinarith only [this, hd_pos]
        have hld : 0 ≤ rlog (d : ℝ) := rlog_nonneg hd1
        have h2y : 2 ≤ rlog y := hlogy_ge2
        have hprod_d : (d : ℝ) * rlog (d : ℝ) ≤ (d : ℝ) * rlog (d : ℝ) * rlog y := by
          have hnn : 0 ≤ (d : ℝ) * rlog (d : ℝ) := mul_nonneg hd_pos.le hld
          nlinarith only [hnn, h2y]
        nlinarith only [hS0_le, hd_pos, hprod_d, h2y]
      have hY_KM : rpow (max 1 (16 * K_M)) 8 ≤ y :=
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hy_ge_Y1
      have h16KM : 16 * K_M ≤ rpow y (1 / 8) := by
        have hm1 : 0 < max 1 (16 * K_M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h1 := rpow_le_rpow (rpow_pos hm1 8) hY_KM (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [rpow_mul hm1, show (8 : ℝ) * (1 / 8) = 1 by ring, rpow_one hm1] at h1
        exact (le_max_right _ _).trans h1
      have hlogy_le : rlog y ≤ 8 * rpow y (1 / 8) := by
        have := rlog_le_div_rpow (p := 1 / 8) (by norm_num) hy_pos
        linarith only [this, show rpow y (1 / 8) / (1 / 8 : ℝ) = 8 * rpow y (1 / 8) by ring]
      have harg_ge : 2 * (d : ℝ) * rpow y (3 / 4) ≤
        (d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog2 (n * L ^ 2 / B) := by
        have hden_pos : 0 < 2 * S0 + (d : ℝ) / 2 := by linarith only [hS0_pos, hd_pos]
        have h1 : (d : ℝ) / (2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog y) *
          ((3 / 4 : ℝ) * y / rlog 2) ≤
            (d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog2 (n * L ^ 2 / B) := by
          have ha := div_le_div_of_nonneg_left hd_pos.le hden_pos hS0_ub
          have hb : (3 / 4 : ℝ) * y / rlog 2 ≤ rlog2 (n * L ^ 2 / B) :=
            div_le_div_of_nonneg_right hlog_div rlog_two_pos.le
          exact mul_le_mul ha hb (div_nonneg (by
            linarith only [hy_pos]) rlog_two_pos.le) (div_nonneg hd_pos.le hden_pos.le)
        have h2 : 2 * (d : ℝ) * rpow y (3 / 4) ≤
            (d : ℝ) / (2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog y) * ((3 / 4 : ℝ) * y / rlog 2) := by
          have hden_big_pos : 0 < 2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog y * rlog 2 :=
            mul_pos (mul_pos (mul_pos (by linarith only [hd_pos]) (by
              linarith only [rlog_nonneg hd1])) hlogy_pos) rlog_two_pos
          have hrew : (d : ℝ) / (2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog y) *
            ((3 / 4 : ℝ) * y / rlog 2) =
              ((3 / 4 : ℝ) * (d : ℝ) * y) / (2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog y * rlog 2) :=
                by
            rw [div_mul_div_comm]; ring
          rw [hrew, le_div_iff₀ hden_big_pos]
          have hprod : rpow y (3 / 4) * (rpow y (1 / 8) * rpow y (1 / 8)) = y := by
            rw [← rpow_add hy_pos, ← rpow_add hy_pos,
              show (3 / 4 : ℝ) + (1 / 8 + 1 / 8) = 1 by ring, rpow_one hy_pos]
          have hcoef : 2 * (d : ℝ) * (2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog 2) * rlog y ≤
              (3 / 4 : ℝ) * (d : ℝ) * (rpow y (1 / 8) * rpow y (1 / 8)) := by
            have hKM_ge : 32 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog 2 ≤ K_M := by
              dsimp only [K_M]; linarith only [hd_pos]
            have hX_nn : 0 ≤ 32 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog 2 :=
              mul_nonneg (mul_nonneg (by linarith only [hd_pos]) (by
                linarith only [rlog_nonneg hd1])) rlog_two_pos.le
            have hstep1 : 32 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog 2 * 8 ≤ rpow y (1 / 8) := by
              linarith only [h16KM, hKM_ge, hX_nn]
            have hmul := mul_le_mul hstep1 hlogy_le hlogy_pos.le (rpow_nonneg hy_pos (1 / 8))
            have hmul_d := mul_le_mul_of_nonneg_left hmul hd_pos.le
            have hnn_d :=
              mul_nonneg hd_pos.le (mul_nonneg (rpow_nonneg hy_pos (1 /
              8)) (rpow_nonneg hy_pos (1 / 8)))
            linarith only [hmul_d, hnn_d]
          have hmul2 := mul_le_mul_of_nonneg_left hcoef (rpow_nonneg hy_pos (3 / 4))
          have hrew2 : rpow y (3 / 4) *
            (2 * (d : ℝ) * (2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog 2) * rlog y) =
              2 * (d : ℝ) * rpow y (3 / 4) *
                (2 * (d : ℝ) * (rlog (d : ℝ) + 4) * rlog y * rlog 2) := by ring
          have hrew3 : rpow y (3 / 4) *
            ((3 / 4 : ℝ) * (d : ℝ) * (rpow y (1 / 8) * rpow y (1 / 8))) =
              (3 / 4 : ℝ) * (d : ℝ) * y := by
            rw [show rpow y (3 / 4) * ((3 / 4 : ℝ) * (d : ℝ) * (rpow y (1 / 8) * rpow y (1 / 8))) =
              (3 / 4 : ℝ) * (d : ℝ) * (rpow y (3 / 4) * (rpow y (1 / 8) * rpow y (1 / 8))) by ring,
                hprod]
          linarith only [hmul2, hrew2, hrew3]
        exact h2.trans h1
      have hfl := Nat.lt_floor_add_one ((d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog2 (n * L ^ 2 / B))
      have hy34_ge1 : 1 ≤ rpow y (3 / 4) := by
        rw [← one_rpow (3 / 4)]
        exact rpow_le_rpow zero_lt_one (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by norm_num)
      have hM'_ge : (d : ℝ) * rpow y (3 / 4) ≤ (M' : ℝ) := by
        have : 1 ≤ (d : ℝ) * rpow y (3 / 4) := by nlinarith only [hd1, hy34_ge1]
        linarith only [harg_ge, hfl, this]
      rwa [le_div_iff₀ hd_pos, mul_comm]
    have hM'_ge_d : d ≤ M' := by
      have hy34_ge1 : 1 ≤ rpow y (3 / 4) := by
        rw [← one_rpow (3 / 4)]
        exact rpow_le_rpow zero_lt_one (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by norm_num)
      have h1 : (d : ℝ) ≤ (M' : ℝ) := by
        have := (le_div_iff₀ hd_pos).mp (hy34_ge1.trans hM'_div_d); linarith only [this]
      exact_mod_cast h1
    -- Every `m ∈ posSimplex d M'` is active with `blockExponent ≤ E`
    let E : ℝ := (U_d ^ 2 * U_tilde / 2) * τ
    have hE_pos : 0 < E :=
      mul_pos (div_pos (mul_pos (sq_pos_of_pos (by linarith only [hUd_gt1])) hUt_pos) (by
      norm_num)) hτ_pos
    have hact : ∀ m ∈ posSimplex d M',
        ∃ s ∈ activeSet L w {s : Fin d → ℝ | ∀ r, 0 < s r} (anisoR m) (fun s =>
          C' * minimaxRadius n L α β (w s)),
          blockExponent n (anisoR m).card (C' * minimaxRadius n L α β (w s)) ≤ E := by
      intro m hm_mem
      have hm_filt := Finset.mem_filter.mp hm_mem
      have hm_ge1 : ∀ r : Fin d, 1 ≤ m r :=
        fun r => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm_filt.1 r)).1
      have hS_le_M' : anisoS m ≤ M' := hm_filt.2
      let Pm : ℝ := ∏ r : Fin d, Real.sqrt (dyadicB (m r))
      have hPm_le2S : Pm ≤ (2 : ℝ) ^ (anisoS m) := by
        dsimp only [Pm, anisoS]; rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun r _ => Real.sqrt_nonneg _) fun r _ => ?_
        have hb := (dyadicB_bounds (hm_ge1 r)).2
        rw [show (2 : ℝ) ^ (2 * m r) = ((2 : ℝ) ^ (m r)) ^ 2 by rw [mul_comm, pow_mul]] at hb
        exact (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (by positivity))
      have hPm_gt1 : 1 < Pm := by
        have hr0 : Fin d := ⟨0, hd0⟩
        dsimp only [Pm]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ hr0)]
        have h1 : 1 < Real.sqrt (dyadicB (m hr0)) := by
          rw [Real.lt_sqrt zero_le_one]; linarith only [dyadicB_ge_two (hm_ge1 hr0)]
        have h2 : 1 ≤ ∏ r ∈ Finset.univ.erase hr0, Real.sqrt (dyadicB (m r)) := by
          have h1' : (1 : ℝ) = ∏ _r ∈ Finset.univ.erase hr0, (1 : ℝ) := by simp
          rw [h1']
          exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun r _ =>
            by rw [Real.one_le_sqrt]; exact dyadicB_ge_one _
        nlinarith only [h1, h2]
      have hPm_pos : 0 < Pm := lt_trans zero_lt_one hPm_gt1
      have hlogPm_pos : 0 < rlog Pm := rlog_pos hPm_gt1
      have hlogPm_bd : (2 * S0 / (d : ℝ) + 1 / 2) * rlog Pm ≤ rlog (n * L ^ 2 / B) := by
        have hlogPm_le : rlog Pm ≤ (anisoS m : ℝ) * rlog 2 := by
          have := rlog_le_rlog hPm_pos hPm_le2S; rwa [rlog_pow (by norm_num : (0 : ℝ) < 2)] at this
        have hfl : (M' : ℝ) ≤ (d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog2 (n * L ^ 2 / B) :=
          Nat.floor_le (mul_nonneg (div_nonneg hd_pos.le (by linarith only [hS0_pos, hd_pos]))
            (div_nonneg (by linarith only [hlog_div, hy_pos]) rlog_two_pos.le))
        have hS_R : (anisoS m : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hS_le_M'
        have hmul := mul_le_mul_of_nonneg_right (hS_R.trans hfl) rlog_two_pos.le
        unfold rlog2 at hmul
        have hrew : (d : ℝ) / (2 * S0 + (d : ℝ) / 2) * (rlog (n * L ^ 2 / B) / rlog 2) * rlog 2 =
            (d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog (n * L ^ 2 / B) := by
              field_simp [rlog_two_pos.ne']
        have h1 : rlog Pm ≤ (d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog (n * L ^ 2 / B) := by
          linarith only [hlogPm_le, hmul, hrew]
        have hcoef_pos : 0 < 2 * S0 / (d : ℝ) + 1 / 2 := by
          have : 0 < 2 * S0 / (d : ℝ) := div_pos (by linarith only [hS0_pos]) hd_pos
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_left h1 hcoef_pos.le
        have hcancel : (2 * S0 / (d : ℝ) + 1 / 2) *
          ((d : ℝ) / (2 * S0 + (d : ℝ) / 2) * rlog (n * L ^ 2 / B)) =
            rlog (n * L ^ 2 / B) := by
          field_simp [hd_pos.ne', (by linarith only [hS0_pos, hd_pos] : 2 * S0 + (d : ℝ) / 2 ≠ 0)]
        linarith only [h2, hcancel]
      have hPm_lt : B * Real.sqrt Pm < n * L ^ 2 := by
        have h1 : (1 / 2 : ℝ) * rlog Pm < rlog (n * L ^ 2 / B) := by
          have hpos_t : 0 < 2 * S0 / (d : ℝ) * rlog Pm :=
            mul_pos (div_pos (by linarith only [hS0_pos]) hd_pos) hlogPm_pos
          linarith only [hlogPm_bd, hpos_t]
        have hexp := rexp_lt_rexp.mpr h1
        rw [show (1 / 2 : ℝ) * rlog Pm = rlog Pm / 2 by ring, ← rlog_sqrt hPm_pos,
          rexp_rlog (Real.sqrt_pos.mpr hPm_pos), rexp_rlog (div_pos hnL_pos hB_pos)] at hexp
        have hmul := mul_lt_mul_of_pos_left hexp hB_pos
        rwa [mul_div_cancel₀ _ hB_pos.ne'] at hmul
      have hwit := aniso_packing_block_witness hd hn hL hBtail hUd_gt1 hB_ge1 hτ_ge1 hm_ge1 hPm_lt
      let Λm : ℝ := n * L ^ 2 / (B * Real.sqrt Pm)
      let sm : Fin d → ℝ := fun r => rlog Λm / rlog (dyadicB (m r))
      let sbar : ℝ := harmonicMean sm
      have hsm_pos : ∀ r, 0 < sm r := hwit.2.1.2
      have hsbar_pos : 0 < sbar := harmonicMean_pos hd0 hsm_pos
      have hden_pos : 0 < 4 * sbar + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
      have hsbar_ge_S0 : S0 ≤ sbar := by
        have hlogΛ : rlog Λm = rlog (n * L ^ 2 / B) - (1 / 2 : ℝ) * rlog Pm := by
          dsimp only [Λm]
          rw [show n * L ^ 2 / (B * Real.sqrt Pm) = (n * L ^ 2 / B) / Real.sqrt Pm by ring,
            rlog_div (div_pos hnL_pos hB_pos) (Real.sqrt_pos.mpr hPm_pos), rlog_sqrt hPm_pos]; ring
        have h1 : (2 * S0 / (d : ℝ)) * rlog Pm ≤ rlog Λm := by linarith only [hlogPm_bd, hlogΛ]
        have h2 : rlog Pm / rlog Λm ≤ (d : ℝ) / (2 * S0) := by
          rw [div_le_div_iff₀ (rlog_pos hwit.2.1.1) (by linarith only [hS0_pos])]
          have hmul := mul_le_mul_of_nonneg_left h1 hd_pos.le
          have hrew : (d : ℝ) * (2 * S0 / (d : ℝ) * rlog Pm) = rlog Pm * (2 * S0) := by
            field_simp [hd_pos.ne']
          linarith only [hmul, hrew]
        have h3 : (d : ℝ) / (2 * sbar) ≤ (d : ℝ) / (2 * S0) := by rw [hwit.2.2.1]; exact h2
        rw [div_le_div_iff₀ (by linarith only [hsbar_pos]) (by linarith only [hS0_pos])] at h3
        nlinarith only [h3, hd_pos]
      have hsbar_ge_d2 : (d : ℝ) / 2 ≤ sbar := hS0_ge_d2.trans hsbar_ge_S0
      have hsbar_ge_dlog : (d : ℝ) * rlog C' ≤ sbar := hS0_ge_dlog.trans hsbar_ge_S0
      -- Exact exponent dominance `C' ≤ τ^{sbar / (4 sbar + d)}`!
      have hC'_le_τ : C' ≤ rpow τ (sbar / (4 * sbar + (d : ℝ))) := by
        dsimp only [τ]
        rw [mul_rpow (rexp_pos 1) (pow_pos hC'_pos 4),
          ← rpow_natCast hC'_pos 4, rpow_mul hC'_pos,
          rpow_of_pos (rexp_pos 1), rlog_rexp, mul_one]
        have hsplit : C' =
          rpow C' ((d : ℝ) / (4 * sbar + (d : ℝ))) *
          rpow C' (((4 : ℕ) : ℝ) * (sbar / (4 * sbar + (d : ℝ)))) := by
          rw [← rpow_add hC'_pos,
            show (d : ℝ) / (4 * sbar + (d : ℝ)) + ((4 : ℕ) : ℝ) * (sbar / (4 * sbar + (d : ℝ))) =
            1 by
            push_cast; field_simp [hden_pos.ne']; ring, rpow_one hC'_pos]
        have hCd : rpow C' ((d : ℝ) / (4 * sbar + (d : ℝ))) ≤ rexp (sbar / (4 * sbar + (d : ℝ))) :=
          by
          rw [rpow_of_pos hC'_pos]
          refine rexp_mono ?_
          rw [show (d : ℝ) / (4 * sbar + (d : ℝ)) * rlog C' =
            ((d : ℝ) * rlog C') / (4 * sbar + (d : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hsbar_ge_dlog hden_pos.le
        conv_lhs => rw [hsplit]
        exact mul_le_mul_of_nonneg_right hCd (rpow_nonneg hC'_pos (((4 : ℕ) : ℝ) *
          (sbar / (4 * sbar + (d : ℝ)))))
      have hexp_ge23 : (2 / 3 : ℝ) ≤ 4 * sbar / (4 * sbar + (d : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden_pos]; linarith only [hsbar_ge_d2]
      have hcond : Btail * U_d * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ))) ≤ 1 := by
        have hratio_eq : Real.sqrt τ / B = rpow U_tilde (-(3 / 2 : ℝ)) := by
          dsimp only [B]; rw [rpow_neg hUt_pos];
            field_simp [(Real.sqrt_pos.mpr hτ_pos).ne', (rpow_pos hUt_pos _).ne']
        rw [hratio_eq, rpow_mul hUt_pos]
        change U_tilde * rpow U_tilde (-(3 / 2 : ℝ) * (4 * sbar / (4 * sbar + (d : ℝ)))) ≤ 1
        conv_lhs => arg 1; rw [← rpow_one hUt_pos]
        rw [← rpow_add hUt_pos]
        conv_rhs => rw [← rpow_zero hUt_pos]
        exact rpow_le_rpow_of_exponent_le (by linarith only [hUt_gt2]) (by
          linarith only [hexp_ge23])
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
      refine ⟨sm, ⟨hsm_pos, hres.1⟩, hres.2.trans ?_⟩
      have hB_exp : rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
        rpow τ (4 * sbar / (4 * sbar + (d : ℝ))) =
          rpow U_tilde (3 * (d : ℝ) / (4 * sbar + (d : ℝ))) * τ := by
        dsimp only [B]
        rw [mul_rpow (rpow_pos hUt_pos _) (Real.sqrt_pos.mpr hτ_pos), rpow_mul hUt_pos,
          ← rpow_half_eq_sqrt hτ_pos, rpow_mul hτ_pos, mul_assoc, ← rpow_add hτ_pos,
          show (3 / 2 : ℝ) * (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) =
            3 * (d : ℝ) / (4 * sbar + (d : ℝ)) by ring,
          show (1 / 2 : ℝ) * (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) +
            4 * sbar / (4 * sbar + (d : ℝ)) = 1 by
            field_simp [hden_pos.ne']; ring,
          rpow_one hτ_pos]
      have hUt_le : rpow U_tilde (3 * (d : ℝ) / (4 * sbar + (d : ℝ))) ≤ U_tilde := by
        conv_rhs => rw [← rpow_one hUt_pos]
        refine rpow_le_rpow_of_exponent_le (by linarith only [hUt_gt2]) ?_
        rw [div_le_one hden_pos]; linarith only [hsbar_ge_d2]
      rw [mul_assoc, hB_exp]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUt_le hτ_pos.le)
        (div_nonneg (sq_nonneg U_d) (by norm_num : (0 : ℝ) ≤ 2))
      dsimp only [E]; linarith only [hmul]
    have hρ_all_pos : ∀ s ∈ {s : Fin d → ℝ | ∀ r, 0 < s r}, 0 < C' * minimaxRadius n L α β (w s) :=
      by
      intro s hs; refine mul_pos hC'_pos ?_
      have hmono := minimaxRadius_mono_weight (n := n) (β := β) hL hα0.le
        (fun k => (one_le_anisoMaxWeight hd0 (fun r => (hs r).le) k).trans (hw_ge s hs k))
        (fun k => by nlinarith only [hBtail, one_le_anisoMaxWeight hd0 (fun r => (hs r).le) k])
        (hw_le s hs)
      have hB0 : 0 < Btail := lt_of_lt_of_le zero_lt_one hBtail
      rw [minimaxRadius_scale_weight hB0 (anisoMaxWeight s)] at hmono
      have hL'_pos : 0 < L / Real.sqrt Btail :=
        div_pos hL (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hBtail))
      have hrate' := aniso_nonAdaptive_rate_max hd hn hL'_pos hα0 hα1 hβ0 hβ1 hαβ s hs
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
        zero_le_one.trans ((one_le_anisoMaxWeight hd0 (fun r => (hs r).le) k).trans (hw_ge s hs k)))
      hρ_all_pos hach' (posSimplex d M') hact
    rw [card_posSimplex d hd M'] at hkraft_lb
    -- Bound `log(1 + C(M', d) / C0) ≥ (1 / 2) * d * rlog y`
    have hch_ge : rpow y ((3 / 4 : ℝ) * (d : ℝ)) ≤ ((M'.choose d : ℕ) : ℝ) := by
      have h1 := nat_choose_lower_bound hd hM'_ge_d
      have h2 := pow_le_pow_left₀ (rpow_nonneg hy_pos (3 / 4)) hM'_div_d d
      rw [← rpow_natCast (rpow_pos hy_pos (3 / 4)) d, rpow_mul hy_pos] at h2
      exact h2.trans h1
    have hC0_le : leCamC0 α β ≤ rpow y ((1 / 4 : ℝ) * (d : ℝ)) := by
      have hY_C0 : rpow (max 1 (leCamC0 α β)) 4 ≤ y :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y1
      have hm1 : 0 < max 1 (leCamC0 α β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := rpow_le_rpow (rpow_pos hm1 4) hY_C0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [rpow_mul hm1, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hm1] at h1
      have h2 : rpow y (1 / 4) ≤ rpow y ((1 / 4 : ℝ) * (d : ℝ)) :=
        rpow_le_rpow_of_exponent_le (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by
          nlinarith only [hd1])
      exact ((le_max_right _ _).trans h1).trans h2
    have hdiv_ge : rpow y ((1 / 2 : ℝ) * (d : ℝ)) ≤ ((M'.choose d : ℕ) : ℝ) / leCamC0 α β := by
      rw [le_div_iff₀ hC0]
      have hprod : rpow y ((1 / 2 : ℝ) * (d : ℝ)) * rpow y ((1 / 4 : ℝ) * (d : ℝ)) =
        rpow y ((3 / 4 : ℝ) * (d : ℝ)) := by
        rw [← rpow_add hy_pos]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hC0_le (rpow_nonneg hy_pos ((1 / 2 : ℝ) * (d : ℝ)))
      linarith only [hmul, hprod, hch_ge]
    have hlog_ge : (1 / 2 : ℝ) * ((d : ℝ) * rlog y) ≤ E := by
      have h1 := rlog_le_rlog (rpow_pos hy_pos ((1 / 2 : ℝ) * (d : ℝ)))
        (by linarith only [hdiv_ge] : rpow y ((1 / 2 : ℝ) * (d : ℝ)) ≤
              1 + ((M'.choose d : ℕ) : ℝ) / leCamC0 α β)
      rw [rlog_rpow hy_pos] at h1
      have h2 := h1.trans hkraft_lb
      linarith only [h2]
    have hC'4_ge : (1 / (U_d ^ 2 * U_tilde * rexp 1)) * ((d : ℝ) * rlog y) ≤ C' ^ 4 := by
      have hden_pos : 0 < U_d ^ 2 * U_tilde * rexp 1 :=
        mul_pos (mul_pos (sq_pos_of_pos (by linarith only [hUd_gt1])) hUt_pos) (rexp_pos 1)
      have hE_eq : E = (U_d ^ 2 * U_tilde * rexp 1) / 2 * C' ^ 4 := by dsimp only [E, τ]; ring
      rw [hE_eq] at hlog_ge
      have hmul :=
        mul_le_mul_of_nonneg_left hlog_ge (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le)
      have hrew1 : 2 / (U_d ^ 2 * U_tilde * rexp 1) * ((1 / 2 : ℝ) * ((d : ℝ) * rlog y)) =
          (1 / (U_d ^ 2 * U_tilde * rexp 1)) * ((d : ℝ) * rlog y) := by ring
      have hrew2 : 2 / (U_d ^ 2 * U_tilde * rexp 1) * ((U_d ^ 2 * U_tilde * rexp 1) / 2 * C' ^ 4) =
        C' ^ 4 := by
        rw [show 2 / (U_d ^ 2 * U_tilde * rexp 1) * ((U_d ^ 2 * U_tilde * rexp 1) / 2 * C' ^ 4) =
          ((U_d ^ 2 * U_tilde * rexp 1) / (U_d ^ 2 * U_tilde * rexp 1)) * C' ^ 4 by ring,
          div_self hden_pos.ne', one_mul]
      linarith only [hmul, hrew1, hrew2]
    have hrt := rpow_le_rpow
      (mul_pos (div_pos zero_lt_one (mul_pos (mul_pos (sq_pos_of_pos (by
        linarith only [hUd_gt1])) hUt_pos) (rexp_pos 1)))
        (mul_pos hd_pos hlogy_pos)) hC'4_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [mul_rpow (div_pos zero_lt_one (mul_pos (mul_pos (sq_pos_of_pos (by
      linarith only [hUd_gt1])) hUt_pos) (rexp_pos 1)))
        (mul_pos hd_pos hlogy_pos),
      ← rpow_natCast hC'_pos 4, rpow_mul hC'_pos, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      rpow_one hC'_pos] at hrt
    exact hrt

/-- Helper for L8.4(3): integer product box `ℬ` strictly inside `∏ r, [s_lo r, s_hi r]` with
`|ℬ| ≥ y^{(3/4) d}` and exact smoothness & exponent control on every block `m ∈ ℬ`. -/
lemma aniso_compact_box_packing {d : ℕ} (hd : 1 ≤ d) {s_lo s_hi : Fin d → ℝ}
    (hs_lo : ∀ r, 0 < s_lo r) (hs_lt : ∀ r, s_lo r < s_hi r)
    {n L B C' : ℝ} (hn : 0 < n) (hL : 0 < L) (hB1 : 1 ≤ B) (hC'1 : 1 ≤ C')
    (hy_ge_e2 : rexp 2 ≤ rlog (n * L ^ 2))
    (hB_le : B ≤ rpow (n * L ^ 2) (1 / 4))
    (hC'_lt : C' <
      rpow ((d : ℝ) *
      rlog (rlog (n * L ^ 2))) (harmonicMean s_hi / (4 * harmonicMean s_hi + (d : ℝ))))
    (hY_large :
      let y := rlog (n * L ^ 2)
      let δ_gap :=
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r => 1 - s_lo r / s_hi r)
      let sbar_lo := harmonicMean s_lo
      let sbar_hi := harmonicMean s_hi
      let α_min := 2 * sbar_hi / (4 * sbar_hi + (d : ℝ))
      let s_max := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ s_hi
      (16 * (d : ℝ) * (rlog (d : ℝ) + rlog (rlog y)) / sbar_lo ≤ rlog y) ∧
      (64 * s_max * rlog 2 / (α_min ^ 2 * min (δ_gap / 4) (1 / rlog y)) ≤ rpow y (1 / 4))) :
    let y := rlog (n * L ^ 2)
    let τ := rexp 1 * rpow C' ((4 * harmonicMean s_hi + (d : ℝ)) / harmonicMean s_hi)
    ∃ ℬ : Finset (Fin d → ℕ),
      rpow y ((3 / 4 : ℝ) * (d : ℝ)) ≤ (ℬ.card : ℝ) ∧
      ∀ m ∈ ℬ,
        (∀ r, 1 ≤ m r) ∧
        (B * Real.sqrt (∏ r : Fin d, Real.sqrt (dyadicB (m r))) < n * L ^ 2) ∧
        (let Pm := ∏ r : Fin d, Real.sqrt (dyadicB (m r))
         let Λm := n * L ^ 2 / (B * Real.sqrt Pm)
         let sm := fun r => rlog Λm / rlog (dyadicB (m r))
         (∀ r, s_lo r ≤ sm r ∧ sm r ≤ s_hi r) ∧
         harmonicMean s_lo ≤ harmonicMean sm ∧
         C' ≤ rpow τ (harmonicMean sm / (4 * harmonicMean sm + (d : ℝ)))) := by
  intro y τ
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_hi_pos : ∀ r, 0 < s_hi r := fun r => lt_trans (hs_lo r) (hs_lt r)
  have hsbar_lo_pos : 0 < harmonicMean s_lo := harmonicMean_pos hd0 hs_lo
  have hsbar_hi_pos : 0 < harmonicMean s_hi := harmonicMean_pos hd0 hs_hi_pos
  have hy_pos : 0 < y := lt_of_lt_of_le (rexp_pos 2) hy_ge_e2
  have hlogy_ge2 : 2 ≤ rlog y := by
    have h1 := rlog_le_rlog (rexp_pos 2) hy_ge_e2; rwa [rlog_rexp] at h1
  have hlogy_pos : 0 < rlog y := by linarith only [hlogy_ge2]
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'1
  have hnL_pos : 0 < n * L ^ 2 := mul_pos hn (sq_pos_of_pos hL)
  let δ_gap : ℝ := Finset.univ.inf' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ (fun r => 1 - s_lo r / s_hi r)
  have hδgap_pos : 0 < δ_gap := by
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' (H := ⟨⟨0, hd0⟩, Finset.mem_univ _⟩)
      (fun r => 1 - s_lo r / s_hi r)
    dsimp only [δ_gap]; rw [hr]
    have h1 : s_lo r / s_hi r < 1 := (div_lt_one (hs_hi_pos r)).mpr (hs_lt r)
    linarith only [h1]
  have hδgap_le1 : δ_gap ≤ 1 := by
    have h0 := Finset.inf'_le (f := fun r : Fin d => 1 - s_lo r / s_hi r) (Finset.mem_univ ⟨0, hd0⟩)
    have hdiv : 0 < s_lo ⟨0, hd0⟩ / s_hi ⟨0, hd0⟩ := div_pos (hs_lo _) (hs_hi_pos _)
    linarith only [h0, hdiv]
  let δ0 : ℝ := min (δ_gap / 4) (1 / rlog y)
  have hδ0_pos : 0 < δ0 := lt_min (by linarith only [hδgap_pos]) (div_pos zero_lt_one hlogy_pos)
  have hδ0_le_gap : δ0 ≤ δ_gap / 4 := min_le_left _ _
  have hδ0_le_inv : δ0 ≤ 1 / rlog y := min_le_right _ _
  have hδ0_le14 : δ0 ≤ 1 / 4 := hδ0_le_gap.trans (by linarith only [hδgap_le1])
  let s_tilde : Fin d → ℝ := fun r => (1 - δ0) * s_hi r
  have hst_pos : ∀ r, 0 < s_tilde r := fun r => mul_pos (by linarith only [hδ0_le14]) (hs_hi_pos r)
  let sbar0 : ℝ := harmonicMean s_tilde
  have hsbar0_eq : sbar0 = (1 - δ0) * harmonicMean s_hi :=
    harmonicMean_const_mul hd0 (by linarith only [hδ0_le14]) hs_hi_pos
  have hsbar0_pos : 0 < sbar0 := harmonicMean_pos hd0 hst_pos
  let α0 : ℝ := 4 * sbar0 / (4 * sbar0 + (d : ℝ))
  have hα0_pos : 0 < α0 := div_pos (by linarith only [hsbar0_pos]) (by
    linarith only [hsbar0_pos, hd_pos])
  have hα0_lt1 : α0 < 1 := (div_lt_one (by linarith only [hsbar0_pos, hd_pos])).mpr (by
    linarith only [hd_pos])
  let α_min : ℝ := 2 * harmonicMean s_hi / (4 * harmonicMean s_hi + (d : ℝ))
  have hα_ge : α_min ≤ α0 := by
    dsimp only [α_min, α0]
    rw [hsbar0_eq, div_le_div_iff₀ (by linarith only [hsbar_hi_pos, hd_pos])
      (by nlinarith only [hδ0_le14, hsbar_hi_pos, hd_pos])]
    have h1 : (1 / 2 : ℝ) ≤ 1 - δ0 := by linarith only [hδ0_le14]
    have h2 : 4 * ((1 - δ0) * harmonicMean s_hi) + (d : ℝ) ≤
      2 * (1 - δ0) * (4 * harmonicMean s_hi + (d : ℝ)) := by
      nlinarith only [h1, hsbar_hi_pos, hd_pos]
    nlinarith only [h2, hsbar_hi_pos]
  have hαmin_pos : 0 < α_min := div_pos (by linarith only [hsbar_hi_pos]) (by
    linarith only [hsbar_hi_pos, hd_pos])
  let ε0 : ℝ := α0 * δ0 / 8
  have hε0_pos : 0 < ε0 := div_pos (mul_pos hα0_pos hδ0_pos) (by norm_num)
  have hε0_le14 : ε0 ≤ 1 / 4 := by
    have : α0 * δ0 ≤ 1 * (1 / 4) := mul_le_mul hα0_lt1.le hδ0_le14 hδ0_pos.le zero_le_one
    dsimp only [ε0]; linarith only [this]
  let L0 : ℝ := rlog2 (n * L ^ 2 / B)
  have hL0_ge : (3 / 4 : ℝ) * y / rlog 2 ≤ L0 := by
    unfold L0 rlog2
    have hlogB := rlog_le_rlog hB_pos hB_le
    rw [rlog_rpow hnL_pos] at hlogB
    rw [rlog_div hnL_pos hB_pos]
    exact div_le_div_of_nonneg_right (by dsimp only [y]; linarith only [hlogB]) rlog_two_pos.le
  have hL0_pos : 0 < L0 := lt_of_lt_of_le (div_pos (by linarith only [hy_pos]) rlog_two_pos) hL0_ge
  let μ : Fin d → ℝ := fun r => (α0 / (2 * s_tilde r)) * L0
  let s_max : ℝ := Finset.univ.sup' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ s_hi
  have hsmax_pos : 0 < s_max :=
    lt_of_lt_of_le (hs_hi_pos ⟨0, hd0⟩) (Finset.le_sup' s_hi (Finset.mem_univ ⟨0, hd0⟩))
  -- Key lower bound `ε0 * μ r ≥ 2 * y^{3/4}` for all `r`!
  have hεμ_ge : ∀ r : Fin d, 2 * rpow y (3 / 4) ≤ ε0 * μ r := by
    intro r
    have hsr_le : s_tilde r ≤ s_max := by
      have h1 : s_hi r ≤ s_max := Finset.le_sup' s_hi (Finset.mem_univ r)
      dsimp only [s_tilde]; nlinarith only [hδ0_pos, hs_hi_pos r, h1]
    have hY2 : 64 * s_max * rlog 2 / (α_min ^ 2 * δ0) ≤ rpow y (1 / 4) := hY_large.2
    have hstep1 : α_min ^ 2 * δ0 / (16 * s_max) * ((3 / 4 : ℝ) * y / rlog 2) ≤ ε0 * μ r := by
      have hrew : ε0 * μ r = (α0 ^ 2 * δ0 / (16 * s_tilde r)) * L0 := by dsimp only [ε0, μ]; ring
      rw [hrew]
      have hcoef : α_min ^ 2 * δ0 / (16 * s_max) ≤ α0 ^ 2 * δ0 / (16 * s_tilde r) := by
        have hnum : α_min ^ 2 * δ0 ≤ α0 ^ 2 * δ0 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hαmin_pos.le hα_ge 2) hδ0_pos.le
        have h1 := div_le_div_of_nonneg_right hnum (by linarith only [hsmax_pos] : 0 ≤ 16 * s_max)
        have h2 := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg α0) hδ0_pos.le)
          (by linarith only [hst_pos r] : 0 < 16 * s_tilde r)
          (by linarith only [hsr_le] : 16 * s_tilde r ≤ 16 * s_max)
        exact h1.trans h2
      exact mul_le_mul hcoef hL0_ge (div_nonneg (by linarith only [hy_pos]) rlog_two_pos.le)
        (div_nonneg (mul_nonneg (sq_nonneg α0) hδ0_pos.le) (by linarith only [hst_pos r]))
    have hstep2 : 2 * rpow y (3 / 4) ≤
      α_min ^ 2 * δ0 / (16 * s_max) * ((3 / 4 : ℝ) * y / rlog 2) := by
      have hprod : rpow y (3 / 4) * rpow y (1 / 4) = y := by
        rw [← rpow_add hy_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by ring, rpow_one hy_pos]
      have hden_pos : 0 < α_min ^ 2 * δ0 := mul_pos (sq_pos_of_pos hαmin_pos) hδ0_pos
      have h1 : 64 * s_max * rlog 2 ≤ rpow y (1 / 4) * (α_min ^ 2 * δ0) :=
        (div_le_iff₀ hden_pos).mp hY2
      have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hy_pos (3 / 4))
      have h3 : 64 * s_max * rlog 2 * rpow y (3 / 4) ≤ y * (α_min ^ 2 * δ0) := by
        have hrewL : rpow y (3 / 4) * (64 * s_max * rlog 2) =
          64 * s_max * rlog 2 * rpow y (3 / 4) := by ring
        have hrewR : rpow y (3 / 4) * (rpow y (1 / 4) * (α_min ^ 2 * δ0)) = y * (α_min ^ 2 * δ0) :=
          by
          rw [← mul_assoc, hprod]
        linarith only [h2, hrewL, hrewR]
      have hdiv :=
        div_le_div_of_nonneg_right h3 (mul_pos (by
        linarith only [hsmax_pos] : 0 < 16 * s_max) rlog_two_pos).le
      have hrewA : 64 * s_max * rlog 2 * rpow y (3 / 4) / (16 * s_max * rlog 2) =
        4 * rpow y (3 / 4) := by
        field_simp [hsmax_pos.ne', rlog_two_pos.ne']; ring
      have hrewB : y * (α_min ^ 2 * δ0) / (16 * s_max * rlog 2) =
          α_min ^ 2 * δ0 / (16 * s_max) * (y / rlog 2) := by ring
      have hrewC : α_min ^ 2 * δ0 / (16 * s_max) * ((3 / 4 : ℝ) * y / rlog 2) =
          (3 / 4 : ℝ) * (α_min ^ 2 * δ0 / (16 * s_max) * (y / rlog 2)) := by ring
      linarith only [hdiv, hrewA, hrewB, hrewC, rpow_nonneg hy_pos (3 / 4)]
    exact hstep2.trans hstep1
  let loN : Fin d → ℕ := fun r => Nat.ceil ((1 - ε0) * μ r)
  let hiN : Fin d → ℕ := fun r => Nat.floor ((1 + ε0) * μ r)
  let ℬ : Finset (Fin d → ℕ) := Fintype.piFinset (fun r => Finset.Icc (loN r) (hiN r))
  have hy34_ge1 : 1 ≤ rpow y (3 / 4) := by
    rw [← one_rpow (3 / 4)]
    exact rpow_le_rpow zero_lt_one (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by norm_num)
  refine ⟨ℬ, ?_, ?_⟩
  · -- Cardinality `|ℬ| ≥ y^{(3/4) d}`
    have hcard : (ℬ.card : ℝ) = ∏ r : Fin d, (((Finset.Icc (loN r) (hiN r)).card : ℕ) : ℝ) := by
      dsimp only [ℬ]; rw [Fintype.card_piFinset, Nat.cast_prod]
    rw [hcard]
    have hcoord : ∀ r : Fin d, rpow y (3 / 4) ≤ (((Finset.Icc (loN r) (hiN r)).card : ℕ) : ℝ) := by
      intro r
      have hμ_pos : 0 < μ r := mul_pos (div_pos hα0_pos (by linarith only [hst_pos r])) hL0_pos
      have hlo_lt : (loN r : ℝ) < (1 - ε0) * μ r + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hε0_le14]) hμ_pos.le)
      have hhi_gt : (1 + ε0) * μ r - 1 < (hiN r : ℝ) := by
        linarith only [Nat.lt_floor_add_one ((1 + ε0) * μ r)]
      have hdiff : rpow y (3 / 4) ≤ (hiN r : ℝ) - (loN r : ℝ) + 1 := by
        have hεμ := hεμ_ge r
        linarith only [hlo_lt, hhi_gt, hεμ, hy34_ge1]
      have hle_nat : loN r ≤ hiN r := by
        have : (loN r : ℝ) ≤ (hiN r : ℝ) := by linarith only [hdiff, hy34_ge1]
        exact_mod_cast this
      rw [Nat.card_Icc, Nat.cast_sub (by omega : loN r ≤ hiN r + 1), Nat.cast_add, Nat.cast_one]
      linarith only [hdiff]
    have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (fun _ _ => rpow_nonneg hy_pos (3 / 4)) (fun r _ => hcoord r)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← rpow_natCast (rpow_pos hy_pos (3 / 4)) d, rpow_mul hy_pos] at hprod
    exact hprod
  · -- Block-level properties for every `m ∈ ℬ`
    intro m hm_mem
    have hmr_bounds : ∀ r, (1 - ε0) * μ r ≤ (m r : ℝ) ∧ (m r : ℝ) ≤ (1 + ε0) * μ r := fun r => by
      have hI := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm_mem r)
      have hμ_pos : 0 < μ r := mul_pos (div_pos hα0_pos (by linarith only [hst_pos r])) hL0_pos
      constructor
      · exact (Nat.le_ceil _).trans (by exact_mod_cast hI.1)
      · exact (by exact_mod_cast hI.2 : (m r : ℝ) ≤ (hiN r : ℝ)).trans
          (Nat.floor_le (mul_nonneg (by linarith only [hε0_pos]) hμ_pos.le))
    have hm_ge1 : ∀ r, 1 ≤ m r := fun r => by
      have hεμ := hεμ_ge r
      have h1 : 1 ≤ (m r : ℝ) := by
        have hμ_ge : 2 * rpow y (3 / 4) / ε0 ≤ μ r := (div_le_iff₀' hε0_pos).mpr hεμ
        have h1m : 1 ≤ (1 - ε0) * μ r := by
          have : 4 * (2 * rpow y (3 / 4)) ≤ μ r := by
            have h4 : 4 * ε0 ≤ 1 := by linarith only [hε0_le14]
            have hmul := mul_le_mul_of_nonneg_right h4
              (div_nonneg (by linarith only [hy34_ge1] : (0 : ℝ) ≤ 2 * rpow y (3 / 4)) hε0_pos.le)
            rw [one_mul] at hmul
            have hrew : 4 * ε0 * (2 * rpow y (3 / 4) / ε0) = 4 * (2 * rpow y (3 / 4)) := by
              field_simp [hε0_pos.ne']
            linarith only [hmul, hrew, hμ_ge]
          nlinarith only [this, hε0_le14, hy34_ge1]
        linarith only [h1m, (hmr_bounds r).1]
      exact_mod_cast h1
    -- Per-coordinate `rlog2 (dyadicB (m r))` sandwich: `(1 - 2 ε0) * (α0 / s_tilde r) * L0 ≤
    -- rlog2 b_{m_r} ≤ (1 + 2 ε0) * (α0 / s_tilde r) * L0`
    have hlog2b : ∀ r, (1 - 2 * ε0) * (α0 / s_tilde r) * L0 ≤ rlog2 (dyadicB (m r)) ∧
        rlog2 (dyadicB (m r)) ≤ (1 + 2 * ε0) * (α0 / s_tilde r) * L0 := by
      intro r
      have hb := dyadicB_rpow_bounds (hm_ge1 r)
      have h1 : 2 * (m r : ℝ) - 2 ≤ rlog2 (dyadicB (m r)) := by
        unfold rlog2
        have hlg := rlog_le_rlog (rpow_pos (by norm_num : (0 : ℝ) < 2) _) hb.1
        rw [rlog_rpow (by norm_num : (0 : ℝ) < 2)] at hlg
        exact (le_div_iff₀ rlog_two_pos).mpr hlg
      have h2 : rlog2 (dyadicB (m r)) ≤ 2 * (m r : ℝ) := by
        unfold rlog2
        have hlg := rlog_le_rlog (dyadicB_pos (m r)) hb.2
        rw [rlog_rpow (by norm_num : (0 : ℝ) < 2)] at hlg
        exact (div_le_iff₀ rlog_two_pos).mpr hlg
      have h2μ : 2 * μ r = (α0 / s_tilde r) * L0 := by dsimp only [μ]; ring
      have hεμ := hεμ_ge r
      have h2_le : 2 ≤ 2 * (ε0 * μ r) := by linarith only [hεμ, hy34_ge1]
      constructor
      · have hlo := (hmr_bounds r).1
        have hdist1 : (1 - 2 * ε0) * (α0 / s_tilde r) * L0 = 2 * μ r - 4 * (ε0 * μ r) := by
          rw [mul_assoc, ← h2μ]; ring
        have hdist2 : 2 * ((1 - ε0) * μ r) = 2 * μ r - 2 * (ε0 * μ r) := by ring
        linarith only [h1, hlo, hdist1, hdist2, h2_le]
      · have hhi := (hmr_bounds r).2
        have hnn : 0 ≤ ε0 * μ r := by linarith only [hεμ, hy34_ge1]
        have hdist1 : (1 + 2 * ε0) * (α0 / s_tilde r) * L0 = 2 * μ r + 4 * (ε0 * μ r) := by
          rw [mul_assoc, ← h2μ]; ring
        have hdist2 : 2 * ((1 + ε0) * μ r) = 2 * μ r + 2 * (ε0 * μ r) := by ring
        linarith only [h2, hhi, hdist1, hdist2, hnn]
    let Pm : ℝ := ∏ r : Fin d, Real.sqrt (dyadicB (m r))
    have hPm_pos : 0 < Pm := Finset.prod_pos fun r _ => Real.sqrt_pos.mpr (dyadicB_pos (m r))
    have hsum_coef : (∑ r : Fin d, α0 / s_tilde r) = 4 * (1 - α0) := by
      have h1 : (∑ r : Fin d, α0 / s_tilde r) = α0 * ∑ r : Fin d, (s_tilde r)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, sum_inv_eq_div_harmonicMean hd0 hst_pos]
      change α0 * ((d : ℝ) / sbar0) = 4 * (1 - α0)
      dsimp only [α0]
      field_simp [hsbar0_pos.ne', (by
        linarith only [hsbar0_pos, hd_pos] : 4 * sbar0 + (d : ℝ) ≠ 0)]; ring
    have hlog2Pm : (1 - 2 * ε0) * (2 * (1 - α0)) * L0 ≤ rlog2 Pm ∧
        rlog2 Pm ≤ (1 + 2 * ε0) * (2 * (1 - α0)) * L0 := by
      have hPm_eq : rlog2 Pm = (1 / 2 : ℝ) * ∑ r : Fin d, rlog2 (dyadicB (m r)) := by
        unfold rlog2; dsimp only [Pm]
        rw [rlog_prod_pos _ _ (fun r _ => Real.sqrt_pos.mpr (dyadicB_pos (m r)))]
        have hcongr : ∑ r : Fin d, rlog (Real.sqrt (dyadicB (m r))) =
            (1 / 2 : ℝ) * ∑ r : Fin d, rlog (dyadicB (m r)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ =>
            by rw [rlog_sqrt (dyadicB_pos (m r))]; ring
        rw [hcongr]
        have hsum_div : (∑ r : Fin d, rlog (dyadicB (m r)) / rlog 2) =
            (∑ r : Fin d, rlog (dyadicB (m r))) / rlog 2 := by
          simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
        rw [hsum_div]; ring
      rw [hPm_eq]
      have hsum_lo : (1 - 2 * ε0) * (4 * (1 - α0)) * L0 ≤ ∑ r : Fin d, rlog2 (dyadicB (m r)) := by
        calc (1 - 2 * ε0) * (4 * (1 - α0)) * L0
            = ∑ r : Fin d, (1 - 2 * ε0) * (α0 / s_tilde r) * L0 := by
                rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_coef]
          _ ≤ ∑ r : Fin d, rlog2 (dyadicB (m r)) := Finset.sum_le_sum fun r _ => (hlog2b r).1
      have hsum_hi : ∑ r : Fin d, rlog2 (dyadicB (m r)) ≤ (1 + 2 * ε0) * (4 * (1 - α0)) * L0 := by
        calc ∑ r : Fin d, rlog2 (dyadicB (m r))
            ≤ ∑ r : Fin d, (1 + 2 * ε0) * (α0 / s_tilde r) * L0 :=
              Finset.sum_le_sum fun r _ => (hlog2b r).2
          _ = (1 + 2 * ε0) * (4 * (1 - α0)) * L0 := by
                rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_coef]
      constructor <;> linarith only [hsum_lo, hsum_hi]
    -- Check `B * √Pm < n L²` and `rlog2 Λm ∈ [α0 (1 - δ0/4) L0, α0 (1 + δ0/4) L0]`
    have h2ε0_eq : 2 * ε0 = α0 * δ0 / 4 := by dsimp only [ε0]; ring
    have h2ε0_le : 2 * ε0 ≤ δ0 / 4 := by
      have : α0 * δ0 ≤ 1 * δ0 := mul_le_mul_of_nonneg_right hα0_lt1.le hδ0_pos.le
      linarith only [h2ε0_eq, this]
    have hhalf_lt : (1 / 2 : ℝ) * rlog2 Pm < L0 := by
      have h1 : (1 + 2 * ε0) * (1 - α0) < 1 := by
        have hstep : 2 * ε0 * (1 - α0) < α0 := by
          have : 2 * ε0 * (1 - α0) ≤ (α0 * δ0 / 4) * 1 :=
            mul_le_mul h2ε0_eq.le (by linarith only [hα0_pos]) (by linarith only [hα0_lt1])
              (div_nonneg (mul_nonneg hα0_pos.le hδ0_pos.le) (by norm_num))
          nlinarith only [this, hα0_pos, hδ0_le14]
        linarith only [hstep]
      have h2 := mul_lt_mul_of_pos_right h1 hL0_pos
      linarith only [hlog2Pm.2, h2]
    have hPm_lt : B * Real.sqrt Pm < n * L ^ 2 := by
      have h1 : rlog (Real.sqrt Pm) < rlog (n * L ^ 2 / B) := by
        rw [rlog_sqrt hPm_pos]
        unfold L0 rlog2 at hhalf_lt
        have hmul := mul_lt_mul_of_pos_right hhalf_lt rlog_two_pos
        have hrew1 : (1 / 2 : ℝ) * (rlog Pm / rlog 2) * rlog 2 = rlog Pm / 2 := by
          field_simp [rlog_two_pos.ne']
        have hrew2 : rlog (n * L ^ 2 / B) / rlog 2 * rlog 2 = rlog (n * L ^ 2 / B) := by
          field_simp [rlog_two_pos.ne']
        linarith only [hmul, hrew1, hrew2]
      have hexp := rexp_lt_rexp.mpr h1
      rw [rexp_rlog (Real.sqrt_pos.mpr hPm_pos), rexp_rlog (div_pos hnL_pos hB_pos)] at hexp
      have hmul := mul_lt_mul_of_pos_left hexp hB_pos
      rwa [mul_div_cancel₀ _ hB_pos.ne'] at hmul
    refine ⟨hm_ge1, hPm_lt, ?_⟩
    let Λm : ℝ := n * L ^ 2 / (B * Real.sqrt Pm)
    let sm : Fin d → ℝ := fun r => rlog Λm / rlog (dyadicB (m r))
    have hΛ_eq : rlog2 Λm = L0 - (1 / 2 : ℝ) * rlog2 Pm := by
      unfold L0 rlog2; dsimp only [Λm]
      rw [show n * L ^ 2 / (B * Real.sqrt Pm) = (n * L ^ 2 / B) / Real.sqrt Pm by ring,
        rlog_div (div_pos hnL_pos hB_pos) (Real.sqrt_pos.mpr hPm_pos), rlog_sqrt hPm_pos]; ring
    have hlog2Λ : α0 * (1 - δ0 / 4) * L0 ≤ rlog2 Λm ∧ rlog2 Λm ≤ α0 * (1 + δ0 / 4) * L0 := by
      have hprod_le : 2 * ε0 * (1 - α0) ≤ α0 * δ0 / 4 := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hα0_pos] : 1 - α0 ≤ 1)
          (by linarith only [hε0_pos] : 0 ≤ 2 * ε0)
        linarith only [this, h2ε0_eq]
      have hmul_L := mul_le_mul_of_nonneg_right hprod_le hL0_pos.le
      constructor <;> linarith only [hΛ_eq, hlog2Pm.1, hlog2Pm.2, hmul_L]
    have hsm_sandwich : ∀ r, (1 - 2 * δ0) * s_hi r ≤ sm r ∧ sm r ≤ s_hi r := by
      intro r
      have hsm_eq : sm r = rlog2 Λm / rlog2 (dyadicB (m r)) := by
        dsimp only [sm]; unfold rlog2; field_simp [rlog_two_pos.ne']
      rw [hsm_eq]
      have hlogb_pos : 0 < rlog2 (dyadicB (m r)) :=
        div_pos (rlog_pos (by linarith only [dyadicB_ge_two (hm_ge1 r)])) rlog_two_pos
      have hlo_b : (1 - δ0 / 4) * (α0 / s_tilde r) * L0 ≤ rlog2 (dyadicB (m r)) := by
        have h1 : (1 - δ0 / 4) ≤ (1 - 2 * ε0) := by linarith only [h2ε0_le]
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (div_pos hα0_pos (hst_pos r)) hL0_pos).le
        linarith only [h2, (hlog2b r).1]
      have hhi_b : rlog2 (dyadicB (m r)) ≤ (1 + δ0 / 4) * (α0 / s_tilde r) * L0 := by
        have h1 : (1 + 2 * ε0) ≤ (1 + δ0 / 4) := by linarith only [h2ε0_le]
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (div_pos hα0_pos (hst_pos r)) hL0_pos).le
        linarith only [h2, (hlog2b r).2]
      constructor
      · rw [le_div_iff₀ hlogb_pos]
        have halg : (1 - 2 * δ0) * (1 + δ0 / 4) ≤ (1 - δ0) * (1 - δ0 / 4) := by
          nlinarith only [hδ0_pos, hδ0_le14]
        have h1 : (1 - 2 * δ0) * s_hi r * ((1 + δ0 / 4) * (α0 / s_tilde r) * L0) =
            ((1 - 2 * δ0) * (1 + δ0 / 4) / (1 - δ0)) * (α0 * L0) := by
          dsimp only [s_tilde];
            field_simp [(hs_hi_pos r).ne', (by linarith only [hδ0_le14] : 1 - δ0 ≠ 0)]
        have h2 : (1 - 2 * δ0) * (1 + δ0 / 4) / (1 - δ0) ≤ 1 - δ0 / 4 := by
          rw [div_le_iff₀ (by linarith only [hδ0_le14])]; linarith only [halg]
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hα0_pos hL0_pos).le
        have h4 :=
          mul_le_mul_of_nonneg_left hhi_b (mul_nonneg (by
          linarith only [hδ0_le14] : (0 : ℝ) ≤ 1 - 2 * δ0) (hs_hi_pos r).le)
        linarith only [h1, h3, h4, hlog2Λ.1]
      · rw [div_le_iff₀ hlogb_pos]
        have halg : (1 - δ0) * (1 + δ0 / 4) ≤ 1 - δ0 / 4 := by nlinarith only [hδ0_pos, hδ0_le14]
        have h1 : s_hi r * ((1 - δ0 / 4) * (α0 / s_tilde r) * L0) =
            ((1 - δ0 / 4) / (1 - δ0)) * (α0 * L0) := by
          dsimp only [s_tilde];
            field_simp [(hs_hi_pos r).ne', (by linarith only [hδ0_le14] : 1 - δ0 ≠ 0)]
        have h2 : 1 + δ0 / 4 ≤ (1 - δ0 / 4) / (1 - δ0) := by
          rw [le_div_iff₀ (by linarith only [hδ0_le14])]; linarith only [halg]
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hα0_pos hL0_pos).le
        have h4 := mul_le_mul_of_nonneg_left hlo_b (hs_hi_pos r).le
        linarith only [h1, h3, h4, hlog2Λ.2]
    have hsm_in : ∀ r, s_lo r ≤ sm r ∧ sm r ≤ s_hi r := fun r => by
      refine ⟨?_, (hsm_sandwich r).2⟩
      have hgap_r : δ_gap ≤ 1 - s_lo r / s_hi r :=
        Finset.inf'_le (f := fun r => 1 - s_lo r / s_hi r) (Finset.mem_univ r)
      have h1 : s_lo r / s_hi r ≤ 1 - 2 * δ0 := by linarith only [hgap_r, hδ0_le_gap, hδ0_pos]
      have h2 : s_lo r ≤ (1 - 2 * δ0) * s_hi r := (div_le_iff₀ (hs_hi_pos r)).mp h1
      exact h2.trans (hsm_sandwich r).1
    have hsbar_lo_le : harmonicMean s_lo ≤ harmonicMean sm :=
      harmonicMean_mono hd0 hs_lo (fun r => (hsm_in r).1)
    have hsbar_ge_hi : (1 - 2 * δ0) * harmonicMean s_hi ≤ harmonicMean sm := by
      rw [← harmonicMean_const_mul hd0 (by linarith only [hδ0_le14]) hs_hi_pos]
      exact harmonicMean_mono hd0 (fun r => mul_pos (by
        linarith only [hδ0_le14]) (hs_hi_pos r)) (fun r => (hsm_sandwich r).1)
    refine ⟨hsm_in, hsbar_lo_le, ?_⟩
    -- Exact compact-box exponent transfer `C' ≤ τ^{sbar / (4 sbar + d)}`!
    let sbar := harmonicMean sm
    have hsbar_pos : 0 < sbar := lt_of_lt_of_le hsbar_lo_pos hsbar_lo_le
    have hden_pos : 0 < 4 * sbar + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
    have hden_hi_pos : 0 < 4 * harmonicMean s_hi + (d : ℝ) := by
      linarith only [hsbar_hi_pos, hd_pos]
    dsimp only [τ]
    rw [mul_rpow (rexp_pos 1) (rpow_pos hC'_pos _), rpow_mul hC'_pos,
      rpow_of_pos (rexp_pos 1), rlog_rexp, mul_one]
    let e_diff : ℝ :=
      1 - (4 * harmonicMean s_hi + (d : ℝ)) / harmonicMean s_hi * (sbar / (4 * sbar + (d : ℝ)))
    have hsplit : C' = rpow C' e_diff *
        rpow C' ((4 * harmonicMean s_hi + (d : ℝ)) / harmonicMean s_hi *
          (sbar / (4 * sbar + (d : ℝ)))) := by
      rw [← rpow_add hC'_pos]; dsimp only [e_diff]; rw [sub_add_cancel, rpow_one hC'_pos]
    have hed_le : e_diff ≤ 2 * (d : ℝ) * δ0 / (4 * sbar + (d : ℝ)) := by
      have heq : e_diff =
        (d : ℝ) * (harmonicMean s_hi - sbar) / (harmonicMean s_hi * (4 * sbar + (d : ℝ))) := by
        dsimp only [e_diff]; field_simp [hsbar_hi_pos.ne', hden_pos.ne']; ring
      rw [heq]
      have hdiff_le : harmonicMean s_hi - sbar ≤ 2 * δ0 * harmonicMean s_hi := by
        linarith only [hsbar_ge_hi]
      have hnum : (d : ℝ) * (harmonicMean s_hi - sbar) ≤ 2 * (d : ℝ) * δ0 * harmonicMean s_hi := by
        have := mul_le_mul_of_nonneg_left hdiff_le hd_pos.le; linarith only [this]
      have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hsbar_hi_pos hden_pos).le
      have hrew : 2 * (d : ℝ) * δ0 *
        harmonicMean s_hi / (harmonicMean s_hi * (4 * sbar + (d : ℝ))) =
          2 * (d : ℝ) * δ0 / (4 * sbar + (d : ℝ)) := by field_simp [hsbar_hi_pos.ne', hden_pos.ne']
      linarith only [hdiv, hrew]
    have hlC'_le : rlog C' ≤ (1 / 4 : ℝ) * (rlog (d : ℝ) + rlog (rlog y)) := by
      have h1 := rlog_le_rlog hC'_pos hC'_lt.le
      rw [rlog_rpow (mul_pos hd_pos hlogy_pos), rlog_mul hd_pos hlogy_pos] at h1
      have hexp_le : harmonicMean s_hi / (4 * harmonicMean s_hi + (d : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hden_hi_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hd_pos]
      have hnn : 0 ≤ rlog (d : ℝ) + rlog (rlog y) :=
        add_nonneg (rlog_nonneg hd1) (rlog_nonneg (by linarith only [hlogy_ge2]))
      exact h1.trans (mul_le_mul_of_nonneg_right hexp_le hnn)
    have hprod_le_sbar : 2 * (d : ℝ) * δ0 * rlog C' ≤ sbar := by
      have hY1 : 16 * (d : ℝ) * (rlog (d : ℝ) + rlog (rlog y)) / harmonicMean s_lo ≤ rlog y :=
        hY_large.1
      have h1 : 2 * (d : ℝ) * (1 / rlog y) * ((1 / 4 : ℝ) * (rlog (d : ℝ) + rlog (rlog y))) ≤
        harmonicMean s_lo := by
        have hmul := (div_le_iff₀ hsbar_lo_pos).mp hY1
        have hdiv : 16 * (d : ℝ) * (rlog (d : ℝ) + rlog (rlog y)) / rlog y ≤ harmonicMean s_lo :=
          (div_le_iff₀ hlogy_pos).mpr (by linarith only [hmul])
        have hrew : 2 * (d : ℝ) * (1 / rlog y) * ((1 / 4 : ℝ) * (rlog (d : ℝ) + rlog (rlog y))) =
            (1 / 32 : ℝ) * (16 * (d : ℝ) * (rlog (d : ℝ) + rlog (rlog y)) / rlog y) := by ring
        linarith only [hdiv, hrew, hsbar_lo_pos]
      have hstep :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδ0_le_inv (by
        linarith only [hd_pos] : (0 : ℝ) ≤ 2 * (d : ℝ))) hlC'_le
        (rlog_nonneg hC'1) (mul_nonneg (by
          linarith only [hd_pos] : (0 : ℝ) ≤ 2 * (d : ℝ)) (div_nonneg zero_le_one hlogy_pos.le))
      exact hstep.trans (h1.trans hsbar_lo_le)
    have hCe_le : rpow C' e_diff ≤ rexp (sbar / (4 * sbar + (d : ℝ))) := by
      rw [rpow_of_pos hC'_pos]
      refine rexp_mono ?_
      have h1 := mul_le_mul_of_nonneg_right hed_le (rlog_nonneg hC'1)
      have hrew : 2 * (d : ℝ) * δ0 / (4 * sbar + (d : ℝ)) * rlog C' =
          (2 * (d : ℝ) * δ0 * rlog C') / (4 * sbar + (d : ℝ)) := by ring
      have h2 := div_le_div_of_nonneg_right hprod_le_sbar hden_pos.le
      linarith only [h1, hrew, h2]
    conv_lhs => rw [hsplit]
    exact mul_le_mul_of_nonneg_right hCe_le
      (rpow_nonneg hC'_pos ((4 * harmonicMean s_hi + (d : ℝ)) / harmonicMean s_hi *
        (sbar / (4 * sbar + (d : ℝ)))))


end AnisotropicAndGrowingD
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
