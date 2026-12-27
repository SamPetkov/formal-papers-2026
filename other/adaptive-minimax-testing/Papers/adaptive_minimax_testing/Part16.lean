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

public import Papers.adaptive_minimax_testing.Part15

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 16)

Part 16 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section AnisotropicAndGrowingD

/-- Core algebraic block witness for Lemma L8.4(1–3): given positive multi-index `m` (`∀ r, 1 ≤ m
r`),
constructs `s(m)` with exact identity `Λ_m^{d / (2 s̄(m))} = P_m`, verifies `s(m) ∈ activeSet`,
and derives the exact Kraft exponent upper bound. -/
lemma aniso_packing_block_witness {d : ℕ} (hd : 1 ≤ d) {n L Btail U_d B τ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hBtail : 1 ≤ Btail) (hUd : 1 < U_d)
    (hB : 1 ≤ B) (hτ : 1 ≤ τ)
    {m : Fin d → ℕ} (hm : ∀ r, 1 ≤ m r)
    (hPm_lt : B * Real.sqrt (∏ r : Fin d, Real.sqrt (dyadicB (m r))) < n * L ^ 2) :
    let Pm : ℝ := ∏ r : Fin d, Real.sqrt (dyadicB (m r))
    let Λm : ℝ := n * L ^ 2 / (B * Real.sqrt Pm)
    let sm : Fin d → ℝ := fun r => rlog Λm / rlog (dyadicB (m r))
    let sbar : ℝ := harmonicMean sm
    let rate : ℝ :=
      rpow L (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) * rpow n (-(4 * sbar / (4 * sbar + (d : ℝ))))
    (1 < Pm ∧ Pm ≤ (2 : ℝ) ^ (anisoS m)) ∧
    (1 < Λm ∧ ∀ r, 0 < sm r) ∧
    ((d : ℝ) / (2 * sbar) = rlog Pm / rlog Λm) ∧
    (∀ k ∈ anisoR m, anisoMaxWeight sm k ≤ Λm) ∧
    (rate = L ^ 2 / Λm * rpow B (-(4 * sbar / (4 * sbar + (d : ℝ))))) ∧
    (rate = rpow B ((d : ℝ) / (4 * sbar + (d : ℝ))) * Real.sqrt Pm / n) ∧
    (∀ (w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ) (ρ : (Fin d → ℝ) → ℝ),
      (∀ k, w sm k ≤ Btail * anisoMaxWeight sm k) →
      0 < ρ sm →
      (ρ sm) ^ 2 ≤ rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) * U_d * rate →
      (Btail * U_d) * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ))) ≤ 1 →
      (∀ k ∈ anisoR m, w sm k * (ρ sm) ^ 2 ≤ L ^ 2) ∧
      blockExponent n (anisoR m).card (ρ sm) ≤
        (U_d ^ 2 / 2) * rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
          rpow τ (4 * sbar / (4 * sbar + (d : ℝ)))) := by
  intro Pm Λm sm sbar rate
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hτpos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hBtail_pos : 0 < Btail := lt_of_lt_of_le zero_lt_one hBtail
  have hUd_pos : 0 < U_d := lt_trans zero_lt_one hUd
  have hb_ge2 : ∀ r, 2 ≤ dyadicB (m r) := fun r => dyadicB_ge_two (hm r)
  have hrt_b_gt1 : ∀ r, 1 < Real.sqrt (dyadicB (m r)) := fun r => by
    rw [Real.lt_sqrt zero_le_one]; linarith only [hb_ge2 r]
  have hrt_b_le : ∀ r, Real.sqrt (dyadicB (m r)) ≤ (2 : ℝ) ^ (m r) := fun r => by
    have hb := (dyadicB_bounds (hm r)).2
    have hsq : (2 : ℝ) ^ (2 * m r) = ((2 : ℝ) ^ (m r)) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hsq] at hb
    exact (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (by positivity))
  have hPm_gt1 : 1 < Pm := by
    dsimp only [Pm]
    have h1 : (1 : ℝ) < ∏ r : Fin d, Real.sqrt (dyadicB (m r)) := by
      have hr0 : Fin d := ⟨0, hd0⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ hr0)]
      have hrest : 1 ≤ ∏ r ∈ Finset.univ.erase hr0, Real.sqrt (dyadicB (m r)) := by
        have h1 : (1 : ℝ) = ∏ _r ∈ Finset.univ.erase hr0, (1 : ℝ) := by simp
        rw [h1]
        exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun r _ => (hrt_b_gt1 r).le)
      nlinarith only [hrt_b_gt1 hr0, hrest]
    exact h1
  have hPm_pos : 0 < Pm := lt_trans zero_lt_one hPm_gt1
  have hPm_le : Pm ≤ (2 : ℝ) ^ (anisoS m) := by
    dsimp only [Pm, anisoS]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun r _ => Real.sqrt_nonneg _) (fun r _ => hrt_b_le r)
  have hΛ_gt1 : 1 < Λm := by
    dsimp only [Λm]
    rw [one_lt_div (mul_pos hBpos (Real.sqrt_pos.mpr hPm_pos))]
    exact hPm_lt
  have hΛ_pos : 0 < Λm := lt_trans zero_lt_one hΛ_gt1
  have hlogΛ_pos : 0 < rlog Λm := rlog_pos hΛ_gt1
  have hlogb_pos : ∀ r, 0 < rlog (dyadicB (m r)) := fun r => rlog_pos (by linarith only [hb_ge2 r])
  have hsm_pos : ∀ r, 0 < sm r := fun r => div_pos hlogΛ_pos (hlogb_pos r)
  have hsbar_pos : 0 < sbar := harmonicMean_pos hd0 hsm_pos
  have hden_pos : 0 < 4 * sbar + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
  have hharm_id : (d : ℝ) / (2 * sbar) = rlog Pm / rlog Λm := by
    have hsum := sum_inv_eq_div_harmonicMean hd0 hsm_pos
    have hPm_log : rlog Pm = ∑ r : Fin d, rlog (dyadicB (m r)) / 2 := by
      dsimp only [Pm]
      rw [rlog_prod_pos _ _ (fun r _ => Real.sqrt_pos.mpr (dyadicB_pos (m r)))]
      refine Finset.sum_congr rfl fun r _ => rlog_sqrt (dyadicB_pos (m r))
    have hinv_sum : ∑ r : Fin d, (sm r)⁻¹ = 2 * rlog Pm / rlog Λm := by
      rw [hPm_log, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by
        dsimp only [sm]; field_simp [hlogΛ_pos.ne', (hlogb_pos r).ne']
    rw [hinv_sum] at hsum
    have h1 : (d : ℝ) / sbar = 2 * rlog Pm / rlog Λm := hsum.symm
    have h2 : (d : ℝ) / (2 * sbar) = ((d : ℝ) / sbar) / 2 := by ring
    rw [h2, h1]; ring
  have hΛ_Pm : rpow Λm ((d : ℝ) / (2 * sbar)) = Pm := by
    rw [hharm_id, rpow_of_pos hΛ_pos, div_mul_cancel₀ _ hlogΛ_pos.ne', rexp_rlog hPm_pos]
  have hΛ_pow : rpow Λm ((4 * sbar + (d : ℝ)) / (4 * sbar)) = n * L ^ 2 / B := by
    have hsplit : (4 * sbar + (d : ℝ)) / (4 * sbar) = 1 + (d : ℝ) / (2 * sbar) * (1 / 2) := by
      field_simp [hsbar_pos.ne']; ring
    rw [hsplit, rpow_add hΛ_pos, rpow_one hΛ_pos, ← rpow_mul hΛ_pos, hΛ_Pm,
      rpow_half_eq_sqrt hPm_pos]
    dsimp only [Λm]; field_simp [hBpos.ne', (Real.sqrt_pos.mpr hPm_pos).ne']
  have hΛ_eq : Λm = rpow (n * L ^ 2 / B) (4 * sbar / (4 * sbar + (d : ℝ))) := by
    rw [← hΛ_pow, rpow_mul hΛ_pos,
      show (4 * sbar + (d : ℝ)) / (4 * sbar) * (4 * sbar / (4 * sbar + (d : ℝ))) = 1 by
        field_simp [hsbar_pos.ne', hden_pos.ne'],
      rpow_one hΛ_pos]
  have hmax_le : ∀ k ∈ anisoR m, anisoMaxWeight sm k ≤ Λm := by
    intro k hk
    rw [anisoMaxWeight_le_iff hd0]
    intro r
    have hkr : k r ∈ dyadicJ (m r) := Fintype.mem_piFinset.mp hk r
    have hbase := dyadicJ_weight_le_dyadicB (m r) hkr
    have hpow := rpow_le_rpow (by
      linarith only [sq_nonneg ((k r).natAbs : ℝ)] : (0 : ℝ) < 1 + ((k r).natAbs : ℝ) ^ 2)
      hbase (hsm_pos r).le
    have hcap : rpow (dyadicB (m r)) (sm r) = Λm := by
      rw [rpow_of_pos (dyadicB_pos (m r))]; dsimp only [sm]
      rw [div_mul_cancel₀ _ (hlogb_pos r).ne', rexp_rlog hΛ_pos]
    exact hpow.trans_eq hcap
  have hrate_eq0 : rate = L ^ 2 * rpow (n * L ^ 2) (-(4 * sbar / (4 * sbar + (d : ℝ)))) := by
    dsimp only [rate]
    rw [mul_rpow hn (sq_pos_of_pos hL), ← rpow_two hL, rpow_mul hL, mul_left_comm, ← rpow_add hL,
      mul_comm]
    congr 2; field_simp [hden_pos.ne']; ring
  have hnL_pos : 0 < n * L ^ 2 := mul_pos hn (sq_pos_of_pos hL)
  have hrate1 : rate = L ^ 2 / Λm * rpow B (-(4 * sbar / (4 * sbar + (d : ℝ)))) := by
    rw [hrate_eq0, hΛ_eq, div_rpow hnL_pos hBpos, rpow_neg hnL_pos, rpow_neg hBpos]
    field_simp [(rpow_pos hnL_pos _).ne', (rpow_pos hBpos _).ne']
  have hrate2 : rate = rpow B ((d : ℝ) / (4 * sbar + (d : ℝ))) * Real.sqrt Pm / n := by
    rw [hrate1]; dsimp only [Λm]
    have hrew1 : L ^ 2 / (n * L ^ 2 / (B * Real.sqrt Pm)) = B * Real.sqrt Pm / n := by
      field_simp [hn.ne', (sq_pos_of_pos hL).ne', hBpos.ne', (Real.sqrt_pos.mpr hPm_pos).ne']
    rw [hrew1]
    have hBcomb : B * rpow B (-(4 * sbar / (4 * sbar + (d : ℝ)))) =
      rpow B ((d : ℝ) / (4 * sbar + (d : ℝ))) := by
      conv_lhs => arg 1; rw [← rpow_one hBpos]
      rw [← rpow_add hBpos]; congr 1; field_simp [hden_pos.ne']; ring
    rw [show B * Real.sqrt Pm / n * rpow B (-(4 * sbar / (4 * sbar + (d : ℝ)))) =
        (B * rpow B (-(4 * sbar / (4 * sbar + (d : ℝ))))) * Real.sqrt Pm / n by ring, hBcomb]
  refine ⟨⟨hPm_gt1, hPm_le⟩, ⟨hΛ_gt1, hsm_pos⟩, hharm_id, hmax_le, hrate1, hrate2, ?_⟩
  intro w ρ hw_le hρ_pos hρ_ub hcond
  constructor
  · intro k hk
    have hwk : w sm k ≤ Btail * Λm :=
      (hw_le k).trans (mul_le_mul_of_nonneg_left (hmax_le k hk) hBtail_pos.le)
    have hτ_rew : rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) *
      rpow B (-(4 * sbar / (4 * sbar + (d : ℝ)))) =
        rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ))) := by
      rw [rpow_neg hBpos, div_rpow (Real.sqrt_pos.mpr hτpos) hBpos, ← rpow_half_eq_sqrt hτpos,
        rpow_mul hτpos,
        show (1 / 2 : ℝ) * (4 * sbar / (4 * sbar + (d : ℝ))) =
          2 * sbar / (4 * sbar + (d : ℝ)) by ring]
      ring
    have hρ_bd : (ρ sm) ^ 2 ≤
      U_d * (L ^ 2 / Λm) * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ))) := by
      rw [hrate1] at hρ_ub
      have hrew : rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) * U_d *
          (L ^ 2 / Λm * rpow B (-(4 * sbar / (4 * sbar + (d : ℝ))))) =
          U_d * (L ^ 2 / Λm) * (rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) *
            rpow B (-(4 * sbar / (4 * sbar + (d : ℝ))))) := by ring
      rw [hτ_rew] at hrew
      linarith only [hρ_ub, hrew]
    have hprod : w sm k * (ρ sm) ^ 2 ≤
        (Btail * U_d * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ)))) * L ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hwk (sq_nonneg (ρ sm))
      have h2 := mul_le_mul_of_nonneg_left hρ_bd (mul_pos hBtail_pos hΛ_pos).le
      have hcancel : Btail * Λm *
        (U_d * (L ^ 2 / Λm) * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ)))) =
          (Btail * U_d * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ)))) * L ^ 2 := by
        field_simp [hΛ_pos.ne']
      linarith only [h1, h2, hcancel]
    have hL2 := mul_le_mul_of_nonneg_right hcond (sq_nonneg L)
    linarith only [hprod, hL2]
  · unfold blockExponent
    refine (min_le_left _ _).trans ?_
    rw [card_anisoR m]
    have h2S_cast : (((2 ^ anisoS m : ℕ) : ℝ)) = (2 : ℝ) ^ (anisoS m) := by push_cast; rfl
    rw [h2S_cast]
    have hρ4 : (ρ sm) ^ 4 ≤ U_d ^ 2 * rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
        rpow τ (4 * sbar / (4 * sbar + (d : ℝ))) * (Pm / n ^ 2) := by
      rw [hrate2] at hρ_ub
      have hsq := pow_le_pow_left₀ (sq_nonneg (ρ sm)) hρ_ub 2
      have hlhs : ((ρ sm) ^ 2) ^ 2 = (ρ sm) ^ 4 := by ring
      have hrhs : (rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) * U_d *
          (rpow B ((d : ℝ) / (4 * sbar + (d : ℝ))) * Real.sqrt Pm / n)) ^ 2 =
          U_d ^ 2 * rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
            rpow τ (4 * sbar / (4 * sbar + (d : ℝ))) * (Pm / n ^ 2) := by
        rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hPm_pos.le,
          ← rpow_two (rpow_pos hτpos _), rpow_mul hτpos,
          ← rpow_two (rpow_pos hBpos _), rpow_mul hBpos,
          show 2 * sbar / (4 * sbar + (d : ℝ)) * 2 = 4 * sbar / (4 * sbar + (d : ℝ)) by ring,
          show (d : ℝ) / (4 * sbar + (d : ℝ)) * 2 = 2 * (d : ℝ) / (4 * sbar + (d : ℝ)) by ring]
        ring
      linarith only [hsq, hlhs, hrhs]
    have hmul := mul_le_mul_of_nonneg_left hρ4 (sq_nonneg n)
    have hdiv := div_le_div_of_nonneg_right hmul (by
      positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (anisoS m))
    have hPm_ratio : Pm / (2 : ℝ) ^ (anisoS m) ≤ 1 :=
      (div_le_one (pow_pos (by norm_num : (0 : ℝ) < 2) (anisoS m))).mpr hPm_le
    have hrew : n ^ 2 * (U_d ^ 2 * rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
        rpow τ (4 * sbar / (4 * sbar + (d : ℝ))) * (Pm / n ^ 2)) / (2 * (2 : ℝ) ^ (anisoS m)) =
        ((U_d ^ 2 / 2) * rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
          rpow τ (4 * sbar / (4 * sbar + (d : ℝ)))) * (Pm / (2 : ℝ) ^ (anisoS m)) := by
      field_simp [hn.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) (anisoS m)).ne']
    have hcoef_nn : 0 ≤ (U_d ^ 2 / 2) * rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
        rpow τ (4 * sbar / (4 * sbar + (d : ℝ))) :=
      mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg U_d) (by
        norm_num)) (rpow_nonneg hBpos _)) (rpow_nonneg hτpos _)
    have hstep := mul_le_mul_of_nonneg_left hPm_ratio hcoef_nn
    linarith only [hdiv, hrew, hstep]

/-- Unified **Lemma L8.4(1) (Threshold-scaled lower bound on `(0, ∞)^d`)**. -/
lemma aniso_packing_threshold_lower_general {d : ℕ} (hd : 1 ≤ d) {α β Btail : ℝ}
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
    let U_d : ℝ := cUp α β * (1 + rpow 3 ((d : ℝ) / 2))
    let U_tilde : ℝ := Btail * U_d
    ∃ N0 : ℝ, rexp 2 ≤ N0 ∧
      ∀ (n L τ : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 → 1 ≤ τ →
        Achievable n L α β w {s : Fin d → ℝ | ∀ r, 0 < s r}
          (fun s =>
            rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            minimaxRadius n L α β (w s)) →
        (2 / (U_d ^ 2 * U_tilde)) *
          rlog (1 +
            (((Nat.floor ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))).choose d : ℕ) : ℝ) / leCamC0 α β) ≤ τ ∧
        (1 / (2 * U_d ^ 2 * U_tilde)) * ((d : ℝ) * rlog (rlog (n * L ^ 2))) ≤ τ := by
  intro U_d U_tilde
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  have hcUp1 : 1 < cUp α β := one_lt_cUp hα0 hα1 hβ0 hβ1
  have hUd_gt2 : 2 < U_d := by
    dsimp only [U_d]
    have h3 : 1 ≤ rpow 3 ((d : ℝ) / 2) := by
      rw [← one_rpow ((d : ℝ) / 2)]; exact rpow_le_rpow zero_lt_one (by norm_num) (by
        linarith only [hd_pos])
    nlinarith only [hcUp1, h3]
  have hUd_gt1 : 1 < U_d := by linarith only [hUd_gt2]
  have hUd_pos : 0 < U_d := lt_trans zero_lt_one hUd_gt1
  have hUt_gt2 : 2 < U_tilde := by dsimp only [U_tilde]; nlinarith only [hBtail, hUd_gt2]
  have hUt_pos : 0 < U_tilde := by linarith only [hUt_gt2]
  -- Choose `Y0` large enough so `y = rlog (n L²)` makes all elementary bounds hold cleanly
  let A_B : ℝ := rpow U_tilde (3 / 2) * Real.sqrt (d : ℝ)
  have hAB_pos : 0 < A_B := mul_pos (rpow_pos hUt_pos _) (Real.sqrt_pos.mpr hd_pos)
  let Y0 : ℝ := max (rexp 2) (max ((4 * (d : ℝ) + 4) * (2 * rlog 2))
    (max (rpow (max 1 (4 * (d : ℝ))) 4) (max (rpow (max 1 (leCamC0 α β)) 4)
      (max (8 * rlog (max 1 A_B) + 64) (rpow (max 1 (16 * (1 / rlog 2) + 16 / leCamC0 α β)) 4)))))
  refine ⟨rexp Y0, by
    have hY2 : 2 ≤ Y0 := (by
      linarith only [five_lt_rexp_two] : (2 : ℝ) ≤ rexp 2).trans (le_max_left _ _)
    exact rexp_mono hY2, ?_⟩
  intro n L τ hn hL hnL_ge hτ1 hach
  let y : ℝ := rlog (n * L ^ 2)
  have hy_ge_Y0 : Y0 ≤ y := by
    have h1 := rlog_le_rlog (rexp_pos Y0) hnL_ge
    rwa [rlog_rexp] at h1
  have hy_ge_e2 : rexp 2 ≤ y := (le_max_left _ _).trans hy_ge_Y0
  have hy_pos : 0 < y := lt_of_lt_of_le (rexp_pos 2) hy_ge_e2
  have hnL_ge1 : 1 ≤ n * L ^ 2 := by
    have h1 : 1 ≤ rexp Y0 := one_le_rexp (lt_of_lt_of_le (rexp_pos 2) (le_max_left _ _)).le
    exact h1.trans hnL_ge
  have hnL_pos : 0 < n * L ^ 2 := lt_of_lt_of_le zero_lt_one hnL_ge1
  have hlogy_ge2 : 2 ≤ rlog y := by
    have h1 := rlog_le_rlog (rexp_pos 2) hy_ge_e2
    rwa [rlog_rexp] at h1
  have hlogy_pos : 0 < rlog y := by linarith only [hlogy_ge2]
  -- Lower bound on `M_half := ⌊(1/2) log₂(n L²)⌋`
  let M_half : ℕ := Nat.floor ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))
  have hMhalf_ge_2d : 2 * d ≤ M_half := by
    have hY_d : (4 * (d : ℝ) + 4) * (2 * rlog 2) ≤ y :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge_Y0
    have h1 : 2 * (d : ℝ) + 2 ≤ (1 / 2 : ℝ) * rlog2 (n * L ^ 2) := by
      unfold rlog2; dsimp only [y] at hY_d
      rw [show (1 / 2 : ℝ) * (rlog (n * L ^ 2) / rlog 2) = rlog (n * L ^ 2) / (2 * rlog 2) by ring,
        le_div_iff₀ (by linarith only [rlog_two_pos])]
      have h2 : (2 * (d : ℝ) + 2) * (2 * rlog 2) ≤ (4 * (d : ℝ) + 4) * (2 * rlog 2) := by
        have hnn : 0 ≤ 2 * rlog 2 := by linarith only [rlog_two_pos]
        nlinarith only [hd_pos, hnn]
      linarith only [hY_d, h2]
    have h2 : ((2 * d : ℕ) : ℝ) ≤ (M_half : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))
      push_cast; linarith only [h1, hfl]
    exact_mod_cast h2
  have hMhalf_div_d : rpow y (3 / 4) ≤ (M_half : ℝ) / (d : ℝ) := by
    have hY_4d : rpow (max 1 (4 * (d : ℝ))) 4 ≤ y :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y0
    have h4d_le : 4 * (d : ℝ) ≤ rpow y (1 / 4) := by
      have hm1 : 0 < max 1 (4 * (d : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := rpow_le_rpow (rpow_pos hm1 4) hY_4d (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [rpow_mul hm1, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hm1] at h1
      exact (le_max_right _ _).trans h1
    have h1 : (1 / 2 : ℝ) * rlog2 (n * L ^ 2) - 1 < (M_half : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))]
    have h2 : y / 2 ≤ (1 / 2 : ℝ) * rlog2 (n * L ^ 2) := by
      unfold rlog2; dsimp only [y]
      rw [show (1 / 2 : ℝ) * (rlog (n * L ^ 2) / rlog 2) = rlog (n * L ^ 2) / (2 * rlog 2) by ring]
      exact div_le_div_of_nonneg_left hy_pos.le (by linarith only [rlog_two_pos]) (by
        linarith only [rlog_two_lt_one])
    have h3 : y / 4 ≤ (M_half : ℝ) := by
      have hy4 : 4 ≤ y := (by linarith only [five_lt_rexp_two] : (4 : ℝ) ≤ rexp 2).trans hy_ge_e2
      linarith only [h1, h2, hy4]
    rw [le_div_iff₀ hd_pos]
    have hprod : rpow y (3 / 4) * rpow y (1 / 4) = y := by
      rw [← rpow_add hy_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by ring, rpow_one hy_pos]
    have hmul := mul_le_mul_of_nonneg_left h4d_le (rpow_nonneg hy_pos (3 / 4))
    linarith only [hmul, hprod, h3]
  have hchoose_lb : (1 / 4 : ℝ) * ((d : ℝ) * rlog y) ≤
      rlog (1 + ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β) := by
    have hch_ge : rpow y ((3 / 4 : ℝ) * (d : ℝ)) ≤ ((M_half.choose d : ℕ) : ℝ) := by
      have h1 := nat_choose_lower_bound hd (by omega : d ≤ M_half)
      have h2 := pow_le_pow_left₀ (rpow_nonneg hy_pos (3 / 4)) hMhalf_div_d d
      rw [← rpow_natCast (rpow_pos hy_pos (3 / 4)) d, rpow_mul hy_pos] at h2
      exact h2.trans h1
    have hC0_le : leCamC0 α β ≤ rpow y ((1 / 4 : ℝ) * (d : ℝ)) := by
      have hY_C0 : rpow (max 1 (leCamC0 α β)) 4 ≤ y :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hy_ge_Y0
      have hm1 : 0 < max 1 (leCamC0 α β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := rpow_le_rpow (rpow_pos hm1 4) hY_C0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [rpow_mul hm1, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hm1] at h1
      have h2 : rpow y (1 / 4) ≤ rpow y ((1 / 4 : ℝ) * (d : ℝ)) :=
        rpow_le_rpow_of_exponent_le (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by
          nlinarith only [hd1])
      exact ((le_max_right _ _).trans h1).trans h2
    have hdiv_ge : rpow y ((1 / 2 : ℝ) * (d : ℝ)) ≤ ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β := by
      rw [le_div_iff₀ hC0]
      have hprod : rpow y ((1 / 2 : ℝ) * (d : ℝ)) * rpow y ((1 / 4 : ℝ) * (d : ℝ)) =
        rpow y ((3 / 4 : ℝ) * (d : ℝ)) := by
        rw [← rpow_add hy_pos]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hC0_le (rpow_nonneg hy_pos ((1 / 2 : ℝ) * (d : ℝ)))
      linarith only [hmul, hprod, hch_ge]
    have hlog := rlog_le_rlog (rpow_pos hy_pos ((1 / 2 : ℝ) * (d : ℝ))) (by
      linarith only [hdiv_ge] : rpow y ((1 / 2 : ℝ) * (d : ℝ)) ≤
      1 + ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β)
    rw [rlog_rpow hy_pos] at hlog
    have hnn : 0 ≤ (d : ℝ) * rlog y := mul_nonneg hd_pos.le hlogy_pos.le
    linarith only [hlog, hnn]
  -- Also upper bound `rlog (1 + C(M_half, d) / C_0) ≤ 2 * d * rlog y` so the `τ ≥ d * rlog y`
  -- branch is trivial!
  have hchoose_ub : (2 / (U_d ^ 2 * U_tilde)) *
      rlog (1 + ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β) ≤ (d : ℝ) * rlog y := by
    have hch_le : ((M_half.choose d : ℕ) : ℝ) ≤ (rexp 1 * ((M_half : ℝ) / (d : ℝ))) ^ d := by
      have h1 := nat_choose_upper_bound (M := M_half) hd
      simpa [mul_div_assoc] using h1
    have hM_le_y : (M_half : ℝ) ≤ y / rlog 2 := by
      have hfl : (M_half : ℝ) ≤ (1 / 2 : ℝ) * rlog2 (n * L ^ 2) :=
        Nat.floor_le (mul_nonneg (by norm_num) (div_nonneg hy_pos.le rlog_two_pos.le))
      unfold rlog2 at hfl; dsimp only [y]
      have hpos : 0 < rlog (n * L ^ 2) / rlog 2 := div_pos hy_pos rlog_two_pos
      linarith only [hfl, hpos]
    have hratio_le : rexp 1 * ((M_half : ℝ) / (d : ℝ)) ≤ rpow y (5 / 4) := by
      have hY_big : rpow (max 1 (16 * (1 / rlog 2) + 16 / leCamC0 α β)) 4 ≤ y :=
        (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y0
      have hm1 : 0 < max 1 (16 * (1 / rlog 2) + 16 / leCamC0 α β) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := rpow_le_rpow (rpow_pos hm1 4) hY_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [rpow_mul hm1, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hm1] at h1
      have he_le4 : rexp 1 ≤ 4 := by
        have hsq : (rexp 1) ^ 2 = rexp 2 := by rw [← rexp_nat_mul]; norm_num
        have h2 : rexp 2 ≤ 16 := by
          have : rexp 1 ≤ 3 := by
            have := rexp_sub_one_sub_le (show |(1 : ℝ)| ≤ 1 by norm_num)
            have h3 := (abs_le.mp this).2; linarith only [h3]
          nlinarith only [this, rexp_pos 1, hsq]
        nlinarith only [hsq, h2, rexp_pos 1]
      have hcoef : rexp 1 / rlog 2 ≤ rpow y (1 / 4) := by
        have h2 : rexp 1 / rlog 2 ≤ 16 * (1 / rlog 2) + 16 / leCamC0 α β := by
          have hpos1 : 0 < 1 / rlog 2 := div_pos zero_lt_one rlog_two_pos
          have hpos2 : 0 < 16 / leCamC0 α β := div_pos (by norm_num) hC0
          have h3 : rexp 1 / rlog 2 = rexp 1 * (1 / rlog 2) := by ring
          nlinarith only [he_le4, hpos1, hpos2, h3]
        exact h2.trans ((le_max_right _ _).trans h1)
      have hdiv_d : (M_half : ℝ) / (d : ℝ) ≤ y / rlog 2 :=
        (div_le_self (Nat.cast_nonneg _) hd1).trans hM_le_y
      calc rexp 1 * ((M_half : ℝ) / (d : ℝ))
          ≤ rexp 1 * (y / rlog 2) := mul_le_mul_of_nonneg_left hdiv_d (rexp_nonneg 1)
        _ = (rexp 1 / rlog 2) * y := by ring
        _ ≤ rpow y (1 / 4) * y := mul_le_mul_of_nonneg_right hcoef hy_pos.le
        _ = rpow y (5 / 4) := by
            conv_lhs => arg 2; rw [← rpow_one hy_pos]
            rw [← rpow_add hy_pos]; congr 1; norm_num
    have hpow_le : ((M_half.choose d : ℕ) : ℝ) ≤ rpow y ((5 / 4 : ℝ) * (d : ℝ)) := by
      have h1 :=
        pow_le_pow_left₀ (mul_nonneg (rexp_nonneg 1) (div_nonneg (Nat.cast_nonneg _) hd_pos.le))
        hratio_le d
      rw [← rpow_natCast (rpow_pos hy_pos (5 / 4)) d, rpow_mul hy_pos] at h1
      exact hch_le.trans h1
    have h1_le : 1 + ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β ≤ rpow y (2 * (d : ℝ)) := by
      have hY_big : rpow (max 1 (16 * (1 / rlog 2) + 16 / leCamC0 α β)) 4 ≤ y :=
        (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y0
      have hm1 : 0 < max 1 (16 * (1 / rlog 2) + 16 / leCamC0 α β) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := rpow_le_rpow (rpow_pos hm1 4) hY_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [rpow_mul hm1, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hm1] at h1
      have hinvC0 : 1 + 1 / leCamC0 α β ≤ rpow y (1 / 4) := by
        have h2 : 1 + 1 / leCamC0 α β ≤ 16 * (1 / rlog 2) + 16 / leCamC0 α β := by
          have hr1 : 1 ≤ 1 / rlog 2 := (one_le_div rlog_two_pos).mpr rlog_two_lt_one.le
          have hc1 : 0 < 1 / leCamC0 α β := div_pos zero_lt_one hC0
          have hrew : 16 / leCamC0 α β = 16 * (1 / leCamC0 α β) := by ring
          linarith only [hr1, hc1, hrew]
        exact h2.trans ((le_max_right _ _).trans h1)
      have h1_le_pow : (1 : ℝ) ≤ rpow y ((5 / 4 : ℝ) * (d : ℝ)) := by
        rw [← one_rpow ((5 / 4 : ℝ) * (d : ℝ))]
        exact rpow_le_rpow zero_lt_one (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by
          positivity)
      have hprod : rpow y (1 / 4) * rpow y ((5 / 4 : ℝ) * (d : ℝ)) ≤ rpow y (2 * (d : ℝ)) := by
        rw [← rpow_add hy_pos]
        exact rpow_le_rpow_of_exponent_le (by linarith only [hy_ge_e2, five_lt_rexp_two]) (by
          nlinarith only [hd1])
      have hstep : 1 + ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β ≤
          (1 + 1 / leCamC0 α β) * rpow y ((5 / 4 : ℝ) * (d : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right hpow_le hC0.le
        have hrew : (1 + 1 / leCamC0 α β) * rpow y ((5 / 4 : ℝ) * (d : ℝ)) =
            rpow y ((5 / 4 : ℝ) * (d : ℝ)) + rpow y ((5 / 4 : ℝ) * (d : ℝ)) / leCamC0 α β := by ring
        linarith only [h1_le_pow, hdiv, hrew]
      exact hstep.trans ((mul_le_mul_of_nonneg_right hinvC0 (rpow_nonneg hy_pos _)).trans hprod)
    have hlog_ub :=
      rlog_le_rlog (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg _) hC0.le))
      h1_le
    rw [rlog_rpow hy_pos] at hlog_ub
    have hden_ge8 : 8 ≤ U_d ^ 2 * U_tilde := by nlinarith only [hUd_gt2, hUt_gt2]
    have hcoef_le : 2 / (U_d ^ 2 * U_tilde) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith only [hden_ge8]) (by norm_num : (0 : ℝ) < 4)]
      linarith only [hden_ge8]
    have hnn : 0 ≤ rlog (1 + ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β) :=
      rlog_nonneg (by
        linarith only [div_nonneg (Nat.cast_nonneg (α := ℝ) (M_half.choose d)) hC0.le])
    have hmul := mul_le_mul hcoef_le hlog_ub hnn (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hnn_dy : 0 ≤ (d : ℝ) * rlog y := mul_nonneg hd_pos.le hlogy_pos.le
    linarith only [hmul, hnn_dy]
  -- Case split on `τ ≥ d * rlog y` vs `τ < d * rlog y`
  by_cases hτ_big : (d : ℝ) * rlog y ≤ τ
  · refine ⟨hchoose_ub.trans hτ_big, ?_⟩
    have hden_ge8 : 8 ≤ U_d ^ 2 * U_tilde := by nlinarith only [hUd_gt2, hUt_gt2]
    have hcoef_le1 : 1 / (2 * U_d ^ 2 * U_tilde) ≤ 1 := by
      rw [div_le_one (by linarith only [hden_ge8])]; linarith only [hden_ge8]
    have hnn : 0 ≤ (d : ℝ) * rlog y := mul_nonneg hd_pos.le hlogy_pos.le
    calc (1 / (2 * U_d ^ 2 * U_tilde)) * ((d : ℝ) * rlog y)
        ≤ 1 * ((d : ℝ) * rlog y) := mul_le_mul_of_nonneg_right hcoef_le1 hnn
      _ = (d : ℝ) * rlog y := one_mul _
      _ ≤ τ := hτ_big
  · push Not at hτ_big
    let B : ℝ := rpow U_tilde (3 / 2) * Real.sqrt τ
    have hB_ge1 : 1 ≤ B := by
      have h1 : 1 ≤ rpow U_tilde (3 / 2) := by
        rw [← one_rpow (3 / 2)]; exact rpow_le_rpow zero_lt_one (by linarith only [hUt_gt2]) (by
          norm_num)
      have h2 : 1 ≤ Real.sqrt τ := by rw [Real.one_le_sqrt]; exact hτ1
      dsimp only [B]; nlinarith only [h1, h2]
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
    -- Show `B ≤ (n * L ^ 2)^{1/4}` so `(2/3) log₂(n L² / B) ≥ (1/2) log₂(n L²)`
    have hB_le : B ≤ rpow (n * L ^ 2) (1 / 4) := by
      have hB_le_A : B ≤ A_B * Real.sqrt (rlog y) := by
        dsimp only [B, A_B]
        have hrt := Real.sqrt_le_sqrt hτ_big.le
        rw [Real.sqrt_mul hd_pos.le] at hrt
        have hmul := mul_le_mul_of_nonneg_left hrt (rpow_nonneg hUt_pos (3 / 2))
        linarith only [hmul]
      have hlogB : rlog B ≤ y / 4 := by
        have h1 := rlog_le_rlog hB_pos hB_le_A
        rw [rlog_mul hAB_pos (Real.sqrt_pos.mpr hlogy_pos), rlog_sqrt hlogy_pos] at h1
        have hY_AB : 8 * rlog (max 1 A_B) + 64 ≤ y :=
          (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge_Y0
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
    have hM_le_23 : (M_half : ℝ) ≤ (2 / 3 : ℝ) * rlog2 (n * L ^ 2 / B) := by
      have h1 : (M_half : ℝ) ≤ (1 / 2 : ℝ) * rlog2 (n * L ^ 2) :=
        Nat.floor_le (mul_nonneg (by norm_num) (div_nonneg hy_pos.le rlog_two_pos.le))
      have hlog_div : (3 / 4 : ℝ) * y ≤ rlog (n * L ^ 2 / B) := by
        rw [rlog_div hnL_pos hB_pos]
        have hlogB := rlog_le_rlog hB_pos hB_le
        rw [rlog_rpow hnL_pos] at hlogB
        dsimp only [y]; linarith only [hlogB]
      have h2 : (1 / 2 : ℝ) * rlog2 (n * L ^ 2) ≤ (2 / 3 : ℝ) * rlog2 (n * L ^ 2 / B) := by
        unfold rlog2; dsimp only [y] at hlog_div
        have hdiv := div_le_div_of_nonneg_right hlog_div rlog_two_pos.le
        have hrew : (2 / 3 : ℝ) * ((3 / 4 : ℝ) * rlog (n * L ^ 2) / rlog 2) =
            (1 / 2 : ℝ) * (rlog (n * L ^ 2) / rlog 2) := by ring
        linarith only [hdiv, hrew]
      exact h1.trans h2
    -- Apply `kraft_card_lower_of_active_blocks` to `posSimplex d M_half`!
    let E : ℝ := (U_d ^ 2 * U_tilde / 2) * τ
    have hE_pos : 0 < E :=
      mul_pos (div_pos (mul_pos (sq_pos_of_pos hUd_pos) hUt_pos) (by
      norm_num)) (lt_of_lt_of_le zero_lt_one hτ1)
    have hact : ∀ m ∈ posSimplex d M_half,
        ∃ s ∈ activeSet L w {s : Fin d → ℝ | ∀ r, 0 < s r} (anisoR m)
            (fun s =>
              rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              minimaxRadius n L α β (w s)),
          blockExponent n (anisoR m).card
            (rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              minimaxRadius n L α β (w s)) ≤ E := by
      intro m hm_mem
      have hm_filt := Finset.mem_filter.mp hm_mem
      have hm_ge1 : ∀ r : Fin d, 1 ≤ m r :=
        fun r => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm_filt.1 r)).1
      have hS_le_M : anisoS m ≤ M_half := hm_filt.2
      let Pm : ℝ := ∏ r : Fin d, Real.sqrt (dyadicB (m r))
      have hPm_le2S : Pm ≤ (2 : ℝ) ^ (anisoS m) := by
        dsimp only [Pm, anisoS]; rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun r _ => Real.sqrt_nonneg _) fun r _ => ?_
        have hb := (dyadicB_bounds (hm_ge1 r)).2
        rw [show (2 : ℝ) ^ (2 * m r) = ((2 : ℝ) ^ (m r)) ^ 2 by rw [mul_comm, pow_mul]] at hb
        exact (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (by positivity))
      have hPm_pos : 0 < Pm := Finset.prod_pos fun r _ => Real.sqrt_pos.mpr (dyadicB_pos (m r))
      have hPm32_le : rpow Pm (3 / 2) ≤ n * L ^ 2 / B := by
        have hlog2S : (anisoS m : ℝ) * rlog 2 ≤ (2 / 3 : ℝ) * rlog (n * L ^ 2 / B) := by
          have hS_R : (anisoS m : ℝ) ≤ (M_half : ℝ) := by exact_mod_cast hS_le_M
          have h1 := hS_R.trans hM_le_23
          unfold rlog2 at h1
          have hmul := mul_le_mul_of_nonneg_right h1 rlog_two_pos.le
          have hrew : (2 / 3 : ℝ) * (rlog (n * L ^ 2 / B) / rlog 2) * rlog 2 =
              (2 / 3 : ℝ) * rlog (n * L ^ 2 / B) := by field_simp [rlog_two_pos.ne']
          linarith only [hmul, hrew]
        have hlogPm : rlog Pm ≤ (anisoS m : ℝ) * rlog 2 := by
          have := rlog_le_rlog hPm_pos hPm_le2S
          rwa [rlog_pow (by norm_num : (0 : ℝ) < 2)] at this
        have h1 : (3 / 2 : ℝ) * rlog Pm ≤ rlog (n * L ^ 2 / B) := by linarith only [hlogPm, hlog2S]
        have hexp := rexp_mono h1
        rwa [← rpow_of_pos hPm_pos, rexp_rlog (div_pos hnL_pos hB_pos)] at hexp
      have hPm_gt1 : 1 < Pm := by
        have hr0 : Fin d := ⟨0, hd0⟩
        dsimp only [Pm]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ hr0)]
        have h1 : 1 < Real.sqrt (dyadicB (m hr0)) := by
          rw [Real.lt_sqrt zero_le_one]; linarith only [dyadicB_ge_two (hm_ge1 hr0)]
        have h2 : 1 ≤ ∏ r ∈ Finset.univ.erase hr0, Real.sqrt (dyadicB (m r)) := by
          have h1' : (1 : ℝ) = ∏ _r ∈ Finset.univ.erase hr0, (1 : ℝ) := by simp
          rw [h1']
          exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun r _ =>
            by rw [Real.one_le_sqrt]; exact dyadicB_ge_one _
        nlinarith only [h1, h2]
      have hPm_lt : B * Real.sqrt Pm < n * L ^ 2 := by
        have hrt_lt : Real.sqrt Pm < rpow Pm (3 / 2) := by
          rw [← rpow_half_eq_sqrt hPm_pos, rpow_of_pos hPm_pos, rpow_of_pos hPm_pos, rexp_lt_rexp]
          linarith only [rlog_pos hPm_gt1]
        have h1 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hrt_lt hPm32_le) hB_pos
        rwa [mul_div_cancel₀ _ hB_pos.ne'] at h1
      have hwit := aniso_packing_block_witness hd hn hL hBtail hUd_gt1 hB_ge1 hτ1 hm_ge1 hPm_lt
      let Λm : ℝ := n * L ^ 2 / (B * Real.sqrt Pm)
      let sm : Fin d → ℝ := fun r => rlog Λm / rlog (dyadicB (m r))
      let sbar : ℝ := harmonicMean sm
      have hsm_pos : ∀ r, 0 < sm r := hwit.2.1.2
      have hsbar_pos : 0 < sbar := harmonicMean_pos hd0 hsm_pos
      have hden_pos : 0 < 4 * sbar + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
      -- `Pm ≤ Λm` hence `sbar ≥ d / 2`!
      have hPm_le_Λm : Pm ≤ Λm := by
        dsimp only [Λm]
        rw [le_div_iff₀ (mul_pos hB_pos (Real.sqrt_pos.mpr hPm_pos))]
        have hmul : Pm * (B * Real.sqrt Pm) = B * rpow Pm (3 / 2) := by
          rw [← rpow_half_eq_sqrt hPm_pos]
          have h1 : Pm * rpow Pm (1 / 2) = rpow Pm (3 / 2) := by
            conv_lhs => arg 1; rw [← rpow_one hPm_pos]
            rw [← rpow_add hPm_pos]; congr 1; norm_num
          rw [show Pm * (B * rpow Pm (1 / 2)) = B * (Pm * rpow Pm (1 / 2)) by ring, h1]
        rw [hmul]
        have h1 := mul_le_mul_of_nonneg_left hPm32_le hB_pos.le
        rwa [mul_div_cancel₀ _ hB_pos.ne'] at h1
      have hsbar_ge : (d : ℝ) / 2 ≤ sbar := by
        have hlog_le : rlog Pm ≤ rlog Λm := rlog_le_rlog hPm_pos hPm_le_Λm
        have hratio_le1 : rlog Pm / rlog Λm ≤ 1 := (div_le_one (rlog_pos hwit.2.1.1)).mpr hlog_le
        have h1 : (d : ℝ) / (2 * sbar) ≤ 1 := by rw [hwit.2.2.1]; exact hratio_le1
        have h2 := (div_le_one (by linarith only [hsbar_pos] : 0 < 2 * sbar)).mp h1
        linarith only [h2]
      have hexp_ge23 : (2 / 3 : ℝ) ≤ 4 * sbar / (4 * sbar + (d : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden_pos]; linarith only [hsbar_ge]
      have hcond : Btail * U_d * rpow (Real.sqrt τ / B) (4 * sbar / (4 * sbar + (d : ℝ))) ≤ 1 := by
        have hratio_eq : Real.sqrt τ / B = rpow U_tilde (-(3 / 2 : ℝ)) := by
          dsimp only [B]
          rw [rpow_neg hUt_pos];
            field_simp [(Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hτ1)).ne',
            (rpow_pos hUt_pos _).ne']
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
        rw [minimaxRadius_scale_weight (lt_of_lt_of_le zero_lt_one hBtail)
          (anisoMaxWeight sm)] at hmono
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
      have hρ_pos : 0 < rpow τ (sbar / (4 * sbar + (d : ℝ))) * minimaxRadius n L α β (w sm) :=
        mul_pos (rpow_pos (lt_of_lt_of_le zero_lt_one hτ1) _) hmr_pos
      have hρ_ub : (rpow τ (sbar / (4 * sbar + (d : ℝ))) * minimaxRadius n L α β (w sm)) ^ 2 ≤
          rpow τ (2 * sbar / (4 * sbar + (d : ℝ))) * U_d *
            (rpow L (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
              rpow n (-(4 * sbar / (4 * sbar + (d : ℝ))))) := by
        rw [mul_pow, ← rpow_two (rpow_pos (lt_of_lt_of_le zero_lt_one hτ1) _),
          rpow_mul (lt_of_lt_of_le zero_lt_one hτ1),
          show sbar / (4 * sbar + (d : ℝ)) * 2 = 2 * sbar / (4 * sbar + (d : ℝ)) by ring, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmr_ub n L hn hL hnL_ge1 sm hsm_pos)
          (rpow_nonneg (lt_of_lt_of_le zero_lt_one hτ1) _)
      have hres := hwit.2.2.2.2.2.2 w
        (fun s =>
          rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * minimaxRadius n L α β (w s))
        (hw_le sm hsm_pos) hρ_pos hρ_ub hcond
      refine ⟨sm, ⟨hsm_pos, hres.1⟩, hres.2.trans ?_⟩
      -- Simplify `(U_d^2 / 2) * B^{2 d / (4 sbar + d)} * τ^{4 sbar / (4 sbar + d)} ≤ (U_d^2 *
      -- U_tilde / 2) * τ`
      have hB_exp : rpow B (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
        rpow τ (4 * sbar / (4 * sbar + (d : ℝ))) =
          rpow U_tilde (3 * (d : ℝ) / (4 * sbar + (d : ℝ))) * τ := by
        dsimp only [B]
        rw [mul_rpow (rpow_pos hUt_pos _) (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hτ1)),
          rpow_mul hUt_pos, ← rpow_half_eq_sqrt (lt_of_lt_of_le zero_lt_one hτ1),
          rpow_mul (lt_of_lt_of_le zero_lt_one hτ1), mul_assoc,
          ← rpow_add (lt_of_lt_of_le zero_lt_one hτ1),
          show (3 / 2 : ℝ) * (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) =
            3 * (d : ℝ) / (4 * sbar + (d : ℝ)) by ring,
          show (1 / 2 : ℝ) * (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) +
            4 * sbar / (4 * sbar + (d : ℝ)) = 1 by
            field_simp [hden_pos.ne']; ring,
          rpow_one (lt_of_lt_of_le zero_lt_one hτ1)]
      have hUt_le : rpow U_tilde (3 * (d : ℝ) / (4 * sbar + (d : ℝ))) ≤ U_tilde := by
        conv_rhs => rw [← rpow_one hUt_pos]
        refine rpow_le_rpow_of_exponent_le (by linarith only [hUt_gt2]) ?_
        rw [div_le_one hden_pos]; linarith only [hsbar_ge]
      rw [mul_assoc, hB_exp]
      have hmul :=
        mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hUt_le (lt_of_lt_of_le zero_lt_one hτ1).le)
        (div_nonneg (sq_nonneg U_d) (by norm_num : (0 : ℝ) ≤ 2))
      dsimp only [E]; linarith only [hmul]
    have hρ_all_pos : ∀ s ∈ {s : Fin d → ℝ | ∀ r, 0 < s r},
        0 < rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
          minimaxRadius n L α β (w s) := by
      intro s hs
      refine mul_pos (rpow_pos (lt_of_lt_of_le zero_lt_one hτ1) _) ?_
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
      hρ_all_pos hach (posSimplex d M_half) hact
    rw [card_posSimplex d hd M_half] at hkraft_lb
    have hden_pos_U : 0 < U_d ^ 2 * U_tilde := mul_pos (sq_pos_of_pos hUd_pos) hUt_pos
    have h1 : (2 / (U_d ^ 2 * U_tilde)) *
        rlog (1 + ((M_half.choose d : ℕ) : ℝ) / leCamC0 α β) ≤ τ := by
      have hmul :=
        mul_le_mul_of_nonneg_left hkraft_lb (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos_U.le)
      have hrew : 2 / (U_d ^ 2 * U_tilde) * E = τ := by dsimp only [E]; field_simp [hden_pos_U.ne']
      linarith only [hmul, hrew]
    refine ⟨h1, ?_⟩
    have h2 :=
      mul_le_mul_of_nonneg_left hchoose_lb (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos_U.le)
    have hrew : 2 / (U_d ^ 2 * U_tilde) * ((1 / 4 : ℝ) * ((d : ℝ) * rlog y)) =
        (1 / (2 * U_d ^ 2 * U_tilde)) * ((d : ℝ) * rlog y) := by ring
    linarith only [h1, h2, hrew]


end AnisotropicAndGrowingD
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
