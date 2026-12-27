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

public import Papers.adaptive_minimax_testing.Part14

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 15)

Part 15 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section AnisotropicAndGrowingD

/-- **Lemma L8.3(1) (Universal sub-Gaussian domination):**
`shellThresh d α m ≤ (rlog (1 / α) + d + 4) * 2^{S(m)} ≤ (rlog (1 / α) + d + 4) * |Q_m|` for ALL
`m`. -/
lemma shellThresh_subgaussian_dom {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (m : Fin d → ℕ) :
    shellThresh d α m ≤ (rlog (1 / α) + (d : ℝ) + 4) * (2 : ℝ) ^ (anisoS m) ∧
    (rlog (1 / α) + (d : ℝ) + 4) * (2 : ℝ) ^ (anisoS m) ≤
      (rlog (1 / α) + (d : ℝ) + 4) * ((anisoQ m).card : ℝ) := by
  let S := anisoS m
  have hlα_pos : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hS1_pos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos S
  have hS2_pos : (0 : ℝ) < ((S + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (S + 1)
  have hC_pos : (0 : ℝ) < (((S + d - 1).choose (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ S + d - 1)
  have hlog_eq : shellThresh d α m = rlog (1 / α) + rlog ((S + 1 : ℕ) : ℝ) +
      rlog ((S + 2 : ℕ) : ℝ) + rlog (((S + d - 1).choose (d - 1) : ℕ) : ℝ) := by
    unfold shellThresh shellAlpha
    rw [one_div, inv_div, show ((((S + 1 : ℕ) : ℝ) * ((S + 2 : ℕ) : ℝ)) *
      (((S + d - 1).choose (d - 1) : ℕ) : ℝ)) / α =
      (1 / α) *
        (((S + 1 : ℕ) : ℝ) * (((S + 2 : ℕ) : ℝ) * (((S + d - 1).choose (d - 1) : ℕ) : ℝ))) by ring]
    rw [rlog_mul (div_pos zero_lt_one hα0) (mul_pos hS1_pos (mul_pos hS2_pos hC_pos)),
      rlog_mul hS1_pos (mul_pos hS2_pos hC_pos), rlog_mul hS2_pos hC_pos]
    ring
  have hlog1 : rlog ((S + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by
    have h1 := rlog_le_sub_one hS1_pos
    have hcast : ((S + 1 : ℕ) : ℝ) = (S : ℝ) + 1 := by push_cast; rfl
    linarith only [h1, hcast]
  have hlog2 : rlog ((S + 2 : ℕ) : ℝ) ≤ (S : ℝ) + 1 := by
    have h1 := rlog_le_sub_one hS2_pos
    have hcast : ((S + 2 : ℕ) : ℝ) = (S : ℝ) + 2 := by push_cast; rfl
    linarith only [h1, hcast]
  have hlogC : rlog (((S + d - 1).choose (d - 1) : ℕ) : ℝ) ≤ (S : ℝ) + (d : ℝ) := by
    have hnat := nat_choose_le_two_pow (S + d - 1) (d - 1)
    have hcast : (((S + d - 1).choose (d - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (S + d - 1) := by
      exact_mod_cast hnat
    have h1 :=
      (rlog_le_rlog hC_pos hcast).trans_eq (rlog_pow (by norm_num : (0 : ℝ) < 2) (S + d - 1))
    have hsd : ((S + d - 1 : ℕ) : ℝ) ≤ (S : ℝ) + (d : ℝ) := by
      have : S + d - 1 ≤ S + d := Nat.sub_le _ _
      exact_mod_cast this
    have h2 : ((S + d - 1 : ℕ) : ℝ) * rlog 2 ≤ ((S + d - 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left rlog_two_lt_one.le (Nat.cast_nonneg _)
    linarith only [h1, h2, hsd]
  have h2S_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ S := by
    have : 1 ≤ 2 ^ S := Nat.one_le_two_pow; exact_mod_cast this
  have hS_le_2S : (S : ℝ) ≤ (2 : ℝ) ^ S := by
    have : S ≤ 2 ^ S := Nat.le_of_lt Nat.lt_two_pow_self; exact_mod_cast this
  have hfac_pos : 0 < rlog (1 / α) + (d : ℝ) + 4 := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith only [hlα_pos, this]
  constructor
  · have hsum_le : shellThresh d α m ≤ rlog (1 / α) + (d : ℝ) + 1 + 3 * (S : ℝ) := by
      linarith only [hlog_eq, hlog1, hlog2, hlogC]
    have h1 : (rlog (1 / α) + (d : ℝ) + 1) * 1 ≤ (rlog (1 / α) + (d : ℝ) + 1) * (2 : ℝ) ^ S :=
      mul_le_mul_of_nonneg_left h2S_ge1 (by linarith only [hlα_pos, Nat.cast_nonneg (α := ℝ) d])
    linarith only [hsum_le, h1, hS_le_2S]
  · have hcard : (2 : ℝ) ^ S ≤ ((anisoQ m).card : ℝ) := by
      have : 2 ^ S ≤ (anisoQ m).card := by rw [← card_anisoR m]; exact card_anisoR_le_card_anisoQ m
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_left hcard hfac_pos.le

/-- Auxiliary definition `cShellBase`. -/
noncomputable def cShellBase (d : ℕ) (α β : ℝ) : ℝ :=
  4 + 4 * Real.sqrt (rlog (1 / α) + (d : ℝ) + 4) + 4 / Real.sqrt (β * rlog 2) +
    32 / (β * Real.sqrt (rlog 2))

lemma cShellBase_pos (d : ℕ) {α β : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (hβ0 : 0 < β) :
    0 < cShellBase d α β := by
  unfold cShellBase
  have h1 : 0 ≤ 4 * Real.sqrt (rlog (1 / α) + (d : ℝ) + 4) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ 4 / Real.sqrt (β * rlog 2) :=
    div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ 32 / (β * Real.sqrt (rlog 2)) :=
    div_nonneg (by norm_num) (mul_nonneg hβ0.le (Real.sqrt_nonneg _))
  linarith only [h1, h2, h3]

lemma shellRegion_typeII_at {d : ℕ} (hd : 1 ≤ d) {n α β : ℝ}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (m : Fin d → ℕ) (θ : (Fin d → ℤ) → ℝ)
    (hμ : cShellBase d α β * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) ≤
      ∑ k ∈ anisoQ m, (θ k) ^ 2) :
    seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β := by
  have hQne : (anisoQ m).Nonempty := anisoQ_nonempty m
  have hQpos : (0 : ℝ) < ((anisoQ m).card : ℝ) := by exact_mod_cast hQne.card_pos
  have hQ1 : (1 : ℝ) ≤ Real.sqrt ((anisoQ m).card : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hQne.card_pos
  have ht_ge : rlog 2 ≤ shellThresh d α m := shellThresh_ge_rlog_two hd hα0 hα1 m
  have ht_pos : 0 < shellThresh d α m := lt_of_lt_of_le rlog_two_pos ht_ge
  let τ : ℝ := (2 / n) * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) + shellThresh d α m)
  have hsub : (shellRegion d n α)ᶜ ⊆ {y | quadStat n (anisoQ m) y ≤ τ} := by
    intro y hy
    simp only [Set.mem_compl_iff, shellRegion, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
      not_le] at hy
    exact (hy m).le
  refine ((seqMeasure n θ).mono hsub).trans ?_
  have hdom := shellThresh_subgaussian_dom hd hα0 hα1 m
  have hdomQ : shellThresh d α m ≤ (rlog (1 / α) + (d : ℝ) + 4) * ((anisoQ m).card : ℝ) :=
    hdom.1.trans hdom.2
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hfac_pos : 0 < rlog (1 / α) + (d : ℝ) + 4 := by
    linarith only [hlα, Nat.cast_nonneg (α := ℝ) d]
  have ht_le_rt : shellThresh d α m ≤ Real.sqrt (rlog (1 / α) + (d : ℝ) + 4) *
      Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) := by
    have hsq : (shellThresh d α m) ^ 2 ≤ (Real.sqrt (rlog (1 / α) + (d : ℝ) + 4) *
        Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hfac_pos.le, Real.sq_sqrt (mul_nonneg hQpos.le ht_pos.le)]
      have hmul := mul_le_mul_of_nonneg_right hdomQ ht_pos.le
      linarith only [hmul]
    have hnn := mul_nonneg (Real.sqrt_nonneg (rlog (1 / α) + (d : ℝ) + 4))
      (Real.sqrt_nonneg (((anisoQ m).card : ℝ) * shellThresh d α m))
    nlinarith only [hsq, ht_pos, hnn]
  have h1 : 2 * τ ≤ (4 + 4 * Real.sqrt (rlog (1 / α) + (d : ℝ) + 4)) *
      (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) := by
    dsimp only [τ]
    have hstep := mul_le_mul_of_nonneg_left (by linarith only [ht_le_rt] :
      Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) + shellThresh d α m ≤
      (1 + Real.sqrt (rlog (1 / α) + (d : ℝ) + 4)) *
        Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m))
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn.le)
    have hrew1 : 2 *
      ((2 / n) * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) + shellThresh d α m)) =
        (4 / n) * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) + shellThresh d α m) := by
          ring
    have hrew2 : (4 / n) * ((1 + Real.sqrt (rlog (1 / α) + (d : ℝ) + 4)) *
        Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m)) =
        (4 + 4 * Real.sqrt (rlog (1 / α) + (d : ℝ) + 4)) *
          (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) := by ring
    linarith only [hstep, hrew1, hrew2]
  have hrt_t : Real.sqrt (rlog 2) ≤ Real.sqrt (shellThresh d α m) := Real.sqrt_le_sqrt ht_ge
  have hrt_prod : Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) =
      Real.sqrt ((anisoQ m).card : ℝ) * Real.sqrt (shellThresh d α m) := Real.sqrt_mul hQpos.le _
  have h2 : 32 / (β * n) ≤ (32 / (β * Real.sqrt (rlog 2))) *
      (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) := by
    rw [hrt_prod]
    have hprod_ge : Real.sqrt (rlog 2) ≤
      Real.sqrt ((anisoQ m).card : ℝ) * Real.sqrt (shellThresh d α m) := by
      calc Real.sqrt (rlog 2) = 1 * Real.sqrt (rlog 2) := (one_mul _).symm
        _ ≤ Real.sqrt ((anisoQ m).card : ℝ) * Real.sqrt (shellThresh d α m) :=
            mul_le_mul hQ1 hrt_t (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hden_pos : 0 < β * Real.sqrt (rlog 2) := mul_pos hβ0 (Real.sqrt_pos.mpr rlog_two_pos)
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_ge (div_nonneg (by
        norm_num : (0 : ℝ) ≤ 32) hden_pos.le)) hn.le
    have hrew : 32 / (β * Real.sqrt (rlog 2)) * Real.sqrt (rlog 2) / n = 32 / (β * n) := by
      field_simp [hβ0.ne', (Real.sqrt_pos.mpr rlog_two_pos).ne', hn.ne']
    rw [hrew, mul_div_assoc] at hdiv; exact hdiv
  have h3 : 4 * Real.sqrt ((anisoQ m).card : ℝ) / (Real.sqrt β * n) ≤
      (4 / Real.sqrt (β * rlog 2)) * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) :=
        by
    rw [hrt_prod, Real.sqrt_mul hβ0.le]
    have hden_pos : 0 < Real.sqrt β * Real.sqrt (rlog 2) :=
      mul_pos (Real.sqrt_pos.mpr hβ0) (Real.sqrt_pos.mpr rlog_two_pos)
    have hmul := mul_le_mul_of_nonneg_left hrt_t (Real.sqrt_nonneg ((anisoQ m).card : ℝ))
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hden_pos.le)) hn.le
    have hrew : 4 / (Real.sqrt β * Real.sqrt (rlog 2)) *
      (Real.sqrt ((anisoQ m).card : ℝ) * Real.sqrt (rlog 2)) / n =
        4 * Real.sqrt ((anisoQ m).card : ℝ) / (Real.sqrt β * n) := by
      field_simp [(Real.sqrt_pos.mpr hβ0).ne', (Real.sqrt_pos.mpr rlog_two_pos).ne', hn.ne']
    have hrewR : 4 / (Real.sqrt β * Real.sqrt (rlog 2)) *
        (Real.sqrt ((anisoQ m).card : ℝ) * Real.sqrt (shellThresh d α m)) / n =
        4 / (Real.sqrt β * Real.sqrt (rlog 2)) *
          (Real.sqrt ((anisoQ m).card : ℝ) * Real.sqrt (shellThresh d α m) / n) := by ring
    linarith only [hdiv, hrew, hrewR]
  have hsum_eq : cShellBase d α β * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) =
      (4 + 4 * Real.sqrt (rlog (1 / α) + (d : ℝ) + 4)) *
        (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) +
      (4 / Real.sqrt (β * rlog 2)) * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) +
      (32 / (β * Real.sqrt (rlog 2))) *
        (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n) := by
    unfold cShellBase; ring
  have hτ_nn : 0 ≤ τ := mul_nonneg (div_nonneg (by norm_num) hn.le)
    (add_nonneg (Real.sqrt_nonneg _) ht_pos.le)
  have h2_nn : 0 ≤ 32 / (β * n) := div_nonneg (by norm_num) (mul_pos hβ0 hn).le
  have h3_nn : 0 ≤ 4 * Real.sqrt ((anisoQ m).card : ℝ) / (Real.sqrt β * n) :=
    div_nonneg (mul_nonneg (by
      norm_num) (Real.sqrt_nonneg _)) (mul_pos (Real.sqrt_pos.mpr hβ0) hn).le
  exact noncentral_chi2_typeII hn θ hQne hβ0 hτ_nn
    (by linarith only [h1, h2, h3, hsum_eq, hμ, h2_nn, h3_nn])
    (by linarith only [h1, h2, h3, hsum_eq, hμ, hτ_nn, h3_nn])
    (by linarith only [h1, h2, h3, hsum_eq, hμ, hτ_nn, h2_nn])

/-- Helper for L8.3(2): exact `T_max` bound for any weight family `anisoMaxWeight ≤ w` with
`minimaxRadius` lower bound. -/
lemma shell_test_Tmax_bound {d : ℕ} (hd : 1 ≤ d) {α β n L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (_hβ1 : β < 1) (_hαβ : α + β < 1)
    (hn : 0 < n) (hL : 0 < L)
    {w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ}
    (hw_ge : ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → ∀ k, anisoMaxWeight s k ≤ w s k)
    {cRate : ℝ} (hcRate_pos : 0 < cRate) (_hcRate_le1 : cRate ≤ 1)
    (hmr_lb : ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
      (1 ≤ n * L ^ 2 → cRate * (rpow L (2 * (d : ℝ) / (4 * harmonicMean s + (d : ℝ))) *
        rpow n (-(4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))) ≤
          (minimaxRadius n L α β (w s)) ^ 2) ∧
      (n * L ^ 2 < 1 → cRate * L ^ 2 ≤ (minimaxRadius n L α β (w s)) ^ 2)) :
    let Smax : ℕ := d + Nat.ceil (2 * rlog2 (max 1 (n * L ^ 2)))
    let Tmax : ℝ := rlog (((((Smax + 1 : ℕ) : ℝ) * ((Smax + 2 : ℕ) : ℝ)) *
      (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ)) / α)
    let Cshell : ℝ := Real.sqrt ((1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate) + 1
    ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
      ∀ θ ∈ H1Centered (w s) L (Cshell *
        rpow (max 1 Tmax) (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
          minimaxRadius n L α β (w s)),
        seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β := by
  intro Smax Tmax Cshell s hs θ hθ
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hsbar_pos : 0 < harmonicMean s := harmonicMean_pos hd0 hs
  have hden_pos : 0 < 4 * harmonicMean s + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
  have hw1 : ∀ k, 1 ≤ w s k :=
    fun k => (one_le_anisoMaxWeight hd0 (fun r => (hs r).le) k).trans (hw_ge s hs k)
  have hTmax_pos : 0 < Tmax := by
    have h0 := shellThresh_ge_rlog_two hd hα0 hα1 (0 : Fin d → ℕ)
    have hle := shellThresh_mono_S hd hα0 (m := (0 : Fin d → ℕ)) (Smax := Smax) (by simp [anisoS])
    linarith only [rlog_two_pos, h0, hle]
  let T1 : ℝ := max 1 Tmax
  have hT1_ge1 : 1 ≤ T1 := le_max_left 1 Tmax
  have hT1_geT : Tmax ≤ T1 := le_max_right 1 Tmax
  have hT1_pos : 0 < T1 := lt_of_lt_of_le zero_lt_one hT1_ge1
  have hCshell_gt1 : 1 < Cshell := by
    dsimp only [Cshell]
    have hnum_pos : 0 < 1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (cShellBase_pos d hα0 hα1 hβ0).le (rpow_nonneg (by norm_num) _))
    linarith only [Real.sqrt_pos.mpr (div_pos hnum_pos hcRate_pos)]
  have hCshell_sq : (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate ≤ Cshell ^ 2 := by
    have hnum_pos : 0 < 1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (cShellBase_pos d hα0 hα1 hβ0).le (rpow_nonneg (by norm_num) _))
    have hq_nn : 0 ≤ (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate :=
      (div_pos hnum_pos hcRate_pos).le
    have h1 : Real.sqrt ((1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate) ≤ Cshell := by
      dsimp only [Cshell]; linarith only []
    calc (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate
        = (Real.sqrt ((1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate)) ^ 2 :=
          (Real.sq_sqrt hq_nn).symm
      _ ≤ Cshell ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hθ_l2 : l2Sq θ ≤ ENNReal.ofReal (L ^ 2) :=
    (tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
      (by nlinarith only [hw1 k, sq_nonneg (θ k)])).trans hθ.1
  have hρ_le_Lsq : (Cshell * rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
      minimaxRadius n L α β (w s)) ^ 2 ≤ L ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp (hθ.2.trans hθ_l2)
  have hCshell_ge_inv : 1 / cRate ≤ Cshell ^ 2 := by
    have h1 : 1 ≤ 1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2) := by
      linarith only [mul_nonneg (cShellBase_pos d hα0 hα1 hβ0).le (rpow_nonneg (by
        norm_num : (0 : ℝ) < 8) ((d : ℝ) / 2))]
    exact (div_le_div_of_nonneg_right h1 hcRate_pos.le).trans hCshell_sq
  have hpowT1_ge1 : 1 ≤ rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) := by
    rw [← one_rpow (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))]
    exact rpow_le_rpow zero_lt_one hT1_ge1 (div_nonneg (by linarith only [hsbar_pos]) hden_pos.le)
  have hpow_sq : (rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ)))) ^ 2 =
      rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) := by
    rw [← rpow_two (rpow_pos hT1_pos _), rpow_mul hT1_pos]; congr 1; ring
  by_cases hnL1 : n * L ^ 2 < 1
  · -- Contradiction: `ρ² > L²`!
    have hmr := (hmr_lb s hs).2 hnL1
    have hgt : L ^ 2 < (Cshell * rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
        minimaxRadius n L α β (w s)) ^ 2 := by
      have h1 : 1 / cRate < Cshell ^ 2 := by
        have hnum_gt1 : 1 < 1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2) :=
          lt_add_of_pos_right 1 (mul_pos (cShellBase_pos d hα0 hα1 hβ0) (rpow_pos (by norm_num) _))
        exact (div_lt_div_of_pos_right hnum_gt1 hcRate_pos).trans_le hCshell_sq
      have h2 : L ^ 2 < Cshell ^ 2 * (cRate * L ^ 2) := by
        have hmul := mul_lt_mul_of_pos_right h1 (mul_pos hcRate_pos (sq_pos_of_pos hL))
        have hrew : 1 / cRate * (cRate * L ^ 2) = L ^ 2 := by field_simp [hcRate_pos.ne']
        linarith only [hmul, hrew]
      have h3 : Cshell ^ 2 * (cRate * L ^ 2) ≤
        Cshell ^ 2 * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
          (minimaxRadius n L α β (w s)) ^ 2 := by
        calc Cshell ^ 2 * (cRate * L ^ 2)
            ≤ Cshell ^ 2 * (minimaxRadius n L α β (w s)) ^ 2 :=
              mul_le_mul_of_nonneg_left hmr (sq_nonneg _)
          _ ≤ (Cshell ^ 2 * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))) *
                (minimaxRadius n L α β (w s)) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hpowT1_ge1)
                (sq_nonneg _)
      have hrew : (Cshell * rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
          minimaxRadius n L α β (w s)) ^ 2 =
          Cshell ^ 2 * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            (minimaxRadius n L α β (w s)) ^ 2 := by rw [mul_pow, mul_pow, hpow_sq]
      linarith only [h2, h3, hrew]
    linarith only [hρ_le_Lsq, hgt]
  · push Not at hnL1
    have hnL_pos : 0 < n * L ^ 2 := lt_of_lt_of_le zero_lt_one hnL1
    let rate := rpow L (2 * (d : ℝ) / (4 * harmonicMean s + (d : ℝ))) *
      rpow n (-(4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))
    have hrate_pos : 0 < rate := mul_pos (rpow_pos hL _) (rpow_pos hn _)
    have hrate_eq : rate =
      L ^ 2 * rpow (n * L ^ 2) (-(4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))) := by
      dsimp only [rate]
      rw [mul_rpow hn (sq_pos_of_pos hL), ← rpow_two hL, rpow_mul hL, mul_left_comm, ← rpow_add hL,
        mul_comm]
      congr 2; field_simp [hden_pos.ne']; ring
    have hmr := (hmr_lb s hs).1 hnL1
    by_cases hmid : n * L ^ 2 < Real.sqrt T1
    · -- Contradiction: `ρ² > L²`!
      have hT1_lt : rpow (n * L ^ 2) (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) <
          rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) := by
        have h1 := rpow_lt_rpow hnL_pos hmid
          (div_pos (by linarith only [hsbar_pos] : 0 < 4 * harmonicMean s) hden_pos)
        rw [← rpow_half_eq_sqrt hT1_pos, rpow_mul hT1_pos,
          show (1 / 2 : ℝ) * (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) =
            2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)) by ring] at h1
        exact h1
      have hgt : L ^ 2 < rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate := by
        rw [hrate_eq, rpow_neg hnL_pos]
        have hpos_p := rpow_pos hnL_pos (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))
        have h1 := mul_lt_mul_of_pos_right hT1_lt (div_pos (sq_pos_of_pos hL) hpos_p)
        have hrew1 : rpow (n * L ^ 2) (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            (L ^ 2 / rpow (n * L ^ 2) (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))) =
              L ^ 2 := by
          field_simp [hpos_p.ne']
        have hrew2 : rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            (L ^ 2 / rpow (n * L ^ 2) (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))) =
            rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              (L ^ 2 *
                (rpow (n * L ^ 2) (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))⁻¹) := by
                ring
        linarith only [h1, hrew1, hrew2]
      have hgt2 : L ^ 2 < (Cshell * rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
          minimaxRadius n L α β (w s)) ^ 2 := by
        have h1 : rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate ≤
            Cshell ^ 2 * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              (minimaxRadius n L α β (w s)) ^ 2 := by
          have ha := mul_le_mul_of_nonneg_left hmr
            (mul_nonneg (sq_nonneg Cshell) (rpow_nonneg hT1_pos (2 *
              harmonicMean s / (4 * harmonicMean s + (d : ℝ)))))
          have hb := mul_le_mul_of_nonneg_right hCshell_ge_inv
            (mul_nonneg (rpow_nonneg hT1_pos (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))
              (mul_nonneg hcRate_pos.le hrate_pos.le))
          have hrew : 1 / cRate *
            (rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * (cRate * rate)) =
              rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate := by
                field_simp [hcRate_pos.ne']
          linarith only [ha, hb, hrew]
        have hrew : (Cshell * rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            minimaxRadius n L α β (w s)) ^ 2 =
            Cshell ^ 2 * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              (minimaxRadius n L α β (w s)) ^ 2 := by rw [mul_pow, mul_pow, hpow_sq]
        linarith only [hgt, h1, hrew]
      linarith only [hρ_le_Lsq, hgt2]
    · -- Main regime `Real.sqrt T1 ≤ n * L ^ 2`
      push Not at hmid
      have hrtT1_pos : 0 < Real.sqrt T1 := Real.sqrt_pos.mpr hT1_pos
      have hratio_ge1 : 1 ≤ n * L ^ 2 / Real.sqrt T1 := (one_le_div hrtT1_pos).mpr hmid
      let Λ : ℝ :=
        rpow (n * L ^ 2 / Real.sqrt T1) (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))
      have hΛ_ge1 : 1 ≤ Λ := by
        dsimp only [Λ]; rw [← one_rpow _]
        exact rpow_le_rpow zero_lt_one hratio_ge1 (div_nonneg (by
          linarith only [hsbar_pos]) hden_pos.le)
      have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
      have hpick : ∀ r : Fin d, ∃ mr : ℕ, rpow (dyadicB mr) (s r) ≤ Λ ∧
        Λ < rpow (dyadicB (mr + 1)) (s r) :=
        fun r => exists_max_dyadicB_le (hs r) hΛ_ge1
      choose m hm using hpick
      -- Bound `2^{anisoS m} ≤ 2^d * Λ^{d / (2 sbar)}`
      have h2S_le : (2 : ℝ) ^ (anisoS m) ≤ (2 : ℝ) ^ d * rpow Λ ((d : ℝ) / (2 * harmonicMean s)) :=
        by
        have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
          (fun r _ => (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m r)))
          (fun r _ => two_pow_le_of_dyadicB_rpow_le (hs r) hΛ_ge1 (hm r).1)
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, finset_prod_rpow _ hΛ_pos] at hprod
        have hsum : (∑ r : Fin d, 1 / (2 * s r)) = (d : ℝ) / (2 * harmonicMean s) := by
          have : (∑ r : Fin d, 1 / (2 * s r)) = (1 / 2 : ℝ) * ∑ r : Fin d, (s r)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [this, sum_inv_eq_div_harmonicMean hd0 hs]; ring
        rw [hsum] at hprod; exact hprod
      -- Deduce `anisoS m ≤ Smax` hence `shellThresh d α m ≤ Tmax ≤ T1`
      have hS_le : anisoS m ≤ Smax := by
        have hΛ_pow_le : rpow Λ ((d : ℝ) / (2 * harmonicMean s)) ≤ (n * L ^ 2) ^ 2 := by
          dsimp only [Λ]
          rw [rpow_mul (div_pos hnL_pos hrtT1_pos)]
          have hexp_le2 : 4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)) *
            ((d : ℝ) / (2 * harmonicMean s)) ≤ 2 := by
            have hrew : 4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)) *
              ((d : ℝ) / (2 * harmonicMean s)) =
                2 * (d : ℝ) / (4 * harmonicMean s + (d : ℝ)) := by
                  field_simp [hsbar_pos.ne', hden_pos.ne']; ring
            rw [hrew, div_le_iff₀ hden_pos]; linarith only [hsbar_pos]
          have hbase_le : n * L ^ 2 / Real.sqrt T1 ≤ n * L ^ 2 :=
            div_le_self hnL_pos.le (by rw [Real.one_le_sqrt]; exact hT1_ge1)
          calc rpow (n * L ^ 2 / Real.sqrt T1) (4 *
            harmonicMean s / (4 * harmonicMean s + (d : ℝ)) * ((d : ℝ) / (2 * harmonicMean s)))
              ≤ rpow (n * L ^ 2 / Real.sqrt T1) 2 := rpow_le_rpow_of_exponent_le hratio_ge1 hexp_le2
            _ ≤ rpow (n * L ^ 2) 2 := rpow_le_rpow (div_pos hnL_pos hrtT1_pos) hbase_le (by
              norm_num)
            _ = (n * L ^ 2) ^ 2 := rpow_two hnL_pos
        have h2S_le2 : (2 : ℝ) ^ (anisoS m) ≤ (2 : ℝ) ^ d * (n * L ^ 2) ^ 2 :=
          h2S_le.trans (mul_le_mul_of_nonneg_left hΛ_pow_le (by positivity))
        have hlog := rlog_le_rlog (pow_pos (by norm_num : (0 : ℝ) < 2) (anisoS m)) h2S_le2
        rw [rlog_pow (by
          norm_num : (0 : ℝ) < 2),
          rlog_mul (pow_pos (by norm_num : (0 : ℝ) < 2) d) (sq_pos_of_pos hnL_pos),
          rlog_pow (by norm_num : (0 : ℝ) < 2), rlog_pow hnL_pos, Nat.cast_ofNat] at hlog
        have hS_real : (anisoS m : ℝ) ≤ (d : ℝ) + 2 * rlog2 (max 1 (n * L ^ 2)) := by
          have hmax_eq : max 1 (n * L ^ 2) = n * L ^ 2 := max_eq_right hnL1
          rw [hmax_eq]; unfold rlog2
          have h1 : (anisoS m : ℝ) * rlog 2 ≤
            ((d : ℝ) + 2 * (rlog (n * L ^ 2) / rlog 2)) * rlog 2 := by
            have hrew : ((d : ℝ) + 2 * (rlog (n * L ^ 2) / rlog 2)) * rlog 2 =
                (d : ℝ) * rlog 2 + 2 * rlog (n * L ^ 2) := by field_simp [rlog_two_pos.ne']
            linarith only [hlog, hrew]
          exact le_of_mul_le_mul_right h1 rlog_two_pos
        have hceil : 2 * rlog2 (max 1 (n * L ^ 2)) ≤
          (Nat.ceil (2 * rlog2 (max 1 (n * L ^ 2))) : ℝ) :=
          Nat.le_ceil _
        have hle_cast : (anisoS m : ℝ) ≤ (Smax : ℝ) := by
          dsimp only [Smax]; rw [Nat.cast_add]; linarith only [hS_real, hceil]
        exact_mod_cast hle_cast
      have ht_le_T1 : shellThresh d α m ≤ T1 := (shellThresh_mono_S hd hα0 hS_le).trans hT1_geT
      -- Outer tail bound outside `anisoQ m`
      have htail : ∀ k ∉ anisoQ m, Λ ≤ w s k := fun k hk => by
        have hex : ∃ r : Fin d, k r ∉ dyadicC (m r) := by
          by_contra hall; push Not at hall; exact hk (Fintype.mem_piFinset.mpr hall)
        rcases hex with ⟨r0, hr0⟩
        have hbase := dyadicB_succ_le_of_not_mem_dyadicC (m r0) hr0
        have hpow := rpow_le_rpow (dyadicB_pos (m r0 + 1)) hbase (hs r0).le
        exact (hm r0).2.le.trans (hpow.trans ((le_anisoMaxWeight hd0 s k r0).trans (hw_ge s hs k)))
      have hμ := sum_sq_block_ge_of_mem_H1 (fun k => zero_le_one.trans (hw1 k)) hΛ_pos htail hθ
      -- Evaluate `L² / Λ` and `√(|Q_m| t_m) / n` in terms of `T1^{2 s̄/(4 s̄+d)} * rate`
      have hL_div_Λ : L ^ 2 / Λ =
        rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate := by
        rw [hrate_eq]; dsimp only [Λ]
        rw [div_rpow hnL_pos hrtT1_pos, ← rpow_half_eq_sqrt hT1_pos, rpow_mul hT1_pos,
          show (1 / 2 : ℝ) * (4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) =
            2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)) by ring,
          rpow_neg hnL_pos]
        field_simp [(rpow_pos hnL_pos _).ne', (rpow_pos hT1_pos _).ne']
      have hQ_le : ((anisoQ m).card : ℝ) ≤ (8 : ℝ) ^ d * rpow Λ ((d : ℝ) / (2 * harmonicMean s)) :=
        by
        calc ((anisoQ m).card : ℝ)
            ≤ (4 : ℝ) ^ d * ((anisoR m).card : ℝ) := card_anisoQ_le m
          _ = (4 : ℝ) ^ d * (2 : ℝ) ^ (anisoS m) := by rw [card_anisoR m]; push_cast; rfl
          _ ≤ (4 : ℝ) ^ d * ((2 : ℝ) ^ d * rpow Λ ((d : ℝ) / (2 * harmonicMean s))) :=
              mul_le_mul_of_nonneg_left h2S_le (by positivity)
          _ = (8 : ℝ) ^ d * rpow Λ ((d : ℝ) / (2 * harmonicMean s)) := by
              rw [← mul_assoc, ← mul_pow]; norm_num
      have hrt_Qt : Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) / n ≤
          rpow 8 ((d : ℝ) / 2) * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            rate := by
        have hprod_le : ((anisoQ m).card : ℝ) * shellThresh d α m ≤
            (8 : ℝ) ^ d * (rpow Λ ((d : ℝ) / (2 * harmonicMean s)) * T1) := by
          have h1 := mul_le_mul hQ_le ht_le_T1
            (rlog_two_pos.le.trans (shellThresh_ge_rlog_two hd hα0 hα1 m))
            (mul_nonneg (by positivity) (rpow_nonneg hΛ_pos _))
          linarith only [h1]
        have hrt := Real.sqrt_le_sqrt hprod_le
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ d),
          ← rpow_half_eq_sqrt (pow_pos (by norm_num : (0 : ℝ) < 8) d),
          ← rpow_natCast (by norm_num : (0 : ℝ) < 8) d,
          rpow_mul (by norm_num : (0 : ℝ) < 8),
          show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring,
          ← rpow_half_eq_sqrt (mul_pos (rpow_pos hΛ_pos _) hT1_pos),
          mul_rpow (rpow_pos hΛ_pos _) hT1_pos, rpow_mul hΛ_pos] at hrt
        have hterm_eq : rpow Λ ((d : ℝ) / (2 * harmonicMean s) * (1 / 2)) * rpow T1 (1 / 2) / n =
            rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate := by
          rw [hrate_eq]; dsimp only [Λ]
          rw [rpow_mul (div_pos hnL_pos hrtT1_pos), div_rpow hnL_pos hrtT1_pos,
            ← rpow_half_eq_sqrt hT1_pos, rpow_mul hT1_pos]
          have hexp1 : 4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)) *
            ((d : ℝ) / (2 * harmonicMean s) * (1 / 2)) =
              1 - 4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)) := by
            field_simp [hsbar_pos.ne', hden_pos.ne']; ring
          have hexp2 : (1 / 2 : ℝ) -
            (1 / 2 : ℝ) * (1 - 4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) =
              2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)) := by
            field_simp [hden_pos.ne']; ring
          rw [hexp1, rpow_sub hnL_pos, rpow_one hnL_pos, rpow_neg hnL_pos]
          have hT_comb : rpow T1 (1 / 2) /
            rpow T1 ((1 / 2 : ℝ) * (1 - 4 * harmonicMean s / (4 * harmonicMean s + (d : ℝ)))) =
              rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) := by
            rw [← rpow_sub hT1_pos, hexp2]
          rw [← hT_comb]
          field_simp [hn.ne', (rpow_pos hnL_pos _).ne', (rpow_pos hT1_pos _).ne']
        have hdiv := div_le_div_of_nonneg_right hrt hn.le
        rw [mul_div_assoc, hterm_eq] at hdiv
        linarith only [hdiv]
      refine shellRegion_typeII_at hd hn hα0 hα1 hβ0 m θ ?_
      have hρ_sq_ge : (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) *
          rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate ≤
          (Cshell * rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            minimaxRadius n L α β (w s)) ^ 2 := by
        have hrew : (Cshell * rpow T1 (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
            minimaxRadius n L α β (w s)) ^ 2 =
            Cshell ^ 2 * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              (minimaxRadius n L α β (w s)) ^ 2 := by rw [mul_pow, mul_pow, hpow_sq]
        rw [hrew]
        have h1 := mul_le_mul_of_nonneg_left hmr
          (mul_nonneg (sq_nonneg Cshell) (rpow_nonneg hT1_pos (2 *
            harmonicMean s / (4 * harmonicMean s + (d : ℝ)))))
        have h2 := mul_le_mul_of_nonneg_right hCshell_sq
          (mul_nonneg (rpow_nonneg hT1_pos (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))))
            (mul_nonneg hcRate_pos.le hrate_pos.le))
        have hassoc : Cshell ^ 2 *
          (rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * (cRate * rate)) =
            Cshell ^ 2 * rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
              (cRate * rate) := by ring
        have hcancel : (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate *
            (rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * (cRate * rate)) =
            (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) *
              rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate := by
          rw [show (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate *
              (rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * (cRate * rate)) =
              (cRate / cRate) * ((1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) *
                rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate) by ring,
            div_self hcRate_pos.ne', one_mul]
        linarith only [h1, h2, hassoc, hcancel]
      have hterm2 := mul_le_mul_of_nonneg_left hrt_Qt (cShellBase_pos d hα0 hα1 hβ0).le
      have hdist : (1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) *
          rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate =
          rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate +
          cShellBase d α β * (rpow 8 ((d : ℝ) / 2) *
            rpow T1 (2 * harmonicMean s / (4 * harmonicMean s + (d : ℝ))) * rate) := by ring
      linarith only [hμ, hL_div_Λ, hρ_sq_ge, hterm2, hdist]

/-- Helper for L8.3(2): explicit log-log upper bound on `Tmax`. -/
lemma shell_Tmax_le_loglog {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        let Smax : ℕ := d + Nat.ceil (2 * rlog2 (max 1 (n * L ^ 2)))
        let Tmax : ℝ := rlog (((((Smax + 1 : ℕ) : ℝ) * ((Smax + 2 : ℕ) : ℝ)) *
          (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ)) / α)
        max 1 Tmax ≤ K * (1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2)))) := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlα_pos : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  let A_const : ℝ := (d : ℝ) + 4 + 2 / rlog 2
  have hA_ge1 : 1 ≤ A_const := by
    have : 0 < 2 / rlog 2 := div_pos (by norm_num) rlog_two_pos
    dsimp only [A_const]; linarith only [hd1, this]
  let K : ℝ := 1 + rlog (1 / α) + 3 * (d : ℝ) * (rlog (rexp 1 * A_const) + 2) + 2 * rlog A_const + 3
  refine ⟨K, ?_, ?_⟩
  · have h1 : 0 ≤ rlog (rexp 1 * A_const) := rlog_nonneg (by
      nlinarith only [two_lt_rexp_one, hA_ge1])
    have h2 : 0 ≤ rlog A_const := rlog_nonneg hA_ge1
    have h3 : 0 ≤ 3 * (d : ℝ) * (rlog (rexp 1 * A_const) + 2) :=
      mul_nonneg (by linarith only [hd_pos]) (by linarith only [h1])
    dsimp only [K]; linarith only [hlα_pos, h2, h3]
  · intro n L hn hL Smax Tmax
    let u : ℝ := max 0 (rlog (n * L ^ 2))
    have hu_nn : 0 ≤ u := le_max_left 0 _
    have hlu_nn : 0 ≤ rlog (1 + u) := rlog_nonneg (by linarith only [hu_nn])
    have hSmax_le : (Smax : ℝ) + 2 ≤ A_const * (1 + u) := by
      have hceil_lt : (Nat.ceil (2 * rlog2 (max 1 (n * L ^ 2))) : ℝ) ≤
        2 * rlog2 (max 1 (n * L ^ 2)) + 1 := by
        have hnn : 0 ≤ 2 * rlog2 (max 1 (n * L ^ 2)) :=
          mul_nonneg (by norm_num) (div_nonneg (rlog_nonneg (le_max_left 1 _)) rlog_two_pos.le)
        exact (Nat.ceil_lt_add_one hnn).le
      have hlog_max : rlog (max 1 (n * L ^ 2)) = u := by
        by_cases h1 : 1 ≤ n * L ^ 2
        · rw [max_eq_right h1]; dsimp only [u]; rw [max_eq_right (rlog_nonneg h1)]
        · push Not at h1
          rw [max_eq_left h1.le, rlog_one]; dsimp only [u]
          have hneg : rlog (n * L ^ 2) ≤ 0 := by
            rw [← rlog_one]; exact rlog_le_rlog (mul_pos hn (sq_pos_of_pos hL)) h1.le
          rw [max_eq_left hneg]
      have hr2 : 2 * rlog2 (max 1 (n * L ^ 2)) = (2 / rlog 2) * u := by
        unfold rlog2; rw [hlog_max]; ring
      have hS_cast : (Smax : ℝ) = (d : ℝ) + (Nat.ceil (2 * rlog2 (max 1 (n * L ^ 2))) : ℝ) := by
        dsimp only [Smax]; rw [Nat.cast_add]
      have h2r_pos : 0 < 2 / rlog 2 := div_pos (by norm_num) rlog_two_pos
      have hbound : (d : ℝ) + (2 / rlog 2) * u + 3 ≤ A_const * (1 + u) := by
        dsimp only [A_const]; nlinarith only [hu_nn, hd1, h2r_pos]
      linarith only [hS_cast, hceil_lt, hr2, hbound]
    have hTmax_le : Tmax ≤ K * (1 + (d : ℝ) * rlog (1 + u)) := by
      have hS1_pos : (0 : ℝ) < ((Smax + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Smax
      have hS2_pos : (0 : ℝ) < ((Smax + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Smax + 1)
      have hC_pos : (0 : ℝ) < (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ Smax + d - 1)
      have hT_split : Tmax = rlog (1 / α) + rlog ((Smax + 1 : ℕ) : ℝ) +
          rlog ((Smax + 2 : ℕ) : ℝ) + rlog (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ) := by
        dsimp only [Tmax]
        rw [show ((((Smax + 1 : ℕ) : ℝ) * ((Smax + 2 : ℕ) : ℝ)) *
          (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ)) / α =
          (1 / α) *
            (((Smax + 1 : ℕ) : ℝ) *
            (((Smax + 2 : ℕ) : ℝ) * (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ))) by ring]
        rw [rlog_mul (div_pos zero_lt_one hα0) (mul_pos hS1_pos (mul_pos hS2_pos hC_pos)),
          rlog_mul hS1_pos (mul_pos hS2_pos hC_pos), rlog_mul hS2_pos hC_pos]; ring
      have hS2_le : ((Smax + 2 : ℕ) : ℝ) ≤ A_const * (1 + u) := by
        rw [Nat.cast_add, Nat.cast_ofNat]; exact hSmax_le
      have hS1_le : ((Smax + 1 : ℕ) : ℝ) ≤ A_const * (1 + u) := by
        have : ((Smax + 1 : ℕ) : ℝ) ≤ ((Smax + 2 : ℕ) : ℝ) := by exact_mod_cast (by
          omega : Smax + 1 ≤ Smax + 2)
        exact this.trans hS2_le
      have hlS1 : rlog ((Smax + 1 : ℕ) : ℝ) ≤ rlog A_const + rlog (1 + u) := by
        have h1 := rlog_le_rlog hS1_pos hS1_le
        rwa [rlog_mul (lt_of_lt_of_le zero_lt_one hA_ge1) (by linarith only [hu_nn])] at h1
      have hlS2 : rlog ((Smax + 2 : ℕ) : ℝ) ≤ rlog A_const + rlog (1 + u) := by
        have h1 := rlog_le_rlog hS2_pos hS2_le
        rwa [rlog_mul (lt_of_lt_of_le zero_lt_one hA_ge1) (by linarith only [hu_nn])] at h1
      have hlC : rlog (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ) ≤
          (d : ℝ) * (rlog (rexp 1 * A_const) + rlog (1 + u)) := by
        by_cases hd_eq1 : d = 1
        · subst hd_eq1
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, rlog_one, one_mul]
          exact add_nonneg (rlog_nonneg (by nlinarith only [two_lt_rexp_one, hA_ge1])) hlu_nn
        · have hd2 : 1 ≤ d - 1 := by omega
          have hcb := nat_choose_upper_bound (M := Smax + d - 1) (d := d - 1) hd2
          have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd2
          have hdm1_ge1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd2
          have hratio : rexp 1 * ((Smax + d - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤
              rexp 1 * (A_const * (1 + u)) := by
            have hnum : ((Smax + d - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (A_const * (1 + u)) := by
              have hle1 : ((Smax + d - 1 : ℕ) : ℝ) = (Smax : ℝ) + ((d - 1 : ℕ) : ℝ) := by
                have : Smax + d - 1 = Smax + (d - 1) := by omega
                rw [this, Nat.cast_add]
              have hS_leA : (Smax : ℝ) ≤ A_const * (1 + u) - 2 := by linarith only [hSmax_le]
              have hA1 : 1 ≤ A_const * (1 + u) := by nlinarith only [hA_ge1, hu_nn]
              have hA_d : (d : ℝ) ≤ A_const * (1 + u) := by
                have h2r_pos : 0 < 2 / rlog 2 := div_pos (by norm_num) rlog_two_pos
                have : (d : ℝ) ≤ A_const := by dsimp only [A_const]; linarith only [h2r_pos]
                nlinarith only [this, hu_nn]
              rw [hle1]
              by_cases hdm2 : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ)
              · nlinarith only [hS_leA, hA_d, hdm2, hA1]
              · have hdm_eq1 : ((d - 1 : ℕ) : ℝ) = 1 := by
                  have : d - 1 = 1 := by
                    have hlt : (d - 1 : ℕ) < 2 := by
                      by_contra hge; push Not at hge
                      have : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hge
                      linarith only [hdm2, this]
                    omega
                  exact_mod_cast this
                rw [hdm_eq1, one_mul]; linarith only [hS_leA]
            rw [div_le_iff₀ hdm1_pos]
            have hmul := mul_le_mul_of_nonneg_left hnum (rexp_nonneg 1)
            linarith only [hmul]
          have hpow_le : (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ) ≤
              (rexp 1 * (A_const * (1 + u))) ^ (d - 1) :=
            hcb.trans
              (pow_le_pow_left₀
              (div_nonneg (mul_nonneg (rexp_nonneg 1) (Nat.cast_nonneg _)) hdm1_pos.le) hratio _)
          have h1 := (rlog_le_rlog hC_pos hpow_le).trans_eq
            (rlog_pow (mul_pos (rexp_pos 1) (mul_pos (lt_of_lt_of_le zero_lt_one hA_ge1) (by
              linarith only [hu_nn]))) (d - 1))
          have hsplit : rlog (rexp 1 * (A_const * (1 + u))) =
            rlog (rexp 1 * A_const) + rlog (1 + u) := by
            rw [← mul_assoc,
              rlog_mul (mul_pos (rexp_pos 1) (lt_of_lt_of_le zero_lt_one hA_ge1)) (by
              linarith only [hu_nn])]
          rw [hsplit] at h1
          have hdm_le_d : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
          have hnn_sum : 0 ≤ rlog (rexp 1 * A_const) + rlog (1 + u) :=
            add_nonneg (rlog_nonneg (by nlinarith only [two_lt_rexp_one, hA_ge1])) hlu_nn
          exact h1.trans (mul_le_mul_of_nonneg_right hdm_le_d hnn_sum)
      have hsum_T : Tmax ≤ rlog (1 / α) + 2 * rlog A_const + (d : ℝ) * rlog (rexp 1 * A_const) +
          ((d : ℝ) + 2) * rlog (1 + u) := by linarith only [hT_split, hlS1, hlS2, hlC]
      have hd2_le : ((d : ℝ) + 2) * rlog (1 + u) ≤ 3 * (d : ℝ) * rlog (1 + u) := by
        nlinarith only [hd1, hlu_nn]
      have hK_ge3 : 3 ≤ K := by
        have h1 : 0 ≤ rlog (rexp 1 * A_const) := rlog_nonneg (by
          nlinarith only [two_lt_rexp_one, hA_ge1])
        have h2 : 0 ≤ rlog A_const := rlog_nonneg hA_ge1
        dsimp only [K]; nlinarith only [hlα_pos, h1, h2, hd1]
      have hbase_le : rlog (1 / α) + 2 * rlog A_const + (d : ℝ) * rlog (rexp 1 * A_const) ≤ K := by
        have h1 : 0 ≤ rlog (rexp 1 * A_const) := rlog_nonneg (by
          nlinarith only [two_lt_rexp_one, hA_ge1])
        dsimp only [K]; nlinarith only [hd1, h1]
      have hterm_u : 3 * (d : ℝ) * rlog (1 + u) ≤ K * ((d : ℝ) * rlog (1 + u)) := by
        have hnn : 0 ≤ (d : ℝ) * rlog (1 + u) := mul_nonneg hd_pos.le hlu_nn
        have := mul_le_mul_of_nonneg_right hK_ge3 hnn
        linarith only [this]
      linarith only [hsum_T, hd2_le, hbase_le, hterm_u]
    refine max_le ?_ hTmax_le
    have hK1 : 1 ≤ K := by
      have h1 : 0 ≤ rlog (rexp 1 * A_const) := rlog_nonneg (by
        nlinarith only [two_lt_rexp_one, hA_ge1])
      have h2 : 0 ≤ rlog A_const := rlog_nonneg hA_ge1
      dsimp only [K]; nlinarith only [hlα_pos, h1, h2, hd1]
    have hge1 : 1 ≤ 1 + (d : ℝ) * rlog (1 + u) := by linarith only [mul_nonneg hd_pos.le hlu_nn]
    nlinarith only [hK1, hge1]

/-- Helper for L8.3(3): exact `d`-independent large-`s` collapse at `m = 0` for BOTH Def (Max) and
Def (B). -/
lemma shellRegion_large_s_collapse {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (_hβ1 : β < 1) (hαβ : α + β < 1) :
    ∃ C_large : ℝ, 1 < C_large ∧
      ∀ (d : ℕ) (_hd : 1 ≤ d) (n L : ℝ), 0 < n → 0 < L →
        ∀ (w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ),
          (∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → w s 0 = 1 ∧ ∀ k, anisoMaxWeight s k ≤ w s k) →
          ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
            (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) ∨
              ∀ r : Fin d, rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s r) →
            ∀ θ ∈ H1Centered (w s) L (C_large * minimaxRadius n L α β (w s)),
              seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β := by
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hrt2δ : 0 < Real.sqrt (2 * leCamDelta α β) := Real.sqrt_pos.mpr (by linarith only [hδ])
  have hl2α : 0 < rlog (2 / α) := rlog_pos (by rw [one_lt_div hα0]; linarith only [hα1])
  let C_num : ℝ :=
    Real.sqrt (2 * leCamDelta α β) + 4 * Real.sqrt (rlog (2 / α)) + 4 * rlog (2 / α) +
      4 / Real.sqrt β + 32 / β
  have hCnum_pos : 0 < C_num := by
    have h1 : 0 ≤ 4 * Real.sqrt (rlog (2 / α)) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ 4 / Real.sqrt β := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ 32 / β := div_nonneg (by norm_num) hβ0.le
    dsimp only [C_num]; linarith only [hrt2δ, hl2α, h1, h2, h3]
  let C_large : ℝ := Real.sqrt (C_num / Real.sqrt (2 * leCamDelta α β)) + 1
  refine ⟨C_large,
    by dsimp only [C_large]; linarith only [Real.sqrt_pos.mpr (div_pos hCnum_pos hrt2δ)], ?_⟩
  intro d hd n L hn hL w hw s hs hcond θ hθ
  have hd0 : 0 < d := by omega
  have hw0 : w s 0 = 1 := (hw s hs).1
  have hw_ge : ∀ k, anisoMaxWeight s k ≤ w s k := (hw s hs).2
  have hw1 : ∀ k, 1 ≤ w s k :=
    fun k => (one_le_anisoMaxWeight hd0 (fun r => (hs r).le) k).trans (hw_ge k)
  have hC_gt1 : 1 < C_large := by
    dsimp only [C_large]; linarith only [Real.sqrt_pos.mpr (div_pos hCnum_pos hrt2δ)]
  have hC_sq : C_num / Real.sqrt (2 * leCamDelta α β) ≤ C_large ^ 2 := by
    have hq_nn : 0 ≤ C_num / Real.sqrt (2 * leCamDelta α β) := (div_pos hCnum_pos hrt2δ).le
    have h1 : Real.sqrt (C_num / Real.sqrt (2 * leCamDelta α β)) ≤ C_large := by
      dsimp only [C_large]; linarith only []
    calc C_num / Real.sqrt (2 * leCamDelta α β)
        = (Real.sqrt (C_num / Real.sqrt (2 * leCamDelta α β))) ^ 2 := (Real.sq_sqrt hq_nn).symm
      _ ≤ C_large ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  by_cases hsmall : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β)
  · -- `minimaxRadius = L`, so `H1Centered (w s) L (C_large * L) = ∅`
    have hge_L : L ≤ minimaxRadius n L α β (w s) := by
      refine minimaxRadius_ge_of_block_le_cam hn hL hα0 hβ0 hαβ hw1
        (Finset.singleton_nonempty (0 : Fin d → ℤ)) hL le_rfl
        (fun k hk => by rw [Finset.mem_singleton.mp hk, hw0, one_mul]) ?_
      simp only [Finset.card_singleton, Nat.cast_one, mul_one]
      refine (min_le_left _ _).trans ?_
      have hsq : (n * L ^ 2) ^ 2 ≤ 2 * leCamDelta α β := by
        calc (n * L ^ 2) ^ 2 ≤ (Real.sqrt (2 * leCamDelta α β)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hn.le (sq_nonneg L)) hsmall.le 2
          _ = 2 * leCamDelta α β := Real.sq_sqrt (by linarith only [hδ])
      have hrew : n ^ 2 * L ^ 4 / 2 = (n * L ^ 2) ^ 2 / 2 := by ring
      linarith only [hsq, hrew]
    have hθ_l2 : l2Sq θ ≤ ENNReal.ofReal (L ^ 2) :=
      (tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
        (by nlinarith only [hw1 k, sq_nonneg (θ k)])).trans hθ.1
    have hle_L2 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp (hθ.2.trans hθ_l2)
    have hgt_L2 : L ^ 2 < (C_large * minimaxRadius n L α β (w s)) ^ 2 := by
      have h1 : L < C_large * minimaxRadius n L α β (w s) := by
        calc L < C_large * L := lt_mul_of_one_lt_left hL hC_gt1
          _ ≤ C_large * minimaxRadius n L α β (w s) := mul_le_mul_of_nonneg_left hge_L (by
            linarith only [hC_gt1])
      exact pow_lt_pow_left₀ h1 hL.le (by norm_num)
    exfalso; linarith only [hle_L2, hgt_L2]
  · push Not at hsmall
    have hs_ge : ∀ r : Fin d, rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s r :=
      hcond.resolve_left (not_lt.mpr hsmall)
    -- Lower bound `(minimaxRadius)² ≥ √(2 δ) / n` on `B = {0}`
    let ρ0 : ℝ := Real.sqrt (Real.sqrt (2 * leCamDelta α β) / n)
    have hρ0_pos : 0 < ρ0 := Real.sqrt_pos.mpr (div_pos hrt2δ hn)
    have hρ0_sq : ρ0 ^ 2 = Real.sqrt (2 * leCamDelta α β) / n := Real.sq_sqrt (div_pos hrt2δ hn).le
    have hρ0_L : ρ0 ≤ L := by
      have h1 : Real.sqrt (2 * leCamDelta α β) / n ≤ L ^ 2 := (div_le_iff₀ hn).mpr (by
        linarith only [hsmall])
      calc ρ0 = Real.sqrt (Real.sqrt (2 * leCamDelta α β) / n) := rfl
        _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt h1
        _ = L := Real.sqrt_sq hL.le
    have hmr_lb : Real.sqrt (2 * leCamDelta α β) / n ≤ (minimaxRadius n L α β (w s)) ^ 2 := by
      have hge := minimaxRadius_ge_of_block_le_cam hn hL hα0 hβ0 hαβ hw1
        (Finset.singleton_nonempty (0 : Fin d → ℤ)) hρ0_pos hρ0_L
        (fun k hk => by
          rw [Finset.mem_singleton.mp hk, hw0, one_mul, hρ0_sq]
          exact (div_le_iff₀ hn).mpr (by linarith only [hsmall]))
        (by
          simp only [Finset.card_singleton, Nat.cast_one, mul_one]
          refine (min_le_left _ _).trans ?_
          rw [show n ^ 2 * ρ0 ^ 4 / 2 = (n * ρ0 ^ 2) ^ 2 / 2 by ring, hρ0_sq,
            mul_div_cancel₀ _ hn.ne', Real.sq_sqrt (by linarith only [hδ])]
          linarith only [])
      calc Real.sqrt (2 * leCamDelta α β) / n = ρ0 ^ 2 := hρ0_sq.symm
        _ ≤ (minimaxRadius n L α β (w s)) ^ 2 := pow_le_pow_left₀ hρ0_pos.le hge 2
    -- Evaluate `shellRegion` at `m = 0` (`anisoQ 0 = {0}`, `shellThresh d α 0 = rlog (2 / α)`)
    have hQ0 : anisoQ (0 : Fin d → ℕ) = {0} := by
      ext k
      simp only [anisoQ, Fintype.mem_piFinset, Pi.zero_apply, mem_dyadicC_zero,
        Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h r => by rw [h]; rfl⟩
    have hQ0_card : ((anisoQ (0 : Fin d → ℕ)).card : ℝ) = 1 := by rw [hQ0]; simp
    have htail : ∀ k ∉ anisoQ (0 : Fin d → ℕ),
      n * L ^ 2 / Real.sqrt (2 * leCamDelta α β) ≤ w s k := by
      intro k hk
      rw [hQ0, Finset.mem_singleton] at hk
      have hex : ∃ r : Fin d, k r ≠ 0 := by
        by_contra hall; push Not at hall; exact hk (funext hall)
      rcases hex with ⟨r0, hr0⟩
      have h1 : (2 : ℝ) ≤ 1 + ((k r0).natAbs : ℝ) ^ 2 := by
        have hpos : (1 : ℝ) ≤ ((k r0).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hr0
        nlinarith only [hpos]
      have hpow1 : rpow 2 (s r0) ≤ rpow (1 + ((k r0).natAbs : ℝ) ^ 2) (s r0) :=
        rpow_le_rpow (by norm_num) h1 (hs r0).le
      have hpow2 : n * L ^ 2 / Real.sqrt (2 * leCamDelta α β) ≤ rpow 2 (s r0) := by
        have hratio_pos : 0 < n * L ^ 2 / Real.sqrt (2 * leCamDelta α β) :=
          div_pos (mul_pos hn (sq_pos_of_pos hL)) hrt2δ
        have hlog := mul_le_mul_of_nonneg_right (hs_ge r0) rlog_two_pos.le
        unfold rlog2 at hlog
        rw [div_mul_cancel₀ _ rlog_two_pos.ne'] at hlog
        have hexp := rexp_mono hlog
        rwa [rexp_rlog hratio_pos, ← rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
      exact hpow2.trans (hpow1.trans ((le_anisoMaxWeight hd0 s k r0).trans (hw_ge k)))
    have hμ := sum_sq_block_ge_of_mem_H1 (fun k => zero_le_one.trans (hw1 k))
      (div_pos (mul_pos hn (sq_pos_of_pos hL)) hrt2δ) htail hθ
    have htail_eq : L ^ 2 / (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) =
      Real.sqrt (2 * leCamDelta α β) / n := by
      field_simp [hn.ne', (sq_pos_of_pos hL).ne', hrt2δ.ne']
    rw [htail_eq] at hμ
    have hρ_ge : C_num / n ≤ (C_large * minimaxRadius n L α β (w s)) ^ 2 := by
      rw [mul_pow]
      have h1 := mul_le_mul hC_sq hmr_lb (div_pos hrt2δ hn).le (sq_nonneg C_large)
      have hrew : C_num / Real.sqrt (2 * leCamDelta α β) * (Real.sqrt (2 * leCamDelta α β) / n) =
        C_num / n := by
        field_simp [hrt2δ.ne', hn.ne']
      linarith only [h1, hrew]
    let τ0 : ℝ :=
      (2 / n) *
      (Real.sqrt (((anisoQ (0 : Fin d → ℕ)).card : ℝ) * shellThresh d α 0) + shellThresh d α 0)
    have hsub : (shellRegion d n α)ᶜ ⊆ {y | quadStat n (anisoQ (0 : Fin d → ℕ)) y ≤ τ0} := by
      intro y hy
      simp only [Set.mem_compl_iff, shellRegion, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
        not_le] at hy
      exact (hy 0).le
    refine ((seqMeasure n θ).mono hsub).trans ?_
    have hτ0_eq : 2 * τ0 = (4 * Real.sqrt (rlog (2 / α)) + 4 * rlog (2 / α)) / n := by
      dsimp only [τ0]; rw [hQ0_card, one_mul, shellThresh_zero hd hα0]; ring
    have hsum_eq : (C_num - Real.sqrt (2 * leCamDelta α β)) / n =
        2 * τ0 + 4 * Real.sqrt ((anisoQ (0 : Fin d → ℕ)).card : ℝ) / (Real.sqrt β * n) +
          32 / (β * n) := by
      rw [hτ0_eq, hQ0_card, Real.sqrt_one]; dsimp only [C_num]; ring
    have hμ_ge : 2 * τ0 + 4 * Real.sqrt ((anisoQ (0 : Fin d → ℕ)).card : ℝ) / (Real.sqrt β * n) +
      32 / (β * n) ≤
        ∑ k ∈ anisoQ (0 : Fin d → ℕ), (θ k) ^ 2 := by
      have hdiff : (C_num - Real.sqrt (2 * leCamDelta α β)) / n =
        C_num / n - Real.sqrt (2 * leCamDelta α β) / n := by
        ring
      linarith only [hμ, hρ_ge, hsum_eq, hdiff]
    have hτ0_nn : 0 ≤ τ0 := mul_nonneg (div_nonneg (by norm_num) hn.le)
      (add_nonneg (Real.sqrt_nonneg _) (by rw [shellThresh_zero hd hα0]; exact hl2α.le))
    have h2_nn : 0 ≤ 32 / (β * n) := div_nonneg (by norm_num) (mul_pos hβ0 hn).le
    have h3_nn : 0 ≤ 4 * Real.sqrt ((anisoQ (0 : Fin d → ℕ)).card : ℝ) / (Real.sqrt β * n) :=
      div_nonneg (mul_nonneg (by
        norm_num) (Real.sqrt_nonneg _)) (mul_pos (Real.sqrt_pos.mpr hβ0) hn).le
    exact noncentral_chi2_typeII hn θ (anisoQ_nonempty 0) hβ0 hτ0_nn
      (by linarith only [hμ_ge, h2_nn, h3_nn])
      (by linarith only [hμ_ge, hτ0_nn, h3_nn])
      (by linarith only [hμ_ge, hτ0_nn, h2_nn])

/-- **Lemma L8.3 (Single Infinite-Horizon Shell-Stratified Test on `𝒮 = (0, ∞)^d`):**
1. Type I `≤ α` for all `d ≥ 1, n > 0`.
2. Universal sub-Gaussian domination `t_m ≤ (log(1/α) + d + 4) 2^{S(m)} ≤ (log(1/α) + d + 4) |Q_m|`.
3. Uniform adaptive penalty `C_shell * T_max^{s̄/(4 s̄+d)} ≤ C'_shell * (1 + d log(1 + log_+(n
L²)))^{s̄/(4 s̄+d)}`
   for BOTH Def (Max) and Def (B), ALL `n > 0, L > 0`, and ALL `s ∈ (0, ∞)^d`.
4. Exact `d`-independent large-`s` collapse to `O_{α,β}(1)` when `min_r s_r ≥ log₂(n L² / √(2δ))`
or `n L² < √(2δ)`. -/
theorem shell_stratified_test {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    (∀ (d : ℕ) (_hd : 1 ≤ d) (n : ℝ), 0 < n →
      MeasurableSet (shellRegion d n α) ∧
      seqMeasure n 0 (shellRegion d n α) ≤ ENNReal.ofReal α ∧
      ∀ m : Fin d → ℕ,
        shellThresh d α m ≤ (rlog (1 / α) + (d : ℝ) + 4) * (2 : ℝ) ^ (anisoS m) ∧
        (rlog (1 / α) + (d : ℝ) + 4) * (2 : ℝ) ^ (anisoS m) ≤
          (rlog (1 / α) + (d : ℝ) + 4) * ((anisoQ m).card : ℝ)) ∧
    (∀ (d : ℕ) (_hd : 1 ≤ d), ∃ C_shell C'_shell : ℝ, 1 < C_shell ∧ 1 < C'_shell ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        let Smax : ℕ := d + Nat.ceil (2 * rlog2 (max 1 (n * L ^ 2)))
        let Tmax : ℝ := rlog (((((Smax + 1 : ℕ) : ℝ) * ((Smax + 2 : ℕ) : ℝ)) *
          (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ)) / α)
        ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
          (∀ θ ∈ H1Centered (anisoMaxWeight s) L
              (C_shell * rpow (max 1 Tmax) (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                minimaxRadius n L α β (anisoMaxWeight s)),
            seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
          (∀ θ ∈ H1Centered (anisoMaxWeight s) L
              (C'_shell * rpow (1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))))
                  (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                minimaxRadius n L α β (anisoMaxWeight s)),
            seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
          (∀ θ ∈ H1Centered (anisoAddWeight s) L
              (C_shell * rpow (max 1 Tmax) (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                minimaxRadius n L α β (anisoAddWeight s)),
            seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
          (∀ θ ∈ H1Centered (anisoAddWeight s) L
              (C'_shell * rpow (1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))))
                  (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                minimaxRadius n L α β (anisoAddWeight s)),
            seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β)) ∧
    (∃ C_large : ℝ, 1 < C_large ∧
      ∀ (d : ℕ) (_hd : 1 ≤ d) (n L : ℝ), 0 < n → 0 < L →
        ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
          (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) ∨
            ∀ r : Fin d, rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s r) →
          (∀ θ ∈ H1Centered (anisoMaxWeight s) L (C_large *
            minimaxRadius n L α β (anisoMaxWeight s)),
            seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
          (∀ θ ∈ H1Centered (anisoAddWeight s) L (C_large *
            minimaxRadius n L α β (anisoAddWeight s)),
            seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β)) := by
  refine ⟨fun d hd n hn => ⟨measurableSet_shellRegion d n α, shellRegion_typeI hd hn hα0 hα1,
      shellThresh_subgaussian_dom hd hα0 hα1⟩, ?_, ?_⟩
  · intro d hd
    have hd0 : 0 < d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    let cRate : ℝ := (cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4)
    have hcRate_pos : 0 < cRate :=
      mul_pos (div_pos (cLow_pos hαβ) hd_pos) (rpow_pos (by norm_num) _)
    have h2le1 : rpow 2 (-(d : ℝ) / 4) ≤ 1 := by
      rw [← rpow_zero (by norm_num : (0 : ℝ) < 2)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd_pos])
    have hcRate_le1 : cRate ≤ 1 := by
      have h1 : cLow α β / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr ((cLow_lt_one hαβ).le.trans hd1)
      calc cRate = (cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4) := rfl
        _ ≤ 1 * 1 := mul_le_mul h1 h2le1 (rpow_nonneg (by norm_num) _) zero_le_one
        _ = 1 := one_mul 1
    let C_shell : ℝ := Real.sqrt ((1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2)) / cRate) + 1
    obtain ⟨K, hK1, hK⟩ := shell_Tmax_le_loglog hd hα0 hα1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    let C'_shell : ℝ := C_shell * rpow K (1 / 4)
    have hCshell_gt1 : 1 < C_shell := by
      dsimp only [C_shell]
      have hnum : 0 < 1 + cShellBase d α β * rpow 8 ((d : ℝ) / 2) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (cShellBase_pos d hα0 hα1 hβ0).le (rpow_nonneg (by norm_num) _))
      linarith only [Real.sqrt_pos.mpr (div_pos hnum hcRate_pos)]
    have hK14_ge1 : 1 ≤ rpow K (1 / 4) := by
      conv_lhs => rw [← one_rpow (1 / 4)]
      exact rpow_le_rpow zero_lt_one hK1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine ⟨C_shell, C'_shell, hCshell_gt1,
      by dsimp only [C'_shell]; nlinarith only [hCshell_gt1, hK14_ge1], ?_⟩
    intro n L hn hL Smax Tmax s hs
    have hsbar_pos : 0 < harmonicMean s := harmonicMean_pos hd0 hs
    have hden_pos : 0 < 4 * harmonicMean s + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
    have hTmax_bound := hK n L hn hL
    have hll_ge1 : 1 ≤ 1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))) := by
      have hnn : 0 ≤ rlog (1 + max 0 (rlog (n * L ^ 2))) := rlog_nonneg (by
        linarith only [le_max_left 0 (rlog (n * L ^ 2))])
      linarith only [mul_nonneg hd_pos.le hnn]
    have hll_pos : 0 < 1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))) :=
      lt_of_lt_of_le zero_lt_one hll_ge1
    have hexp_le : harmonicMean s / (4 * harmonicMean s + (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hd_pos]
    have hpow_le : C_shell * rpow (max 1 Tmax) (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) ≤
        C'_shell * rpow (1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))))
          (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) := by
      have h1 := rpow_le_rpow (lt_of_lt_of_le zero_lt_one (le_max_left 1 Tmax)) hTmax_bound
        (div_nonneg hsbar_pos.le hden_pos.le)
      rw [mul_rpow hK_pos hll_pos] at h1
      have hK_exp : rpow K (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) ≤ rpow K (1 / 4) :=
        rpow_le_rpow_of_exponent_le hK1 hexp_le
      have h2 : rpow (max 1 Tmax) (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) ≤
          rpow K (1 / 4) * rpow (1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))))
            (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) :=
        h1.trans (mul_le_mul_of_nonneg_right hK_exp (rpow_nonneg hll_pos _))
      dsimp only [C'_shell]
      have hmul := mul_le_mul_of_nonneg_left h2 (by linarith only [hCshell_gt1] : 0 ≤ C_shell)
      linarith only [hmul]
    have hMax_T := shell_test_Tmax_bound hd hα0 hα1 hβ0 hβ1 hαβ hn hL
      (fun _ _ _ => le_rfl) hcRate_pos hcRate_le1
      (fun s' hs' => by
        have hrate := aniso_nonAdaptive_rate hd hn hL hα0 hα1 hβ0 hβ1 hαβ s' hs'
        constructor
        · intro hnL1
          have hlb := (hrate.1 hnL1).1.1
          have h1 : cLow α β / (d : ℝ) ≤ cLow α β := div_le_self (cLow_pos hαβ).le hd1
          have h2 : cRate ≤ cLow α β * rpow 2 (-(d : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h1 (rpow_nonneg (by norm_num) _)
          exact (mul_le_mul_of_nonneg_right h2
            (mul_nonneg (rpow_nonneg hL _) (rpow_nonneg hn _))).trans hlb
        · intro hnL1
          have hlb := (hrate.2 hnL1).1.1
          have h1 : cRate ≤ cLow α β := by
            calc cRate ≤ (cLow α β / (d : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h2le1 (div_nonneg (cLow_pos hαβ).le hd_pos.le)
              _ = cLow α β / (d : ℝ) := mul_one _
              _ ≤ cLow α β := div_le_self (cLow_pos hαβ).le hd1
          exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg L)).trans hlb)
      s hs
    have hAdd_T := shell_test_Tmax_bound hd hα0 hα1 hβ0 hβ1 hαβ hn hL
      (fun s' hs' =>
        anisoMaxWeight_le_anisoAddWeight hd0 (fun r => (hs' r).le)) hcRate_pos hcRate_le1
      (fun s' hs' => by
        have hrate := aniso_nonAdaptive_rate hd hn hL hα0 hα1 hβ0 hβ1 hαβ s' hs'
        constructor
        · intro hnL1; exact (hrate.1 hnL1).2.1
        · intro hnL1
          have hlb := (hrate.2 hnL1).2.1
          have h1 : cRate ≤ cLow α β / (d : ℝ) :=
            mul_le_of_le_one_right (div_nonneg (cLow_pos hαβ).le hd_pos.le) h2le1
          exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg L)).trans hlb)
      s hs
    refine ⟨hMax_T, ?_, hAdd_T, ?_⟩
    · intro θ hθ
      refine hMax_T θ ⟨hθ.1, (ENNReal.ofReal_le_ofReal ?_).trans hθ.2⟩
      have hmr_nn := minimaxRadius_nonneg n L α β (anisoMaxWeight s)
      have hle := mul_le_mul_of_nonneg_right hpow_le hmr_nn
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by
        linarith only [hCshell_gt1])
        (rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 Tmax)) _)) hmr_nn) hle 2
    · intro θ hθ
      refine hAdd_T θ ⟨hθ.1, (ENNReal.ofReal_le_ofReal ?_).trans hθ.2⟩
      have hmr_nn := minimaxRadius_nonneg n L α β (anisoAddWeight s)
      have hle := mul_le_mul_of_nonneg_right hpow_le hmr_nn
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by
        linarith only [hCshell_gt1])
        (rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 Tmax)) _)) hmr_nn) hle 2
  · obtain ⟨C_large, hCl, hcoll⟩ := shellRegion_large_s_collapse hα0 hα1 hβ0 hβ1 hαβ
    refine ⟨C_large, hCl, fun d hd n L hn hL s hs hcond => ⟨?_, ?_⟩⟩
    · exact hcoll d hd n L hn hL anisoMaxWeight (fun _ _ =>
        ⟨anisoMaxWeight_zero _, fun _ => le_rfl⟩) s hs hcond
    · exact hcoll d hd n L hn hL anisoAddWeight
        (fun s' hs' =>
          ⟨anisoAddWeight_zero s', anisoMaxWeight_le_anisoAddWeight (by
          omega) (fun r => (hs' r).le)⟩)
        s hs hcond

/-! ### Lemma L8.4: Anisotropic Stars-and-Bars Packing Lower Bounds (Full `(0, ∞)^d` & Compact
Boxes) -/

lemma rlog_prod_pos {ι : Type*} (F : Finset ι) (f : ι → ℝ) (hf : ∀ r ∈ F, 0 < f r) :
    rlog (∏ r ∈ F, f r) = ∑ r ∈ F, rlog (f r) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [rlog_one]
  | insert x s hx ih =>
    have hfx : 0 < f x := hf x (Finset.mem_insert_self x s)
    have hfs : ∀ r ∈ s, 0 < f r := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    have hprod_pos : 0 < ∏ r ∈ s, f r := Finset.prod_pos hfs
    rw [Finset.prod_insert hx, Finset.sum_insert hx, rlog_mul hfx hprod_pos, ih hfs]

lemma rlog_le_div_rpow {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    rlog x ≤ rpow x p / p := by
  have h1 : p * rlog x ≤ rpow x p - 1 := by
    rw [← rlog_rpow hx p]
    exact rlog_le_sub_one (rpow_pos hx p)
  rw [le_div_iff₀ hp]; linarith only [h1]

lemma harmonicMean_mono {d : ℕ} (hd : 0 < d) {s₁ s₂ : Fin d → ℝ}
    (hs₁ : ∀ r, 0 < s₁ r) (hle : ∀ r, s₁ r ≤ s₂ r) :
    harmonicMean s₁ ≤ harmonicMean s₂ := by
  unfold harmonicMean
  have hsum2 : 0 < ∑ r : Fin d, (s₂ r)⁻¹ :=
    Finset.sum_pos (fun r _ => inv_pos.mpr (lt_of_lt_of_le (hs₁ r) (hle r)))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  have hsum_le : ∑ r : Fin d, (s₂ r)⁻¹ ≤ ∑ r : Fin d, (s₁ r)⁻¹ :=
    Finset.sum_le_sum fun r _ => inv_anti₀ (hs₁ r) (hle r)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) hsum2 hsum_le

lemma harmonicMean_const_mul {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) {s : Fin d → ℝ}
    (hs : ∀ r, 0 < s r) :
    harmonicMean (fun r => c * s r) = c * harmonicMean s := by
  unfold harmonicMean
  have hsum : (∑ r : Fin d, (c * s r)⁻¹) = c⁻¹ * ∑ r : Fin d, (s r)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [mul_inv]
  rw [hsum]
  have hS : (∑ r : Fin d, (s r)⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun r _ => inv_pos.mpr (hs r)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)).ne'
  field_simp [hc.ne', hS]

/-- Reusable Kraft-sum-to-cardinality lower bound: if `F` disjoint blocks each contain an active
smoothness point with `blockExponent ≤ E`, then `log(1 + |F| / C_0(α, β)) ≤ E`. -/
lemma kraft_card_lower_of_active_blocks {d : ℕ} {n L α β E : ℝ}
    (hn : 0 < n) (hαβ : α + β < 1) (hE : 0 < E)
    {𝒮 : Set (Fin d → ℝ)} {w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ}
    (hw : ∀ s ∈ 𝒮, ∀ k, 0 ≤ w s k) {ρ : (Fin d → ℝ) → ℝ} (hρ : ∀ s ∈ 𝒮, 0 < ρ s)
    (hach : Achievable n L α β w 𝒮 ρ)
    (F : Finset (Fin d → ℕ))
    (hact : ∀ m ∈ F, ∃ s ∈ activeSet L w 𝒮 (anisoR m) ρ,
      blockExponent n (anisoR m).card (ρ s) ≤ E) :
    rlog (1 + (F.card : ℝ) / leCamC0 α β) ≤ E := by
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  have hkraft := kraft_necessity hn hαβ hw hρ anisoR_nonempty anisoR_pairwise_disjoint hach
  have heE_gt1 : 1 < rexp E := one_lt_rexp hE
  have hterm_ge : ∀ m ∈ F, ENNReal.ofReal ((rexp E - 1)⁻¹) ≤
      kraftTerm (kraftScale n L w 𝒮 (anisoR m) ρ) := by
    intro m hm
    rcases hact m hm with ⟨s, hs, hub⟩
    have hsc_le : kraftScale n L w 𝒮 (anisoR m) ρ ≤ ENNReal.ofReal E :=
      (biInf_le (fun s' => ENNReal.ofReal (blockExponent n (anisoR m).card (ρ s'))) hs).trans
        (ENNReal.ofReal_le_ofReal hub)
    rw [← kraftTerm_ofReal hE]
    exact kraftTerm_antitone hsc_le
  have hcard_le : ENNReal.ofReal ((F.card : ℝ) * (rexp E - 1)⁻¹) ≤ ENNReal.ofReal (leCamC0 α β) :=
    by
    calc ENNReal.ofReal ((F.card : ℝ) * (rexp E - 1)⁻¹)
        = (F.card : ℝ≥0∞) * ENNReal.ofReal ((rexp E - 1)⁻¹) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _m ∈ F, ENNReal.ofReal ((rexp E - 1)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ F, kraftTerm (kraftScale n L w 𝒮 (anisoR m) ρ) := Finset.sum_le_sum hterm_ge
      _ ≤ ENNReal.ofReal (leCamC0 α β) := (sum_le_tsum F).trans hkraft
  have hreal := (ENNReal.ofReal_le_ofReal_iff hC0.le).mp hcard_le
  have hpos : 0 < rexp E - 1 := by linarith only [heE_gt1]
  have h1 : (F.card : ℝ) ≤ leCamC0 α β * (rexp E - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hreal hpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  have h2 : (F.card : ℝ) / leCamC0 α β ≤ rexp E - 1 :=
    (div_le_iff₀ hC0).mpr (by linarith only [h1] : (F.card : ℝ) ≤ (rexp E - 1) * leCamC0 α β)
  have h3 : 1 + (F.card : ℝ) / leCamC0 α β ≤ rexp E := by linarith only [h2]
  have hlog :=
    rlog_le_rlog (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg _) hC0.le)) h3
  rwa [rlog_rexp] at hlog


end AnisotropicAndGrowingD
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
