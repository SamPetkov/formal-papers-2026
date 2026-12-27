module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional
Mixture Models",
Hexagon 2612.01055v1 (30 November 2026), https://hexagonmath.org/2612.01055v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/small-snr-monotonicity-lean/tree/e3628960cc343105228fad220a247d0ea617bd0f
-/

public import Papers.small_snr_monotonicity.Part08

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 9)

Part 9 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section EffectiveBulkTheory

/-- Boundary limit: for `x > sup supp(F)`, `F.stieltjes ⟨x, η⟩ → ⟨F.stieltjesReal x, 0⟩` as `η →
0⁺`. -/
theorem ProbLaw.tendsto_stieltjes_real (F : ProbLaw) (hbdd : BddAbove F.support)
    {x : ℝ} (hx : sSup F.support < x) :
    Tendsto (fun η : ℝ => (F.stieltjes ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (F.stieltjesReal x)) ∧
    Tendsto (fun η : ℝ => (F.stieltjes ⟨x, η⟩).im) (𝓝[>] 0) (𝓝 0) := by
  set B : ℝ := (sSup F.support + x) / 2
  have hB1 : sSup F.support < B := by dsimp only [B]; linarith
  have hB2 : B < x := by dsimp only [B]; linarith
  have hxB : 0 < x - B := sub_pos.mpr hB2
  -- Split impInt = impIntIic B + impIntIci B for both re and im kernels
  have hsplit_re_im : ∀ η : ℝ, 0 < η →
      (F.stieltjes ⟨x, η⟩).re = (B - x) / ((B - x) ^ 2 + η ^ 2) +
        impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) ∧
      (F.stieltjes ⟨x, η⟩).im = η / ((B - x) ^ 2 + η ^ 2) +
        impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
    intro η hη
    have hcre : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) =
          fun t => ((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).1
      rw [heq]
      exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    have hcim : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
          fun t => (2 * η * (t - x)) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).2
      rw [heq]
      exact (continuous_const.mul (continuous_id.sub continuous_const)).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    -- Antiderivatives on [B, R]: F.cdf t = 1 on (B, R), derivative of -(Cx.ofReal t - Cx.mk x η)⁻¹
    have hftc_right : ∀ R : ℝ, B ≤ R →
        rInt B R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) =
          (B - x) / ((B - x) ^ 2 + η ^ 2) - (R - x) / ((R - x) ^ 2 + η ^ 2) ∧
        rInt B R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
          η / ((B - x) ^ 2 + η ^ 2) - η / ((R - x) ^ 2 + η ^ 2) := by
      intro R hBR
      have hd_cx : ∀ t : ℝ,
        HasCxDerivAt (fun w : Cx =>
        -(w - Cx.mk x η)⁻¹) (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹) ⟨t, 0⟩ := by
        intro t
        have hne : Cx.ofReal t - Cx.mk x η ≠ 0 := by
          intro h0; have := congrArg Cx.im h0; simp at this; linarith
        intro ε hε
        set d₀ : ℝ := (Cx.ofReal t - Cx.mk x η).abs
        have hd₀ : 0 < d₀ := Cx.abs_pos hne
        refine ⟨min (d₀ / 2) (ε * d₀ ^ 3 / 2), lt_min (by positivity) (by
          positivity), fun w hw => ?_⟩
        by_cases hwt : w = ⟨t, 0⟩
        · subst hwt; simp [Cx.abs, Cx.normSq]
        have hwnz : w - Cx.mk x η ≠ 0 := by
          intro h0
          have h1 : d₀ ≤ (w - Cx.mk t 0).abs := by
            have : Cx.ofReal t - Cx.mk x η = -(w - Cx.mk t 0) := by
              have hof : Cx.ofReal t = Cx.mk t 0 := rfl
              rw [hof]; linear_combination h0
            rw [show d₀ = (Cx.ofReal t - Cx.mk x η).abs from rfl, this, Cx.abs_neg]
          linarith [hw.trans_le (min_le_left _ _)]
        have hge : d₀ / 2 ≤ (w - Cx.mk x η).abs := by
          have h1 : d₀ - (w - Cx.mk x η).abs ≤ (Cx.ofReal t - w).abs := by
            have hsub := Cx.abs_sub_abs_le (Cx.ofReal t - Cx.mk x η) (w - Cx.mk x η)
            have hrew : (Cx.ofReal t - Cx.mk x η) - (w - Cx.mk x η) = Cx.ofReal t - w := by ring
            rwa [hrew] at hsub
          have hrev : (Cx.ofReal t - w).abs = (w - Cx.mk t 0).abs := by
            have hof : Cx.ofReal t = Cx.mk t 0 := rfl
            rw [hof, Cx.abs_sub_rev]
          linarith [hw.trans_le (min_le_left _ _)]
        have hdiff : -(w - Cx.mk x η)⁻¹ - -(Cx.mk t 0 - Cx.mk x η)⁻¹ -
            ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹ * (w - Cx.mk t 0) =
            -((w - Cx.mk t 0) ^ 2 / ((w - Cx.mk x η) * (Cx.ofReal t - Cx.mk x η) ^ 2)) := by
          have hof : Cx.mk t 0 = Cx.ofReal t := rfl
          rw [hof]; field_simp [hne, hwnz]; ring
        rw [hdiff, Cx.abs_neg, Cx.abs_div, sq, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
        have hden : d₀ ^ 3 / 2 ≤ (w - Cx.mk x η).abs * (d₀ * d₀) := by
          have : d₀ / 2 * (d₀ * d₀) ≤ (w - Cx.mk x η).abs * (d₀ * d₀) :=
            mul_le_mul_of_nonneg_right hge (by positivity)
          linarith
        have hlt2 : (w - Cx.mk t 0).abs < ε * d₀ ^ 3 / 2 := hw.trans_le (min_le_right _ _)
        have hw_nn : 0 ≤ (w - Cx.mk t 0).abs := Cx.abs_nonneg _
        calc (w - Cx.mk t 0).abs * (w - Cx.mk t 0).abs / ((w - Cx.mk x η).abs * (d₀ * d₀))
            ≤ (w - Cx.mk t 0).abs * (w - Cx.mk t 0).abs / (d₀ ^ 3 / 2) :=
              div_le_div_of_nonneg_left (mul_nonneg hw_nn hw_nn) (by positivity) hden
          _ ≤ (ε * d₀ ^ 3 / 2) * (w - Cx.mk t 0).abs / (d₀ ^ 3 / 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt2.le hw_nn) (by positivity)
          _ = ε * (w - Cx.mk t 0).abs := by field_simp [show d₀ ^ 3 / 2 ≠ 0 by positivity]
      have hre_deriv : ∀ t ∈ Set.Ioo B R,
          HasDerivAt (fun s =>
            -((s - x) / ((s - x) ^ 2 + η ^ 2))) (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) t := by
        intro t _
        have h1 := (hasCxDerivAt_to_partial_x (hd_cx t)).1
        convert h1 using 1
        ext s; simp [Cx.inv_re, Cx.normSq]
      have him_deriv : ∀ t ∈ Set.Ioo B R,
          HasDerivAt (fun s =>
            -(η / ((s - x) ^ 2 + η ^ 2))) (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) t := by
        intro t _
        have h1 := (hasCxDerivAt_to_partial_x (hd_cx t)).2
        convert h1 using 1
        ext s; simp [Cx.inv_im, Cx.normSq]
      have hFc_re : ContinuousOn (fun s => -((s - x) / ((s - x) ^ 2 + η ^ 2))) (Set.Icc B R) :=
        ((continuousOn_id.sub continuousOn_const).div
          (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
          fun s _ => ne_of_gt (by dsimp; positivity)).neg
      have hFc_im : ContinuousOn (fun s => -(η / ((s - x) ^ 2 + η ^ 2))) (Set.Icc B R) :=
        (continuousOn_const.div
          (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
          fun s _ => ne_of_gt (by dsimp; positivity)).neg
      have hftc1 := hasRInt_of_hasDerivAt hBR hcre.continuousOn hFc_re hre_deriv
      have hftc2 := hasRInt_of_hasDerivAt hBR hcim.continuousOn hFc_im him_deriv
      constructor
      · have hcongr :=
          hasRInt_congr hBR (g := fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re)
          (fun t ht =>
            by rw [F.cdf_eq_one_of_gt_sSup hbdd (hB1.trans ht.1), one_mul]) hftc1
        rw [rInt_eq_of_hasRInt hcongr]; ring
      · have hcongr :=
          hasRInt_congr hBR (g := fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im)
          (fun t ht =>
            by rw [F.cdf_eq_one_of_gt_sSup hbdd (hB1.trans ht.1), one_mul]) hftc2
        rw [rInt_eq_of_hasRInt hcongr]; ring
    -- ImpIntegrableIic B for both re and im kernels
    have hiic : ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) ∧
        ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
      have htail_iic : ∀ t : ℝ, t ≤ B - 1 →
        (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs ≤ 1 / (B - t) ^ 2 := fun t ht => by
        have habs : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
          rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
        rw [habs, one_div]
        exact inv_anti₀ (by nlinarith) (by nlinarith)
      constructor
      · exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
          (fun u v huv _ =>
            rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcre.continuousOn)
          (fun u m v hum hmv _ =>
            rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _)
            hcre.continuousOn)
          (fun t ht => by
            rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
            exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans
              (by rw [one_mul]; exact htail_iic t ht))).1
      · exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
          (fun u v huv _ =>
            rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcim.continuousOn)
          (fun u m v hum hmv _ =>
            rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _)
            hcim.continuousOn)
          (fun t ht => by
            rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
            exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans
              (by rw [one_mul]; exact htail_iic t ht))).1
    -- Pass R → ∞ in rInt (-R) R = rInt (-R) B + rInt B R
    have hR_re_zero : Tendsto (fun R : ℝ => (R - x) / ((R - x) ^ 2 + η ^ 2)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun R : ℝ => (2 : ℝ) * R⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (max 2 (2 * |x| + 2))] with R hR
      have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
      have hRx : R / 2 ≤ R - x := by
        have h1 : 2 * |x| + 2 ≤ R := (le_max_right _ _).trans hR
        linarith [le_abs_self x]
      have hRx_pos : 0 < R - x := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (R - x) / ((R - x) ^ 2 + η ^ 2) ≤ (R - x) / (R - x) ^ 2 :=
            div_le_div_of_nonneg_left hRx_pos.le (by positivity) (by nlinarith)
        _ = (R - x)⁻¹ := by field_simp [hRx_pos.ne']
        _ ≤ (R / 2)⁻¹ := inv_anti₀ (by linarith) hRx
        _ = 2 * R⁻¹ := by field_simp [show R ≠ 0 by linarith]
    have hR_im_zero : Tendsto (fun R : ℝ => η / ((R - x) ^ 2 + η ^ 2)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun R : ℝ => (4 * η) * R⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * η)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (max 2 (2 * |x| + 2))] with R hR
      have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
      have hRx : R / 2 ≤ R - x := by
        have h1 : 2 * |x| + 2 ≤ R := (le_max_right _ _).trans hR
        linarith [le_abs_self x]
      have hR_le_sq : R / 4 ≤ (R - x) ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc η / ((R - x) ^ 2 + η ^ 2) ≤ η / (R / 4) :=
            div_le_div_of_nonneg_left hη.le (by linarith) (by nlinarith)
        _ = 4 * η * R⁻¹ := by field_simp [show R ≠ 0 by linarith]
    have harg_B : Tendsto (fun R : ℝ => R + B) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hre_orig := (hasImpInt_impInt (F.stieltjes_integrable (z := ⟨x, η⟩) hη).1.1).2
    have him_orig := (hasImpInt_impInt (F.stieltjes_integrable (z := ⟨x, η⟩) hη).2.1).2
    have hiic_re := (hasImpIntIic_impIntIic hiic.1).2.comp harg_B
    have hiic_im := (hasImpIntIic_impIntIic hiic.2).2.comp harg_B
    constructor
    · have hsum_lim :
        Tendsto (fun R : ℝ => rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re))
          atTop (𝓝 (impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) +
            ((B - x) / ((B - x) ^ 2 + η ^ 2) - 0))) := by
        refine (hiic_re.add (tendsto_const_nhds.sub hR_re_zero)).congr' ?_
        filter_upwards [eventually_ge_atTop (|B| + 1)] with R hR
        have h1 : -R ≤ B := by linarith [neg_abs_le B]
        have h2 : B ≤ R := by linarith [le_abs_self B]
        have hrew : B - (R + B) = -R := by ring
        rw [Function.comp_apply, hrew, ← (hftc_right R h2).1]
        exact rInt_add_adjacent_of_mono_mul_continuousOn h1 h2 (F.mono.monotoneOn _)
          hcre.continuousOn
      have huniq := tendsto_nhds_unique hre_orig hsum_lim
      change impInt (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) = _
      linarith
    · have hsum_lim :
        Tendsto (fun R : ℝ => rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im))
          atTop (𝓝 (impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) +
            (η / ((B - x) ^ 2 + η ^ 2) - 0))) := by
        refine (hiic_im.add (tendsto_const_nhds.sub hR_im_zero)).congr' ?_
        filter_upwards [eventually_ge_atTop (|B| + 1)] with R hR
        have h1 : -R ≤ B := by linarith [neg_abs_le B]
        have h2 : B ≤ R := by linarith [le_abs_self B]
        have hrew : B - (R + B) = -R := by ring
        rw [Function.comp_apply, hrew, ← (hftc_right R h2).2]
        exact rInt_add_adjacent_of_mono_mul_continuousOn h1 h2 (F.mono.monotoneOn _)
          hcim.continuousOn
      have huniq := tendsto_nhds_unique him_orig hsum_lim
      change impInt (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) = _
      linarith
  -- Quantitative bounds on (-∞, B] error as η → 0⁺
  have hinv_iic_bd : ∀ η : ℝ, 0 < η →
      |impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) -
        impIntIic B (fun t => F.cdf t / (t - x) ^ 2)| ≤ 3 * η ^ 2 / (x - B) ^ 3 ∧
      |impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im)| ≤
        2 * η / (x - B) ^ 2 := by
    intro η hη
    have hcre : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) =
          fun t => ((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).1
      rw [heq]
      exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    have hcim : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
          fun t => (2 * η * (t - x)) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).2
      rw [heq]
      exact (continuous_const.mul (continuous_id.sub continuous_const)).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
        dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
        exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
    have hftc_inv : ∀ R : ℝ, 0 ≤ R →
        HasRInt (fun t => ((t - x) ^ 2)⁻¹) (B - R) B ((B - R - x)⁻¹ - (B - x)⁻¹) := fun R hR => by
      have hderiv : ∀ t ∈ Set.Ioo (B - R) B, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t :=
        fun t ht => by
        have hne : t - x ≠ 0 := by linarith [ht.2]
        have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
          simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
        simpa [Function.comp_def] using (hasDerivAt_neg_inv hne).comp t hsub
      have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc (B - R) B) :=
        ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs =>
          by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]).neg
      have h := hasRInt_of_hasDerivAt (by linarith) (hinv_c.mono fun t ht => ht.2) hFc hderiv
      convert h using 1; ring
    have htail_iic : ∀ t : ℝ, t ≤ B - 1 →
      (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs ≤ 1 / (B - t) ^ 2 := fun t ht => by
      have habs : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
        rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
      rw [habs, one_div]; exact inv_anti₀ (by nlinarith) (by nlinarith)
    have hi1 : ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) :=
      (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
        (fun u v huv _ =>
          rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcre.continuousOn)
        (fun u m v hum hmv _ =>
          rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _)
          hcre.continuousOn)
        (fun t ht => by
          rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
          exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul]; exact htail_iic t ht))).1
    have hi2 : ImpIntegrableIic B (fun t => F.cdf t / (t - x) ^ 2) := by
      have hrew : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
        ext t; rw [div_eq_mul_inv]
      rw [hrew]
      exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
        (fun u v huv hvB =>
          rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) (hinv_c.mono fun t ht =>
          ht.2.trans hvB))
        (fun u m v hum hmv hvB =>
          rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _)
          (hinv_c.mono fun t ht => ht.2.trans hvB))
        (fun t ht => by
          rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t),
            abs_of_pos (inv_pos.mpr (sq_pos_of_neg (by linarith)))]
          calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
            _ = 1 / (t - x) ^ 2 := by rw [one_mul, one_div]
            _ ≤ 1 / (B - t) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by
              nlinarith))).1
    have hi3 : ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) :=
      (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
        (fun u v huv _ =>
          rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcim.continuousOn)
        (fun u m v hum hmv _ =>
          rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _)
          hcim.continuousOn)
        (fun t ht => by
          rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
          exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul]; exact htail_iic t ht))).1
    constructor
    · refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        ((hasImpIntIic_impIntIic hi1).2.sub (hasImpIntIic_impIntIic hi2).2)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hsub := hasRInt_sub (hasRInt_rInt ((hasImpIntIic_impIntIic hi1).1 R hR))
        (hasRInt_rInt ((hasImpIntIic_impIntIic hi2).1 R hR))
      have hdom := hasRInt_const_mul (3 * η ^ 2 / (x - B) ^ 2) (hftc_inv R hR)
      have hbd := abs_hasRInt_le_of_le (a := B - R) (b := B) (by linarith) hsub hdom fun t ht => by
        rw [(inv_sq_sub_re_im t x η).1]
        have htx : x - B ≤ x - t := by linarith [ht.2]
        have htx_ne : t - x ≠ 0 := by linarith [ht.2]
        have htx2_pos : 0 < (t - x) ^ 2 := sq_pos_of_neg (by linarith [ht.2])
        have hden_pos : 0 < (t - x) ^ 2 + η ^ 2 := by positivity
        have hFnn : 0 ≤ F.cdf t := F.cdf_nonneg t
        have hdiff : F.cdf t * (((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2) -
          F.cdf t / (t - x) ^ 2 =
            -(F.cdf t *
              (η ^ 2 * (3 * (t - x) ^ 2 + η ^ 2)) / ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2) ^ 2)) := by
          field_simp [htx_ne, hden_pos.ne']; ring
        rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
        have h3 : 3 * (t - x) ^ 2 + η ^ 2 ≤ 3 * ((t - x) ^ 2 + η ^ 2) := by nlinarith
        have hsq_ge : (x - B) ^ 2 ≤ (t - x) ^ 2 + η ^ 2 := by
          have : (x - B) ^ 2 ≤ (x - t) ^ 2 := pow_le_pow_left₀ hxB.le htx 2
          nlinarith
        calc F.cdf t *
          (η ^ 2 * (3 * (t - x) ^ 2 + η ^ 2)) / ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2) ^ 2)
            ≤ 1 * (η ^ 2 * (3 * ((t - x) ^ 2 + η ^ 2))) /
              ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2) ^ 2) := by
              gcongr; exact F.cdf_le_one t
          _ = 3 * η ^ 2 / ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2)) := by
              field_simp [htx2_pos.ne', hden_pos.ne']
          _ ≤ 3 * η ^ 2 / ((t - x) ^ 2 * (x - B) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by
                positivity) (mul_le_mul_of_nonneg_left hsq_ge htx2_pos.le)
          _ = 3 * η ^ 2 / (x - B) ^ 2 * ((t - x) ^ 2)⁻¹ := by
              field_simp [htx2_pos.ne', show (x - B) ^ 2 ≠ 0 by positivity]
      have hneg_inv : (B - R - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hbx_eq : -(B - x)⁻¹ = (x - B)⁻¹ := by rw [← inv_neg]; congr 1; ring
      have hmul_le : 3 * η ^ 2 / (x - B) ^ 2 * ((B - R - x)⁻¹ - (B - x)⁻¹) ≤
        3 * η ^ 2 / (x - B) ^ 3 := by
        have h1 : (B - R - x)⁻¹ - (B - x)⁻¹ ≤ (x - B)⁻¹ := by linarith
        calc 3 * η ^ 2 / (x - B) ^ 2 * ((B - R - x)⁻¹ - (B - x)⁻¹)
            ≤ 3 * η ^ 2 / (x - B) ^ 2 * (x - B)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 * η ^ 2 / (x - B) ^ 3 := by field_simp [hxB.ne']
      exact hbd.trans hmul_le
    · refine le_of_tendsto
        (continuous_abs.continuousAt.tendsto.comp (hasImpIntIic_impIntIic hi3).2) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hdom := hasRInt_const_mul (2 * η / (x - B)) (hftc_inv R hR)
      have hbd := abs_hasRInt_le_of_le (a := B - R) (b := B) (by linarith)
        (hasRInt_rInt ((hasImpIntIic_impIntIic hi3).1 R hR)) hdom fun t ht => by
        rw [(inv_sq_sub_re_im t x η).2, abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_div,
          abs_of_pos (by positivity : 0 < ((t - x) ^ 2 + η ^ 2) ^ 2)]
        have htx : x - B ≤ x - t := by linarith [ht.2]
        have htx_pos : 0 < x - t := by linarith [ht.2]
        have habs_tx : |2 * η * (t - x)| = 2 * η * (x - t) := by
          rw [show 2 * η * (t - x) = -(2 * η * (x - t)) by ring, abs_neg, abs_of_pos (by
            positivity)]
        rw [habs_tx]
        have hden_ge : (x - t) ^ 4 ≤ ((t - x) ^ 2 + η ^ 2) ^ 2 := by
          have : (x - t) ^ 2 ≤ (t - x) ^ 2 + η ^ 2 := by nlinarith
          have h2 := pow_le_pow_left₀ (by positivity) this 2
          linarith [show ((x - t) ^ 2) ^ 2 = (x - t) ^ 4 by ring]
        have htx2_eq : (x - t) ^ 2 = (t - x) ^ 2 := by ring
        have htx2_pos : 0 < (t - x) ^ 2 := sq_pos_of_neg (by linarith [ht.2])
        calc F.cdf t * (2 * η * (x - t) / ((t - x) ^ 2 + η ^ 2) ^ 2)
            ≤ 1 * (2 * η * (x - t) / (x - t) ^ 4) := by
              refine mul_le_mul (F.cdf_le_one t) (div_le_div_of_nonneg_left (by positivity) (by
                positivity) hden_ge)
                (by positivity) zero_le_one
          _ = 2 * η / ((x - t) * (t - x) ^ 2) := by
              rw [one_mul, ← htx2_eq]; field_simp [htx_pos.ne']
          _ ≤ 2 * η / ((x - B) * (t - x) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by
                positivity) (mul_le_mul_of_nonneg_right htx (sq_nonneg _))
          _ = 2 * η / (x - B) * ((t - x) ^ 2)⁻¹ := by
              field_simp [hxB.ne', htx2_pos.ne']
      have hneg_inv : (B - R - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hbx_eq : -(B - x)⁻¹ = (x - B)⁻¹ := by rw [← inv_neg]; congr 1; ring
      have hmul_le : 2 * η / (x - B) * ((B - R - x)⁻¹ - (B - x)⁻¹) ≤ 2 * η / (x - B) ^ 2 := by
        have h1 : (B - R - x)⁻¹ - (B - x)⁻¹ ≤ (x - B)⁻¹ := by linarith
        calc 2 * η / (x - B) * ((B - R - x)⁻¹ - (B - x)⁻¹)
            ≤ 2 * η / (x - B) * (x - B)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * η / (x - B) ^ 2 := by field_simp [hxB.ne']
      exact hbd.trans hmul_le
  -- Combine both pieces as η → 0⁺
  have hden0 : (B - x) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_neg (by linarith)) (sq_nonneg 0))
  have h1_re : Tendsto (fun η : ℝ => (B - x) / ((B - x) ^ 2 + η ^ 2)) (𝓝[>] 0) (𝓝 (B - x)⁻¹) := by
    have hc : ContinuousAt (fun η : ℝ => (B - x) / ((B - x) ^ 2 + η ^ 2)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuous_pow 2).continuousAt) hden0
    have hval : (B - x) / ((B - x) ^ 2 + (0 : ℝ) ^ 2) = (B - x)⁻¹ := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero]
      field_simp [show B - x ≠ 0 by linarith]
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    exact congrArg 𝓝 hval.symm
  have h1_im : Tendsto (fun η : ℝ => η / ((B - x) ^ 2 + η ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ => η / ((B - x) ^ 2 + η ^ 2)) 0 :=
      continuousAt_id.div (continuousAt_const.add (continuous_pow 2).continuousAt) hden0
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
  have h2_re :
    Tendsto (fun η : ℝ => impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re))
      (𝓝[>] 0) (𝓝 (impIntIic B (fun t => F.cdf t / (t - x) ^ 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun η : ℝ => 3 * η ^ 2 / (x - B) ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun η : ℝ => 3 * η ^ 2 / (x - B) ^ 3) 0 :=
        (continuousAt_const.mul (continuous_pow 2).continuousAt).div_const _
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
    filter_upwards [self_mem_nhdsWithin] with η hη
    simpa [Real.norm_eq_abs] using (hinv_iic_bd η hη).1
  have h2_im :
    Tendsto (fun η : ℝ => impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im))
      (𝓝[>] 0) (𝓝 0) := by
    have hdom : Tendsto (fun η : ℝ => 2 * η / (x - B) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun η : ℝ => 2 * η / (x - B) ^ 2) 0 :=
        (continuousAt_const.mul continuousAt_id).div_const _
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [self_mem_nhdsWithin] with η hη
    simpa [Real.norm_eq_abs] using (hinv_iic_bd η hη).2
  constructor
  · rw [ProbLaw.stieltjesReal]
    refine (h1_re.add h2_re).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hsplit_re_im η hη).1.symm
  · have hsum_im := (h1_im.add h2_im).congr' (by
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hsplit_re_im η hη).2.symm)
    simpa only [add_zero] using hsum_im

/-! ### 7.2 Complex Fixed-Point Solver on `ℂ⁺`, Holomorphicity, and Tail Bounds -/

/-- Complex mixture expectation `∑_b p_b E_g[F b g]`. -/
noncomputable def cmixExpect {C k : ℕ} (p : Fin k → ℝ) (F : Fin k → (Fin (C + k) → ℝ) → Cx) : Cx :=
  ⟨mixExpect p (fun b g => (F b g).re), mixExpect p (fun b g => (F b g).im)⟩

lemma mixExpect_congr {C k : ℕ} {p : Fin k → ℝ} {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (h : ∀ b x, f b x = g b x) : mixExpect p f = mixExpect p g := by
  unfold mixExpect
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_congr (h b)]

lemma mixExpect_const {C k : ℕ} {p : Fin k → ℝ} (hp_sum : ∑ b : Fin k, p b = 1) (c : ℝ) :
    mixExpect (C := C) p (fun _ _ => c) = c := by
  unfold mixExpect
  simp only [gaussExpect_const, ← Finset.sum_mul, hp_sum, one_mul]

lemma mixExpect_add {C k : ℕ} {p : Fin k → ℝ} {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b)) :
    mixExpect p (fun b x => f b x + g b x) = mixExpect p f + mixExpect p g := by
  unfold mixExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_add (hf b) (hg b), mul_add]

lemma mixExpect_sub {C k : ℕ} {p : Fin k → ℝ} {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b)) :
    mixExpect p (fun b x => f b x - g b x) = mixExpect p f - mixExpect p g := by
  unfold mixExpect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_sub (hf b) (hg b), mul_sub]

lemma mixExpect_const_mul {C k : ℕ} {p : Fin k → ℝ} (c : ℝ) {f : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) :
    mixExpect p (fun b x => c * f b x) = c * mixExpect p f := by
  unfold mixExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_const_mul c (hf b)]; ring

lemma mixExpect_mono {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b))
    (hle : ∀ b x, f b x ≤ g b x) : mixExpect p f ≤ mixExpect p g := by
  unfold mixExpect
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (gaussExpect_mono (hf b) (hg b) (hle b)) (hp b)

lemma mixExpect_nonneg {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {f : Fin k → (Fin (C + k) → ℝ) → ℝ} (hf : ∀ b, PolyGrowth (C + k) (f b))
    (h0 : ∀ b x, 0 ≤ f b x) : 0 ≤ mixExpect p f := by
  have h := mixExpect_mono hp (f := fun _ _ => (0 : ℝ)) (fun _ => polyGrowth_const 0) hf h0
  unfold mixExpect at h
  simpa [mixExpect, gaussExpect_const] using h

/-- Cauchy-Schwarz inequality for `mixExpect`. -/
lemma mixExpect_cs {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b)) :
    mixExpect p (fun b x => f b x * g b x) ^ 2 ≤
      mixExpect p (fun b x => f b x ^ 2) * mixExpect p (fun b x => g b x ^ 2) := by
  set A := mixExpect p (fun b x => f b x ^ 2)
  set B := mixExpect p (fun b x => f b x * g b x)
  set D := mixExpect p (fun b x => g b x ^ 2)
  have hf2 : ∀ b, PolyGrowth (C + k) (fun x => f b x ^ 2) := fun b => by
    simpa [sq] using polyGrowth_mul (hf b) (hf b)
  have hg2 : ∀ b, PolyGrowth (C + k) (fun x => g b x ^ 2) := fun b => by
    simpa [sq] using polyGrowth_mul (hg b) (hg b)
  have hfg : ∀ b, PolyGrowth (C + k) (fun x => f b x * g b x) :=
    fun b => polyGrowth_mul (hf b) (hg b)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + D := by
    intro t
    have hpg : ∀ b, PolyGrowth (C + k) (fun x => (t * f b x - g b x) ^ 2) := fun b => by
      have hlin := polyGrowth_sub (polyGrowth_const_mul t (hf b)) (hg b)
      simpa [sq] using polyGrowth_mul hlin hlin
    have hnn := mixExpect_nonneg hp hpg fun b x => sq_nonneg _
    have hexp : mixExpect p (fun b x => (t * f b x - g b x) ^ 2) = t ^ 2 * A - 2 * t * B + D := by
      have h1 : ∀ b x,
        (t * f b x - g b x) ^ 2 = (t ^ 2 * f b x ^ 2 - (2 * t) * (f b x * g b x)) + g b x ^ 2 :=
        fun b x => by ring
      rw [mixExpect_congr h1,
        mixExpect_add (fun b =>
          polyGrowth_sub (polyGrowth_const_mul _ (hf2 b)) (polyGrowth_const_mul _ (hfg b))) hg2,
        mixExpect_sub (fun b => polyGrowth_const_mul _ (hf2 b)) (fun b =>
          polyGrowth_const_mul _ (hfg b)),
        mixExpect_const_mul (t ^ 2) hf2, mixExpect_const_mul (2 * t) hfg]
    linarith
  have hA0 : 0 ≤ A := mixExpect_nonneg hp hf2 fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · by_contra hlt
    push Not at hlt
    have hBne : B ≠ 0 := by intro hB0; rw [hB0, ← hA_eq] at hlt; norm_num at hlt
    have h := hquad ((D + 1) / (2 * B))
    rw [← hA_eq, mul_zero, zero_sub] at h
    have hsimp : 2 * ((D + 1) / (2 * B)) * B = D + 1 := by field_simp [hBne]
    linarith
  · have h := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + D = (A * D - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

lemma cmixExpect_congr {C k : ℕ} {p : Fin k → ℝ} {F G : Fin k → (Fin (C + k) → ℝ) → Cx}
    (h : ∀ b x, F b x = G b x) : cmixExpect p F = cmixExpect p G := by
  ext
  · exact mixExpect_congr fun b x => congrArg Cx.re (h b x)
  · exact mixExpect_congr fun b x => congrArg Cx.im (h b x)

lemma cmixExpect_const {C k : ℕ} {p : Fin k → ℝ} (hp_sum : ∑ b : Fin k, p b = 1) (c : Cx) :
    cmixExpect (C := C) p (fun _ _ => c) = c := by
  ext
  · exact mixExpect_const (C := C) hp_sum c.re
  · exact mixExpect_const (C := C) hp_sum c.im

lemma cmixExpect_add {C k : ℕ} {p : Fin k → ℝ} {F G : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im))
    (hG1 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).re))
    (hG2 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).im)) :
    cmixExpect p (fun b x => F b x + G b x) = cmixExpect p F + cmixExpect p G := by
  ext
  · exact mixExpect_add hF1 hG1
  · exact mixExpect_add hF2 hG2

lemma cmixExpect_sub {C k : ℕ} {p : Fin k → ℝ} {F G : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im))
    (hG1 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).re))
    (hG2 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).im)) :
    cmixExpect p (fun b x => F b x - G b x) = cmixExpect p F - cmixExpect p G := by
  ext
  · exact mixExpect_sub hF1 hG1
  · exact mixExpect_sub hF2 hG2

lemma cmixExpect_const_mul {C k : ℕ} {p : Fin k → ℝ} (c : Cx) {F : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im)) :
    cmixExpect p (fun b x => c * F b x) = c * cmixExpect p F := by
  ext
  · change mixExpect p (fun b x => c.re * (F b x).re - c.im * (F b x).im) =
      c.re * mixExpect p (fun b x => (F b x).re) - c.im * mixExpect p (fun b x => (F b x).im)
    rw [mixExpect_sub (fun b => polyGrowth_const_mul _ (hF1 b)) (fun b =>
      polyGrowth_const_mul _ (hF2 b)),
      mixExpect_const_mul c.re hF1, mixExpect_const_mul c.im hF2]
  · change mixExpect p (fun b x => c.re * (F b x).im + c.im * (F b x).re) =
      c.re * mixExpect p (fun b x => (F b x).im) + c.im * mixExpect p (fun b x => (F b x).re)
    rw [mixExpect_add (fun b => polyGrowth_const_mul _ (hF2 b)) (fun b =>
      polyGrowth_const_mul _ (hF1 b)),
      mixExpect_const_mul c.re hF2, mixExpect_const_mul c.im hF1]

/-- Triangle inequality `|E[F]| ≤ E[|F|]` for bounded continuous `Cx`-valued functions. -/
lemma abs_cmixExpect_le {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {F : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im))
    (hFa : ∀ b, PolyGrowth (C + k) (fun x => (F b x).abs)) :
    (cmixExpect p F).abs ≤ mixExpect p (fun b x => (F b x).abs) := by
  set c := cmixExpect p F
  by_cases hc : c = 0
  · rw [hc, show (0 : Cx).abs = 0 by simp [Cx.abs, Cx.normSq]]
    exact mixExpect_nonneg hp hFa fun _ _ => Cx.abs_nonneg _
  · set u : Cx := c.conj / Cx.ofReal c.abs
    have hu_abs : u.abs = 1 := by
      dsimp only [u]
      rw [Cx.abs_div, Cx.abs_conj, Cx.abs_ofReal, abs_of_pos (Cx.abs_pos hc),
        div_self (Cx.abs_pos hc).ne']
    have huc_re : (u * c).re = c.abs := by
      have huc : u * c = Cx.ofReal c.abs := by
        dsimp only [u]
        have hcc : c.conj * c = Cx.ofReal c.normSq := by ext <;> simp [Cx.normSq] <;> ring
        have hof_ne : Cx.ofReal c.abs ≠ 0 := by
          intro h0; exact (Cx.abs_pos hc).ne' (congrArg Cx.re h0)
        rw [div_mul_eq_mul_div, hcc, div_eq_iff hof_ne, ← Cx.ofReal_mul, ← sq, Cx.abs_sq]
      rw [huc, Cx.ofReal_re]
    rw [← huc_re, ← cmixExpect_const_mul u hF1 hF2]
    change mixExpect p (fun b x => (u * F b x).re) ≤ mixExpect p (fun b x => (F b x).abs)
    refine mixExpect_mono hp (fun b => ?_) hFa fun b x => ?_
    · change PolyGrowth (C + k) (fun x => u.re * (F b x).re - u.im * (F b x).im)
      exact polyGrowth_sub (polyGrowth_const_mul _ (hF1 b)) (polyGrowth_const_mul _ (hF2 b))
    · calc (u * F b x).re ≤ |(u * F b x).re| := le_abs_self _
        _ ≤ (u * F b x).abs := Cx.abs_re_le _
        _ = u.abs * (F b x).abs := Cx.abs_mul _ _
        _ = (F b x).abs := by rw [hu_abs, one_mul]

/-- Reusable algebraic helpers for `w - a τ` on `ℂ⁺`. -/
lemma cx_sub_ofReal_mul_im (w a : ℝ) (τ : Cx) :
    (Cx.ofReal w - Cx.ofReal a * τ).im = -(a * τ.im) := by
  simp [Cx.sub_im, Cx.ofReal_im, Cx.mul_im, Cx.ofReal_re]

lemma cx_sub_ofReal_mul_ne_zero {w a : ℝ} {τ : Cx} (ha : 0 < a) (hτ : 0 < τ.im) :
    Cx.ofReal w - Cx.ofReal a * τ ≠ 0 := by
  intro h0
  have h := congrArg Cx.im h0
  rw [cx_sub_ofReal_mul_im, Cx.zero_im] at h
  nlinarith

lemma cx_sub_ofReal_mul_normSq_ge {w a : ℝ} {τ : Cx} :
    (a * τ.im) ^ 2 ≤ (Cx.ofReal w - Cx.ofReal a * τ).normSq := by
  unfold Cx.normSq
  simp only [Cx.sub_re, Cx.sub_im, Cx.ofReal_re, Cx.ofReal_im, Cx.mul_re, Cx.mul_im,
    zero_mul, sub_zero, zero_sub, add_zero, neg_sq]
  nlinarith [sq_nonneg (w - a * τ.re)]

lemma cx_sub_ofReal_mul_abs_ge {w a : ℝ} {τ : Cx} (ha : 0 < a) (hτ : 0 < τ.im) :
    a * τ.im ≤ (Cx.ofReal w - Cx.ofReal a * τ).abs := by
  rw [Cx.abs, Real.le_sqrt (by positivity) (Cx.normSq_nonneg _)]
  exact cx_sub_ofReal_mul_normSq_ge

lemma cx_add_mul_ofReal_ne_zero {a w : ℝ} {s : Cx} (ha : 0 < a) (hs : 0 < s.im) :
    Cx.ofReal a + s * Cx.ofReal w ≠ 0 := by
  intro h0
  have h2 := congrArg Cx.im h0
  simp only [Cx.add_im, Cx.ofReal_im, Cx.mul_im, Cx.ofReal_re, mul_zero, zero_add, Cx.zero_im] at h2
  have hw0 : w = 0 := (mul_eq_zero.mp h2).resolve_left hs.ne'
  rw [hw0, Cx.ofReal_zero, mul_zero, add_zero] at h0
  exact ha.ne' (congrArg Cx.re h0)

lemma cx_bulk_ratio_eq {a w : ℝ} {τ : Cx} (ha : 0 < a) (hτ : 0 < τ.im) :
    ((-τ⁻¹) * Cx.ofReal w) / (Cx.ofReal a + (-τ⁻¹) * Cx.ofReal w) =
      Cx.ofReal w / (Cx.ofReal w - Cx.ofReal a * τ) := by
  have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτ; linarith
  have hs_im : 0 < (-τ⁻¹).im := by
    rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]; exact div_pos hτ (Cx.normSq_pos hτ_ne)
  have hden1 : Cx.ofReal a + (-τ⁻¹) * Cx.ofReal w ≠ 0 := cx_add_mul_ofReal_ne_zero ha hs_im
  have hden2 : Cx.ofReal w - Cx.ofReal a * τ ≠ 0 := cx_sub_ofReal_mul_ne_zero ha hτ
  rw [div_eq_div_iff hden1 hden2]
  apply mul_left_cancel₀ hτ_ne
  have hcancel : τ * (-τ⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ hτ_ne]
  calc τ * (-τ⁻¹ * Cx.ofReal w * (Cx.ofReal w - Cx.ofReal a * τ))
      = (τ * (-τ⁻¹)) * (Cx.ofReal w * (Cx.ofReal w - Cx.ofReal a * τ)) := by ring
    _ = -1 * (Cx.ofReal w * (Cx.ofReal w - Cx.ofReal a * τ)) := by rw [hcancel]
    _ = Cx.ofReal w * (τ * Cx.ofReal a + (τ * (-τ⁻¹)) * Cx.ofReal w) := by rw [hcancel]; ring
    _ = τ * (Cx.ofReal w * (Cx.ofReal a + -τ⁻¹ * Cx.ofReal w)) := by ring

/-- The complex fixed-point operator `Φ_z(τ) = z - β⁻¹ E[W] + β⁻¹ E[W² / (W - β φ τ)]` on `ℂ⁺`. -/
noncomputable def bulkPhi {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z τ : Cx) : Cx :=
  z - Cx.ofReal (β⁻¹ * mixExpect p W) +
    Cx.ofReal β⁻¹ *
      cmixExpect p (fun b g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))

lemma polyGrowth_bulkKernel {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {a : ℝ} (ha : 0 < a) {τ : Cx} (hτ : 0 < τ.im) (b : Fin k) :
    let K : (Fin (C + k) → ℝ) → Cx :=
      fun g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)
    PolyGrowth (C + k) (fun g => (K g).re) ∧
    PolyGrowth (C + k) (fun g => (K g).im) ∧
    PolyGrowth (C + k) (fun g => (K g).abs) ∧
    PolyGrowth (C + k) (fun g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
  intro K
  have hden_cont : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
    have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
        fun g => (W b g - a * τ.re) ^ 2 + (a * τ.im) ^ 2 := by
      ext g; unfold Cx.normSq; simp
    rw [heq]; exact (((hW_cont b).sub continuous_const).pow 2).add continuous_const
  have hden_ne : ∀ g, (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq ≠ 0 := fun g =>
    (Cx.normSq_pos (cx_sub_ofReal_mul_ne_zero ha hτ)).ne'
  have hK_re : (fun g => (K g).re) = fun g =>
    W b g ^ 2 * (W b g - a * τ.re) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
    ext g; dsimp only [K]; rw [Cx.div_re]; simp
  have hK_im : (fun g => (K g).im) = fun g =>
    W b g ^ 2 * (a * τ.im) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
    ext g; dsimp only [K]; rw [Cx.div_im]; simp
  have hK_abs_le : ∀ g, (K g).abs ≤ (a * τ.im)⁻¹ := fun g => by
    dsimp only [K]; rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), ← one_div]
    exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by positivity)
      (cx_sub_ofReal_mul_abs_ge ha hτ)
  have hcont_re : Continuous (fun g => (K g).re) := by
    rw [hK_re];
      exact (((hW_cont b).pow 2).mul ((hW_cont b).sub continuous_const)).div hden_cont hden_ne
  have hcont_im : Continuous (fun g => (K g).im) := by
    rw [hK_im]; exact (((hW_cont b).pow 2).mul continuous_const).div hden_cont hden_ne
  have hcont_abs : Continuous (fun g => (K g).abs) := by
    unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcont_re.pow 2).add (hcont_im.pow 2))
  refine ⟨polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcont_re (by
    positivity) fun g => (Cx.abs_re_le _).trans (hK_abs_le g),
    polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcont_im (by
      positivity) fun g => (Cx.abs_im_le _).trans (hK_abs_le g),
    polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcont_abs (by
      positivity) fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hK_abs_le g,
    polyGrowth_of_bounded (M := 1 / (a * τ.im) ^ 2) (((hW_cont b).pow 2).div hden_cont hden_ne) (by
      positivity) fun g => ?_⟩
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Cx.normSq_nonneg _))]
  exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by
    positivity) cx_sub_ofReal_mul_normSq_ge

lemma polyGrowth_bulkPairKernel {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {a : ℝ} (ha : 0 < a) {τ₁ τ₂ : Cx} (hτ₁ : 0 < τ₁.im) (hτ₂ : 0 < τ₂.im) (b : Fin k) :
    let F : (Fin (C + k) → ℝ) → Cx := fun g =>
      Cx.ofReal (W b g ^ 2) /
        ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂))
    PolyGrowth (C + k) (fun g => (F g).re) ∧
    PolyGrowth (C + k) (fun g => (F g).im) ∧
    PolyGrowth (C + k) (fun g => (F g).abs) ∧
    PolyGrowth (C + k) (fun g => W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) := by
  intro F
  have hden_ne : ∀ g,
    ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq ≠ 0 :=
    fun g =>
      (Cx.normSq_pos
      (mul_ne_zero (cx_sub_ofReal_mul_ne_zero ha hτ₁) (cx_sub_ofReal_mul_ne_zero ha hτ₂))).ne'
  have hd1_re : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).re) := by
    have h : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).re) = fun g => W b g - a * τ₁.re := by
      ext g; simp
    rw [h]; exact (hW_cont b).sub continuous_const
  have hd1_im : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).im) := by
    simpa using continuous_const
  have hd2_re : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₂).re) := by
    have h : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₂).re) = fun g => W b g - a * τ₂.re := by
      ext g; simp
    rw [h]; exact (hW_cont b).sub continuous_const
  have hd2_im : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₂).im) := by
    simpa using continuous_const
  have hprod_re : Continuous (fun g => ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).re) := (hd1_re.mul hd2_re).sub (hd1_im.mul hd2_im)
  have hprod_im : Continuous (fun g => ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).im) := (hd1_re.mul hd2_im).add (hd1_im.mul hd2_re)
  have hprod_ns : Continuous (fun g => ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq) := (hprod_re.pow 2).add (hprod_im.pow 2)
  have hbd : ∀ g, (F g).abs ≤ (a * τ₁.im * (a * τ₂.im))⁻¹ := fun g => by
    dsimp only [F]
    rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul, ← one_div]
    exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by positivity)
      (mul_le_mul (cx_sub_ofReal_mul_abs_ge ha hτ₁) (cx_sub_ofReal_mul_abs_ge ha hτ₂) (by
        positivity) (Cx.abs_nonneg _))
  have hcre : Continuous (fun g => (F g).re) := by
    have heq : (fun g => (F g).re) = fun g => (W b g ^ 2 * ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
        (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).re) /
        ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq :=
          by
      ext g; dsimp only [F]; rw [Cx.div_re]; simp
    rw [heq]; exact (((hW_cont b).pow 2).mul hprod_re).div hprod_ns hden_ne
  have hcim : Continuous (fun g => (F g).im) := by
    have heq : (fun g => (F g).im) = fun g =>
      (-(W b g ^ 2 * ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
        (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).im)) /
        ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq :=
          by
      ext g; dsimp only [F]; rw [Cx.div_im]; simp
    rw [heq]; exact (((hW_cont b).pow 2).mul hprod_im).neg.div hprod_ns hden_ne
  have hcabs : Continuous (fun g => (F g).abs) := by
    unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcre.pow 2).add (hcim.pow 2))
  have hA_cont : Continuous (fun g => W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) := by
    have habs_c : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) := by
      have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) =
          fun g => Real.sqrt ((W b g - a * τ₁.re) ^ 2 + (a * τ₁.im) ^ 2) := by
            ext g; unfold Cx.abs Cx.normSq; simp
      rw [heq];
        exact Real.continuous_sqrt.comp
        ((((hW_cont b).sub continuous_const).pow 2).add continuous_const)
    exact (hW_cont b).div habs_c fun g => (Cx.abs_pos (cx_sub_ofReal_mul_ne_zero ha hτ₁)).ne'
  refine ⟨polyGrowth_of_bounded (M := (a * τ₁.im * (a * τ₂.im))⁻¹) hcre (by
    positivity) fun g => (Cx.abs_re_le _).trans (hbd g),
    polyGrowth_of_bounded (M := (a * τ₁.im * (a * τ₂.im))⁻¹) hcim (by
      positivity) fun g => (Cx.abs_im_le _).trans (hbd g),
    polyGrowth_of_bounded (M := (a * τ₁.im * (a * τ₂.im))⁻¹) hcabs (by
      positivity) fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hbd g,
    polyGrowth_of_bounded (M := (a * τ₁.im)⁻¹) hA_cont (by positivity) fun g => ?_⟩
  rw [abs_of_nonneg (div_nonneg (hW0 b g) (Cx.abs_nonneg _)), ← one_div]
  exact div_le_div₀ zero_le_one (hW1 b g) (by positivity) (cx_sub_ofReal_mul_abs_ge ha hτ₁)

lemma bulkPhi_im_eq {C k : ℕ} (p : Fin k → ℝ) {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (z τ : Cx) (hτ : 0 < τ.im) :
    (bulkPhi p W φ β z τ).im =
      z.im + τ.im * φ *
        mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
        by
  unfold bulkPhi cmixExpect
  simp only [Cx.add_im, Cx.sub_im, Cx.ofReal_im, sub_zero, Cx.mul_im, Cx.ofReal_re, zero_mul,
    add_zero]
  have him_fn : ∀ b g, (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im =
      (β * φ * τ.im) * (W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
        fun b g => by
    rw [Cx.div_im]; simp; ring
  have hpg := fun b => (polyGrowth_bulkKernel hW_cont hW0 hW1 (mul_pos hβ hφ) hτ b).2.2.2
  rw [mixExpect_congr him_fn, mixExpect_const_mul (β * φ * τ.im) hpg]
  have hcancel : β⁻¹ * (β * φ * τ.im) = τ.im * φ := by field_simp [hβ.ne']
  rw [← mul_assoc, hcancel]

lemma bulkPhi_im_bounds {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z τ : Cx} (hτ : 0 < τ.im) :
    z.im ≤ (bulkPhi p W φ β z τ).im ∧
    (bulkPhi p W φ β z τ).im ≤ z.im + (β ^ 2 * φ * τ.im)⁻¹ := by
  rw [bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ hτ]
  have ha : 0 < β * φ := mul_pos hβ hφ
  have hpg := fun b => (polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ b).2.2.2
  have hnn : 0 ≤
    mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
    mixExpect_nonneg hp hpg fun b g => div_nonneg (sq_nonneg _) (Cx.normSq_nonneg _)
  have hle :
    mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) ≤
      ((β * φ * τ.im) ^ 2)⁻¹ := by
    have h1 :=
      mixExpect_mono hp hpg (fun _ => polyGrowth_const (((β * φ * τ.im) ^ 2)⁻¹)) fun b g => by
      rw [← one_div]
      exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by
        positivity) cx_sub_ofReal_mul_normSq_ge
    rwa [mixExpect_const (C := C) hp_sum] at h1
  constructor
  · have : 0 ≤
      τ.im * φ *
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
      mul_nonneg (mul_nonneg hτ.le hφ.le) hnn
    linarith
  · have hmul : τ.im * φ *
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) ≤
        τ.im * φ * ((β * φ * τ.im) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
    have hsimp : τ.im * φ * ((β * φ * τ.im) ^ 2)⁻¹ = (β ^ 2 * φ * τ.im)⁻¹ := by
      field_simp [hβ.ne', hφ.ne', hτ.ne']
    linarith

lemma bulkPhi_sub_eq {C k : ℕ} (p : Fin k → ℝ) {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (z τ₁ τ₂ : Cx) (hτ₁ : 0 < τ₁.im) (hτ₂ : 0 < τ₂.im) :
    bulkPhi p W φ β z τ₁ - bulkPhi p W φ β z τ₂ =
      (τ₁ - τ₂) * Cx.ofReal φ * cmixExpect p (fun b g =>
        Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))) := by
  have ha : 0 < β * φ := mul_pos hβ hφ
  have hpg1 := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ₁
  have hpg2 := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ₂
  have hsub : bulkPhi p W φ β z τ₁ - bulkPhi p W φ β z τ₂ =
      Cx.ofReal β⁻¹ *
        (cmixExpect p (fun b g =>
        Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁)) -
        cmixExpect p (fun b g =>
          Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))) := by
    unfold bulkPhi; ring
  rw [hsub, ← cmixExpect_sub (fun b => (hpg1 b).1) (fun b => (hpg1 b).2.1)
    (fun b => (hpg2 b).1) (fun b => (hpg2 b).2.1)]
  have hdiff_pt : ∀ b g,
      Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) -
        Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂) =
      (Cx.ofReal (β * φ) * (τ₁ - τ₂)) *
        (Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))) := fun b g => by
    have hne1 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hτ₁
    have hne2 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hτ₂
    field_simp [hne1, hne2]; ring
  rw [cmixExpect_congr hdiff_pt]
  have hpg_prod := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha hτ₁ hτ₂
  rw [cmixExpect_const_mul _ (fun b => (hpg_prod b).1) (fun b => (hpg_prod b).2.1)]
  rw [← mul_assoc, ← mul_assoc, ← Cx.ofReal_mul]
  have hcancel : β⁻¹ * (β * φ) = φ := by field_simp [hβ.ne']
  rw [hcancel, mul_comm (Cx.ofReal φ) (τ₁ - τ₂)]

/-- Hyperbolic contraction bound for `bulkPhi p W φ β z` on `{τ : τ.im ≥ z.im}` (for `z.im > 0`). -/
lemma bulkPhi_hyperbolic_contraction {C k : ℕ} {p : Fin k →
  ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z τ₁ τ₂ : Cx} (hz : 0 < z.im) (hτ₁ : z.im ≤
      τ₁.im) (hτ₂ : z.im ≤ τ₂.im) :
    let q : ℝ := (β ^ 2 * φ * z.im ^ 2 + 1)⁻¹
    (bulkPhi p W φ β z τ₁ - bulkPhi p W φ β z τ₂).abs /
        Real.sqrt ((bulkPhi p W φ β z τ₁).im * (bulkPhi p W φ β z τ₂).im) ≤
      q * ((τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im)) := by
  intro q
  have hτ₁_pos : 0 < τ₁.im := lt_of_lt_of_le hz hτ₁
  have hτ₂_pos : 0 < τ₂.im := lt_of_lt_of_le hz hτ₂
  have ha : 0 < β * φ := mul_pos hβ hφ
  rw [bulkPhi_sub_eq p hW_cont hW0 hW1 hφ hβ z τ₁ τ₂ hτ₁_pos hτ₂_pos]
  rw [Cx.abs_mul, Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ]
  let F : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
    Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))
  let A : Fin k → (Fin (C + k) → ℝ) → ℝ :=
    fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).abs
  let B : Fin k → (Fin (C + k) → ℝ) → ℝ :=
    fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).abs
  have hpg12 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha hτ₁_pos hτ₂_pos
  have hpg21 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha hτ₂_pos hτ₁_pos
  have hF_abs_eq : ∀ b g, (F b g).abs = A b g * B b g := fun b g => by
    dsimp only [F, A, B];
      rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul, sq, div_mul_div_comm]
  have hcm_le : (cmixExpect p F).abs ≤
    Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) := by
    have h1 :=
      abs_cmixExpect_le hp (fun b => (hpg12 b).1) (fun b => (hpg12 b).2.1) (fun b =>
      (hpg12 b).2.2.1)
    rw [mixExpect_congr hF_abs_eq] at h1
    exact h1.trans (Real.le_sqrt_of_sq_le (mixExpect_cs hp (fun b => (hpg12 b).2.2.2) (fun b =>
      (hpg21 b).2.2.2)))
  set K₁ : ℝ :=
    τ₁.im * φ *
    mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).normSq)
  set K₂ : ℝ :=
    τ₂.im * φ *
    mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).normSq)
  have hA2_eq : mixExpect p (fun b g => A b g ^ 2) =
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).normSq) :=
    mixExpect_congr fun b g => by dsimp only [A]; rw [div_pow, Cx.abs_sq]
  have hB2_eq : mixExpect p (fun b g => B b g ^ 2) =
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).normSq) :=
    mixExpect_congr fun b g => by dsimp only [B]; rw [div_pow, Cx.abs_sq]
  have him1 : (bulkPhi p W φ β z τ₁).im = z.im + K₁ :=
    bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ₁ hτ₁_pos
  have him2 : (bulkPhi p W φ β z τ₂).im = z.im + K₂ :=
    bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ₂ hτ₂_pos
  have hK1_bd : 0 ≤ K₁ ∧ K₁ ≤ (β ^ 2 * φ * z.im)⁻¹ := by
    have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hτ₁_pos
    rw [him1] at hb
    exact ⟨by linarith, (by linarith : K₁ ≤ (β ^ 2 * φ * τ₁.im)⁻¹).trans
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hτ₁ (by positivity)))⟩
  have hK2_bd : 0 ≤ K₂ ∧ K₂ ≤ (β ^ 2 * φ * z.im)⁻¹ := by
    have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hτ₂_pos
    rw [him2] at hb
    exact ⟨by linarith, (by linarith : K₂ ≤ (β ^ 2 * φ * τ₂.im)⁻¹).trans
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hτ₂ (by positivity)))⟩
  have hratio : ∀ K : ℝ, 0 ≤ K → K ≤ (β ^ 2 * φ * z.im)⁻¹ → K / (z.im + K) ≤ q :=
    fun K hK0 hK_le => by
    rw [div_le_iff₀ (by linarith)]
    dsimp only [q]
    have hden_pos : 0 < β ^ 2 * φ * z.im ^ 2 + 1 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hden_pos]
    have hmul : K * (β ^ 2 * φ * z.im) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ β ^ 2 * φ * z.im)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have hmul_z : K * (β ^ 2 * φ * z.im ^ 2) ≤ z.im := by
      have := mul_le_mul_of_nonneg_right hmul hz.le
      linarith [show K * (β ^ 2 * φ * z.im) * z.im = K * (β ^ 2 * φ * z.im ^ 2) by ring]
    linarith
  have hK1_q : K₁ / (z.im + K₁) ≤ q := hratio K₁ hK1_bd.1 hK1_bd.2
  have hK2_q : K₂ / (z.im + K₂) ≤ q := hratio K₂ hK2_bd.1 hK2_bd.2
  have hsq_id : φ *
    Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) /
      Real.sqrt ((z.im + K₁) * (z.im + K₂)) =
      Real.sqrt ((K₁ / (z.im + K₁)) * (K₂ / (z.im + K₂))) / Real.sqrt (τ₁.im * τ₂.im) := by
    rw [hA2_eq, hB2_eq]
    have hE1_nn : 0 ≤
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).normSq) :=
      nonneg_of_mul_nonneg_right hK1_bd.1 (by positivity)
    have hE2_nn : 0 ≤
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).normSq) :=
      nonneg_of_mul_nonneg_right hK2_bd.1 (by positivity)
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hE1_nn hE2_nn),
      Real.sq_sqrt (by nlinarith [hK1_bd.1, hK2_bd.1]),
      Real.sq_sqrt (mul_nonneg (div_nonneg hK1_bd.1 (by
        linarith [hK1_bd.1])) (div_nonneg hK2_bd.1 (by linarith [hK2_bd.1]))),
      Real.sq_sqrt (mul_pos hτ₁_pos hτ₂_pos).le]
    dsimp only [K₁, K₂]
    field_simp [hτ₁_pos.ne', hτ₂_pos.ne', show z.im + K₁ ≠ 0 by linarith [hK1_bd.1],
      show z.im + K₂ ≠ 0 by linarith [hK2_bd.1]]
  have hsqrt_q : Real.sqrt ((K₁ / (z.im + K₁)) * (K₂ / (z.im + K₂))) ≤ q := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,
      by simpa [sq] using mul_le_mul hK1_q hK2_q (div_nonneg hK2_bd.1 (by linarith [hK2_bd.1])) (by
      positivity)⟩
  rw [him1, him2]
  have hfac_nn : 0 ≤ (τ₁ - τ₂).abs * φ := mul_nonneg (Cx.abs_nonneg _) hφ.le
  calc (τ₁ - τ₂).abs * φ * (cmixExpect p F).abs / Real.sqrt ((z.im + K₁) * (z.im + K₂))
      ≤ (τ₁ - τ₂).abs * φ *
        Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) /
          Real.sqrt ((z.im + K₁) * (z.im + K₂)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcm_le hfac_nn) (Real.sqrt_nonneg _)
    _ = (τ₁ - τ₂).abs *
      (φ * Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) /
          Real.sqrt ((z.im + K₁) * (z.im + K₂))) := by ring
    _ = (τ₁ - τ₂).abs *
      (Real.sqrt ((K₁ / (z.im + K₁)) * (K₂ / (z.im + K₂))) / Real.sqrt (τ₁.im * τ₂.im)) := by
      rw [hsq_id]
    _ ≤ (τ₁ - τ₂).abs * (q / Real.sqrt (τ₁.im * τ₂.im)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsqrt_q (Real.sqrt_nonneg _))
          (Cx.abs_nonneg _)
    _ = q * ((τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im)) := by ring

/-- Helper: a sequence in `Cx` with geometrically bounded steps `|seq(n+1) - seq(n)| ≤ C * q^n`
(`0 ≤ q < 1`)
converges to a limit `τ_lim : Cx`. -/
lemma exists_tendsto_of_geom_step {seq : ℕ → Cx} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ n : ℕ, (seq (n + 1) - seq n).abs ≤ C * q ^ n) :
    ∃ τ_lim : Cx, Tendsto (fun n => (seq n).re) atTop (𝓝 τ_lim.re) ∧
      Tendsto (fun n => (seq n).im) atTop (𝓝 τ_lim.im) ∧
      Tendsto (fun n => (seq n - τ_lim).abs) atTop (𝓝 0) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hdist_le : ∀ m n : ℕ, m ≤ n → (seq n - seq m).abs ≤ (C / (1 - q)) * q ^ m := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsum : (seq (m + k) - seq m).abs ≤ C * ∑ j ∈ Finset.range k, q ^ (m + j) := by
      clear hmn
      induction k with
      | zero => simp [Cx.abs, Cx.normSq]
      | succ k ih =>
        have htri : (seq (m + (k + 1)) - seq m).abs ≤
            (seq (m + k + 1) - seq (m + k)).abs + (seq (m + k) - seq m).abs := by
          have hrew : seq (m + (k + 1)) - seq m =
            (seq (m + k + 1) - seq (m + k)) + (seq (m + k) - seq m) := by
            rw [Nat.add_assoc]; ring
          rw [hrew]; exact Cx.abs_add_le _ _
        rw [Finset.sum_range_succ, mul_add]
        linarith [hstep (m + k), ih]
    have hgeom : ∑ j ∈ Finset.range k, q ^ (m + j) ≤ q ^ m / (1 - q) := by
      have hfac : ∑ j ∈ Finset.range k, q ^ (m + j) = q ^ m * ∑ j ∈ Finset.range k, q ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_add q m j
      rw [hfac, geom_sum_eq hq1.ne]
      have hrew : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
        have hne1 : q - 1 ≠ 0 := by linarith
        field_simp [hne1, h1q.ne']; ring
      rw [hrew]
      have h1 : (1 - q ^ k) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 k]) h1q.le
      calc q ^ m * ((1 - q ^ k) / (1 - q)) ≤ q ^ m * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0 m)
        _ = q ^ m / (1 - q) := by ring
    calc (seq (m + k) - seq m).abs ≤ C * (q ^ m / (1 - q)) :=
      hsum.trans (mul_le_mul_of_nonneg_left hgeom hC)
      _ = (C / (1 - q)) * q ^ m := by ring
  have hcauchy_coord : ∀ f : Cx → ℝ, (∀ z : Cx, |f z| ≤ z.abs) →
    (∀ z w : Cx, f (z - w) = f z - f w) →
      CauchySeq (fun n => f (seq n)) := by
    intro f hf_le hf_sub
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hq_lim : Tendsto (fun m : ℕ => (C / (1 - q)) * q ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C / (1 - q))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq_lim) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hnn_m : 0 ≤ (C / (1 - q)) * q ^ m := mul_nonneg (div_nonneg hC h1q.le) (pow_nonneg hq0 m)
    have hnn_n : 0 ≤ (C / (1 - q)) * q ^ n := mul_nonneg (div_nonneg hC h1q.le) (pow_nonneg hq0 n)
    have hbd_m : (C / (1 - q)) * q ^ m < ε := by
      have h := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_m] at h; exact h
    have hbd_n : (C / (1 - q)) * q ^ n < ε := by
      have h := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_n] at h; exact h
    rcases le_total m n with h | h
    · rw [abs_sub_comm, ← hf_sub];
        exact ((hf_le (seq n - seq m)).trans (hdist_le m n h)).trans_lt hbd_m
    · rw [← hf_sub]; exact ((hf_le (seq m - seq n)).trans (hdist_le n m h)).trans_lt hbd_n
  obtain ⟨u, hu⟩ :=
    cauchySeq_tendsto_of_complete (hcauchy_coord Cx.re Cx.abs_re_le (fun _ _ => rfl))
  obtain ⟨v, hv⟩ :=
    cauchySeq_tendsto_of_complete (hcauchy_coord Cx.im Cx.abs_im_le (fun _ _ => rfl))
  refine ⟨⟨u, v⟩, hu, hv, ?_⟩
  unfold Cx.abs Cx.normSq
  have h1 :
    Tendsto (fun n =>
    ((seq n).re - u) ^ 2 + ((seq n).im - v) ^ 2) atTop (𝓝 ((u - u) ^ 2 + (v - v) ^ 2)) :=
    ((hu.sub (tendsto_const_nhds (x := u))).pow 2).add ((hv.sub (tendsto_const_nhds (x :=
      v))).pow 2)
  have h0 : (u - u) ^ 2 + (v - v) ^ 2 = 0 := by ring
  rw [h0] at h1
  simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1

/-- Existence and uniqueness of the fixed point `τ(z) ∈ ℂ⁺` of `bulkPhi p W φ β z`. -/
lemma existsUnique_bulkTau {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    ∃! τ : Cx, 0 < τ.im ∧ τ = bulkPhi p W φ β z τ := by
  set q : ℝ := (β ^ 2 * φ * z.im ^ 2 + 1)⁻¹
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]; rw [inv_lt_one_iff₀]; right;
      nlinarith [sq_pos_of_pos hz, mul_pos (sq_pos_of_pos hβ) hφ]
  have huniq : ∀ τ₁ τ₂ : Cx, 0 < τ₁.im → τ₁ = bulkPhi p W φ β z τ₁ →
      0 < τ₂.im → τ₂ = bulkPhi p W φ β z τ₂ → τ₁ = τ₂ := by
    intro τ₁ τ₂ h1 heq1 h2 heq2
    have hge1 : z.im ≤ τ₁.im := by
      rw [heq1]; exact (bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ h1).1
    have hge2 : z.im ≤ τ₂.im := by
      rw [heq2]; exact (bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ h2).1
    have hcon := bulkPhi_hyperbolic_contraction hp hp_sum hW_cont hW0 hW1 hφ hβ hz hge1 hge2
    rw [← heq1, ← heq2] at hcon
    have hnn : 0 ≤ (τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im) :=
      div_nonneg (Cx.abs_nonneg _) (Real.sqrt_nonneg _)
    have hzero : (τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im) = 0 := by nlinarith
    have hden_pos : 0 < Real.sqrt (τ₁.im * τ₂.im) := Real.sqrt_pos.mpr (mul_pos h1 h2)
    exact sub_eq_zero.mp (Cx.abs_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hden_pos.ne'))
  let seq : ℕ → Cx := fun n => Nat.rec z (fun _ prev => bulkPhi p W φ β z prev) n
  have hseq_im : ∀ n : ℕ, z.im ≤ (seq n).im ∧ (seq n).im ≤ z.im + (β ^ 2 * φ * z.im)⁻¹ := by
    intro n
    induction n with
    | zero =>
      change z.im ≤ z.im ∧ z.im ≤ z.im + (β ^ 2 * φ * z.im)⁻¹
      exact ⟨le_rfl, by linarith [show (0 : ℝ) < (β ^ 2 * φ * z.im)⁻¹ by positivity]⟩
    | succ n ih =>
      have hpos : 0 < (seq n).im := lt_of_lt_of_le hz ih.1
      have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hpos
      refine ⟨hb.1, hb.2.trans ?_⟩
      gcongr; exact ih.1
  set M : ℝ := z.im + (β ^ 2 * φ * z.im)⁻¹
  have hM_pos : 0 < M := by positivity
  set d₀ : ℝ := (seq 1 - seq 0).abs / Real.sqrt ((seq 1).im * (seq 0).im)
  have hd₀_nn : 0 ≤ d₀ := div_nonneg (Cx.abs_nonneg _) (Real.sqrt_nonneg _)
  have hstep_rho : ∀ n : ℕ,
    (seq (n + 1) - seq n).abs / Real.sqrt ((seq (n + 1)).im * (seq n).im) ≤ q ^ n * d₀ := by
    intro n
    induction n with
    | zero => simp [d₀]
    | succ n ih =>
      have hcon := bulkPhi_hyperbolic_contraction hp hp_sum hW_cont hW0 hW1 hφ hβ hz
        (hseq_im (n + 1)).1 (hseq_im n).1
      calc (seq (n + 2) - seq (n + 1)).abs / Real.sqrt ((seq (n + 2)).im * (seq (n + 1)).im)
          ≤ q * ((seq (n + 1) - seq n).abs / Real.sqrt ((seq (n + 1)).im * (seq n).im)) := hcon
        _ ≤ q * (q ^ n * d₀) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ = q ^ (n + 1) * d₀ := by rw [pow_succ']; ring
  have hstep_abs : ∀ n : ℕ, (seq (n + 1) - seq n).abs ≤ (M * d₀) * q ^ n := fun n => by
    have hsqrt_le : Real.sqrt ((seq (n + 1)).im * (seq n).im) ≤ M :=
      Real.sqrt_le_iff.mpr ⟨hM_pos.le,
        by simpa [sq] using mul_le_mul (hseq_im (n +
        1)).2 (hseq_im n).2 (lt_of_lt_of_le hz (hseq_im n).1).le hM_pos.le⟩
    have hpos_sq : 0 < Real.sqrt ((seq (n + 1)).im * (seq n).im) :=
      Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le hz (hseq_im (n +
        1)).1) (lt_of_lt_of_le hz (hseq_im n).1))
    have h1 := (div_le_iff₀ hpos_sq).mp (hstep_rho n)
    calc (seq (n + 1) - seq n).abs ≤ q ^ n * d₀ * Real.sqrt ((seq (n + 1)).im * (seq n).im) := h1
      _ ≤ q ^ n * d₀ * M := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (M * d₀) * q ^ n := by ring
  obtain ⟨τ_lim, _, hv_lim, hlim_abs⟩ :=
    exists_tendsto_of_geom_step (mul_nonneg hM_pos.le hd₀_nn) hq_pos.le hq_lt1 hstep_abs
  have hτ_ge : z.im ≤ τ_lim.im := ge_of_tendsto hv_lim (Eventually.of_forall fun n => (hseq_im n).1)
  have hτ_pos : 0 < τ_lim.im := lt_of_lt_of_le hz hτ_ge
  have hphi_abs :
    Tendsto (fun n => (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n => (M * q / z.im) * (seq n - τ_lim).abs) atTop (𝓝 0) := by
      simpa using hlim_abs.const_mul (M * q / z.im)
    refine squeeze_zero (fun _ => Cx.abs_nonneg _) (fun n => ?_) hdom
    have hcon :=
      bulkPhi_hyperbolic_contraction hp hp_sum hW_cont hW0 hW1 hφ hβ hz (hseq_im n).1 hτ_ge
    have hτlim_phi := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hτ_pos
    have h2le : (bulkPhi p W φ β z τ_lim).im ≤ M := hτlim_phi.2.trans (by dsimp only [M]; gcongr)
    have hden1_le : Real.sqrt ((bulkPhi p W φ β z (seq n)).im * (bulkPhi p W φ β z τ_lim).im) ≤ M :=
      Real.sqrt_le_iff.mpr ⟨hM_pos.le,
        by simpa [sq] using mul_le_mul (hseq_im (n +
        1)).2 h2le (hz.trans_le hτlim_phi.1).le hM_pos.le⟩
    have hden2_ge : z.im ≤ Real.sqrt ((seq n).im * τ_lim.im) :=
      Real.le_sqrt hz.le (mul_nonneg (hz.trans_le (hseq_im n).1).le hτ_pos.le) |>.mpr
        (by simpa [sq] using mul_le_mul (hseq_im n).1 hτ_ge hz.le (hz.trans_le (hseq_im n).1).le)
    have hden1_pos : 0 <
      Real.sqrt ((bulkPhi p W φ β z (seq n)).im * (bulkPhi p W φ β z τ_lim).im) :=
      Real.sqrt_pos.mpr (mul_pos (hz.trans_le (hseq_im (n + 1)).1) (hz.trans_le hτlim_phi.1))
    have h1 := (div_le_iff₀ hden1_pos).mp hcon
    have hq_nn : 0 ≤ q * ((seq n - τ_lim).abs / z.im) :=
      mul_nonneg hq_pos.le (div_nonneg (Cx.abs_nonneg _) hz.le)
    have hstep1 : q * ((seq n - τ_lim).abs / Real.sqrt ((seq n).im * τ_lim.im)) ≤
      q * ((seq n - τ_lim).abs / z.im) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Cx.abs_nonneg _) hz hden2_ge) hq_pos.le
    calc (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs
        ≤ q * ((seq n - τ_lim).abs / Real.sqrt ((seq n).im * τ_lim.im)) *
            Real.sqrt ((bulkPhi p W φ β z (seq n)).im * (bulkPhi p W φ β z τ_lim).im) := h1
      _ ≤ q * ((seq n - τ_lim).abs / z.im) * M :=
        mul_le_mul hstep1 hden1_le (Real.sqrt_nonneg _) hq_nn
      _ = (M * q / z.im) * (seq n - τ_lim).abs := by ring
  have hfp : τ_lim = bulkPhi p W φ β z τ_lim := by
    have hshift := hlim_abs.comp (tendsto_add_atTop_nat 1)
    have hsum : Tendsto (fun n => ((fun k => (seq k - τ_lim).abs) ∘ (fun k => k + 1)) n +
        (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs) atTop (𝓝 0) := by
      simpa using hshift.add hphi_abs
    have hle_zero : (τ_lim - bulkPhi p W φ β z τ_lim).abs ≤ 0 :=
      ge_of_tendsto hsum (Eventually.of_forall fun n => by
        change (τ_lim - bulkPhi p W φ β z τ_lim).abs ≤
          (bulkPhi p W φ β z (seq n) - τ_lim).abs +
            (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs
        have htri := Cx.abs_sub_le τ_lim (bulkPhi p W φ β z (seq n)) (bulkPhi p W φ β z τ_lim)
        rwa [Cx.abs_sub_rev τ_lim (bulkPhi p W φ β z (seq n))] at htri)
    exact sub_eq_zero.mp (Cx.abs_eq_zero.mp (le_antisymm hle_zero (Cx.abs_nonneg _)))
  exact ⟨τ_lim, ⟨hτ_pos, hfp⟩, fun τ ⟨hτp, hτeq⟩ => huniq τ τ_lim hτp hτeq hτ_pos hfp⟩

/-- Unique `ℂ⁺` fixed point `τ(z)` of `bulkPhi p W φ β z` (returns `0` outside `ℂ⁺`). -/
noncomputable def bulkTau {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z : Cx) : Cx :=
  open Classical in
  if h : ∃ τ : Cx, 0 < τ.im ∧ τ = bulkPhi p W φ β z τ then Classical.choose h else 0

/-- Unique `ℂ⁺` Stieltjes solution `S(z) := -(bulkTau z)⁻¹` on `ℂ⁺`. -/
noncomputable def bulkS {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z : Cx) : Cx :=
  -(bulkTau p W φ β z)⁻¹

/-- Derivative kernel `D(τ₁, τ₂) = φ E[W² / ((W - β φ τ₁)(W - β φ τ₂))]`. -/
noncomputable def bulkD {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (τ₁ τ₂ : Cx) : Cx :=
  Cx.ofReal φ * cmixExpect p (fun b g =>
    Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂)))

lemma bulkTau_spec {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    0 < (bulkTau p W φ β z).im ∧ bulkTau p W φ β z = bulkPhi p W φ β z (bulkTau p W φ β z) := by
  classical
  have hex : ∃ τ : Cx, 0 < τ.im ∧ τ = bulkPhi p W φ β z τ :=
    (existsUnique_bulkTau hp hp_sum hW_cont hW0 hW1 hφ hβ hz).exists
  simp only [bulkTau, dite_eq_left hex]
  exact Classical.choose_spec hex

lemma bulkTau_im_ge {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    z.im ≤ (bulkTau p W φ β z).im := by
  have hs := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  rw [hs.2]
  exact (bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ hs.1).1


end EffectiveBulkTheory
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
