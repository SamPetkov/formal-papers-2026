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

public import Papers.small_snr_monotonicity.Part10

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 11)

Part 11 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section EffectiveBulkTheory

/-- Cauchy-kernel improper integral `∫_{-∞}^∞ η / ((t - x₀)^2 + η^2) dt = cauchyConst` for `η >
0`. -/
lemma hasImpInt_cauchy_kernel (x₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    HasImpInt (fun t : ℝ => η / ((t - x₀) ^ 2 + η ^ 2)) cauchyConst := by
  have hscale : HasImpInt (fun u : ℝ => η / (u ^ 2 + η ^ 2)) cauchyConst := by
    have h1 :=
      hasImpInt_const_mul η⁻¹
      (hasImpInt_const_mul_arg (inv_ne_zero hη.ne') hasImpInt_inv_one_add_sq)
    have hval : η⁻¹ * (|η⁻¹|⁻¹ * cauchyConst) = cauchyConst := by
      rw [abs_inv, abs_of_pos hη, inv_inv, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
    rw [hval] at h1
    refine hasImpInt_congr (fun u => ?_) h1
    field_simp [hη.ne']; ring
  have hc : Continuous (fun u : ℝ => η / (u ^ 2 + η ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) fun u => ne_of_gt (by positivity)
  have htail : ∀ u : ℝ, 1 ≤ |u| → |η / (u ^ 2 + η ^ 2)| ≤ η / u ^ 2 := fun u hu => by
    rw [abs_of_pos (by positivity)]
    have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
    exact div_le_div_of_nonneg_left hη.le hu2 (by linarith [sq_nonneg η])
  have hsh := impInt_add_const_of_continuous_tail (-x₀) hη.le hc htail
  rw [impInt_eq_of_hasImpInt hscale] at hsh
  exact hasImpInt_congr (fun t => by simp [sub_eq_add_neg]) hsh

/-- General improper-integral & tail properties of `impIntIic x g` for continuous `g` with `M /
t²` tail. -/
lemma impIntIic_props_of_continuous_tail {g : ℝ → ℝ} {R₀ M : ℝ}
    (hg : Continuous g) (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M)
    (htail : ∀ t : ℝ, R₀ ≤ |t| → |g t| ≤ M / t ^ 2) :
    ImpIntegrable g ∧
    (∀ x : ℝ, ImpIntegrableIic x g) ∧
    (∀ x y : ℝ, x ≤ y → impIntIic y g - impIntIic x g = rInt x y g) ∧
    (∀ x : ℝ, HasDerivAt (fun u => impIntIic u g) (g x) x) ∧
    (∀ x : ℝ, x ≤ -R₀ → |impIntIic x g| ≤ M / (-x)) ∧
    (∀ x : ℝ, R₀ ≤ x → |impInt g - impIntIic x g| ≤ M / x) := by
  have hg_int : ∀ a b : ℝ, a ≤ b → RIntegrable g a b := fun a b hab =>
    rIntegrable_of_continuousOn hab hg.continuousOn
  have hg_add : ∀ a c b : ℝ, a ≤ c → c ≤ b → rInt a c g + rInt c b g = rInt a b g :=
    fun a c b hac hcb =>
    rInt_add_adjacent_of_continuousOn hac hcb hg.continuousOn
  -- Bound |g| ≤ B₀ on [-R₀, R₀] so |g t| ≤ M₀ / t^2 for all |t| ≥ 1
  obtain ⟨B₀, hB₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc (-R₀) R₀))
  set M₀ : ℝ := max M (max B₀ 0 * R₀ ^ 2)
  have hM₀ : 0 ≤ M₀ := le_trans hM (le_max_left _ _)
  have htail1 : ∀ t : ℝ, 1 ≤ |t| → |g t| ≤ M₀ / t ^ 2 := fun t ht => by
    have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
    by_cases hbig : R₀ ≤ |t|
    · exact (htail t hbig).trans (div_le_div_of_nonneg_right (le_max_left _ _) ht2.le)
    · push Not at hbig
      have ht_mem : t ∈ Set.Icc (-R₀) R₀ := abs_le.mp hbig.le
      have hgt : |g t| ≤ max B₀ 0 := (by
        simpa [Real.norm_eq_abs] using hB₀ t ht_mem : |g t| ≤ B₀).trans (le_max_left _ _)
      have htsq : t ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hbig.le 2
      have h1 : |g t| ≤ (max B₀ 0 * R₀ ^ 2) / t ^ 2 := by
        rw [le_div_iff₀ ht2]; nlinarith [le_max_right B₀ 0]
      exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) ht2.le)
  have hg_imp : ImpIntegrable g := (impIntegrable_of_continuous_tail hM₀ hg htail1).1
  -- ImpIntegrableIic x g for every x
  have hiic : ∀ x : ℝ, ImpIntegrableIic x g := fun x => by
    set A : ℝ := max R₀ (2 * |x| + 1)
    obtain ⟨B₁, hB₁⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc (-A) (max x A)))
    set Mx : ℝ := max (9 * M / 4) (max B₁ 0 * (|x| + A) ^ 2)
    have hMx : 0 ≤ Mx := le_trans (by positivity) (le_max_left _ _)
    refine (hasImpIntIic_of_tail_inv_sq (B := x) (M := Mx) hMx
      (fun a b hab _ => hg_int a b hab) (fun a c b hac hcb _ => hg_add a c b hac hcb) fun t ht =>
        ?_).1
    have hxt_pos : 0 < x - t := by linarith
    by_cases hbig : t ≤ -A
    · have ht_abs : A ≤ |t| := by
        rw [abs_of_neg (by linarith [le_max_left R₀ (2 * |x| + 1)])]; linarith
      have htR₀ : R₀ ≤ |t| := (le_max_left _ _).trans ht_abs
      have hxt_le : x - t ≤ (3 / 2 : ℝ) * |t| := by
        have h2x : 2 * |x| + 1 ≤ |t| := (le_max_right _ _).trans ht_abs
        have habs_t : -t = |t| := by rw [abs_of_neg (by linarith [le_max_left R₀ (2 * |x| + 1)])]
        linarith [le_abs_self x]
      have hsq : (x - t) ^ 2 ≤ (9 / 4 : ℝ) * t ^ 2 := by
        have h1 := pow_le_pow_left₀ hxt_pos.le hxt_le 2
        rw [mul_pow, sq_abs] at h1; linarith
      have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; nlinarith [htR₀, hR₀]
      have h1 : M / t ^ 2 ≤ (9 * M / 4) / (x - t) ^ 2 := by
        rw [div_le_div_iff₀ ht2 (sq_pos_of_pos hxt_pos)]; nlinarith
      exact (htail t htR₀).trans
        (h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    · push Not at hbig
      have ht_mem : t ∈ Set.Icc (-A) (max x A) :=
        ⟨hbig.le, (by linarith : t ≤ x).trans (le_max_left _ _)⟩
      have hgt : |g t| ≤ max B₁ 0 := (by
        simpa [Real.norm_eq_abs] using hB₁ t ht_mem : |g t| ≤ B₁).trans (le_max_left _ _)
      have hxt_le : x - t ≤ |x| + A := by linarith [le_abs_self x]
      have hsq : (x - t) ^ 2 ≤ (|x| + A) ^ 2 := pow_le_pow_left₀ hxt_pos.le hxt_le 2
      have h1 : |g t| ≤ (max B₁ 0 * (|x| + A) ^ 2) / (x - t) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hxt_pos)]; nlinarith [le_max_right B₁ 0]
      exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  -- Difference identity: impIntIic y g - impIntIic x g = rInt x y g
  have hdiff : ∀ x y : ℝ, x ≤ y → impIntIic y g - impIntIic x g = rInt x y g := fun x y hxy => by
    have hx := hasImpIntIic_impIntIic (hiic x)
    have hy := hasImpIntIic_impIntIic (hiic y)
    have hshift : Tendsto (fun R : ℝ => rInt (x - (R - (y - x))) x g + rInt x y g) atTop
        (𝓝 (impIntIic x g + rInt x y g)) := by
      have harg : Tendsto (fun R : ℝ => R - (y - x)) atTop atTop := by
        have hrew : (fun R : ℝ => R - (y - x)) = fun R => R + (-(y - x)) := by ext R; ring
        rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
      exact (hx.2.comp harg).add tendsto_const_nhds
    have hcongr : Tendsto (fun R : ℝ => rInt (y - R) y g) atTop (𝓝 (impIntIic x g + rInt x y g)) :=
      by
      refine hshift.congr' ?_
      filter_upwards [eventually_ge_atTop (y - x)] with R hR
      have hrew : x - (R - (y - x)) = y - R := by ring
      rw [hrew]
      exact hg_add (y - R) x y (by linarith) hxy
    linarith [tendsto_nhds_unique hy.2 hcongr]
  -- Derivative: HasDerivAt (fun u => impIntIic u g) (g x) x
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u => impIntIic u g) (g x) x := fun x => by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := (Metric.continuousAt_iff.mp hg.continuousAt) (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun u hu => ?_⟩
    rw [Real.dist_eq] at hu ⊢; rw [sub_zero]
    by_cases hux : u = x
    · subst hux; simpa using hε
    have hbd_seg : |impIntIic u g - impIntIic x g - (u - x) * g x| ≤ (ε / 2) * |u - x| := by
      rcases le_total x u with hxu | hux_le
      · rw [hdiff x u hxu, abs_of_nonneg (sub_nonneg.mpr hxu)]
        have hsub := hasRInt_sub (hasRInt_rInt (hg_int x u hxu)) (hasRInt_const (g x) x u)
        rw [mul_comm (g x)] at hsub
        exact abs_hasRInt_le_const hxu hsub fun t ht => by
          have htx : |t - x| < δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
            exact (sub_le_sub_right ht.2 x).trans_lt (by
              rwa [abs_of_nonneg (sub_nonneg.mpr hxu)] at hu)
          exact (by simpa [Real.dist_eq] using hδ_prop htx : |g t - g x| < ε / 2).le
      · have heq : impIntIic u g - impIntIic x g - (u - x) * g x =
            -(rInt u x g - (x - u) * g x) := by linarith [hdiff u x hux_le]
        rw [heq, abs_neg, abs_sub_comm u x, abs_of_nonneg (sub_nonneg.mpr hux_le)]
        have hsub := hasRInt_sub (hasRInt_rInt (hg_int u x hux_le)) (hasRInt_const (g x) u x)
        rw [mul_comm (g x)] at hsub
        exact abs_hasRInt_le_const hux_le hsub fun t ht => by
          have htx : |t - x| < δ := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            exact (sub_le_sub_left ht.1 x).trans_lt (by
              rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hux_le)] at hu)
          exact (by simpa [Real.dist_eq] using hδ_prop htx : |g t - g x| < ε / 2).le
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |u - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hux)
    calc |u - x|⁻¹ * |impIntIic u g - impIntIic x g - (u - x) * g x|
        ≤ |u - x|⁻¹ * ((ε / 2) * |u - x|) := mul_le_mul_of_nonneg_left hbd_seg (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  -- Left tail: x ≤ -R₀ → |impIntIic x g| ≤ M / (-x)
  have hleft_tail : ∀ x : ℝ, x ≤ -R₀ → |impIntIic x g| ≤ M / (-x) := fun x hx => by
    have hmx_pos : 0 < -x := by linarith
    have hR_bd : ∀ R : ℝ, 0 < R → |rInt (x - R) x g| ≤ M / (-x) := fun R hR => by
      have h0 : HasRInt g (-(R - x)) (-(-x)) (rInt (x - R) x g) := by
        have h1 : -(R - x) = x - R := by ring
        have h2 : -(-x) = x := neg_neg x
        rw [h1, h2]; exact hasRInt_rInt (hg_int (x - R) x (by linarith))
      have hneg := hasRInt_neg_arg h0
      have hinv := hasRInt_const_mul M (hasRInt_inv_sq hmx_pos (by linarith : -x ≤ R - x))
      have habs := abs_hasRInt_le_of_le (by linarith) hneg hinv fun u hu => by
        have huR₀ : R₀ ≤ |-u| := by rw [abs_neg, abs_of_pos (by linarith [hu.1])]; linarith [hu.1]
        have hsq : (-u) ^ 2 = u ^ 2 := neg_sq u
        simpa [div_eq_mul_inv, hsq] using htail (-u) huR₀
      have hsub : M * ((-x)⁻¹ - (R - x)⁻¹) ≤ M / (-x) := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R - x by linarith)]
      exact habs.trans hsub
    exact le_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp (hasImpIntIic_impIntIic (hiic x)).2)
      ((eventually_gt_atTop (0 : ℝ)).mono hR_bd)
  -- Right tail: R₀ ≤ x → |impInt g - impIntIic x g| ≤ M / x
  have hright_tail : ∀ x : ℝ, R₀ ≤ x → |impInt g - impIntIic x g| ≤ M / x := fun x hx => by
    have hx_pos : 0 < x := by linarith
    have hR_bd : ∀ R : ℝ, x ≤ R → |rInt (-R) R g - rInt (x - (x + R)) x g| ≤ M / x := fun R hR => by
      have hrew : x - (x + R) = -R := by ring
      rw [hrew]
      have hsp := hg_add (-R) x R (by linarith) hR
      have heq : rInt (-R) R g - rInt (-R) x g = rInt x R g := by linarith
      rw [heq]
      have hinv := hasRInt_const_mul M (hasRInt_inv_sq hx_pos hR)
      have habs := abs_hasRInt_le_of_le hR (hasRInt_rInt (hg_int x R hR)) hinv fun u hu => by
        have huR₀ : R₀ ≤ |u| := by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1]
        simpa [div_eq_mul_inv] using htail u huR₀
      have hsub : M * (x⁻¹ - R⁻¹) ≤ M / x := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R by linarith)]
      exact habs.trans hsub
    have harg : Tendsto (fun R : ℝ => x + R) atTop atTop :=
      (tendsto_const_nhds (x := x)).add_atTop tendsto_id
    have ht := continuous_abs.continuousAt.tendsto.comp
      ((hasImpInt_impInt hg_imp).2.sub ((hasImpIntIic_impIntIic (hiic x)).2.comp harg))
    exact le_of_tendsto ht ((eventually_ge_atTop x).mono hR_bd)
  exact ⟨hg_imp, hiic, hdiff, hderiv, hleft_tail, hright_tail⟩

/-- Asymptotic Cauchy rectangle: if `H` is `C¹` on `{Im w ≥ 0}` and `|H w| ≤ C_bd / R²` on the 3
outer
edges of `[-R, R] × [0, R]` for large `R`, then `cRInt (-R) R (H ⟨t, 0⟩) → 0`. -/
lemma cauchy_rect_bottom_tendsto_zero {H H' : Cx → Cx} {R_min C_bd : ℝ}
    (_hC : 0 ≤ C_bd)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) {p | 0 ≤ p.2})
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) {p | 0 ≤ p.2})
    (hH're : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).re) {p | 0 ≤ p.2})
    (hH'im : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).im) {p | 0 ≤ p.2})
    (hderiv : ∀ x y : ℝ, 0 ≤ y → HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩)
    (houter : ∀ R : ℝ, max 1 R_min ≤ R →
      (∀ x ∈ Set.Icc (-R) R, (H ⟨x, R⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨R, y⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨-R, y⟩).abs ≤ C_bd / R ^ 2)) :
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).re) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).im) atTop (𝓝 0) := by
  have habs_bd : ∀ R : ℝ, max 1 R_min ≤ R →
      (cRInt (-R) R (fun t => H ⟨t, 0⟩)).abs ≤ 4 * C_bd / R := by
    intro R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hsub : Set.Icc (-R) R ×ˢ Set.Icc 0 R ⊆ {p : ℝ × ℝ | 0 ≤ p.2} := fun p hp => hp.2.1
    have hrect := cauchy_rect_eq_zero (by linarith : -R ≤ R) (by linarith : (0 : ℝ) ≤ R)
      (hHre.mono hsub) (hHim.mono hsub) (hH're.mono hsub) (hH'im.mono hsub)
      fun x _ y hy => hderiv x y hy.1
    have hbot_eq : cRInt (-R) R (fun t => H ⟨t, 0⟩) =
        cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩) +
        Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩) := by linear_combination hrect
    obtain ⟨htop, hright, hleft⟩ := houter R hR
    have hb_top : (cRInt (-R) R (fun x => H ⟨x, R⟩)).abs ≤ (C_bd / R ^ 2) * (2 * R) := by
      have h := abs_cRInt_le_const (by linarith : -R ≤ R)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x _ =>
          by simp; linarith))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x _ =>
          by simp; linarith))
        htop
      rwa [show R - -R = 2 * R by ring] at h
    have hb_right : (cRInt 0 R (fun y => H ⟨R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hright
      rwa [sub_zero] at h
    have hb_left : (cRInt 0 R (fun y => H ⟨-R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hleft
      rwa [sub_zero] at h
    have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
    rw [hbot_eq]
    have h1 :=
      Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩))
      (Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩))
    have h2 :=
      Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩)) (-(Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩)))
    rw [← sub_eq_add_neg, Cx.abs_neg, Cx.abs_mul, hI, one_mul] at h2
    rw [Cx.abs_mul, hI, one_mul] at h1
    have hsum : (C_bd / R ^ 2) * (2 * R) + (C_bd / R ^ 2) * R + (C_bd / R ^ 2) * R =
      4 * C_bd / R := by
      field_simp [show R ≠ 0 by linarith]; ring
    linarith
  have hdom : Tendsto (fun R : ℝ => (4 * C_bd) * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * C_bd)
  constructor
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 1 R_min)] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_re_le _).trans (habs_bd R hR)
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 1 R_min)] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_im_le _).trans (habs_bd R hR)

/-- Asymptotic Cauchy rectangle with one removable interior singularity `(x₀, y₀)` (`y₀ > 0`). -/
lemma cauchy_rect_bottom_tendsto_zero_off_point {H H' : Cx → Cx} {x₀ y₀ R_min C_bd : ℝ}
    (hy₀ : 0 < y₀) (_hC : 0 ≤ C_bd)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) {p | 0 ≤ p.2})
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) {p | 0 ≤ p.2})
    (hH're : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).re) ({p | 0 ≤ p.2} \ {(x₀, y₀)}))
    (hH'im : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).im) ({p | 0 ≤ p.2} \ {(x₀, y₀)}))
    (hderiv : ∀ x y : ℝ, 0 ≤ y → (x, y) ≠ (x₀, y₀) → HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩)
    (houter : ∀ R : ℝ, max (max 1 R_min) (max (|x₀| + 1) (y₀ + 1)) ≤ R →
      (∀ x ∈ Set.Icc (-R) R, (H ⟨x, R⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨R, y⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨-R, y⟩).abs ≤ C_bd / R ^ 2)) :
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).re) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).im) atTop (𝓝 0) := by
  set R_thr : ℝ := max (max 1 R_min) (max (|x₀| + 1) (y₀ + 1))
  have habs_bd : ∀ R : ℝ, R_thr ≤ R →
      (cRInt (-R) R (fun t => H ⟨t, 0⟩)).abs ≤ 4 * C_bd / R := by
    intro R hR
    have hR1 : 1 ≤ R := ((le_max_left 1 R_min).trans (le_max_left _ _)).trans hR
    have hxR : |x₀| + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have hyR : y₀ + 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have hx₀_mem : x₀ ∈ Set.Ioo (-R) R :=
      ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
    have hy₀_mem : y₀ ∈ Set.Ioo (0 : ℝ) R := ⟨hy₀, by linarith⟩
    have hsub : Set.Icc (-R) R ×ˢ Set.Icc 0 R ⊆ {p : ℝ × ℝ | 0 ≤ p.2} := fun p hp => hp.2.1
    have hsub' :
      (Set.Icc (-R) R ×ˢ Set.Icc 0 R) \ {(x₀, y₀)} ⊆ {p : ℝ × ℝ | 0 ≤ p.2} \ {(x₀, y₀)} :=
      Set.sdiff_subset_sdiff_left hsub
    have hrect := cauchy_rect_eq_zero_off_point hx₀_mem hy₀_mem
      (hHre.mono hsub) (hHim.mono hsub) (hH're.mono hsub') (hH'im.mono hsub')
      fun x _ y hy hne => hderiv x y hy.1 hne
    have hbot_eq : cRInt (-R) R (fun t => H ⟨t, 0⟩) =
        cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩) +
        Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩) := by linear_combination hrect
    obtain ⟨htop, hright, hleft⟩ := houter R hR
    have hb_top : (cRInt (-R) R (fun x => H ⟨x, R⟩)).abs ≤ (C_bd / R ^ 2) * (2 * R) := by
      have h := abs_cRInt_le_const (by linarith : -R ≤ R)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x _ =>
          by simp; linarith))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x _ =>
          by simp; linarith))
        htop
      rwa [show R - -R = 2 * R by ring] at h
    have hb_right : (cRInt 0 R (fun y => H ⟨R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hright
      rwa [sub_zero] at h
    have hb_left : (cRInt 0 R (fun y => H ⟨-R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hleft
      rwa [sub_zero] at h
    have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
    rw [hbot_eq]
    have h1 :=
      Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩))
      (Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩))
    have h2 :=
      Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩)) (-(Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩)))
    rw [← sub_eq_add_neg, Cx.abs_neg, Cx.abs_mul, hI, one_mul] at h2
    rw [Cx.abs_mul, hI, one_mul] at h1
    have hsum : (C_bd / R ^ 2) * (2 * R) + (C_bd / R ^ 2) * R + (C_bd / R ^ 2) * R =
      4 * C_bd / R := by
      field_simp [show R ≠ 0 by linarith]; ring
    linarith
  have hdom : Tendsto (fun R : ℝ => (4 * C_bd) * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * C_bd)
  constructor
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop R_thr] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_re_le _).trans (habs_bd R hR)
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop R_thr] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_im_le _).trans (habs_bd R hR)

/-! #### Rectangle 1: Regularized density `Im bulkS(t + iη) / cauchyConst` has total mass `1` and
uniform `O(η/R)` tails -/

lemma continuousOn_comp_shift_snd {f : ℝ × ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : ContinuousOn f {q | 0 < q.2}) :
    ContinuousOn (fun q : ℝ × ℝ => f (q.1, q.2 + η)) {q | 0 ≤ q.2} :=
  hf.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    fun q hq => by simp only [Set.mem_ofPred_eq] at hq ⊢; linarith

lemma continuous_slice_snd {f : ℝ × ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : ContinuousOn f {q | 0 < q.2}) :
    Continuous (fun t : ℝ => f (t, η)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hf.continuousAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_snd) hη)).comp
    (continuous_id.prodMk continuous_const).continuousAt

lemma continuousOn_slice_zero {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f {q | 0 ≤ q.2}) :
    ContinuousOn (fun t : ℝ => f (t, 0)) (Set.Icc a b) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => show (0 : ℝ) ≤ 0 from le_rfl

lemma bulkS_im_total_mass {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    let M_im : ℝ := 2 * (1 + Real.sqrt φ) ^ 2 * η
    HasImpInt (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) cauchyConst ∧
    (∀ x : ℝ, ImpIntegrableIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im)) ∧
    (∀ x y : ℝ, x ≤ y →
      impIntIic y (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) -
      impIntIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) =
      rInt x y (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im)) ∧
    (∀ x : ℝ, HasDerivAt (fun u => impIntIic u (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im))
      (bulkS p W φ β ⟨x, η⟩).im x) ∧
    (∀ x : ℝ, x ≤ -R₁ → impIntIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) ≤ M_im / (-x)) ∧
    (∀ x : ℝ, R₁ ≤ x →
      cauchyConst - impIntIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) ≤ M_im / x) := by
  intro R₁ M_im
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have htail_all := bulkS_tail_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hR₁_ge2 : 2 ≤ R₁ := le_max_left _ _
  have hS_im_pos : ∀ t : ℝ, 0 < (bulkS p W φ β ⟨t, η⟩).im := fun t =>
    (bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨t, η⟩) hη).1
  have hS_im_cont : Continuous (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) :=
    continuous_slice_snd hη hcont_all.2.1
  have hS_im_tail : ∀ t : ℝ, R₁ ≤ |t| → |(bulkS p W φ β ⟨t, η⟩).im| ≤ M_im / t ^ 2 := fun t ht => by
    rw [abs_of_pos (hS_im_pos t)]
    have hz_abs : R₁ ≤ (Cx.mk t η).abs := by
      have h1 : |t| ≤ (Cx.mk t η).abs := Cx.abs_re_le ⟨t, η⟩
      exact ht.trans h1
    have hbd := (htail_all.2 ⟨t, η⟩ hη hz_abs).2
    have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; nlinarith [ht, hR₁_ge2]
    have hns : t ^ 2 ≤ (Cx.mk t η).normSq := by unfold Cx.normSq; linarith [sq_nonneg η]
    exact hbd.trans (div_le_div_of_nonneg_left (by positivity) ht2 hns)
  have hprops := impIntIic_props_of_continuous_tail hS_im_cont (by linarith) (by
    positivity) hS_im_tail
  -- Apply Rectangle 1 to H₁(w) = bulkS(w + iη) + (w + iη)⁻¹
  let H₁ : Cx → Cx := fun w => bulkS p W φ β (w + Cx.mk 0 η) + (w + Cx.mk 0 η)⁻¹
  let H₁' : Cx → Cx := fun w => bulkS' p W φ β (w + Cx.mk 0 η) - ((w + Cx.mk 0 η) ^ 2)⁻¹
  have hS_sh_re :
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} :=
    by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) =
        fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.1
  have hS_sh_im :
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} :=
    by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) =
        fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.1
  have hS'_sh_re :
    ContinuousOn (fun q : ℝ × ℝ =>
    (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) =
        fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.1
  have hS'_sh_im :
    ContinuousOn (fun q : ℝ × ℝ =>
    (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) =
        fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.2
  have hden_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → q.1 ^ 2 + (q.2 + η) ^ 2 ≠ 0 := fun q hq =>
    ne_of_gt (by nlinarith [sq_nonneg q.1, show 0 < q.2 + η by linarith [Set.mem_ofPred_eq.mp hq]])
  have hden_cont : Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + (q.2 + η) ^ 2) :=
    (continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)
  have hH1_re : ContinuousOn (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).re) =
        fun q => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re +
          q.1 / (q.1 ^ 2 + (q.2 + η) ^ 2) := by
      ext q; dsimp only [H₁]; simp [Cx.inv_re, Cx.normSq]
    rw [heq]; exact hS_sh_re.add (continuousOn_fst.div hden_cont.continuousOn hden_ne)
  have hH1_im : ContinuousOn (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).im) =
        fun q => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im +
          -(q.2 + η) / (q.1 ^ 2 + (q.2 + η) ^ 2) := by
      ext q; dsimp only [H₁]; simp [Cx.inv_im, Cx.normSq]
    rw [heq];
      exact hS_sh_im.add
      ((continuousOn_snd.add continuousOn_const).neg.div hden_cont.continuousOn hden_ne)
  have hH1'_re : ContinuousOn (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).re) =
        fun q => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re -
          (q.1 ^ 2 - (q.2 + η) ^ 2) / (q.1 ^ 2 + (q.2 + η) ^ 2) ^ 2 := by
      ext q; dsimp only [H₁']; simp only [Cx.sub_re]
      congr 1
      have h := (inv_sq_sub_re_im q.1 0 (-(q.2 + η))).1
      have hrew : Cx.mk q.1 q.2 + Cx.mk 0 η = Cx.ofReal q.1 - Cx.mk 0 (-(q.2 + η)) := by
        ext <;> simp
      rw [hrew, h]; ring
    rw [heq]
    exact hS'_sh_re.sub
      ((((continuousOn_fst.pow 2).sub ((continuousOn_snd.add continuousOn_const).pow 2))).div
      (hden_cont.continuousOn.pow 2) fun q hq => pow_ne_zero 2 (hden_ne q hq))
  have hH1'_im : ContinuousOn (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).im) =
        fun q => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im -
          (-(2 * (q.2 + η) * q.1)) / (q.1 ^ 2 + (q.2 + η) ^ 2) ^ 2 := by
      ext q; dsimp only [H₁']; simp only [Cx.sub_im]
      congr 1
      have h := (inv_sq_sub_re_im q.1 0 (-(q.2 + η))).2
      have hrew : Cx.mk q.1 q.2 + Cx.mk 0 η = Cx.ofReal q.1 - Cx.mk 0 (-(q.2 + η)) := by
        ext <;> simp
      rw [hrew, h]; ring
    rw [heq]
    exact hS'_sh_im.sub
      ((((continuousOn_const.mul (continuousOn_snd.add continuousOn_const)).mul
      continuousOn_fst).neg).div
      (hden_cont.continuousOn.pow 2) fun q hq => pow_ne_zero 2 (hden_ne q hq))
  have hH1_deriv : ∀ x y : ℝ, 0 ≤ y → HasCxDerivAt H₁ (H₁' ⟨x, y⟩) ⟨x, y⟩ := fun x y hy => by
    have hyη : 0 < (Cx.mk x y + Cx.mk 0 η).im := by simp; linarith
    have h1 :=
      hasCxDerivAt_shift (c := Cx.mk 0 η) (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ hyη)
    have hne : Cx.mk x y - Cx.mk 0 (-η) ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; simp at this; linarith
    have h2 := hasCxDerivAt_inv_sub hne
    have h2' :
      HasCxDerivAt (fun w => (w + Cx.mk 0 η)⁻¹) (-((Cx.mk x y + Cx.mk 0 η) ^ 2)⁻¹) ⟨x, y⟩ := by
      have hfn : (fun w : Cx => (w - Cx.mk 0 (-η))⁻¹) = fun w => (w + Cx.mk 0 η)⁻¹ := by
        funext w; congr 1; ext <;> simp [sub_eq_add_neg]
      have hd_eq : -((Cx.mk x y - Cx.mk 0 (-η)) ^ 2)⁻¹ = -((Cx.mk x y + Cx.mk 0 η) ^ 2)⁻¹ := by
        congr 3; ext <;> simp [sub_eq_add_neg]
      rwa [hfn, hd_eq] at h2
    have hadd := hasCxDerivAt_add h1 h2'
    simpa only [H₁', sub_eq_add_neg] using hadd
  set C₁ : ℝ := 2 * (1 + Real.sqrt φ) / β
  have hH1_bd : ∀ w : Cx, 0 ≤ w.im → ∀ R : ℝ, R₁ ≤ R → R ≤ (w + Cx.mk 0 η).abs →
    (H₁ w).abs ≤ C₁ / R ^ 2 := by
    intro w hw R hR hwR
    have hw_pos : 0 < (w + Cx.mk 0 η).im := by simp; linarith
    have hw_ne : w + Cx.mk 0 η ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hw_pos; linarith
    have hrew : H₁ w = (1 + (w + Cx.mk 0 η) * bulkS p W φ β (w + Cx.mk 0 η)) / (w + Cx.mk 0 η) := by
      dsimp only [H₁]; field_simp [hw_ne]; ring
    rw [hrew, Cx.abs_div]
    have ht1 := (htail_all.2 (w + Cx.mk 0 η) hw_pos (hR.trans hwR)).1
    have hRpos : 0 < R := by linarith
    have hw_abs_pos : 0 < (w + Cx.mk 0 η).abs := lt_of_lt_of_le hRpos hwR
    calc (1 + (w + Cx.mk 0 η) * bulkS p W φ β (w + Cx.mk 0 η)).abs / (w + Cx.mk 0 η).abs
        ≤ (C₁ / (w + Cx.mk 0 η).abs) / (w + Cx.mk 0 η).abs :=
          div_le_div_of_nonneg_right ht1 hw_abs_pos.le
      _ = C₁ / (w + Cx.mk 0 η).abs ^ 2 := by rw [div_div, sq]
      _ ≤ C₁ / R ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hRpos)
          (pow_le_pow_left₀ hRpos.le hwR 2)
  have hrect_im := (cauchy_rect_bottom_tendsto_zero (H := H₁) (H' := H₁') (R_min := R₁) (C_bd := C₁)
    (by positivity) hH1_re hH1_im hH1'_re hH1'_im hH1_deriv fun R hR => by
      have hR_ge : R₁ ≤ R := (le_max_right 1 R₁).trans hR
      have hR_pos : 0 < R := by linarith
      refine ⟨fun x _ => hH1_bd ⟨x, R⟩ hR_pos.le R hR_ge ?_,
        fun y hy => hH1_bd ⟨R, y⟩ hy.1 R hR_ge ?_,
        fun y hy => hH1_bd ⟨-R, y⟩ hy.1 R hR_ge ?_⟩
      · have h1 : R ≤ |(Cx.mk x R + Cx.mk 0 η).im| := by
          simp only [Cx.add_im]; rw [abs_of_pos (by linarith)]; linarith
        exact h1.trans (Cx.abs_im_le _)
      · have h1 : R ≤ |(Cx.mk R y + Cx.mk 0 η).re| := by simp [abs_of_pos hR_pos]
        exact h1.trans (Cx.abs_re_le _)
      · have h1 : R ≤ |(Cx.mk (-R) y + Cx.mk 0 η).re| := by simp [abs_of_pos hR_pos]
        exact h1.trans (Cx.abs_re_le _)).2
  -- Identify (cRInt (-R) R (H₁ ⟨t, 0⟩)).im = rInt (-R) R (Im S) - rInt (-R) R (η / (t^2 + η^2))
  have hcauchy_k := hasImpInt_cauchy_kernel 0 hη
  have hlim_S :
    Tendsto (fun R : ℝ =>
    rInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).im)) atTop (𝓝 cauchyConst) := by
    have hsum := hrect_im.add hcauchy_k.2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 :=
      hasRInt_rInt (rIntegrable_of_continuousOn (by linarith : -R ≤ R) hS_im_cont.continuousOn)
    have h2 := hasRInt_rInt (hcauchy_k.1 R hR)
    have hsub := hasRInt_sub h1 h2
    have hcongr : HasRInt (fun t => (H₁ ⟨t, 0⟩).im) (-R) R
        (rInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).im) -
          rInt (-R) R (fun t => η / ((t - 0) ^ 2 + η ^ 2))) :=
      hasRInt_congr (by linarith) (fun t _ => by
        dsimp only [H₁];
          simp only [Cx.add_im, Cx.inv_im, Cx.normSq, Cx.add_re, zero_add, add_zero, sub_zero]
        have hrew : Cx.mk t 0 + Cx.mk 0 η = Cx.mk t η := by ext <;> simp
        rw [hrew]; ring) hsub
    change rInt (-R) R (fun t => (H₁ ⟨t, 0⟩).im) +
      rInt (-R) R (fun t => η / ((t - 0) ^ 2 + η ^ 2)) = _
    rw [rInt_eq_of_hasRInt hcongr]; ring
  have hHasImp : HasImpInt (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) cauchyConst :=
    ⟨fun R hR => rIntegrable_of_continuousOn (by linarith) hS_im_cont.continuousOn, hlim_S⟩
  have himp_eq : impInt (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) = cauchyConst :=
    impInt_eq_of_hasImpInt hHasImp
  refine ⟨hHasImp, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
    fun x hx => (le_abs_self _).trans (hprops.2.2.2.2.1 x hx),
    fun x hx => ?_⟩
  rw [← himp_eq]
  exact (le_abs_self _).trans (hprops.2.2.2.2.2 x hx)

/-- Regularized probability law `F_η` for `η > 0` with density `cauchyConst⁻¹ * Im bulkS(t + iη)`.
-/
noncomputable def bulkLawApprox {C k : ℕ} {p : Fin k →
  ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) : ProbLaw :=
  let htm := bulkS_im_total_mass hp hp_sum hW_cont hW0 hW1 hφ hβ hη
  let g : ℝ → ℝ := fun t => (bulkS p W φ β ⟨t, η⟩).im
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t =>
    (bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨t, η⟩) hη).1
  have hg_cont : Continuous g :=
    continuous_slice_snd hη (bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ).2.1
  have hiic_nn : ∀ x : ℝ, 0 ≤ impIntIic x g := fun x =>
    ge_of_tendsto (hasImpIntIic_impIntIic (htm.2.1 x)).2 ((eventually_ge_atTop (0 :
      ℝ)).mono fun R hR => by
      simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (x - R) x)
        (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) hg_cont.continuousOn))
        fun t _ => (hg_pos t).le)
  have hiic_le : ∀ x : ℝ, impIntIic x g ≤ cauchyConst := fun x => by
    have harg : Tendsto (fun R : ℝ => x + R) atTop atTop :=
      (tendsto_const_nhds (x := x)).add_atTop tendsto_id
    refine le_of_tendsto_of_tendsto ((hasImpIntIic_impIntIic (htm.2.1 x)).2.comp harg) htm.1.2 ?_
    filter_upwards [eventually_ge_atTop (|x| + 1)] with R hR
    dsimp only [Function.comp_apply]
    have hrew : x - (x + R) = -R := by ring
    rw [hrew]
    have hsp := rInt_add_adjacent_of_continuousOn (a := -R) (c := x) (b := R)
      (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]) hg_cont.continuousOn
    have hnn : 0 ≤ rInt x R g := by
      simpa using hasRInt_mono (by linarith [le_abs_self x]) (hasRInt_const 0 x R)
        (hasRInt_rInt (rIntegrable_of_continuousOn (by
          linarith [le_abs_self x]) hg_cont.continuousOn))
        fun t _ => (hg_pos t).le
    linarith
  { cdf := fun x => cauchyConst⁻¹ * impIntIic x g
    mono := fun x y hxy => by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr cauchyConst_pos.le)
      have hnn : 0 ≤ rInt x y g := by
        simpa using hasRInt_mono hxy (hasRInt_const 0 x y)
          (hasRInt_rInt (rIntegrable_of_continuousOn hxy hg_cont.continuousOn)) fun t _ =>
            (hg_pos t).le
      linarith [htm.2.2.1 x y hxy]
    right_cont := fun x =>
      (hasDerivAt_const_mul_real cauchyConst⁻¹ (htm.2.2.2.1 x)).continuousAt.continuousWithinAt
    tendsto_bot := by
      set R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
      set C_t : ℝ := cauchyConst⁻¹ * (2 * (1 + Real.sqrt φ) ^ 2 * η)
      have hdom : Tendsto (fun x : ℝ => C_t * (-x)⁻¹) atBot (𝓝 0) := by
        have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
        simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hneg).const_mul C_t
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_le_atBot (-R₁)] with x hx
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr cauchyConst_pos.le) (hiic_nn x))]
      have hbd := htm.2.2.2.2.1 x hx
      have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr cauchyConst_pos.le)
      simpa [C_t, div_eq_mul_inv, mul_assoc] using hmul
    tendsto_top := by
      set R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
      set C_t : ℝ := cauchyConst⁻¹ * (2 * (1 + Real.sqrt φ) ^ 2 * η)
      have hdiff0 : Tendsto (fun x : ℝ => 1 - cauchyConst⁻¹ * impIntIic x g) atTop (𝓝 0) := by
        have hdom : Tendsto (fun x : ℝ => C_t * x⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C_t
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop R₁] with x hx
        have hnn : 0 ≤ 1 - cauchyConst⁻¹ * impIntIic x g := by
          have h1 := mul_le_mul_of_nonneg_left (hiic_le x) (inv_nonneg.mpr cauchyConst_pos.le)
          rw [inv_mul_cancel₀ cauchyConst_pos.ne'] at h1; linarith
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have heq : 1 - cauchyConst⁻¹ * impIntIic x g =
          cauchyConst⁻¹ * (cauchyConst - impIntIic x g) := by
          field_simp [cauchyConst_pos.ne']
        rw [heq]
        have hbd := htm.2.2.2.2.2 x hx
        have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr cauchyConst_pos.le)
        simpa [C_t, div_eq_mul_inv, mul_assoc] using hmul
      have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdiff0
      rw [sub_zero] at hlim
      exact hlim.congr fun x => by ring }

lemma bulkLawApprox_tails {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    let C_tail : ℝ := 2 * (1 + Real.sqrt φ) ^ 2 / cauchyConst
    let Fη := bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ hη
    (∀ R : ℝ, R₁ ≤ R → Fη.cdf (-R) ≤ C_tail * η / R) ∧
    (∀ R : ℝ, R₁ ≤ R → 1 - Fη.cdf R ≤ C_tail * η / R) := by
  intro R₁ C_tail Fη
  have htm := bulkS_im_total_mass hp hp_sum hW_cont hW0 hW1 hφ hβ hη
  constructor
  · intro R hR
    have h1 :=
      mul_le_mul_of_nonneg_left (htm.2.2.2.2.1 (-R) (by
      linarith)) (inv_nonneg.mpr cauchyConst_pos.le)
    rw [neg_neg] at h1
    dsimp only [Fη, bulkLawApprox]
    exact h1.trans_eq (by simp only [C_tail, div_eq_mul_inv]; ring)
  · intro R hR
    have h1 := mul_le_mul_of_nonneg_left (htm.2.2.2.2.2 R hR) (inv_nonneg.mpr cauchyConst_pos.le)
    dsimp only [Fη, bulkLawApprox]
    have heq : 1 - cauchyConst⁻¹ * impIntIic R (fun t => (bulkS p W φ β ⟨t, η⟩).im) =
        cauchyConst⁻¹ * (cauchyConst - impIntIic R (fun t => (bulkS p W φ β ⟨t, η⟩).im)) := by
      field_simp [cauchyConst_pos.ne']
    rw [heq]
    exact h1.trans_eq (by simp only [C_tail, div_eq_mul_inv]; ring)

/-! #### Rectangles 2 & 3 + FTC IBP: `F_η.stieltjes z₀ = bulkS (z₀ + iη)` -/

/-- Rectangle 2 conjugated: `∫_{-R}^R (bulkS ⟨t, η⟩).conj / (t - z₀) dt → 0` as `R → ∞`. -/
lemma bulkS_rect2_conj_zero {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) {z₀ : Cx} (hz₀ : 0 < z₀.im) :
    Tendsto (fun R : ℝ =>
      (cRInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀))).re) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ =>
      (cRInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀))).im) atTop (𝓝 0) :=
      by
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have htail_all := bulkS_tail_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ
  let z0b : Cx := z₀.conj
  let K : Cx → Cx := fun w => bulkS p W φ β (w + Cx.mk 0 η) / (w - z0b)
  let K' : Cx → Cx := fun w =>
    (bulkS' p W φ β (w + Cx.mk 0 η) * (w - z0b) - bulkS p W φ β (w + Cx.mk 0 η)) / (w - z0b) ^ 2
  have hS_re :
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} :=
    by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) = fun q =>
      (bulkS p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.1
  have hS_im :
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} :=
    by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) = fun q =>
      (bulkS p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.1
  have hS'_re :
    ContinuousOn (fun q : ℝ × ℝ =>
    (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) = fun q =>
      (bulkS' p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.1
  have hS'_im :
    ContinuousOn (fun q : ℝ × ℝ =>
    (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) = fun q =>
      (bulkS' p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.2
  have hdz_re : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).re) {q | 0 ≤ q.2} :=
    continuousOn_fst.sub continuousOn_const
  have hdz_im : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).im) {q | 0 ≤ q.2} :=
    continuousOn_snd.sub continuousOn_const
  have hdz_ns : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).normSq) {q | 0 ≤ q.2} :=
    (hdz_re.pow 2).add (hdz_im.pow 2)
  have hdz_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → (Cx.mk q.1 q.2 - z0b).normSq ≠ 0 :=
    fun q hq => by
    have him : 0 < (Cx.mk q.1 q.2 - z0b).im := by
      dsimp only [z0b]; simp; linarith [Set.mem_ofPred_eq.mp hq]
    exact (Cx.normSq_pos fun h0 => by rw [h0, Cx.zero_im] at him; linarith).ne'
  have hKre : ContinuousOn (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).re) = fun q =>
        ((bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re * (Cx.mk q.1 q.2 - z0b).re +
         (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im *
           (Cx.mk q.1 q.2 - z0b).im) / (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; dsimp only [K]; exact Cx.div_re _ _
    rw [heq]; exact ((hS_re.mul hdz_re).add (hS_im.mul hdz_im)).div hdz_ns hdz_ne
  have hKim : ContinuousOn (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).im) = fun q =>
        ((bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im * (Cx.mk q.1 q.2 - z0b).re -
         (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re *
           (Cx.mk q.1 q.2 - z0b).im) / (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; dsimp only [K]; exact Cx.div_im _ _
    rw [heq]; exact ((hS_im.mul hdz_re).sub (hS_re.mul hdz_im)).div hdz_ns hdz_ne
  have hnum_re :
    ContinuousOn (fun q : ℝ × ℝ =>
    (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
      bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} :=
    ((hS'_re.mul hdz_re).sub (hS'_im.mul hdz_im)).sub hS_re
  have hnum_im :
    ContinuousOn (fun q : ℝ × ℝ =>
    (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
      bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} :=
    ((hS'_re.mul hdz_im).add (hS'_im.mul hdz_re)).sub hS_im
  have hsq_re : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) =
        fun q => (Cx.mk q.1 q.2 - z0b).re ^ 2 - (Cx.mk q.1 q.2 - z0b).im ^ 2 := by
          ext q; rw [sq]; simp [Cx.mul_re]; ring
    rw [heq]; exact (hdz_re.pow 2).sub (hdz_im.pow 2)
  have hsq_im : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) =
        fun q => 2 * ((Cx.mk q.1 q.2 - z0b).re * (Cx.mk q.1 q.2 - z0b).im) := by
          ext q; rw [sq]; simp [Cx.mul_im]; ring
    rw [heq]; exact continuousOn_const.mul (hdz_re.mul hdz_im)
  have hsq_ns : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq) {q | 0 ≤ q.2} :=
    (hsq_re.pow 2).add (hsq_im.pow 2)
  have hsq_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq ≠ 0 :=
    fun q hq => by
    rw [sq, Cx.normSq_mul]; exact mul_ne_zero (hdz_ne q hq) (hdz_ne q hq)
  have hK're : ContinuousOn (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).re) = fun q =>
        ((bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
          bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).re +
         (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
           bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).im) / ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
      ext q; dsimp only [K']; exact Cx.div_re _ _
    rw [heq]; exact ((hnum_re.mul hsq_re).add (hnum_im.mul hsq_im)).div hsq_ns hsq_ne
  have hK'im : ContinuousOn (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).im) = fun q =>
        ((bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
          bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).re -
         (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
           bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).im) / ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
      ext q; dsimp only [K']; exact Cx.div_im _ _
    rw [heq]; exact ((hnum_im.mul hsq_re).sub (hnum_re.mul hsq_im)).div hsq_ns hsq_ne
  have hK_deriv : ∀ x y : ℝ, 0 ≤ y → HasCxDerivAt K (K' ⟨x, y⟩) ⟨x, y⟩ := fun x y hy => by
    have hyη : 0 < (Cx.mk x y + Cx.mk 0 η).im := by simp; linarith
    have hne : Cx.mk x y - z0b ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; dsimp only [z0b] at this; simp at this; linarith
    exact hasCxDerivAt_div_sub (hasCxDerivAt_shift (c := Cx.mk 0 η)
      (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ hyη)) hne
  have hK_bd : ∀ w : Cx, 0 ≤ w.im → ∀ R : ℝ, 2 * z₀.abs + 2 ≤ R → R ≤ w.abs →
    R ≤ (w + Cx.mk 0 η).abs →
      (K w).abs ≤ (2 * (1 + Real.sqrt φ)) / R ^ 2 := by
    intro w hw R hR hwR hwηR
    have hRpos : 0 < R := by linarith [Cx.abs_nonneg z₀]
    have hnum : (bulkS p W φ β (w + Cx.mk 0 η)).abs ≤ (1 + Real.sqrt φ) / R :=
      (htail_all.1 (w + Cx.mk 0 η) (by simp; linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hRpos hwηR)
    have hden : R / 2 ≤ (w - z0b).abs := by
      have h1 := Cx.abs_sub_abs_le w z0b
      rw [show z0b.abs = z₀.abs from Cx.abs_conj z₀] at h1
      linarith
    dsimp only [K]; rw [Cx.abs_div]
    calc (bulkS p W φ β (w + Cx.mk 0 η)).abs / (w - z0b).abs
        ≤ ((1 + Real.sqrt φ) / R) / (R / 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 * (1 + Real.sqrt φ)) / R ^ 2 := by field_simp [hRpos.ne']
  have hlim := cauchy_rect_bottom_tendsto_zero (H := K) (H' := K') (R_min := 2 * z₀.abs + 2)
    (C_bd := 2 * (1 + Real.sqrt φ)) (by positivity) hKre hKim hK're hK'im hK_deriv fun R hR => by
      have hR_ge : 2 * z₀.abs + 2 ≤ R := (le_max_right 1 _).trans hR
      have hR_pos : 0 < R := by linarith [Cx.abs_nonneg z₀]
      refine ⟨fun x _ => hK_bd ⟨x, R⟩ hR_pos.le R hR_ge
          ((show R ≤ |(Cx.mk x R).im| by simp [abs_of_pos hR_pos]).trans (Cx.abs_im_le _))
          ((by
            simp only [Cx.add_im]; rw [abs_of_pos (by linarith)]; linarith
            : R ≤ |(Cx.mk x R + Cx.mk 0 η).im|).trans (Cx.abs_im_le _)),
        fun y hy => hK_bd ⟨R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk R y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤
            |(Cx.mk R y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _)),
        fun y hy => hK_bd ⟨-R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk (-R) y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤
            |(Cx.mk (-R) y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))⟩
  -- Conjugate the bottom integral: (cRInt K).re = cRInt (K.conj).re, -(cRInt K).im = cRInt
  -- (K.conj).im
  have hconj_eq : ∀ t : ℝ, (K ⟨t, 0⟩).conj = (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀) :=
    fun t => by
    dsimp only [K, z0b]
    have hrew : Cx.mk t 0 + Cx.mk 0 η = Cx.mk t η := by ext <;> simp
    rw [hrew]
    ext
    · simp [Cx.div_re, Cx.normSq, Cx.conj]
    · simp [Cx.div_im, Cx.normSq, Cx.conj]; ring
  constructor
  · refine hlim.1.congr fun R => ?_
    change rInt (-R) R (fun t => (K ⟨t, 0⟩).re) =
      rInt (-R) R (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re)
    congr 1; ext t; rw [← hconj_eq t]; rfl
  · have hneg := hlim.2.neg; rw [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hint : RIntegrable (fun t => (K ⟨t, 0⟩).im) (-R) R :=
      rIntegrable_of_continuousOn (by linarith) (continuousOn_slice_zero hKim)
    have h1 := hasRInt_neg (hasRInt_rInt hint)
    have h2 : HasRInt (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) (-R) R
        (-rInt (-R) R (fun t => (K ⟨t, 0⟩).im)) :=
      hasRInt_congr (by linarith) (fun t _ => by rw [← hconj_eq t]; rfl) h1
    exact (rInt_eq_of_hasRInt h2).symm


end EffectiveBulkTheory
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
