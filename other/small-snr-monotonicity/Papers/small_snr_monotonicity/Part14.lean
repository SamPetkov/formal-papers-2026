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

public import Papers.small_snr_monotonicity.Part13

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 14)

Part 14 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section EffectiveBulkTheory

/-- Exact branch identification: if `bFunc(t₁) < 1` and `0 < t < t₁`, then `zZero(t) > sSup
ν.support`
and `ν.stieltjesReal (zZero t) = -(β * φ * t)`. -/
lemma effectiveBulkLaw_branch_id {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t t₁ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht : 0 < t) (htt₁ : t < t₁) (hc₀ : c₀ < 1) (htW : ∀ b g, t₁ * fWeight M c α G β b g ≤ c₀)
    (hB : bFunc p (fWeight M c α G β) φ t₁ < 1) :
    sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support <
      zZero p (fWeight M c α G β) φ β t ∧
    (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal
      (zZero p (fWeight M c α G β) φ β t) =
      -(β * φ * t) := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have ht₁ : 0 < t₁ := ht.trans htt₁
  have htW_t : ∀ b g, t * W b g ≤ c₀ :=
    fun b g => (mul_le_mul_of_nonneg_right htt₁.le (hW0 b g)).trans (htW b g)
  have hBt_le : bFunc p W φ t ≤ bFunc p W φ t₁ := bFunc_mono hp hWc hW0 hW1 hφ ht.le htt₁.le hc₀ htW
  have hBt : bFunc p W φ t < 1 := hBt_le.trans_lt hB
  -- Step 1: zZero(t₁) < zZero(t) via zZero_diff_formula + Cauchy-Schwarz
  have hz_gt : zZero p W φ β t₁ < zZero p W φ β t := by
    have hdiff := zZero_diff_formula (p := p) hWc hW0 hW1 hφ hβ ht ht₁ hc₀ htW_t htW
    have hcs := mixExpect_cs hp (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t)
      (polyGrowth_real_bTerm hWc hW0 hW1 ht₁.le hc₀ htW)
    have hprod_lt1 : φ *
      mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g))) <
      1 := by
      have h1 :
        (φ * mixExpect p (fun b g =>
        (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g)))) ^ 2 ≤
          bFunc p W φ t * bFunc p W φ t₁ := by
        unfold bFunc; rw [mul_pow]; nlinarith [sq_nonneg φ]
      have hBt_nn : 0 ≤ bFunc p W φ t := mul_nonneg hφ.le (mixExpect_nonneg hp
        (fun b =>
          by simpa [sq] using (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
          (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b))) fun _ _ => sq_nonneg _)
      have hsq_lt :
        (φ * mixExpect p (fun b g =>
        (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g)))) ^ 2 < 1 := by
        nlinarith [hBt, hB, hBt_nn]
      nlinarith [sq_nonneg (φ *
        mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g))) -
        1)]
    have hpos_f : 0 < (t₁ - t) / (β * φ * t * t₁) := div_pos (sub_pos.mpr htt₁) (by positivity)
    nlinarith
  have hsSup_lt : sSup ν.support < zZero p W φ β t :=
    (effectiveBulkLaw_sSup_le_zZero M p c α φ β t₁ c₀ G hp hp_sum hφ hβ ht₁ hc₀ htW hB).trans_lt
      hz_gt
  refine ⟨hsSup_lt, ?_⟩
  -- Step 2: τ(zZero(t) + iη) → (β φ t)⁻¹ as η → 0⁺ via (τ - τ_t)(1 - D(τ, τ_t)) = iη
  set x : ℝ := zZero p W φ β t
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set τ₀ : ℝ := (a * t)⁻¹
  have hτ₀ : 0 < τ₀ := by positivity
  have haτ₀ : a * τ₀ = t⁻¹ := by dsimp only [τ₀]; field_simp [ha.ne', ht.ne']
  have hBt_nn : 0 ≤ bFunc p W φ t := mul_nonneg hφ.le (mixExpect_nonneg hp
    (fun b =>
      by simpa [sq] using (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
      (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b))) fun _ _ => sq_nonneg _)
  have hsqB_lt1 : Real.sqrt (bFunc p W φ t) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; simpa using hBt
  have hτ_dist : ∀ η : ℝ, 0 < η →
      (bulkTau p W φ β ⟨x, η⟩ - Cx.ofReal τ₀).abs ≤ η / (1 - Real.sqrt (bFunc p W φ t)) := by
    intro η hη
    set τ := bulkTau p W φ β ⟨x, η⟩
    have hspec := bulkTau_spec hp hp_sum hWc hW0 hW1 hφ hβ (z := ⟨x, η⟩) hη
    -- Real fixed point identity: Cx.ofReal τ₀ = bulkPhi (Cx.ofReal x) (Cx.ofReal τ₀)
    have hker_pt : ∀ b g,
      (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).re =
        -(t * W b g ^ 2 / (1 - t * W b g)) := fun b g => by
      rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, ← Cx.ofReal_div, Cx.ofReal_re, haτ₀]
      have hd1 : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith [htW_t b g])
      have hd2 : W b g - t⁻¹ ≠ 0 := ne_of_lt (by
        have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
        have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
        linarith)
      have hlin : t * (W b g - t⁻¹) = -(1 - t * W b g) := by
        rw [mul_sub, mul_inv_cancel₀ ht.ne']; ring
      rw [← neg_div, div_eq_div_iff hd2 hd1]
      linear_combination W b g ^ 2 * hlin
    have hreal_fix : Cx.ofReal τ₀ = bulkPhi p W φ β (Cx.ofReal x) (Cx.ofReal τ₀) := by
      ext
      · simp only [bulkPhi, Cx.add_re, Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul,
          sub_zero]
        change τ₀ = x - β⁻¹ * mixExpect p W + β⁻¹ * mixExpect p (fun b g =>
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).re)
        rw [mixExpect_congr hker_pt]
        have hcomb : mixExpect p W - mixExpect p (fun b g => -(t * W b g ^ 2 / (1 - t * W b g))) =
            mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
          have hpg_r : ∀ b, PolyGrowth (C + k) (fun g => -(t * W b g ^ 2 / (1 - t * W b g))) :=
            fun b => by
            have h1 :=
              polyGrowth_neg (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
              (polyGrowth_of_bounded (M := 1) (hWc b) zero_le_one fun g =>
                by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g))
            convert h1 using 1; ext g; ring
          rw [← mixExpect_sub (fun b => polyGrowth_of_bounded (M := 1) (hWc b) zero_le_one fun g =>
            by
            rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g) hpg_r]
          refine mixExpect_congr fun b g => ?_
          have hd : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith [htW_t b g])
          rw [sub_neg_eq_add, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
        have hdist : β⁻¹ * mixExpect p W -
          β⁻¹ * mixExpect p (fun b g => -(t * W b g ^ 2 / (1 - t * W b g))) =
            β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by rw [← mul_sub, hcomb]
        have hx_def : x = τ₀ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g)) := rfl
        linarith
      · simp only [bulkPhi, Cx.add_im, Cx.sub_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im,
          zero_mul, add_zero, sub_zero, zero_add]
        change 0 = β⁻¹ * mixExpect p (fun b g =>
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).im)
        have hz :
          mixExpect p (fun b g =>
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).im) = 0 := by
          rw [mixExpect_congr fun b g =>
            by rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, ← Cx.ofReal_div, Cx.ofReal_im]]
          exact mixExpect_const (C := C) hp_sum 0
        rw [hz, mul_zero]
    -- Define D_r and its integrand F, establishing PolyGrowth first
    set D_r : Cx := bulkD p W φ β τ (Cx.ofReal τ₀)
    let A : Fin k → (Fin (C + k) → ℝ) → ℝ :=
      fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).abs
    let B : Fin k → (Fin (C + k) → ℝ) → ℝ := fun b g => t * W b g / (1 - t * W b g)
    let F : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
      Cx.ofReal (W b g ^ 2) /
        ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀))
    have hF_abs : ∀ b g, (F b g).abs = A b g * B b g := fun b g => by
      dsimp only [F, A, B]
      rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul,
        ← Cx.ofReal_mul, ← Cx.ofReal_sub, Cx.abs_ofReal]
      have hβφτ₀ : β * φ * τ₀ = t⁻¹ := haτ₀
      rw [hβφτ₀]
      have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
      have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
      rw [abs_of_neg (by linarith)]
      have hd1 : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith)
      have hd2 : -(W b g - t⁻¹) ≠ 0 := ne_of_gt (by linarith)
      have hd3 : (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).abs ≠ 0 :=
        (Cx.abs_pos (cx_sub_ofReal_mul_ne_zero ha hspec.1)).ne'
      have hlin : t * (-(W b g - t⁻¹)) = 1 - t * W b g := by
        rw [mul_neg, mul_sub, mul_inv_cancel₀ ht.ne']; ring
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd3 hd2) (mul_ne_zero hd3 hd1)]
      linear_combination -W b g ^ 2 * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).abs * hlin
    have hF_pg : ∀ b, PolyGrowth (C + k) (fun g => (F b g).re) ∧
      PolyGrowth (C + k) (fun g => (F b g).im) ∧
        PolyGrowth (C + k) (fun g => (F b g).abs) ∧ PolyGrowth (C + k) (A b) := fun b => by
      have hden_c : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) := by
        have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) =
            fun g => (W b g - (β * φ) * τ.re) ^ 2 + ((β * φ) * τ.im) ^ 2 := by
              ext g; unfold Cx.normSq; simp
        rw [heq]; exact (((hWc b).sub continuous_const).pow 2).add continuous_const
      have hA_c : Continuous (A b) := (hWc b).div (Real.continuous_sqrt.comp hden_c) fun g =>
        (Cx.abs_pos (cx_sub_ofReal_mul_ne_zero ha hspec.1)).ne'
      have hA_pg : PolyGrowth (C + k) (A b) := polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hA_c (by
        positivity [hspec.1]) fun g => by
        rw [abs_of_nonneg (div_nonneg (hW0 b g) (Cx.abs_nonneg _)), ← one_div]
        exact div_le_div₀ zero_le_one (hW1 b g) (by
          positivity [hspec.1]) (cx_sub_ofReal_mul_abs_ge ha hspec.1)
      have hB_pg := polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b
      have hF_eq : ∀ g,
        F b g = (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) *
          Cx.ofReal (-(t / (1 - t * W b g))) := fun g => by
        dsimp only [F];
          rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, show β * φ * τ₀ = t⁻¹ from haτ₀, ← div_div]
        have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
        have hd1 : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith)
        have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
        have hd2 : W b g - t⁻¹ ≠ 0 := ne_of_lt (by linarith)
        have hinv_eq : (Cx.ofReal (W b g - t⁻¹))⁻¹ = Cx.ofReal (-(t / (1 - t * W b g))) := by
          rw [← one_div, ← Cx.ofReal_one, ← Cx.ofReal_div]
          congr 1
          have hlin : t * (W b g - t⁻¹) = -(1 - t * W b g) := by
            rw [mul_sub, mul_inv_cancel₀ ht.ne']; ring
          rw [← neg_div, div_eq_div_iff hd2 hd1]
          linear_combination hlin
        rw [div_eq_mul_inv, hinv_eq]
      have hker := polyGrowth_bulkKernel hWc hW0 hW1 ha hspec.1 b
      have hfac_pg : PolyGrowth (C + k) (fun g => -(t / (1 - t * W b g))) := by
        have hc : Continuous (fun g => -(t / (1 - t * W b g))) :=
          (continuous_const.div (continuous_const.sub (continuous_const.mul (hWc b))) fun g =>
            ne_of_gt (by dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith [htW_t b g])).neg
        exact polyGrowth_of_bounded (M := t / (1 - c₀)) hc (by
          positivity [sub_pos.mpr hc₀]) fun g => by
          rw [abs_neg, abs_of_nonneg (div_nonneg ht.le (by linarith [htW_t b g]))]
          exact div_le_div_of_nonneg_left ht.le (sub_pos.mpr hc₀) (by linarith [htW_t b g])
      have hre_pg : PolyGrowth (C + k) (fun g => (F b g).re) := by
        have heq : (fun g => (F b g).re) = fun g =>
            (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).re *
              (-(t / (1 - t * W b g))) :=
          funext fun g =>
            by rw [hF_eq g]; simp only [Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero, sub_zero]
        rw [heq]; exact polyGrowth_mul hker.1 hfac_pg
      have him_pg : PolyGrowth (C + k) (fun g => (F b g).im) := by
        have heq : (fun g => (F b g).im) = fun g =>
            (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im *
              (-(t / (1 - t * W b g))) :=
          funext fun g =>
            by rw [hF_eq g]; simp only [Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero, zero_add]
        rw [heq]; exact polyGrowth_mul hker.2.1 hfac_pg
      have habs_pg : PolyGrowth (C + k) (fun g => (F b g).abs) := by
        have heq : (fun g => (F b g).abs) = fun g => A b g * B b g := funext (hF_abs b)
        rw [heq]; exact polyGrowth_mul hA_pg hB_pg
      exact ⟨hre_pg, him_pg, habs_pg, hA_pg⟩
    -- Algebraic difference: (τ - τ₀) * (1 - D_real) = Cx.mk 0 η
    have hdiff_id : (τ - Cx.ofReal τ₀) * (1 - D_r) = Cx.mk 0 η := by
      have hpg1 := polyGrowth_bulkKernel hWc hW0 hW1 ha hspec.1
      have hpg2_re : ∀ b,
        PolyGrowth (C + k) (fun g =>
        (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).re) :=
        fun b => by
        have hrew :
          (fun g =>
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).re) =
            fun g => -(t * W b g ^ 2 / (1 - t * W b g)) := funext (hker_pt b)
        rw [hrew]
        have h1 :=
          polyGrowth_neg (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
          (polyGrowth_of_bounded (M := 1) (hWc b) zero_le_one fun g =>
            by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g))
        convert h1 using 1; ext g; ring
      have hpg2_im : ∀ b,
        PolyGrowth (C + k) (fun g =>
        (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).im) :=
        fun b => by
        have hrew :
          (fun g =>
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).im) =
          fun _ => 0 :=
          funext fun g => by rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, ← Cx.ofReal_div, Cx.ofReal_im]
        rw [hrew]; exact polyGrowth_const 0
      have hsub_phi : τ - Cx.ofReal τ₀ = Cx.mk 0 η + (τ - Cx.ofReal τ₀) * D_r := by
        have h1 : τ - Cx.ofReal τ₀ =
          bulkPhi p W φ β ⟨x, η⟩ τ - bulkPhi p W φ β (Cx.ofReal x) (Cx.ofReal τ₀) := by
          rw [← hspec.2, ← hreal_fix]
        conv_lhs => rw [h1]
        unfold bulkPhi D_r bulkD
        have hzx : Cx.mk x η - Cx.ofReal x = Cx.mk 0 η := by ext <;> simp
        have hcmix : Cx.ofReal β⁻¹ *
          cmixExpect p (fun b g =>
          Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) -
            Cx.ofReal β⁻¹ *
              cmixExpect p (fun b g =>
              Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)) =
            (τ - Cx.ofReal τ₀) * (Cx.ofReal φ * cmixExpect p F) := by
          rw [← mul_sub,
            ← cmixExpect_sub (fun b => (hpg1 b).1) (fun b => (hpg1 b).2.1) hpg2_re hpg2_im,
            ← mul_assoc,
            ← cmixExpect_const_mul (Cx.ofReal β⁻¹)
              (fun b => polyGrowth_sub (hpg1 b).1 (hpg2_re b)) (fun b =>
                polyGrowth_sub (hpg1 b).2.1 (hpg2_im b)),
            ← cmixExpect_const_mul ((τ - Cx.ofReal τ₀) * Cx.ofReal φ) (fun b =>
              (hF_pg b).1) (fun b => (hF_pg b).2.1)]
          refine cmixExpect_congr fun b g => ?_
          dsimp only [F]
          have hne1 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hspec.1
          have hne2 : Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀ ≠ 0 := fun h0 => by
            have := congrArg Cx.re h0;
              simp only [Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero,
              sub_zero, Cx.zero_re] at this
            have hβφτ₀ : β * φ * τ₀ = t⁻¹ := haτ₀
            rw [hβφτ₀] at this
            have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
            have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
            linarith
          have hinv_b : Cx.ofReal β⁻¹ * Cx.ofReal β = 1 := by
            rw [← Cx.ofReal_mul, inv_mul_cancel₀ hβ.ne', Cx.ofReal_one]
          rw [div_sub_div _ _ hne1 hne2, ← mul_div_assoc, ← mul_div_assoc,
            div_eq_div_iff (mul_ne_zero hne1 hne2) (mul_ne_zero hne1 hne2), Cx.ofReal_mul β φ]
          linear_combination (τ - Cx.ofReal τ₀) * Cx.ofReal φ * Cx.ofReal (W b g ^ 2) *
            ((Cx.ofReal (W b g) - Cx.ofReal β * Cx.ofReal φ * τ) *
              (Cx.ofReal (W b g) - Cx.ofReal β * Cx.ofReal φ * Cx.ofReal τ₀)) * hinv_b
        change _ = Cx.mk 0 η + (τ - Cx.ofReal τ₀) * (Cx.ofReal φ * cmixExpect p F)
        linear_combination hzx + hcmix
      linear_combination hsub_phi
    -- Bound |D_r| ≤ √(bFunc(t)) via Cauchy-Schwarz
    have hD_le : D_r.abs ≤ Real.sqrt (bFunc p W φ t) := by
      have him := bulkPhi_im_eq p hWc hW0 hW1 hφ hβ ⟨x, η⟩ τ hspec.1
      rw [← hspec.2] at him
      have hE1_le1 : φ *
        mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) ≤
        1 := by
        have h1 : τ.im *
          (φ * mixExpect p (fun b g =>
          W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq)) ≤ τ.im * 1 := by
          linarith
        exact le_of_mul_le_mul_left h1 hspec.1
      dsimp only [D_r, bulkD]
      rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ]
      have hcm :=
        abs_cmixExpect_le hp (fun b => (hF_pg b).1) (fun b => (hF_pg b).2.1) (fun b =>
        (hF_pg b).2.2.1)
      rw [mixExpect_congr hF_abs] at hcm
      have hcs :=
        mixExpect_cs hp (fun b =>
        (hF_pg b).2.2.2) (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t)
      have hA2_eq : mixExpect p (fun b g => A b g ^ 2) =
          mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
        mixExpect_congr fun b g => by dsimp only [A]; rw [div_pow, Cx.abs_sq]
      rw [hA2_eq] at hcs
      refine (mul_le_mul_of_nonneg_left hcm hφ.le).trans (Real.le_sqrt_of_sq_le ?_)
      rw [mul_pow]; unfold bFunc
      have hB_nn : 0 ≤ mixExpect p (fun b g => B b g ^ 2) := mixExpect_nonneg hp
        (fun b =>
          by simpa [sq] using (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
          (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b))) fun _ _ => sq_nonneg _
      have hφB : 0 ≤ φ * mixExpect p (fun b g => B b g ^ 2) := mul_nonneg hφ.le hB_nn
      have h1 : φ ^ 2 * mixExpect p (fun b g => A b g * B b g) ^ 2 ≤
          (φ * mixExpect p (fun b g =>
            W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq)) *
          (φ * mixExpect p (fun b g => B b g ^ 2)) := by nlinarith [sq_nonneg φ, hcs]
      exact h1.trans (by nlinarith [hE1_le1, hφB])
    have hlow : 1 - Real.sqrt (bFunc p W φ t) ≤ (1 - D_r).abs := by
      have h1 := Cx.abs_sub_abs_le 1 D_r
      rw [show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at h1; linarith
    have hid := congrArg Cx.abs hdiff_id
    rw [Cx.abs_mul] at hid
    have hη_abs : (Cx.mk 0 η).abs = η := by
      rw [Cx.abs, Cx.normSq];
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.sqrt_sq hη.le]
    rw [hη_abs] at hid
    rw [le_div_iff₀ (sub_pos.mpr hsqB_lt1), mul_comm]
    calc (1 - Real.sqrt (bFunc p W φ t)) * (τ - Cx.ofReal τ₀).abs
        ≤ (1 - D_r).abs * (τ - Cx.ofReal τ₀).abs :=
          mul_le_mul_of_nonneg_right hlow (Cx.abs_nonneg _)
      _ = η := by rw [mul_comm]; exact hid
  -- Step 3: Pass η → 0⁺ in (ν.stieltjes ⟨x, η⟩).re = (bulkS ⟨x, η⟩).re
  have hS_lim : Tendsto (fun η : ℝ => (bulkS p W φ β ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (-(a * t))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set d₁ : ℝ := (1 - Real.sqrt (bFunc p W φ t)) * min (τ₀ / 2) (ε * τ₀ ^ 2 / 4)
    have hd₁ : 0 < d₁ := mul_pos (sub_pos.mpr hsqB_lt1) (lt_min (by positivity) (by positivity))
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hd₁] with η hη hη_lt
    have hη_pos : 0 < η := hη
    have hdist := hτ_dist η hη_pos
    have hdist_lt : (bulkTau p W φ β ⟨x, η⟩ - Cx.ofReal τ₀).abs < min (τ₀ / 2) (ε * τ₀ ^ 2 / 4) :=
      by
      have hlt : η / (1 - Real.sqrt (bFunc p W φ t)) < min (τ₀ / 2) (ε * τ₀ ^ 2 / 4) := by
        rw [div_lt_iff₀ (sub_pos.mpr hsqB_lt1)]; linarith [hη_lt.2]
      exact hdist.trans_lt hlt
    set τ := bulkTau p W φ β ⟨x, η⟩
    have hτ_ge : τ₀ / 2 ≤ τ.abs := by
      have h1 := Cx.abs_sub_abs_le (Cx.ofReal τ₀) τ
      rw [Cx.abs_ofReal, abs_of_pos hτ₀, Cx.abs_sub_rev] at h1
      linarith [hdist_lt.trans_le (min_le_left _ _)]
    have hτ_ne : τ ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
    have hτ₀_ne : Cx.ofReal τ₀ ≠ 0 := fun h0 => hτ₀.ne' (congrArg Cx.re h0)
    have hS_diff : bulkS p W φ β ⟨x, η⟩ - Cx.ofReal (-(a * t)) =
      (τ - Cx.ofReal τ₀) / (τ * Cx.ofReal τ₀) := by
      have h1 : Cx.ofReal (-(a * t)) = -(Cx.ofReal τ₀)⁻¹ := by
        dsimp only [τ₀]; ext
        · simp [Cx.inv_re, Cx.normSq]; field_simp [ha.ne', ht.ne']
        · simp [Cx.inv_im, Cx.normSq]
      change -τ⁻¹ - _ = _; rw [h1]; field_simp [hτ_ne, hτ₀_ne]; ring
    rw [Real.dist_eq, ← Cx.ofReal_re (-(a * t)), ← Cx.sub_re, hS_diff]
    refine (Cx.abs_re_le _).trans_lt ?_
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hτ₀]
    have hden : τ₀ ^ 2 / 2 ≤ τ.abs * τ₀ := by nlinarith
    calc (τ - Cx.ofReal τ₀).abs / (τ.abs * τ₀)
        ≤ (τ - Cx.ofReal τ₀).abs / (τ₀ ^ 2 / 2) := div_le_div_of_nonneg_left (Cx.abs_nonneg _) (by
          positivity) hden
      _ < (ε * τ₀ ^ 2 / 4) / (τ₀ ^ 2 / 2) :=
        div_lt_div_of_pos_right (hdist_lt.trans_le (min_le_right _ _)) (by positivity)
      _ = ε / 2 := by field_simp [hτ₀.ne']; ring
      _ < ε := by linarith
  have hbdd := (effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ).1
  have hν_lim := (ν.tendsto_stieltjes_real hbdd hsSup_lt).1
  have hcongr : Tendsto (fun η : ℝ => (ν.stieltjes ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (-(a * t))) :=
    hS_lim.congr' (eventually_nhdsWithin_of_forall fun η hη =>
      (congrArg Cx.re
        (effectiveBulkLaw_stieltjes_eq M p c α φ β G hp hp_sum hφ hβ (Set.mem_Ioi.mp hη))).symm)
  exact tendsto_nhds_unique hν_lim hcongr

/-- Continuity and decay at `+∞` of `F.stieltjesReal` on `(sSup F.support, ∞)` for compactly
supported `F`. -/
lemma ProbLaw.stieltjesReal_continuousOn_and_tendsto (F : ProbLaw)
    (hbdd_above : BddAbove F.support) (hbdd_below : BddBelow F.support) :
    ContinuousOn F.stieltjesReal (Set.Ioi (sSup F.support)) ∧
    Tendsto F.stieltjesReal atTop (𝓝 0) := by
  set A : ℝ := sInf F.support - 1
  have hA : A < sInf F.support := by dsimp only [A]; linarith
  constructor
  · intro x₀ hx₀
    have hx₀_gt : sSup F.support < x₀ := hx₀
    set B : ℝ := (sSup F.support + x₀) / 2
    have hB1 : sSup F.support < B := by dsimp only [B]; linarith
    have hB2 : B < x₀ := by dsimp only [B]; linarith
    have hAB : A ≤ B := by
      obtain ⟨s₀, hs₀⟩ := F.support_nonempty
      exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans
        ((le_csSup hbdd_above hs₀).trans_lt hB1).le
    set d : ℝ := (x₀ - B) / 2
    have hd : 0 < d := by positivity [sub_pos.mpr hB2]
    set L_K : ℝ := (x₀ + 1 - A) * 2 / d ^ 4 + 1 / d ^ 2
    have hLK : 0 < L_K := by positivity [show 0 < x₀ + 1 - A by linarith]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min d (min 1 (ε / ((L_K * (B - A + 1)) + 1))),
      lt_min hd (lt_min zero_lt_one (by positivity [sub_nonneg.mpr hAB])), fun x _ hx_dist => ?_⟩
    rw [Real.dist_eq] at hx_dist ⊢
    have hxd : |x - x₀| < d := hx_dist.trans_le (min_le_left _ _)
    have hx1 : |x - x₀| < 1 := hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hBx : B + d ≤ x := by dsimp only [d] at hxd ⊢; linarith [(abs_lt.mp hxd).1]
    have hBx_lt : B < x := by linarith
    rw [F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 hBx_lt,
      F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 hB2]
    have hinv_diff : |(A - x)⁻¹ - (A - x₀)⁻¹| ≤ (1 / d ^ 2) * |x - x₀| := by
      have h1 : A - x ≠ 0 := by linarith
      have h2 : A - x₀ ≠ 0 := by linarith
      have h1' : x - A ≠ 0 := by linarith
      have h2' : x₀ - A ≠ 0 := by linarith
      have heq : (A - x)⁻¹ - (A - x₀)⁻¹ = (x - x₀) / ((x - A) * (x₀ - A)) := by
        rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h1 h2,
          div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1' h2')]; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < x - A), abs_of_pos (by
        linarith : 0 < x₀ - A)]
      have hxA : d ≤ x - A := by linarith [hBx, hAB]
      have hx0A : d ≤ x₀ - A := by dsimp only [d]; linarith
      have hden : d ^ 2 ≤ (x - A) * (x₀ - A) := by nlinarith
      calc |x - x₀| / ((x - A) * (x₀ - A)) ≤ |x - x₀| / d ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hd) hden
        _ = (1 / d ^ 2) * |x - x₀| := by ring
    have hint_sub : ∀ u : ℝ, B < u → RIntegrable (fun t => (1 - F.cdf t) / (t - u) ^ 2) A B :=
      fun u hBu => by
      have hinv_c : ContinuousOn (fun t : ℝ => ((t - u) ^ 2)⁻¹) (Set.Icc A B) :=
        ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht =>
          ne_of_gt (sq_pos_of_neg (show t - u < 0 by linarith [ht.2, hBu]))
      have h1 := hasRInt_rInt (rIntegrable_of_continuousOn hAB hinv_c)
      have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) hinv_c)
      exact ⟨_, hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv]; ring) (hasRInt_sub h1 h2)⟩
    have hsub_r := hasRInt_sub (hasRInt_rInt (hint_sub x hBx_lt)) (hasRInt_rInt (hint_sub x₀ hB2))
    have hint_bd : |rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) -
      rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)| ≤
        ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| * (B - A) := by
      refine abs_hasRInt_le_const hAB hsub_r fun t ht => ?_
      have h1 : t - x ≠ 0 := by linarith [ht.2]
      have h2 : t - x₀ ≠ 0 := by linarith [ht.2]
      have h1' : x - t ≠ 0 := by linarith [ht.2]
      have h2' : x₀ - t ≠ 0 := by linarith [ht.2]
      have heq : (1 - F.cdf t) / (t - x) ^ 2 - (1 - F.cdf t) / (t - x₀) ^ 2 =
          (1 - F.cdf t) * ((x₀ - x) * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2)) := by
        rw [div_sub_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2), ← mul_div_assoc,
          div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))
            (mul_ne_zero (pow_ne_zero 2 h1') (pow_ne_zero 2 h2'))]; ring
      have hden_pos : 0 < (x - t) ^ 2 * (x₀ - t) ^ 2 :=
        mul_pos (sq_pos_of_pos (by linarith [ht.2])) (sq_pos_of_pos (by linarith [ht.2]))
      rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr (F.cdf_le_one t)), abs_div, abs_mul,
        abs_sub_comm x₀ x,
        abs_of_pos (by linarith [ht.2] : 0 < (x - t) + (x₀ - t)), abs_of_pos hden_pos]
      have hF1 : 1 - F.cdf t ≤ 1 := by linarith [F.cdf_nonneg t]
      have hsum_le : (x - t) + (x₀ - t) ≤ (x₀ + 1 - A) * 2 := by linarith [ht.1, (abs_lt.mp hx1).2]
      have hden_ge : d ^ 4 ≤ (x - t) ^ 2 * (x₀ - t) ^ 2 := by
        have hxt : d ^ 2 ≤ (x - t) ^ 2 := by nlinarith [ht.2]
        have hx0t : d ^ 2 ≤ (x₀ - t) ^ 2 := by dsimp only [d]; nlinarith [ht.2]
        have := mul_le_mul hxt hx0t (sq_nonneg d) (sq_nonneg (x - t))
        linarith [show d ^ 2 * d ^ 2 = d ^ 4 by ring]
      have hfrac : |x - x₀| * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2) ≤
          ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| := by
        calc |x - x₀| * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2)
            ≤ |x - x₀| * ((x₀ + 1 - A) * 2) / d ^ 4 :=
              div_le_div₀ (by positivity [show 0 < x₀ + 1 - A by linarith])
                (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) (by positivity) hden_ge
          _ = ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| := by ring
      calc (1 - F.cdf t) * (|x - x₀| * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2))
          ≤ 1 * (((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀|) :=
            mul_le_mul hF1 hfrac (div_nonneg (mul_nonneg (abs_nonneg _) (by
              linarith [ht.2])) hden_pos.le) zero_le_one
        _ = ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| := one_mul _
    have htri : |((A - x)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2)) -
        ((A - x₀)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2))| ≤
        |(A - x)⁻¹ - (A - x₀)⁻¹| + |rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) -
          rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)| := by
      have hrew : ((A - x)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2)) -
            ((A - x₀)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)) =
          ((A - x)⁻¹ - (A - x₀)⁻¹) + -(rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) -
            rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)) := by ring
      rw [hrew]; have := abs_add_le ((A - x)⁻¹ - (A - x₀)⁻¹)
        (-(rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) -
          rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)))
      rwa [abs_neg] at this
    have hlt_eps : |x - x₀| * (L_K * (B - A + 1) + 1) < ε :=
      (lt_div_iff₀ (by
        positivity [sub_nonneg.mpr hAB])).mp
        (hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hcomb_bd : (1 / d ^ 2) * |x - x₀| + ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| * (B - A) ≤
        |x - x₀| * (L_K * (B - A + 1) + 1) := by
      have hcoeff : 1 / d ^ 2 + ((x₀ + 1 - A) * 2 / d ^ 4) * (B - A) ≤ L_K * (B - A + 1) + 1 := by
        dsimp only [L_K]
        have h1 : 0 ≤ (x₀ + 1 - A) * 2 / d ^ 4 := div_nonneg (by linarith) (by positivity)
        have h2 : 0 ≤ (1 : ℝ) / d ^ 2 := by positivity
        have h3 : 0 ≤ B - A := sub_nonneg.mpr hAB
        nlinarith
      calc (1 / d ^ 2) * |x - x₀| + ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| * (B - A)
          = |x - x₀| * (1 / d ^ 2 + ((x₀ + 1 - A) * 2 / d ^ 4) * (B - A)) := by ring
        _ ≤ |x - x₀| * (L_K * (B - A + 1) + 1) := mul_le_mul_of_nonneg_left hcoeff (abs_nonneg _)
    linarith
  · set B : ℝ := sSup F.support + 1
    have hB1 : sSup F.support < B := by dsimp only [B]; linarith
    have hAB : A ≤ B := by
      obtain ⟨s₀, hs₀⟩ := F.support_nonempty
      exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans
        ((le_csSup hbdd_above hs₀).trans_lt hB1).le
    have hdom : Tendsto (fun x : ℝ => (1 + (B - A)) * (x - B)⁻¹) atTop (𝓝 0) := by
      have hsh : Tendsto (fun x : ℝ => x - B) atTop atTop := by
        have hrew : (fun x : ℝ => x - B) = fun x => x + (-B) := by ext x; ring
        rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsh).const_mul (1 + (B - A))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (B + 1)] with x hx
    rw [Real.norm_eq_abs, F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 (by
      linarith)]
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Icc A B) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht =>
        ne_of_gt (sq_pos_of_neg (show t - x < 0 by linarith [ht.2, hx]))
    have hint : RIntegrable (fun t => (1 - F.cdf t) / (t - x) ^ 2) A B := by
      have h1 := hasRInt_rInt (rIntegrable_of_continuousOn hAB hinv_c)
      have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) hinv_c)
      exact ⟨_, hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv]; ring) (hasRInt_sub h1 h2)⟩
    have h1 : |(A - x)⁻¹| ≤ (x - B)⁻¹ := by
      rw [abs_inv, abs_of_neg (by linarith), show -(A - x) = x - A by ring]
      exact inv_anti₀ (by linarith) (by linarith)
    have h2 : |rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2)| ≤ (B - A) * (x - B)⁻¹ := by
      have hbd := abs_hasRInt_le_const hAB (hasRInt_rInt hint) fun t ht => by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (F.cdf_le_one t)) (sq_nonneg _))]
        have hsq : (x - B) ^ 2 ≤ (t - x) ^ 2 := by nlinarith [ht.2]
        calc (1 - F.cdf t) / (t - x) ^ 2 ≤ 1 / (x - B) ^ 2 :=
              div_le_div₀ zero_le_one (by
                linarith [F.cdf_nonneg t]) (sq_pos_of_pos (by linarith)) hsq
          _ ≤ 1 / (x - B) := div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith)
      simpa [one_div, mul_comm] using hbd
    have htri := abs_sub (A - x)⁻¹ (rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2))
    linarith

/-- Real-axis equation: if `x > sSup ν.support` and `t := -ν.stieltjesReal x / (β φ)` satisfies
`t * W ≤ c < 1`, then `x = zZero(t)`. -/
lemma effectiveBulkLaw_stieltjesReal_eq_zZero {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k →
  Fin C)
    (α : Fin C) (φ β x c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (hx : sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support < x)
    (hc₀ : c₀ < 1)
    (htW : ∀ b g, (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x / (β * φ)) *
      fWeight M c α G β b g ≤ c₀) :
    x = zZero p (fWeight M c α G β) φ β
      (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x / (β * φ)) := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have hbdd := (effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ).1
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set s₀ : ℝ := ν.stieltjesReal x
  have hs₀_neg : s₀ < 0 := ν.stieltjesReal_neg hbdd hx
  set t : ℝ := -s₀ / a
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hs₀_neg) ha
  have hs₀_eq : s₀ = -(a * t) := by dsimp only [t]; field_simp [ha.ne']
  -- Pass η → 0⁺ in Re(1 + ⟨x, η⟩ * S(x + iη)) = φ * Re(cmixExpect p (S W / (a + S W)))
  have hlim_s := ν.tendsto_stieltjes_real hbdd hx
  have hlhs :
    Tendsto (fun η : ℝ => (1 + Cx.mk x η * ν.stieltjes ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (1 + x * s₀)) := by
    have hrew : (fun η : ℝ => (1 + Cx.mk x η * ν.stieltjes ⟨x, η⟩).re) =
        fun η => 1 + (x * (ν.stieltjes ⟨x, η⟩).re - η * (ν.stieltjes ⟨x, η⟩).im) :=
          funext fun η => by
      simp [Cx.add_re, Cx.mul_re]
    rw [hrew]
    have hη0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hlim_s.1).sub (hη0.mul hlim_s.2))
  have hrhs : Tendsto (fun η : ℝ => φ * mixExpect p (fun b g =>
      ((ν.stieltjes ⟨x, η⟩ * Cx.ofReal (W b g)) /
        (Cx.ofReal a + ν.stieltjes ⟨x, η⟩ * Cx.ofReal (W b g))).re))
      (𝓝[>] 0) (𝓝 (φ * mixExpect p (fun b g => -(t * W b g / (1 - t * W b g))))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
    set δ : ℝ := min (a * (1 - c₀) / 4) (ε * a * (1 - c₀) ^ 2 / (8 * φ))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hre_ev := (Metric.tendsto_nhds.mp hlim_s.1) (δ / 2) (by positivity)
    have him_ev := (Metric.tendsto_nhds.mp hlim_s.2) (δ / 2) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hre_ev, him_ev] with η hη hre_d him_d
    have hη_pos : 0 < η := hη
    set s := ν.stieltjes ⟨x, η⟩
    have hs_im : 0 < s.im := ν.stieltjes_im_pos hη_pos
    have hs_dist : (s - Cx.ofReal s₀).abs < δ := by
      have h1 : |s.re - s₀| < δ / 2 := by simpa [Real.dist_eq] using hre_d
      have h2 : |s.im| < δ / 2 := by simpa [Real.dist_eq, sub_zero] using him_d
      have htri : (s - Cx.ofReal s₀).abs ≤ |s.re - s₀| + |s.im| := by
        rw [Cx.abs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        unfold Cx.normSq; simp only [Cx.sub_re, Cx.sub_im, Cx.ofReal_re, Cx.ofReal_im, sub_zero]
        nlinarith [sq_abs (s.re - s₀), sq_abs s.im, abs_nonneg (s.re - s₀), abs_nonneg s.im]
      linarith
    have hden_ge : ∀ b g, a * (1 - c₀) / 2 ≤ (Cx.ofReal a + s * Cx.ofReal (W b g)).abs :=
      fun b g => by
      have h0 : a * (1 - c₀) ≤ (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs := by
        rw [← Cx.ofReal_mul, ← Cx.ofReal_add, Cx.abs_ofReal, hs₀_eq]
        have hpos : a * (1 - c₀) ≤ a + -(a * t) * W b g := by nlinarith [htW b g]
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hpos)]; exact hpos
      have hdiff :
        ((Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) -
        (Cx.ofReal a + s * Cx.ofReal (W b g))).abs ≤
          a * (1 - c₀) / 4 := by
        have hrew : (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) -
          (Cx.ofReal a + s * Cx.ofReal (W b g)) =
            -(s - Cx.ofReal s₀) * Cx.ofReal (W b g) := by ring
        rw [hrew, Cx.abs_mul, Cx.abs_neg, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
        calc (s - Cx.ofReal s₀).abs * W b g ≤ (a * (1 - c₀) / 4) * 1 :=
              mul_le_mul (hs_dist.le.trans (min_le_left _ _)) (hW1 b g) (hW0 b g) (by positivity)
          _ = a * (1 - c₀) / 4 := mul_one _
      have h1c_pos : 0 < a * (1 - c₀) := mul_pos ha h1c
      linarith [Cx.abs_sub_abs_le (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) (Cx.ofReal a +
        s * Cx.ofReal (W b g))]
    have hpt_diff : ∀ b g, |((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re -
        (-(t * W b g / (1 - t * W b g)))| ≤ 2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2) :=
          fun b g => by
      have hne1 : Cx.ofReal a + s * Cx.ofReal (W b g) ≠ 0 :=
        Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (by positivity) (hden_ge b g)))
      have hne2 : Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g) ≠ 0 := fun h0 => by
        have := congrArg Cx.re h0;
          simp only [Cx.add_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero,
          sub_zero, Cx.zero_re] at this
        rw [hs₀_eq] at this; nlinarith [htW b g]
      have hreal_val : Cx.ofReal (-(t * W b g / (1 - t * W b g))) =
          (Cx.ofReal s₀ * Cx.ofReal (W b g)) / (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) :=
            by
        rw [← Cx.ofReal_mul, ← Cx.ofReal_add, ← Cx.ofReal_div]; congr 1
        rw [hs₀_eq]
        have hd : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
        have hd2 : a + -(a * t) * W b g ≠ 0 := ne_of_gt (by nlinarith [htW b g])
        rw [← neg_div, div_eq_div_iff hd hd2]; ring
      have hdiff_cx : (s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g)) -
          Cx.ofReal (-(t * W b g / (1 - t * W b g))) =
          Cx.ofReal a * Cx.ofReal (W b g) * (s - Cx.ofReal s₀) /
          ((Cx.ofReal a + s * Cx.ofReal (W b g)) *
            (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g))) := by
        rw [hreal_val, div_sub_div _ _ hne1 hne2,
          div_eq_div_iff (mul_ne_zero hne1 hne2) (mul_ne_zero hne1 hne2)]; ring
      rw [← Cx.ofReal_re (-(t * W b g / (1 - t * W b g))), ← Cx.sub_re, hdiff_cx]
      refine (Cx.abs_re_le _).trans ?_
      rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul, Cx.abs_ofReal, Cx.abs_ofReal, abs_of_pos ha,
        abs_of_nonneg (hW0 b g), Cx.abs_mul]
      have hnum : a * W b g * (s - Cx.ofReal s₀).abs ≤ a * (s - Cx.ofReal s₀).abs :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le (hW1 b g)) (Cx.abs_nonneg _)
      have hden0 : a * (1 - c₀) ≤ (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs := by
        rw [← Cx.ofReal_mul, ← Cx.ofReal_add, Cx.abs_ofReal, hs₀_eq]
        have hpos : a * (1 - c₀) ≤ a + -(a * t) * W b g := by nlinarith [htW b g]
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hpos)]; exact hpos
      have hden_prod : (a * (1 - c₀) / 2) * (a * (1 - c₀)) ≤
          (Cx.ofReal a + s * Cx.ofReal (W b g)).abs *
            (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs :=
        mul_le_mul (hden_ge b g) hden0 (by positivity) (Cx.abs_nonneg _)
      calc a * W b g * (s - Cx.ofReal s₀).abs /
              ((Cx.ofReal a + s * Cx.ofReal (W b g)).abs *
                (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs)
          ≤ a * (s - Cx.ofReal s₀).abs / ((a * (1 - c₀) / 2) * (a * (1 - c₀))) :=
            div_le_div₀ (by positivity [Cx.abs_nonneg (s - Cx.ofReal s₀)]) hnum (by
              positivity) hden_prod
        _ = 2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2) := by field_simp [ha.ne', h1c.ne']
    have hpg_lhs : ∀ b,
      PolyGrowth (C + k) (fun g =>
      ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re) := fun b => by
      have hd_c : Continuous (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) := by
        have heq : (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) =
            fun g => (a + s.re * W b g) ^ 2 + (s.im * W b g) ^ 2 := by ext g; unfold Cx.normSq; simp
        rw [heq];
          exact ((continuous_const.add (continuous_const.mul (hWc b))).pow 2).add
          ((continuous_const.mul (hWc b)).pow 2)
      have hd_ne : ∀ g, (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq ≠ 0 := fun g =>
        (Cx.normSq_pos (Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (by
          positivity) (hden_ge b g))))).ne'
      have hc :
        Continuous (fun g =>
        ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re) := by
        have heq : (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re) =
            fun g => ((s.re * W b g) * (a + s.re * W b g) + (s.im * W b g) * (s.im * W b g)) /
              (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq :=
                funext fun g => by rw [Cx.div_re]; simp
        rw [heq]
        exact (((continuous_const.mul (hWc b)).mul
          (continuous_const.add (continuous_const.mul (hWc b)))).add
          ((continuous_const.mul (hWc b)).mul (continuous_const.mul (hWc b)))).div hd_c hd_ne
      exact polyGrowth_of_bounded (M := s.abs / (a * (1 - c₀) / 2)) hc (by
        positivity [Cx.abs_nonneg s]) fun g => by
        refine (Cx.abs_re_le _).trans ?_
        rw [Cx.abs_div, Cx.abs_mul, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
        exact div_le_div₀ (Cx.abs_nonneg s) (by nlinarith [hW1 b g, Cx.abs_nonneg s]) (by
          positivity) (hden_ge b g)
    have hpg_rhs : ∀ b, PolyGrowth (C + k) (fun g => -(t * W b g / (1 - t * W b g))) := fun b =>
      polyGrowth_neg (polyGrowth_real_bTerm hWc hW0 hW1 ht_pos.le hc₀ htW b)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hφ, ← mixExpect_sub hpg_lhs hpg_rhs]
    have hM := mixExpect_mono hp (fun b => polyGrowth_sub (hpg_lhs b) (hpg_rhs b))
      (fun _ => polyGrowth_const (2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2)))
      fun b g => (le_abs_self _).trans (hpt_diff b g)
    have hM_neg :=
      mixExpect_mono hp (fun _ =>
      polyGrowth_const (-(2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2))))
      (fun b => polyGrowth_sub (hpg_lhs b) (hpg_rhs b))
      fun b g => by linarith [(abs_le.mp (hpt_diff b g)).1]
    rw [mixExpect_const (C := C) hp_sum] at hM hM_neg
    have habs_E :
      |mixExpect p (fun b g =>
      ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re -
        -(t * W b g / (1 - t * W b g)))| ≤ 2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2) :=
      abs_le.mpr ⟨hM_neg, hM⟩
    have hlt_eps : φ * (2 * δ / (a * (1 - c₀) ^ 2)) < ε := by
      have h1 : δ ≤ ε * a * (1 - c₀) ^ 2 / (8 * φ) := min_le_right _ _
      calc φ * (2 * δ / (a * (1 - c₀) ^ 2)) ≤
        φ * (2 * (ε * a * (1 - c₀) ^ 2 / (8 * φ)) / (a * (1 - c₀) ^ 2)) := by gcongr
        _ = ε / 4 := by field_simp [hφ.ne', ha.ne', h1c.ne']; ring
        _ < ε := by linarith
    have hstrict : φ * (2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2)) <
      φ * (2 * δ / (a * (1 - c₀) ^ 2)) := by
      gcongr
    exact (mul_le_mul_of_nonneg_left habs_E hφ.le).trans_lt (hstrict.trans hlt_eps)
  -- Equate limits via effectiveBulkLaw_isEffectiveBulkLaw
  have hcongr : Tendsto (fun η : ℝ => (1 + Cx.mk x η * ν.stieltjes ⟨x, η⟩).re) (𝓝[>] 0)
      (𝓝 (φ * mixExpect p (fun b g => -(t * W b g / (1 - t * W b g))))) := by
    refine hrhs.congr' (eventually_nhdsWithin_of_forall fun η hη => ?_)
    have heff :=
      effectiveBulkLaw_isEffectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ ⟨x, η⟩ (Set.mem_Ioi.mp hη)
    rw [← cmixExpect_eq_sum] at heff
    have hre := congrArg Cx.re heff
    simpa only [cmixExpect, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero, a, W,
      ν] using hre.symm
  have hreal_eq := tendsto_nhds_unique hlhs hcongr
  have hneg_pull : mixExpect p (fun b g => -(t * W b g / (1 - t * W b g))) =
      -t * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
    rw [← mixExpect_const_mul (-t) (polyGrowth_real_weight_ratio hWc hW0 hW1 hc₀ htW)]
    exact mixExpect_congr fun b g => by ring
  rw [hneg_pull, hs₀_eq] at hreal_eq
  unfold zZero
  have h1 : a * t * x = 1 + φ * t * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by linarith
  have hat_ne : a * t ≠ 0 := by positivity
  calc x = (a * t * x) / (a * t) := by field_simp [hat_ne]
    _ = (1 + φ * t * mixExpect p (fun b g => W b g / (1 - t * W b g))) / (a * t) := by rw [h1]
    _ = (β * φ * t)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
        dsimp only [a]; field_simp [hβ.ne', hφ.ne', ht_pos.ne']

/-- IVT upper bound: if `bFunc(t₂) > 1` with `t₂ * W ≤ c₀ < 1`, then EVERY `x > sSup ν.support`
satisfies `-ν.stieltjesReal x / (β φ) < t₂`. -/
lemma effectiveBulkLaw_t_lt_of_bFunc_gt_one {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t₂ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht₂ : 0 < t₂) (hc₀ : c₀ < 1) (htW : ∀ b g, t₂ * fWeight M c α G β b g ≤ c₀)
    (hB : 1 < bFunc p (fWeight M c α G β) φ t₂) :
    ∀ x : ℝ, sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support < x →
      -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x / (β * φ) < t₂ := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have hbdd := effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ
  have hst_ct := ν.stieltjesReal_continuousOn_and_tendsto hbdd.1 hbdd.2
  let tFn : ℝ → ℝ := fun u => -ν.stieltjesReal u / (β * φ)
  have htFn_cont : ContinuousOn tFn (Set.Ioi (sSup ν.support)) :=
    hst_ct.1.neg.div_const (β * φ)
  have htFn_zero : Tendsto tFn atTop (𝓝 0) := by
    simpa [tFn] using hst_ct.2.neg.div_const (β * φ)
  intro x₀ hx₀
  by_contra hge
  push Not at hge
  -- Pick X_big > x₀ with tFn X_big < t₂ / 2
  have hev := (Metric.tendsto_atTop.mp htFn_zero) (t₂ / 2) (by positivity)
  obtain ⟨X₀, hX₀⟩ := hev
  set X_big : ℝ := max (x₀ + 1) (X₀ + 1)
  have hX_gt : x₀ < X_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hX_val : tFn X_big < t₂ / 2 := by
    have h1 := hX₀ X_big ((by linarith : X₀ ≤ X₀ + 1).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero] at h1; linarith [(abs_lt.mp h1).2]
  -- By IVT on [x₀, X_big], find x₂ with tFn x₂ = t₂
  have hsub1 : Set.Icc x₀ X_big ⊆ Set.Ioi (sSup ν.support) := fun u hu => hx₀.trans_le hu.1
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ :=
    intermediate_value_Icc' hX_gt.le (htFn_cont.mono hsub1) ⟨by linarith, hge⟩
  have hx₂_gt : sSup ν.support < x₂ := hsub1 hx₂_mem
  have hx₂_t : -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x₂ / (β * φ) = t₂ :=
    hx₂_eq
  have hx₂_z0 : x₂ = zZero p W φ β t₂ := by
    have h := effectiveBulkLaw_stieltjesReal_eq_zZero M p c α φ β x₂ c₀ G hp hp_sum hφ hβ hx₂_gt hc₀
      (by simpa only [hx₂_t] using htW)
    simpa only [hx₂_t] using h
  -- Pick t₁ ∈ [t₂ / 2, t₂) close enough to t₂ that φ E[(t₁ W/(1-t₁W)) (t₂ W/(1-t₂W))] > 1
  have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
  set δ : ℝ := (bFunc p W φ t₂ - 1) * (1 - c₀) ^ 3 / (2 * φ * t₂ + 1)
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hB) (pow_pos h1c 3)) (by positivity)
  set t₁ : ℝ := max (t₂ / 2) (t₂ - δ)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have ht₁_lt : t₁ < t₂ := max_lt (by linarith) (by linarith)
  have ht₂_sub_t₁ : t₂ - t₁ ≤ δ := by linarith [le_max_right (t₂ / 2) (t₂ - δ)]
  have htW₁ : ∀ b g, t₁ * W b g ≤ c₀ :=
    fun b g => (mul_le_mul_of_nonneg_right ht₁_lt.le (hW0 b g)).trans (htW b g)
  have hcross_gt1 : 1 <
    φ * mixExpect p (fun b g =>
    (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) := by
    have hpg1 := polyGrowth_real_bTerm hWc hW0 hW1 ht₁_pos.le hc₀ htW₁
    have hpg2 := polyGrowth_real_bTerm hWc hW0 hW1 ht₂.le hc₀ htW
    have hpg2_sq : ∀ b, PolyGrowth (C + k) (fun g => (t₂ * W b g / (1 - t₂ * W b g)) ^ 2) :=
      fun b => by
      have h1 := polyGrowth_mul (hpg2 b) (hpg2 b)
      convert h1 using 1; ext g; rw [sq]
    have hdiff_le : mixExpect p (fun b g => (t₂ * W b g / (1 - t₂ * W b g)) ^ 2) -
        mixExpect p (fun b g => (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) ≤
        t₂ * δ / (1 - c₀) ^ 3 := by
      rw [← mixExpect_sub hpg2_sq (fun b => polyGrowth_mul (hpg1 b) (hpg2 b))]
      have hmono := mixExpect_mono hp
        (fun b => polyGrowth_sub (hpg2_sq b) (polyGrowth_mul (hpg1 b) (hpg2 b)))
        (fun _ => polyGrowth_const (t₂ * δ / (1 - c₀) ^ 3)) fun b g => by
          have hd1 : 0 < 1 - t₁ * W b g := by linarith [htW₁ b g]
          have hd2 : 0 < 1 - t₂ * W b g := by linarith [htW b g]
          have heq : (t₂ * W b g / (1 - t₂ * W b g)) ^ 2 -
              (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g)) =
              (t₂ * W b g ^ 2 * (t₂ - t₁)) / ((1 - t₁ * W b g) * (1 - t₂ * W b g) ^ 2) := by
            rw [div_pow, div_mul_div_comm,
              div_sub_div _ _ (pow_ne_zero 2 hd2.ne') (mul_ne_zero hd1.ne' hd2.ne'),
              div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd2.ne') (mul_ne_zero hd1.ne' hd2.ne'))
                (mul_ne_zero hd1.ne' (pow_ne_zero 2 hd2.ne'))]; ring
          change (t₂ * W b g / (1 - t₂ * W b g)) ^ 2 -
              (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g)) ≤ _
          rw [heq]
          have hnum : t₂ * W b g ^ 2 * (t₂ - t₁) ≤ t₂ * δ := by
            have hW2 : W b g ^ 2 ≤ 1 := by nlinarith [hW0 b g, hW1 b g]
            have h1 : t₂ * W b g ^ 2 ≤ t₂ := by nlinarith
            nlinarith [sub_pos.mpr ht₁_lt]
          have hden : (1 - c₀) ^ 3 ≤ (1 - t₁ * W b g) * (1 - t₂ * W b g) ^ 2 := by
            have h1 : 1 - c₀ ≤ 1 - t₁ * W b g := by linarith [htW₁ b g]
            have h2 : (1 - c₀) ^ 2 ≤ (1 - t₂ * W b g) ^ 2 := pow_le_pow_left₀ h1c.le (by
              linarith [htW b g]) 2
            have h3 := mul_le_mul h1 h2 (sq_nonneg (1 - c₀)) hd1.le
            linarith [show (1 - c₀) * (1 - c₀) ^ 2 = (1 - c₀) ^ 3 by ring]
          exact div_le_div₀ (by positivity) hnum (pow_pos h1c 3) hden
      rwa [mixExpect_const (C := C) hp_sum] at hmono
    have hmul : φ * (t₂ * δ / (1 - c₀) ^ 3) < (bFunc p W φ t₂ - 1) / 2 := by
      dsimp only [δ]
      have hrew : φ *
        (t₂ * ((bFunc p W φ t₂ - 1) * (1 - c₀) ^ 3 / (2 * φ * t₂ + 1)) / (1 - c₀) ^ 3) =
          (φ * t₂) * (bFunc p W φ t₂ - 1) / (2 * φ * t₂ + 1) := by
        field_simp [(pow_pos h1c 3).ne', show 2 * φ * t₂ + 1 ≠ 0 by positivity]
      rw [hrew, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [sub_pos.mpr hB]
    have hφdiff := mul_le_mul_of_nonneg_left hdiff_le hφ.le
    rw [mul_sub] at hφdiff
    unfold bFunc at hmul hB
    linarith
  -- Hence zZero(t₁) < zZero(t₂) = x₂!
  have hz1_lt_x2 : zZero p W φ β t₁ < x₂ := by
    rw [hx₂_z0]
    have hdiff := zZero_diff_formula (p := p) hWc hW0 hW1 hφ hβ ht₁_pos ht₂ hc₀ htW₁ htW
    have hpos_f : 0 < (t₂ - t₁) / (β * φ * t₁ * t₂) := div_pos (sub_pos.mpr ht₁_lt) (by positivity)
    nlinarith
  -- Yet by IVT on [x₂, X_big], there exists x₁ ∈ [x₂, X_big] with tFn x₁ = t₁, giving x₁ =
  -- zZero(t₁) < x₂!
  have hsub2 : Set.Icc x₂ X_big ⊆ Set.Ioi (sSup ν.support) := fun u hu => hx₂_gt.trans_le hu.1
  have ht₁_mem : t₁ ∈ Set.Icc (tFn X_big) (tFn x₂) :=
    ⟨by linarith [le_max_left (t₂ / 2) (t₂ - δ), hX_val], by linarith [hx₂_eq, ht₁_lt]⟩
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' hx₂_mem.2 (htFn_cont.mono hsub2) ht₁_mem
  have hx₁_t : -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x₁ / (β * φ) = t₁ :=
    hx₁_eq
  have hx₁_z0 : x₁ = zZero p W φ β t₁ := by
    have h :=
      effectiveBulkLaw_stieltjesReal_eq_zZero M p c α φ β x₁ c₀ G hp hp_sum hφ hβ (hsub2 hx₁_mem)
      hc₀
      (by simpa only [hx₁_t] using htW₁)
    simpa only [hx₁_t] using h
  linarith [hx₁_mem.1]

/-- Exact determinant factorization on `(sSup ν.support, ∞)`:
`z ∈ O_M(β, G) ↔ det(I_q - (φ t) • Δ^M(t)) = 0` where `t = -S_ν(z) / (β φ)`. -/
lemma mem_effectiveRightOutliers_iff_det_delta {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k →
  Fin C)
    (α : Fin C) (φ β z c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (hz : sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support < z)
    (hc₀ : c₀ < 1)
    (htW : ∀ b g, (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal z / (β * φ)) *
      fWeight M c α G β b g ≤ c₀) :
    z ∈ effectiveRightOutliers M p c α φ β G hp hp_sum hφ hβ ↔
      Matrix.det ((1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) -
        (φ * (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal z / (β * φ))) •
          deltaMatrix M p c α G β
            (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal z / (β * φ))) = 0 := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have hbdd := (effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ).1
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set s : ℝ := ν.stieltjesReal z
  have hs_neg : s < 0 := ν.stieltjesReal_neg hbdd hz
  set t : ℝ := -s / a
  have ht : 0 < t := div_pos (neg_pos.mpr hs_neg) ha
  have hs_eq : s = -(a * t) := by dsimp only [t]; field_simp [ha.ne']
  have hz_eq : z = zZero p W φ β t :=
    effectiveBulkLaw_stieltjesReal_eq_zZero M p c α φ β z c₀ G hp hp_sum hφ hβ hz hc₀ htW
  -- Matrix identity: z • 1 - FMatrixOf z = (β φ t)⁻¹ • (1 - (φ t) • deltaMatrix t)
  have hmat : z • (1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) - FMatrixOf M p c α φ β G ν z =
      (β * φ * t)⁻¹ • ((1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) -
        (φ * t) • deltaMatrix M p c α G β t) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, FMatrixOf,
      deltaMatrix]
    have hpg_r := polyGrowth_real_weight_ratio hWc hW0 hW1 hc₀ htW
    have hpg_F : ∀ b, PolyGrowth (C + k) (fun g =>
        (W b g / (1 - t * W b g)) * (g i * g j +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := fun b => by
      have hc1 : PolyGrowth (C + k) (fun g : Fin (C + k) → ℝ => g i) := polyGrowth_coord i
      have hc2 : PolyGrowth (C + k) (fun g : Fin (C + k) → ℝ => g j) := polyGrowth_coord j
      have hquad : PolyGrowth (C + k) (fun g : Fin (C + k) → ℝ =>
          g i * g j + Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)) :=
        polyGrowth_add (polyGrowth_add (polyGrowth_mul hc1 hc2)
          (polyGrowth_const_mul _ (polyGrowth_add (polyGrowth_mul hc1 (polyGrowth_const _))
            (polyGrowth_mul (polyGrowth_const _) hc2)))) (polyGrowth_const _)
      exact polyGrowth_mul (hpg_r b) hquad
    have hF_rew : β * φ * ∑ b : Fin k, p b * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) =
        β⁻¹ * mixExpect p (fun b g => (W b g / (1 - t * W b g)) * (g i * g j +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := by
      unfold mixExpect
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hrew_l : β * φ * (p b * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b)))) =
        p b * (β * φ * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b)))) := by ring
      have hrew_r : β⁻¹ * (p b * gaussExpect (C + k) (fun g =>
          (W b g / (1 - t * W b g)) * (g i * g j +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)))) =
        p b * (β⁻¹ * gaussExpect (C + k) (fun g =>
          (W b g / (1 - t * W b g)) * (g i * g j +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)))) := by ring
      rw [hrew_l, hrew_r]
      congr 1
      have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
      have hsb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
      have hpt_eq : ∀ g,
        (β * φ) * ((W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) =
          β⁻¹ * ((W b g / (1 - t * W b g)) * (g i * g j +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := fun g => by
        have hden_eq : β * φ + s * W b g = β * φ * (1 - t * W b g) := by
          rw [hs_eq]; dsimp only [a]; ring
        have hcancel : (β * φ) * (W b g / (β * φ + s * W b g)) = W b g / (1 - t * W b g) := by
          rw [hden_eq, mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero hβ.ne' hφ.ne')]
        have hprod : (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
          (g j / Real.sqrt β + psdSqrt G j (idxMu b)) =
            β⁻¹ * (g i * g j +
              Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
              β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)) := by
          have haux : (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b)) =
              (Real.sqrt β ^ 2)⁻¹ *
                (g i * g j +
                Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
                Real.sqrt β ^ 2 * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)) := by
            field_simp [hsb]; ring
          rwa [hsq] at haux
        calc (β * φ) *
          ((W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
                (g j / Real.sqrt β + psdSqrt G j (idxMu b)))
            = ((β * φ) * (W b g / (β * φ + s * W b g))) *
                ((g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
                  (g j / Real.sqrt β + psdSqrt G j (idxMu b))) := by ring
          _ = (W b g / (1 - t * W b g)) * (β⁻¹ * (g i * g j +
                Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
                β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := by rw [hcancel, hprod]
          _ = _ := by ring
      have hpg_lhs : PolyGrowth (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) := by
        have h1 := polyGrowth_const_mul ((β * φ)⁻¹ * β⁻¹) (hpg_F b)
        convert h1 using 1; ext g
        have hmul := congrArg ((β * φ)⁻¹ * ·) (hpt_eq g)
        rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hβ.ne' hφ.ne'), one_mul, ← mul_assoc] at hmul
        exact hmul
      rw [← gaussExpect_const_mul (β * φ) hpg_lhs, ← gaussExpect_const_mul β⁻¹ (hpg_F b)]
      exact gaussExpect_congr hpt_eq
    have hD_rew : mixExpect p (fun b g => (W b g / (1 - t * W b g)) *
          (g i * g j - (if i = j then (1 : ℝ) else 0) +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) =
        mixExpect p (fun b g => (W b g / (1 - t * W b g)) * (g i * g j +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) -
        (if i = j then (1 : ℝ) else 0) * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
      rw [← mixExpect_const_mul (if i = j then (1 : ℝ) else 0) hpg_r,
        ← mixExpect_sub hpg_F (fun b => polyGrowth_const_mul _ (hpg_r b))]
      exact mixExpect_congr fun b g => by ring
    change z * (if i = j then 1 else 0) -
        β * φ * ∑ b : Fin k, p b * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) = _
    rw [hF_rew, hD_rew, hz_eq]
    unfold zZero
    split_ifs <;> field_simp [hβ.ne', hφ.ne', ht.ne'] <;> ring
  unfold effectiveRightOutliers effectiveRightOutliersOf
  simp only [Set.mem_ofPred_eq]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hpow_ne : ((β * φ * t)⁻¹) ^ (C + k) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by positivity))
  constructor
  · intro h; exact (mul_eq_zero.mp h.1).resolve_left hpow_ne
  · intro h; exact ⟨by rw [h, mul_zero], hbdd, hz⟩

/-- Convenience specialization at `z = zZero(t)` when `bFunc(t₁) < 1` and `0 < t < t₁`. -/
lemma zZero_mem_effectiveRightOutliers_iff {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t t₁ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht : 0 < t) (htt₁ : t < t₁) (hc₀ : c₀ < 1) (htW : ∀ b g, t₁ * fWeight M c α G β b g ≤ c₀)
    (hB : bFunc p (fWeight M c α G β) φ t₁ < 1) :
    zZero p (fWeight M c α G β) φ β t ∈ effectiveRightOutliers M p c α φ β G hp hp_sum hφ hβ ↔
      Matrix.det ((1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) -
        (φ * t) • deltaMatrix M p c α G β t) = 0 := by
  have hbr := effectiveBulkLaw_branch_id M p c α φ β t t₁ c₀ G hp hp_sum hφ hβ ht htt₁ hc₀ htW hB
  have ht_eq : -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal
      (zZero p (fWeight M c α G β) φ β t) / (β * φ) = t := by
    rw [hbr.2]; field_simp [hβ.ne', hφ.ne']
  have htW_t : ∀ b g, t * fWeight M c α G β b g ≤ c₀ := fun b g =>
    (mul_le_mul_of_nonneg_right htt₁.le (fWeight_nonneg M c α G β b g)).trans (htW b g)
  have hiff := mem_effectiveRightOutliers_iff_det_delta M p c α φ β
    (zZero p (fWeight M c α G β) φ β t) c₀ G hp hp_sum hφ hβ hbr.1 hc₀ (by
      simpa only [ht_eq] using htW_t)
  simpa only [ht_eq] using hiff

end EffectiveBulkTheory

/-! ## Section 8: Shared 2D Cone-Softmax Toolkit and Counterexample A (`disproof_all_four`) -/

section SharedConeTools

/-- Orthogonal similarity preserves determinants. -/
lemma det_conj_orth {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    Matrix.det (Qᵀ * A * Q) = Matrix.det A := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have hdetQ : Matrix.det Qᵀ * Matrix.det Q = 1 := by
    rw [← Matrix.det_mul, hQ, Matrix.det_one]
  calc Matrix.det Qᵀ * Matrix.det A * Matrix.det Q
      = Matrix.det A * (Matrix.det Qᵀ * Matrix.det Q) := by ring
    _ = Matrix.det A * 1 := by rw [hdetQ]
    _ = Matrix.det A := mul_one _

/-- Universal 2D cone softmax weight `s_m(β, x, y) = (m + e^{-(√3 x - y)/√(2β)} + e^{-(√3 x +
y)/√(2β)})⁻¹`. -/
noncomputable def coneSoftmax (m β x y : ℝ) : ℝ :=
  (m + rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) +
    rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)))⁻¹

lemma coneSoftmax_pos {m β : ℝ} (hm : 0 < m) (x y : ℝ) : 0 < coneSoftmax m β x y := by
  unfold coneSoftmax
  have h1 := rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
  have h2 := rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  exact inv_pos.mpr (by linarith)

lemma coneSoftmax_le_inv {m β : ℝ} (hm : 0 < m) (x y : ℝ) : coneSoftmax m β x y ≤ m⁻¹ := by
  unfold coneSoftmax
  have h1 := rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
  have h2 := rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  exact inv_anti₀ hm (by linarith)

lemma coneSoftmax_even (m β x y : ℝ) : coneSoftmax m β x (-y) = coneSoftmax m β x y := by
  unfold coneSoftmax
  congr 1
  have h1 : -(Real.sqrt 3 * x - -y) / Real.sqrt (2 * β) =
    -(Real.sqrt 3 * x + y) / Real.sqrt (2 * β) := by ring
  have h2 : -(Real.sqrt 3 * x + -y) / Real.sqrt (2 * β) =
    -(Real.sqrt 3 * x - y) / Real.sqrt (2 * β) := by ring
  rw [h1, h2]; ring

lemma coneSoftmax_continuous {m β : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ => coneSoftmax m β p.1 p.2) := by
  unfold coneSoftmax
  have h1 : Continuous (fun p : ℝ × ℝ => rexp (-(Real.sqrt 3 * p.1 - p.2) / Real.sqrt (2 * β))) :=
    continuous_rexp.comp
      ((((continuous_const.mul continuous_fst).sub continuous_snd).neg).div_const _)
  have h2 : Continuous (fun p : ℝ × ℝ => rexp (-(Real.sqrt 3 * p.1 + p.2) / Real.sqrt (2 * β))) :=
    continuous_rexp.comp
      ((((continuous_const.mul continuous_fst).add continuous_snd).neg).div_const _)
  refine ((continuous_const.add h1).add h2).inv₀ fun p => ne_of_gt ?_
  have hr1 := rexp_pos (-(Real.sqrt 3 * p.1 - p.2) / Real.sqrt (2 * β))
  have hr2 := rexp_pos (-(Real.sqrt 3 * p.1 + p.2) / Real.sqrt (2 * β))
  dsimp only [Pi.add_apply]; linarith

lemma rexp_neg_le_inv_of_pos {u : ℝ} (hu : 0 < u) : rexp (-u) ≤ u⁻¹ := by
  rw [rexp_neg]
  exact inv_anti₀ hu (by linarith [rexp_ge_one_add_of_nonneg hu.le])

lemma coneSoftmax_in_cone {m : ℝ} (hm : 0 < m) :
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |coneSoftmax m β x y - m⁻¹| ≤ ε := by
  intro δ hδ ε hε
  set β₁ : ℝ := (ε * m ^ 2 * δ / 2) ^ 2 / 2
  have hβ₁ : 0 < β₁ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hβ₁] with β hβ x y hxy
  have hβ_pos : 0 < β := hβ.1
  have hs2β : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr (by positivity)
  have h1 : δ ≤ Real.sqrt 3 * x - y := by linarith [le_abs_self y]
  have h2 : δ ≤ Real.sqrt 3 * x + y := by linarith [neg_le_abs y]
  have he1 : rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) ≤ Real.sqrt (2 * β) / δ := by
    have hle : -(Real.sqrt 3 * x - y) / Real.sqrt (2 * β) ≤ -(δ / Real.sqrt (2 * β)) := by
      rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right h1 hs2β.le)
    calc rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
        ≤ rexp (-(δ / Real.sqrt (2 * β))) := rexp_mono hle
      _ ≤ (δ / Real.sqrt (2 * β))⁻¹ := rexp_neg_le_inv_of_pos (div_pos hδ hs2β)
      _ = Real.sqrt (2 * β) / δ := inv_div _ _
  have he2 : rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) ≤ Real.sqrt (2 * β) / δ := by
    have hle : -(Real.sqrt 3 * x + y) / Real.sqrt (2 * β) ≤ -(δ / Real.sqrt (2 * β)) := by
      rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right h2 hs2β.le)
    calc rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
        ≤ rexp (-(δ / Real.sqrt (2 * β))) := rexp_mono hle
      _ ≤ (δ / Real.sqrt (2 * β))⁻¹ := rexp_neg_le_inv_of_pos (div_pos hδ hs2β)
      _ = Real.sqrt (2 * β) / δ := inv_div _ _
  set r₁ := rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
  set r₂ := rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  have hr1 : 0 < r₁ := rexp_pos _
  have hr2 : 0 < r₂ := rexp_pos _
  have hden_pos : 0 < m + r₁ + r₂ := by linarith
  have hdiff_nonpos : coneSoftmax m β x y - m⁻¹ ≤ 0 := sub_nonpos.mpr (coneSoftmax_le_inv hm x y)
  rw [abs_of_nonpos hdiff_nonpos]
  have heq : -(coneSoftmax m β x y - m⁻¹) = (r₁ + r₂) / (m * (m + r₁ + r₂)) := by
    unfold coneSoftmax
    rw [neg_sub, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hm.ne' hden_pos.ne']
    ring
  rw [heq]
  have hsqrt_le : Real.sqrt (2 * β) ≤ ε * m ^ 2 * δ / 2 := by
    have hsq : 2 * β ≤ (ε * m ^ 2 * δ / 2) ^ 2 := by
      have : β < β₁ := hβ.2
      dsimp only [β₁] at this; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  calc (r₁ + r₂) / (m * (m + r₁ + r₂))
      ≤ (2 * (Real.sqrt (2 * β) / δ)) / (m * m) :=
        div_le_div₀ (by positivity) (by
          linarith) (mul_pos hm hm) (mul_le_mul_of_nonneg_left (by linarith) hm.le)
    _ ≤ (2 * ((ε * m ^ 2 * δ / 2) / δ)) / (m * m) := by gcongr
    _ = ε := by field_simp [hm.ne', hδ.ne']

lemma coneSoftmax_out_cone {m : ℝ} (hm : 0 < m) :
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |coneSoftmax m β x y| ≤ ε := by
  intro δ hδ ε hε
  set β₁ : ℝ := (ε * δ) ^ 2 / 2
  have hβ₁ : 0 < β₁ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hβ₁] with β hβ x y hxy
  have hβ_pos : 0 < β := hβ.1
  have hs2β : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos (coneSoftmax_pos hm x y)]
  have hden_ge : δ / Real.sqrt (2 * β) ≤
      m + rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) +
        rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) := by
    have hcase : δ ≤ -(Real.sqrt 3 * x - y) ∨ δ ≤ -(Real.sqrt 3 * x + y) := by
      by_cases hy : 0 ≤ y
      · left; rw [abs_of_nonneg hy] at hxy; linarith
      · right; rw [abs_of_neg (not_le.mp hy)] at hxy; linarith
    rcases hcase with hc | hc
    · have h1 : δ / Real.sqrt (2 * β) ≤ rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) := by
        have harg : δ / Real.sqrt (2 * β) ≤ -(Real.sqrt 3 * x - y) / Real.sqrt (2 * β) :=
          div_le_div_of_nonneg_right hc hs2β.le
        have := rexp_ge_one_add_of_nonneg (show 0 ≤ δ / Real.sqrt (2 * β) by positivity)
        linarith [rexp_mono harg]
      linarith [rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))]
    · have h2 : δ / Real.sqrt (2 * β) ≤ rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) := by
        have harg : δ / Real.sqrt (2 * β) ≤ -(Real.sqrt 3 * x + y) / Real.sqrt (2 * β) :=
          div_le_div_of_nonneg_right hc hs2β.le
        have := rexp_ge_one_add_of_nonneg (show 0 ≤ δ / Real.sqrt (2 * β) by positivity)
        linarith [rexp_mono harg]
      linarith [rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))]
  have hsqrt_le : Real.sqrt (2 * β) ≤ ε * δ := by
    have hsq : 2 * β ≤ (ε * δ) ^ 2 := by
      have : β < β₁ := hβ.2
      dsimp only [β₁] at this; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  calc coneSoftmax m β x y
      ≤ (δ / Real.sqrt (2 * β))⁻¹ := inv_anti₀ (div_pos hδ hs2β) hden_ge
    _ = Real.sqrt (2 * β) / δ := inv_div _ _
    _ ≤ (ε * δ) / δ := by gcongr
    _ = ε := mul_div_cancel_right₀ ε hδ.ne'


end SharedConeTools
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
