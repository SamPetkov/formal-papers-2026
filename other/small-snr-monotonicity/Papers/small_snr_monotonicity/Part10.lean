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

public import Papers.small_snr_monotonicity.Part09

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 10)

Part 10 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section EffectiveBulkTheory

/-- Equivalence between `τ = bulkPhi z τ` and the effective bulk Stieltjes equation for `s =
-τ⁻¹`. -/
lemma bulkEq_iff_bulkPhi {C k : ℕ} {p : Fin k → ℝ}
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (z : Cx) {s : Cx} (hs : 0 < s.im) :
    (1 + z * s = Cx.ofReal φ * cmixExpect p (fun b g =>
      (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)))) ↔
    (-s⁻¹ = bulkPhi p W φ β z (-s⁻¹)) := by
  set τ : Cx := -s⁻¹
  have hs_ne : s ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hs; linarith
  have hτ_im : 0 < τ.im := by
    dsimp only [τ]; rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg];
      exact div_pos hs (Cx.normSq_pos hs_ne)
  have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτ_im; linarith
  have hs_eq : s = -τ⁻¹ := by dsimp only [τ]; rw [inv_neg, inv_inv, neg_neg]
  have ha : 0 < β * φ := mul_pos hβ hφ
  have hpg_W : ∀ b, PolyGrowth (C + k) (W b) := fun b =>
    polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g =>
      by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g
  have hpg_K := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ_im
  have hpt : ∀ b g,
      τ * ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))) =
        -(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g)) +
          Cx.ofReal (β * φ)⁻¹ *
            (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) := fun b g => by
    rw [hs_eq, cx_bulk_ratio_eq ha hτ_im]
    have hden2 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hτ_im
    have hof_a : Cx.ofReal (β * φ) ≠ 0 := fun h0 => ha.ne' (congrArg Cx.re h0)
    have hinv_a : Cx.ofReal (β * φ)⁻¹ = (Cx.ofReal (β * φ))⁻¹ := by
      rw [← one_div, Cx.ofReal_div, Cx.ofReal_one, one_div]
    rw [hinv_a, show Cx.ofReal (W b g ^ 2) = Cx.ofReal (W b g) ^ 2 by rw [sq, sq, Cx.ofReal_mul]]
    apply mul_left_cancel₀ (mul_ne_zero hof_a hden2)
    have h1 : Cx.ofReal (β * φ) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
        (τ * (Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) =
        Cx.ofReal (β * φ) * τ * Cx.ofReal (W b g) := by
      have : (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
        (Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) =
          Cx.ofReal (W b g) := mul_div_cancel₀ _ hden2
      calc _ = Cx.ofReal (β * φ) * τ * ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
            (Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) := by ring
        _ = Cx.ofReal (β * φ) * τ * Cx.ofReal (W b g) := by rw [this]
    have h2 : Cx.ofReal (β * φ) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
        (-((Cx.ofReal (β * φ))⁻¹ * Cx.ofReal (W b g)) +
          (Cx.ofReal (β * φ))⁻¹ *
            (Cx.ofReal (W b g) ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) =
        -(Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * Cx.ofReal (W b g) + Cx.ofReal (W b g) ^ 2 :=
          by
      have ha_c : Cx.ofReal (β * φ) * (Cx.ofReal (β * φ))⁻¹ = 1 := mul_inv_cancel₀ hof_a
      have hd_c : (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
          (Cx.ofReal (W b g) ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) =
            Cx.ofReal (W b g) ^ 2 :=
        mul_div_cancel₀ _ hden2
      calc _ =
        -((Cx.ofReal (β * φ) * (Cx.ofReal (β * φ))⁻¹) *
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * Cx.ofReal (W b g)) +
            (Cx.ofReal (β * φ) * (Cx.ofReal (β * φ))⁻¹) *
              ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
              (Cx.ofReal (W b g) ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) := by ring
        _ = -(Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * Cx.ofReal (W b g) +
          Cx.ofReal (W b g) ^ 2 := by
            rw [ha_c, hd_c]; ring
    rw [h1, h2]; ring
  have hpg_L : ∀ b,
      PolyGrowth (C + k) (fun g =>
        ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).re) ∧
      PolyGrowth (C + k) (fun g =>
        ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).im) := fun b => by
    set F0 : (Fin (C + k) → ℝ) → Cx := fun g =>
      -(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g)) +
        Cx.ofReal (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))
    have heq_fn : ∀ g,
      (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)) = τ⁻¹ * F0 g :=
      fun g => by
      dsimp only [F0]; rw [← hpt b g, inv_mul_cancel_left₀ hτ_ne]
    have hF0_re : PolyGrowth (C + k) (fun g => (F0 g).re) := by
      have hr : (fun g => (F0 g).re) = fun g => -(β * φ)⁻¹ * W b g +
          (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).re := by
        ext g; dsimp only [F0]; simp
      rw [hr];
        exact polyGrowth_add (polyGrowth_const_mul _ (hpg_W b)) (polyGrowth_const_mul _ (hpg_K b).1)
    have hF0_im : PolyGrowth (C + k) (fun g => (F0 g).im) := by
      have hi : (fun g => (F0 g).im) = fun g =>
          (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im := by
        ext g; dsimp only [F0]; simp
      rw [hi]; exact polyGrowth_const_mul _ (hpg_K b).2.1
    constructor
    · have hr :
        (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).re) =
          fun g => (τ⁻¹).re * (F0 g).re - (τ⁻¹).im * (F0 g).im := by ext g; rw [heq_fn g, Cx.mul_re]
      rw [hr]; exact polyGrowth_sub (polyGrowth_const_mul _ hF0_re) (polyGrowth_const_mul _ hF0_im)
    · have hi :
        (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).im) =
          fun g => (τ⁻¹).re * (F0 g).im + (τ⁻¹).im * (F0 g).re := by ext g; rw [heq_fn g, Cx.mul_im]
      rw [hi]; exact polyGrowth_add (polyGrowth_const_mul _ hF0_im) (polyGrowth_const_mul _ hF0_re)
  have hmul_eq : τ * (Cx.ofReal φ * cmixExpect p (fun b g =>
        (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)))) =
      bulkPhi p W φ β z τ - z := by
    rw [mul_left_comm, ← cmixExpect_const_mul τ (fun b => (hpg_L b).1) (fun b => (hpg_L b).2),
      cmixExpect_congr hpt]
    have hpg_t1_re : ∀ b,
      PolyGrowth (C + k) (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).re) := fun b => by
      have hr : (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).re) = fun g =>
        -((β * φ)⁻¹ * W b g) := by ext g; simp
      rw [hr]; exact polyGrowth_neg (polyGrowth_const_mul _ (hpg_W b))
    have hpg_t1_im : ∀ b,
      PolyGrowth (C + k) (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).im) := fun b => by
      have hi : (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).im) = fun _ => 0 := by
        ext g; simp
      rw [hi]; exact polyGrowth_const 0
    have hpg_t2_re : ∀ b, PolyGrowth (C + k) (fun g =>
        (Cx.ofReal (β * φ)⁻¹ *
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).re) := fun b => by
      have hr :
        (fun g =>
        (Cx.ofReal (β * φ)⁻¹ *
        (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).re) =
          fun g => (β * φ)⁻¹ *
            (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).re := by
            ext g; simp
      rw [hr]; exact polyGrowth_const_mul _ (hpg_K b).1
    have hpg_t2_im : ∀ b, PolyGrowth (C + k) (fun g =>
        (Cx.ofReal (β * φ)⁻¹ *
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).im) := fun b => by
      have hi :
        (fun g =>
        (Cx.ofReal (β * φ)⁻¹ *
        (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).im) =
          fun g => (β * φ)⁻¹ *
            (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im := by
            ext g; simp
      rw [hi]; exact polyGrowth_const_mul _ (hpg_K b).2.1
    rw [cmixExpect_add hpg_t1_re hpg_t1_im hpg_t2_re hpg_t2_im,
      cmixExpect_const_mul (Cx.ofReal (β * φ)⁻¹) (fun b => (hpg_K b).1) (fun b => (hpg_K b).2.1)]
    have ht1 : cmixExpect p (fun b g => -(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))) =
        -Cx.ofReal ((β * φ)⁻¹ * mixExpect p W) := by
      ext
      · simp only [cmixExpect, Cx.neg_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero, sub_zero]
        have h1 : (fun b g => -((β * φ)⁻¹ * W b g)) = fun b g => (-((β * φ)⁻¹)) * W b g := by
          ext b g; ring
        rw [h1, mixExpect_const_mul _ hpg_W]; ring
      · simp only [cmixExpect, Cx.neg_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero, neg_zero]
        unfold mixExpect; simp [gaussExpect_const]
    rw [ht1]
    unfold bulkPhi
    have hφa : Cx.ofReal φ * Cx.ofReal (β * φ)⁻¹ = Cx.ofReal β⁻¹ := by
      rw [← Cx.ofReal_mul]; congr 1; field_simp [hβ.ne', hφ.ne']
    have hφaW : Cx.ofReal φ * Cx.ofReal ((β * φ)⁻¹ * mixExpect p W) =
      Cx.ofReal (β⁻¹ * mixExpect p W) := by
      rw [← Cx.ofReal_mul]; congr 1; field_simp [hβ.ne', hφ.ne']
    linear_combination -hφaW +
      hφa * cmixExpect p (fun b g =>
      Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))
  have hlhs : τ * (1 + z * s) = τ - z := by rw [hs_eq]; field_simp [hτ_ne]; ring
  constructor
  · intro heq
    have h1 : τ * (1 + z * s) = τ * (Cx.ofReal φ * cmixExpect p (fun b g =>
        (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)))) :=
          congrArg (τ * ·) heq
    rw [hlhs, hmul_eq] at h1
    linear_combination h1
  · intro heq
    apply mul_left_cancel₀ hτ_ne
    rw [hlhs, hmul_eq]
    linear_combination heq

/-- `bulkS` solves the effective bulk Stieltjes equation uniquely in `ℂ⁺`. -/
lemma bulkS_spec {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    0 < (bulkS p W φ β z).im ∧
    1 + z * bulkS p W φ β z = Cx.ofReal φ * cmixExpect p (fun b g =>
      (bulkS p W φ β z * Cx.ofReal (W b g)) /
        (Cx.ofReal (β * φ) + bulkS p W φ β z * Cx.ofReal (W b g))) := by
  have hτ := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  have hτ_ne : bulkTau p W φ β z ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτ; linarith
  have hs_im : 0 < (bulkS p W φ β z).im := by
    unfold bulkS; rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]
    exact div_pos hτ.1 (Cx.normSq_pos hτ_ne)
  refine ⟨hs_im, (bulkEq_iff_bulkPhi hW_cont hW0 hW1 hφ hβ z hs_im).mpr ?_⟩
  have hneg_inv : -(bulkS p W φ β z)⁻¹ = bulkTau p W φ β z := by
    unfold bulkS; rw [inv_neg, inv_inv, neg_neg]
  rw [hneg_inv]; exact hτ.2

/-- Fundamental algebraic identity and uniform bound for `bulkD (bulkTau z₁) (bulkTau z₂)` on `{Im
z ≥ δ}`. -/
lemma bulkTau_diff_id_and_D_bound {C k : ℕ} {p : Fin k →
  ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    (∀ z₁ z₂ : Cx, 0 < z₁.im → 0 < z₂.im →
      (bulkTau p W φ β z₁ - bulkTau p W φ β z₂) *
        (1 - bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)) = z₁ - z₂) ∧
    (∀ δ > 0, ∀ z₁ z₂ : Cx, δ ≤ z₁.im → δ ≤ z₂.im →
      (bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs ≤ (β ^ 2 * φ * δ ^ 2 + 1)⁻¹) :=
        by
  have ha : 0 < β * φ := mul_pos hβ hφ
  constructor
  · intro z₁ z₂ hz₁ hz₂
    have h1 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₁
    have h2 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₂
    have hphi_sub :=
      bulkPhi_sub_eq p hW_cont hW0 hW1 hφ hβ z₁ (bulkTau p W φ β z₁) (bulkTau p W φ β z₂) h1.1 h2.1
    have hphi_z : bulkPhi p W φ β z₁ (bulkTau p W φ β z₂) -
      bulkPhi p W φ β z₂ (bulkTau p W φ β z₂) = z₁ - z₂ := by
      unfold bulkPhi; ring
    have hlhs : bulkTau p W φ β z₁ - bulkTau p W φ β z₂ =
        (bulkPhi p W φ β z₁ (bulkTau p W φ β z₁) - bulkPhi p W φ β z₁ (bulkTau p W φ β z₂)) +
        (bulkPhi p W φ β z₁ (bulkTau p W φ β z₂) - bulkPhi p W φ β z₂ (bulkTau p W φ β z₂)) := by
      rw [← h1.2, ← h2.2]; ring
    rw [hphi_sub, hphi_z] at hlhs
    unfold bulkD; linear_combination hlhs
  · intro δ hδ z₁ z₂ hz₁ hz₂
    have hz₁_pos : 0 < z₁.im := lt_of_lt_of_le hδ hz₁
    have hz₂_pos : 0 < z₂.im := lt_of_lt_of_le hδ hz₂
    have h1 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₁_pos
    have h2 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₂_pos
    set q : ℝ := (β ^ 2 * φ * δ ^ 2 + 1)⁻¹
    let A : Fin k → (Fin (C + k) → ℝ) → ℝ :=
      fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₁).abs
    let B : Fin k → (Fin (C + k) → ℝ) → ℝ :=
      fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₂).abs
    have hpg12 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h1.1 h2.1
    have hpg21 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h2.1 h1.1
    have hF_abs_eq : ∀ b g,
        (Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₁) *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₂))).abs = A b g * B b g :=
            fun b g => by
      dsimp only [A, B];
        rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul, sq,
        div_mul_div_comm]
    have hD_cs : (bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs ≤
        Real.sqrt ((φ * mixExpect p (fun b g => A b g ^ 2)) *
          (φ * mixExpect p (fun b g => B b g ^ 2))) := by
      unfold bulkD; rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ]
      have hcm :=
        abs_cmixExpect_le hp (fun b => (hpg12 b).1) (fun b => (hpg12 b).2.1) (fun b =>
        (hpg12 b).2.2.1)
      rw [mixExpect_congr hF_abs_eq] at hcm
      have hcs := mixExpect_cs hp (fun b => (hpg12 b).2.2.2) (fun b => (hpg21 b).2.2.2)
      refine (mul_le_mul_of_nonneg_left hcm hφ.le).trans (Real.le_sqrt_of_sq_le ?_)
      rw [mul_pow]; nlinarith [sq_nonneg φ]
    have hEA_le : ∀ z : Cx, δ ≤ z.im →
        0 ≤ φ * mixExpect p (fun b g =>
          (W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).abs) ^ 2) ∧
        φ * mixExpect p (fun b g =>
          (W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).abs) ^ 2) ≤ q := by
      intro z hz
      have hz_pos : 0 < z.im := lt_of_lt_of_le hδ hz
      have hspec := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz_pos
      have him := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z (bulkTau p W φ β z) hspec.1
      rw [← hspec.2] at him
      have hrew :
        mixExpect p (fun b g =>
        (W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).abs) ^ 2) =
          mixExpect p (fun b g =>
            W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).normSq) :=
        mixExpect_congr fun b g => by rw [div_pow, Cx.abs_sq]
      rw [hrew]
      set K : ℝ := (bulkTau p W φ β z).im - z.im
      have hK_eq : K =
        (bulkTau p W φ β z).im *
        (φ * mixExpect p (fun b g =>
        W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).normSq)) := by
        dsimp only [K]; linarith
      have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hspec.1
      rw [← hspec.2] at hb
      have hK0 : 0 ≤ K := by dsimp only [K]; linarith [hb.1]
      have hK_le : K ≤ (β ^ 2 * φ * δ)⁻¹ :=
        (show K ≤ (β ^ 2 * φ * (bulkTau p W φ β z).im)⁻¹ by dsimp only [K]; linarith [hb.2]).trans
          (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hz.trans hb.1) (by positivity)))
      have hdiv_eq : φ *
        mixExpect p (fun b g =>
        W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).normSq) =
          K / (z.im + K) := by
        have hτ_eq : (bulkTau p W φ β z).im = z.im + K := by dsimp only [K]; ring
        rw [eq_div_iff (by linarith [hspec.1, hτ_eq]), mul_comm, ← hτ_eq, ← hK_eq]
      rw [hdiv_eq]
      have hmono_z : K / (z.im + K) ≤ K / (δ + K) :=
        div_le_div_of_nonneg_left hK0 (by linarith) (by linarith)
      refine ⟨div_nonneg hK0 (by linarith), hmono_z.trans ?_⟩
      rw [div_le_iff₀ (by linarith)]
      dsimp only [q]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have hmul : K * (β ^ 2 * φ * δ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ β ^ 2 * φ * δ)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have hmul_d : K * (β ^ 2 * φ * δ ^ 2) ≤ δ := by
        have := mul_le_mul_of_nonneg_right hmul hδ.le
        linarith [show K * (β ^ 2 * φ * δ) * δ = K * (β ^ 2 * φ * δ ^ 2) by ring]
      linarith
    have hE1 := hEA_le z₁ hz₁
    have hE2 := hEA_le z₂ hz₂
    refine hD_cs.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hprod := mul_le_mul hE1.2 hE2.2 hE2.1 (by positivity)
    rw [← sq] at hprod
    exact hprod

lemma bulkTau_lipschitz {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) {z₁ z₂ : Cx} (hz₁ : δ ≤
      z₁.im) (hz₂ : δ ≤ z₂.im) :
    (bulkTau p W φ β z₁ - bulkTau p W φ β z₂).abs ≤
      (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹ * (z₁ - z₂).abs := by
  have hmain := bulkTau_diff_id_and_D_bound hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
  have h1q : 0 < 1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ := sub_pos.mpr hq_lt1
  have hD_le := hmain.2 δ hδ z₁ z₂ hz₁ hz₂
  have hlow : 1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ ≤
    (1 - bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs := by
    have htri := Cx.abs_sub_abs_le 1 (bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂))
    rw [show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at htri; linarith
  have hid := congrArg Cx.abs (hmain.1 z₁ z₂ (lt_of_lt_of_le hδ hz₁) (lt_of_lt_of_le hδ hz₂))
  rw [Cx.abs_mul] at hid
  have hmul : (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹) * (bulkTau p W φ β z₁ - bulkTau p W φ β z₂).abs ≤
    (z₁ - z₂).abs := by
    calc _ ≤
      (1 - bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs *
      (bulkTau p W φ β z₁ - bulkTau p W φ β z₂).abs :=
          mul_le_mul_of_nonneg_right hlow (Cx.abs_nonneg _)
      _ = (z₁ - z₂).abs := by rw [mul_comm]; exact hid
  rw [inv_mul_eq_div, le_div_iff₀ h1q, mul_comm]; exact hmul

lemma bulkD_lipschitz {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) {τ₁ τ₂ τ₃ : Cx}
    (h1 : δ ≤ τ₁.im) (h2 : δ ≤ τ₂.im) (h3 : δ ≤ τ₃.im) :
    (bulkD p W φ β τ₁ τ₃ - bulkD p W φ β τ₂ τ₃).abs ≤
      (β * φ ^ 2 / (β * φ * δ) ^ 3) * (τ₁ - τ₂).abs := by
  have ha : 0 < β * φ := mul_pos hβ hφ
  have h1p : 0 < τ₁.im := lt_of_lt_of_le hδ h1
  have h2p : 0 < τ₂.im := lt_of_lt_of_le hδ h2
  have h3p : 0 < τ₃.im := lt_of_lt_of_le hδ h3
  have hpg13 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h1p h3p
  have hpg23 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h2p h3p
  unfold bulkD
  rw [← mul_sub, Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ,
    ← cmixExpect_sub (fun b => (hpg13 b).1) (fun b => (hpg13 b).2.1) (fun b =>
      (hpg23 b).1) (fun b => (hpg23 b).2.1)]
  let Diff : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
    Cx.ofReal (W b g ^ 2) /
      ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃)) -
    Cx.ofReal (W b g ^ 2) /
      ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃))
  have hden_ge : ∀ (σ : Cx), δ ≤ σ.im →
    ∀ b g, β * φ * δ ≤ (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * σ).abs := fun σ hσ b g =>
    (mul_le_mul_of_nonneg_left hσ ha.le).trans (cx_sub_ofReal_mul_abs_ge ha (lt_of_lt_of_le hδ hσ))
  have hDiff_abs : ∀ b g, (Diff b g).abs ≤ (β * φ * (τ₁ - τ₂).abs) / (β * φ * δ) ^ 3 :=
    fun b g => by
    have hne1 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha h1p
    have hne2 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha h2p
    have hne3 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha h3p
    have hrew : Diff b g = Cx.ofReal (W b g ^ 2) * (Cx.ofReal (β * φ) * (τ₁ - τ₂)) /
        ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
         (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂) *
         (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃)) := by
      dsimp only [Diff]; field_simp [hne1, hne2, hne3]; ring
    rw [hrew, Cx.abs_div, Cx.abs_mul, Cx.abs_mul, Cx.abs_ofReal, Cx.abs_ofReal,
      abs_of_nonneg (sq_nonneg _), abs_of_pos ha, Cx.abs_mul, Cx.abs_mul]
    have hnum : W b g ^ 2 * (β * φ * (τ₁ - τ₂).abs) ≤ β * φ * (τ₁ - τ₂).abs := by
      calc W b g ^ 2 * (β * φ * (τ₁ - τ₂).abs) ≤ 1 * (β * φ * (τ₁ - τ₂).abs) :=
            mul_le_mul_of_nonneg_right (by
              nlinarith [hW0 b g, hW1 b g]) (mul_nonneg ha.le (Cx.abs_nonneg _))
        _ = β * φ * (τ₁ - τ₂).abs := one_mul _
    have hden3 : (β * φ * δ) ^ 3 ≤
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).abs *
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).abs *
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃).abs := by
      have h12 : (β * φ * δ) ^ 2 ≤ (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).abs *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).abs := by
        rw [sq]; exact mul_le_mul (hden_ge τ₁ h1 b g) (hden_ge τ₂ h2 b g) (by
          positivity) (Cx.abs_nonneg _)
      simpa [pow_succ] using mul_le_mul h12 (hden_ge τ₃ h3 b g) (by
        positivity) (mul_nonneg (Cx.abs_nonneg _) (Cx.abs_nonneg _))
    exact div_le_div₀ (mul_nonneg ha.le (Cx.abs_nonneg _)) hnum (by positivity) hden3
  have hDiff_re : ∀ b, PolyGrowth (C + k) (fun g => (Diff b g).re) :=
    fun b => polyGrowth_sub (hpg13 b).1 (hpg23 b).1
  have hDiff_im : ∀ b, PolyGrowth (C + k) (fun g => (Diff b g).im) :=
    fun b => polyGrowth_sub (hpg13 b).2.1 (hpg23 b).2.1
  have hDiff_pg_abs : ∀ b, PolyGrowth (C + k) (fun g => (Diff b g).abs) := fun b => by
    have hc : Continuous (fun g => (Diff b g).abs) := by
      unfold Cx.abs Cx.normSq;
        exact Real.continuous_sqrt.comp (((hDiff_re b).1.pow 2).add ((hDiff_im b).1.pow 2))
    exact polyGrowth_of_bounded (M := (β * φ * (τ₁ - τ₂).abs) / (β * φ * δ) ^ 3) hc
      (div_nonneg (mul_nonneg ha.le (Cx.abs_nonneg _)) (by positivity))
      fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hDiff_abs b g
  have hmono := (abs_cmixExpect_le hp hDiff_re hDiff_im hDiff_pg_abs).trans
    (mixExpect_mono hp hDiff_pg_abs (fun _ => polyGrowth_const _) hDiff_abs)
  rw [mixExpect_const (C := C) hp_sum] at hmono
  calc φ * (cmixExpect p Diff).abs ≤ φ * (β * φ * (τ₁ - τ₂).abs / (β * φ * δ) ^ 3) :=
        mul_le_mul_of_nonneg_left hmono hφ.le
    _ = β * φ ^ 2 / (β * φ * δ) ^ 3 * (τ₁ - τ₂).abs := by ring

/-- Derivative of `bulkS` on `ℂ⁺`: `S'(z) = ((1 - D(τ(z), τ(z))) * τ(z)^2)⁻¹`. -/
noncomputable def bulkS' {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z : Cx) : Cx :=
  (1 - bulkD p W φ β (bulkTau p W φ β z) (bulkTau p W φ β z))⁻¹ / (bulkTau p W φ β z) ^ 2

lemma bulkS_hasCxDerivAt {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    HasCxDerivAt (bulkS p W φ β) (bulkS' p W φ β z) z := by
  have hmain := bulkTau_diff_id_and_D_bound hp hp_sum hW_cont hW0 hW1 hφ hβ
  set δ : ℝ := z.im / 2
  have hδ : 0 < δ := by positivity
  have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
  set L : ℝ := (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹
  have hL_pos : 0 < L := inv_pos.mpr (sub_pos.mpr hq_lt1)
  set τz := bulkTau p W φ β z
  set τ'z : Cx := (1 - bulkD p W φ β τz τz)⁻¹
  have h1D_low : L⁻¹ ≤ (1 - bulkD p W φ β τz τz).abs := by
    have htri := Cx.abs_sub_abs_le 1 (bulkD p W φ β τz τz)
    rw [show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at htri
    have hDb := hmain.2 δ hδ z z (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
    dsimp only [L]; rw [inv_inv]; linarith
  have h1D_ne : 1 - bulkD p W φ β τz τz ≠ 0 :=
    Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hL_pos) h1D_low))
  have hτ'_abs : τ'z.abs ≤ L := by
    dsimp only [τ'z]; rw [Cx.abs_inv]
    have h := inv_anti₀ (inv_pos.mpr hL_pos) h1D_low; rwa [inv_inv] at h
  have hτ_deriv : HasCxDerivAt (bulkTau p W φ β) τ'z z := by
    intro ε hε
    set C_lip : ℝ := L ^ 2 * (β * φ ^ 2 / (β * φ * δ) ^ 3) * L
    refine ⟨min δ (ε / (C_lip + 1)), lt_min hδ (by positivity), fun w hw => ?_⟩
    have hw_im : δ ≤ w.im := by
      have h1 : |w.im - z.im| < δ := (Cx.abs_im_le (w - z)).trans_lt (hw.trans_le (min_le_left _ _))
      dsimp only [δ] at h1 ⊢; linarith [(abs_lt.mp h1).1]
    have hz_im : δ ≤ z.im := by dsimp only [δ]; linarith
    have hw_pos : 0 < w.im := lt_of_lt_of_le hδ hw_im
    have hτw_im : δ ≤ (bulkTau p W φ β w).im :=
      hw_im.trans (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ hw_pos)
    have hτz_im : δ ≤ τz.im := hz_im.trans (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ hz)
    have hrem : bulkTau p W φ β w - τz - τ'z * (w - z) =
        (bulkTau p W φ β w - τz) * τ'z *
          (bulkD p W φ β (bulkTau p W φ β w) τz - bulkD p W φ β τz τz) := by
      have hid := hmain.1 w z hw_pos hz
      dsimp only [τ'z, τz] at h1D_ne ⊢
      rw [← hid]; field_simp [h1D_ne]; ring
    rw [hrem, Cx.abs_mul, Cx.abs_mul]
    have hb1 : (bulkTau p W φ β w - τz).abs ≤ L * (w - z).abs :=
      bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hw_im hz_im
    have hb2 := bulkD_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hτw_im hτz_im hτz_im
    have hbd_sq : (bulkTau p W φ β w - τz).abs * τ'z.abs *
      (bulkD p W φ β (bulkTau p W φ β w) τz - bulkD p W φ β τz τz).abs ≤
        C_lip * (w - z).abs * (w - z).abs := by
      have hs1 := mul_le_mul hb1 hτ'_abs (Cx.abs_nonneg _) (mul_nonneg hL_pos.le (Cx.abs_nonneg _))
      have hs2 := hb2.trans (mul_le_mul_of_nonneg_left hb1 (by positivity))
      calc _ ≤ (L * (w - z).abs) * L * ((β * φ ^ 2 / (β * φ * δ) ^ 3) * (L * (w - z).abs)) :=
            mul_le_mul hs1 hs2 (Cx.abs_nonneg _)
              (mul_nonneg (mul_nonneg hL_pos.le (Cx.abs_nonneg _)) hL_pos.le)
        _ = C_lip * (w - z).abs * (w - z).abs := by dsimp only [C_lip]; ring
    have hlt_eps : C_lip * (w - z).abs ≤ ε := by
      have h2 : (w - z).abs * (C_lip + 1) < ε :=
        (lt_div_iff₀ (by positivity)).mp (hw.trans_le (min_le_right _ _))
      nlinarith [Cx.abs_nonneg (w - z)]
    exact hbd_sq.trans (mul_le_mul_of_nonneg_right hlt_eps (Cx.abs_nonneg _))
  have hτz_pos : 0 < τz.im := (bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz).1
  have hτz_ne : τz ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτz_pos; linarith
  have hτz_abs : 0 < τz.abs := Cx.abs_pos hτz_ne
  intro ε hε
  set d₀ : ℝ := τz.abs
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hτ_deriv (ε * d₀ ^ 2 / 4) (by positivity)
  set C₂ : ℝ := 2 * L ^ 2 / d₀ ^ 3 + 1
  refine ⟨min δ (min δ₁ (min (d₀ / (2 * L)) (ε / (2 * C₂)))),
    lt_min hδ (lt_min hδ₁ (lt_min (by positivity) (by positivity))), fun w hw => ?_⟩
  have hw_im : δ ≤ w.im := by
    have h1 : |w.im - z.im| < δ := (Cx.abs_im_le (w - z)).trans_lt (hw.trans_le (min_le_left _ _))
    dsimp only [δ] at h1 ⊢; linarith [(abs_lt.mp h1).1]
  have hz_im : δ ≤ z.im := by dsimp only [δ]; linarith
  have hτw_lip : (bulkTau p W φ β w - τz).abs ≤ L * (w - z).abs :=
    bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hw_im hz_im
  have hτw_ge : d₀ / 2 ≤ (bulkTau p W φ β w).abs := by
    have h1 := Cx.abs_sub_abs_le τz (bulkTau p W φ β w)
    rw [Cx.abs_sub_rev] at h1
    have h2 : (w - z).abs < d₀ / (2 * L) :=
      hw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 : L * (w - z).abs < d₀ / 2 := by
      linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp h2]
    linarith
  have hτw_ne : bulkTau p W φ β w ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
  have hrem_S : bulkS p W φ β w - bulkS p W φ β z - bulkS' p W φ β z * (w - z) =
      (bulkTau p W φ β w - τz - τ'z * (w - z)) / τz ^ 2 -
      ((bulkTau p W φ β w - τz) * (bulkTau p W φ β w - τz) / (bulkTau p W φ β w * τz ^ 2)) := by
    change -(bulkTau p W φ β w)⁻¹ - -τz⁻¹ - (τ'z / τz ^ 2) * (w - z) = _
    field_simp [hτw_ne, hτz_ne]; ring
  rw [hrem_S]
  have htri := Cx.abs_add_le ((bulkTau p W φ β w - τz - τ'z * (w - z)) / τz ^ 2)
    (-((bulkTau p W φ β w - τz) * (bulkTau p W φ β w - τz) / (bulkTau p W φ β w * τz ^ 2)))
  rw [← sub_eq_add_neg, Cx.abs_neg] at htri
  have ht1 : ((bulkTau p W φ β w - τz - τ'z * (w - z)) / τz ^ 2).abs ≤ (ε / 2) * (w - z).abs := by
    rw [Cx.abs_div, sq, Cx.abs_mul]
    have h1 := hδ₁_prop w (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    calc (bulkTau p W φ β w - τz - τ'z * (w - z)).abs / (d₀ * d₀)
        ≤ (ε * d₀ ^ 2 / 4 * (w - z).abs) / (d₀ * d₀) := div_le_div_of_nonneg_right h1 (by
          positivity)
      _ = (ε / 4) * (w - z).abs := by field_simp [hτz_abs.ne']
      _ ≤ (ε / 2) * (w - z).abs := by nlinarith [Cx.abs_nonneg (w - z)]
  have ht2 :
    ((bulkTau p W φ β w - τz) * (bulkTau p W φ β w - τz) / (bulkTau p W φ β w * τz ^ 2)).abs ≤
    (ε / 2) * (w - z).abs := by
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
    have hnum :=
      mul_le_mul hτw_lip hτw_lip (Cx.abs_nonneg _) (mul_nonneg hL_pos.le (Cx.abs_nonneg _))
    have hden : d₀ ^ 3 / 2 ≤ (bulkTau p W φ β w).abs * (d₀ * d₀) := by
      linarith [mul_le_mul_of_nonneg_right hτw_ge (by positivity : 0 ≤ d₀ * d₀)]
    have hlt_w : (w - z).abs < ε / (2 * C₂) :=
      hw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hcoef : 2 * L ^ 2 / d₀ ^ 3 ≤ C₂ := by dsimp only [C₂]; linarith
    have hnum_nn : 0 ≤ (L * (w - z).abs) * (L * (w - z).abs) :=
      mul_nonneg (mul_nonneg hL_pos.le (Cx.abs_nonneg _)) (mul_nonneg hL_pos.le (Cx.abs_nonneg _))
    calc (bulkTau p W φ β w - τz).abs *
      (bulkTau p W φ β w - τz).abs / ((bulkTau p W φ β w).abs * (d₀ * d₀))
        ≤ (L * (w - z).abs) * (L * (w - z).abs) / (d₀ ^ 3 / 2) := div_le_div₀ hnum_nn hnum (by
          positivity) hden
      _ = (2 * L ^ 2 / d₀ ^ 3) * (w - z).abs * (w - z).abs := by field_simp [hτz_abs.ne']
      _ ≤ C₂ * (ε / (2 * C₂)) * (w - z).abs :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcoef hlt_w.le (Cx.abs_nonneg _) (by
            positivity)) (Cx.abs_nonneg _)
      _ = (ε / 2) * (w - z).abs := by field_simp [show C₂ ≠ 0 by positivity]
  linarith

lemma bulkS_and_deriv_continuousOn {C k : ℕ} {p : Fin k →
  ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} ∧
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} ∧
    ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} ∧
    ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} := by
  have hmain := bulkTau_diff_id_and_D_bound hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hdz_le : ∀ q q₀ : ℝ × ℝ, (Cx.mk q.1 q.2 - Cx.mk q₀.1 q₀.2).abs ≤ 2 * dist q q₀ :=
    fun q q₀ => by
    rw [Cx.abs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    unfold Cx.normSq; simp only [Cx.sub_re, Cx.sub_im]
    have hq1 : |q.1 - q₀.1| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_left _ _
    have hq2 : |q.2 - q₀.2| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_right _ _
    have s1 : (q.1 - q₀.1) ^ 2 ≤ dist q q₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq1 2
    have s2 : (q.2 - q₀.2) ^ 2 ≤ dist q q₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq2 2
    nlinarith
  -- Continuity of bulkTau
  have hτ_cont : ContinuousOn (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} ∧
      ContinuousOn (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} := by
    have hpt : ∀ q₀ : ℝ × ℝ, 0 < q₀.2 →
        ContinuousWithinAt (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} q₀ ∧
        ContinuousWithinAt (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} q₀ := by
      intro q₀ hq₀
      set δ := q₀.2 / 2; have hδ : 0 < δ := by positivity
      have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
      set L := (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹; have hL_pos : 0 < L :=
        inv_pos.mpr (sub_pos.mpr hq_lt1)
      have hbd : ∀ q : ℝ × ℝ, dist q q₀ < δ →
        (bulkTau p W φ β ⟨q.1, q.2⟩ - bulkTau p W φ β ⟨q₀.1, q₀.2⟩).abs ≤ (2 * L) * dist q q₀ :=
        fun q hq => by
        have hq2 : |q.2 - q₀.2| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_right _ _
        have h1 :=
          bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ (z₁ := ⟨q.1, q.2⟩) (z₂ :=
          ⟨q₀.1, q₀.2⟩)
          (by dsimp only [δ] at hq ⊢; linarith [(abs_le.mp hq2).1]) (by dsimp only [δ]; linarith)
        calc _ ≤ L * (2 * dist q q₀) := h1.trans (mul_le_mul_of_nonneg_left (hdz_le q q₀) hL_pos.le)
          _ = (2 * L) * dist q q₀ := by ring
      constructor <;> (
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        refine ⟨min δ (ε / (2 * L + 1)), lt_min hδ (by positivity), fun q _ hq => ?_⟩
        rw [Real.dist_eq])
      · have h1 := (Cx.abs_re_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (2 * L + 1) < ε :=
          (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_re]; nlinarith [dist_nonneg (x := q) (y := q₀)]
      · have h1 := (Cx.abs_im_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (2 * L + 1) < ε :=
          (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_im]; nlinarith [dist_nonneg (x := q) (y := q₀)]
    exact ⟨fun q hq => (hpt q hq).1, fun q hq => (hpt q hq).2⟩
  -- Continuity of bulkS = -(bulkTau)⁻¹
  have hτ_ns_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 < q.2} →
    (bulkTau p W φ β ⟨q.1, q.2⟩).normSq ≠ 0 := fun q hq =>
    (Cx.normSq_pos fun h0 => by
      have hpos :=
        (bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨q.1, q.2⟩) (Set.mem_ofPred_eq.mp hq)).1
      rw [h0, Cx.zero_im] at hpos; linarith).ne'
  have hτ_ns_cont :
    ContinuousOn (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).normSq) {q | 0 < q.2} :=
    (hτ_cont.1.pow 2).add (hτ_cont.2.pow 2)
  have hS_re : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).re) = fun q =>
      -((bulkTau p W φ β ⟨q.1, q.2⟩).re / (bulkTau p W φ β ⟨q.1, q.2⟩).normSq) := by
      ext q; unfold bulkS; simp
    rw [heq]; exact (hτ_cont.1.div hτ_ns_cont hτ_ns_ne).neg
  have hS_im : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).im) = fun q =>
      (bulkTau p W φ β ⟨q.1, q.2⟩).im / (bulkTau p W φ β ⟨q.1, q.2⟩).normSq := by
      ext q; unfold bulkS; simp [neg_div]
    rw [heq]; exact hτ_cont.2.div hτ_ns_cont hτ_ns_ne
  -- Continuity of D(τ, τ)
  have hD_cont :
    ContinuousOn (fun q : ℝ × ℝ =>
    (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) {q | 0 < q.2} ∧
      ContinuousOn (fun q : ℝ × ℝ =>
        (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) {q | 0 <
        q.2} := by
    have hsym : ∀ a b : Cx, bulkD p W φ β a b = bulkD p W φ β b a := fun a b => by
      unfold bulkD; congr 1; exact cmixExpect_congr fun _ _ => by ring
    have hpt : ∀ q₀ : ℝ × ℝ, 0 < q₀.2 →
        ContinuousWithinAt (fun q : ℝ × ℝ =>
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) {q | 0 <
          q.2} q₀ ∧
        ContinuousWithinAt (fun q : ℝ × ℝ =>
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) {q | 0 <
          q.2} q₀ := by
      intro q₀ hq₀
      set δ := q₀.2 / 2; have hδ : 0 < δ := by positivity
      have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
      set L := (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹; have hL_pos : 0 < L :=
        inv_pos.mpr (sub_pos.mpr hq_lt1)
      set K := 4 * L * (β * φ ^ 2 / (β * φ * δ) ^ 3)
      have hbd : ∀ q : ℝ × ℝ, dist q q₀ < δ →
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) -
           bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩)).abs ≤
             K * dist q q₀ := fun q hq => by
        have hq2 : |q.2 - q₀.2| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_right _ _
        have hq2_ge : δ ≤ q.2 := by dsimp only [δ] at hq ⊢; linarith [(abs_le.mp hq2).1]
        have hτq :=
          hq2_ge.trans (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ (z :=
          ⟨q.1, q.2⟩) (lt_of_lt_of_le hδ hq2_ge))
        have hδq0 : δ ≤ q₀.2 := by dsimp only [δ]; linarith
        have hτ0 := hδq0.trans
          (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨q₀.1, q₀.2⟩) hq₀)
        have htri := Cx.abs_sub_le
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩))
          (bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩))
          (bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩))
        have hs1 := bulkD_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hτq hτ0 hτq
        have hs2 : (bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) -
            bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩)).abs ≤
            (β * φ ^ 2 / (β * φ * δ) ^ 3) *
              (bulkTau p W φ β ⟨q.1, q.2⟩ - bulkTau p W φ β ⟨q₀.1, q₀.2⟩).abs := by
          rw [hsym (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)]
          exact bulkD_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hτq hτ0 hτ0
        have hτ_d :=
          (bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ (z₁ := ⟨q.1, q.2⟩) (z₂ :=
          ⟨q₀.1, q₀.2⟩)
          hq2_ge (by
            dsimp only [δ]; linarith)).trans (mul_le_mul_of_nonneg_left (hdz_le q q₀) hL_pos.le)
        have h2 : (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) -
            bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩)).abs ≤
            2 * (β * φ ^ 2 / (β * φ * δ) ^ 3) *
              (bulkTau p W φ β ⟨q.1, q.2⟩ - bulkTau p W φ β ⟨q₀.1, q₀.2⟩).abs := by
          linarith
        calc _ ≤ 2 * (β * φ ^ 2 / (β * φ * δ) ^ 3) * (L * (2 * dist q q₀)) :=
              h2.trans (mul_le_mul_of_nonneg_left hτ_d (by positivity))
          _ = K * dist q q₀ := by dsimp only [K]; ring
      constructor <;> (
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        refine ⟨min δ (ε / (K + 1)), lt_min hδ (by positivity), fun q _ hq => ?_⟩
        rw [Real.dist_eq])
      · have h1 := (Cx.abs_re_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (K + 1) < ε :=
          (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_re]; nlinarith [dist_nonneg (x := q) (y := q₀)]
      · have h1 := (Cx.abs_im_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (K + 1) < ε :=
          (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_im]; nlinarith [dist_nonneg (x := q) (y := q₀)]
    exact ⟨fun q hq => (hpt q hq).1, fun q hq => (hpt q hq).2⟩
  -- Assemble S' = ((1 - D) * τ^2)⁻¹
  have hden_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 < q.2} →
      ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).normSq ≠ 0 := fun q hq => by
    have hq_pos : 0 < q.2 := Set.mem_ofPred_eq.mp hq
    have hD_lt : (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).abs <
      1 :=
      (hmain.2 q.2 hq_pos ⟨q.1, q.2⟩ ⟨q.1, q.2⟩ le_rfl le_rfl).trans_lt
        (by rw [inv_lt_one_iff₀]; right;
              nlinarith [sq_pos_of_pos hq_pos, mul_pos (sq_pos_of_pos hβ) hφ])
    have h1D_ne : 1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) ≠
      0 := fun h0 => by
      have heq : bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) = 1 := by
        linear_combination -h0
      rw [heq, show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at hD_lt; linarith
    have hτ_ne : bulkTau p W φ β ⟨q.1, q.2⟩ ≠ 0 := fun h0 => by
      have hpos := (bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨q.1, q.2⟩) hq_pos).1
      rw [h0, Cx.zero_im] at hpos; linarith
    exact (Cx.normSq_pos (mul_ne_zero h1D_ne (pow_ne_zero 2 hτ_ne))).ne'
  have hP_re :
    ContinuousOn (fun q : ℝ × ℝ =>
    ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
      (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).re) {q | 0 < q.2} := by
    have heq :
      (fun q : ℝ × ℝ =>
      ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).re) =
        fun q => (1 -
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) *
          ((bulkTau p W φ β ⟨q.1, q.2⟩).re ^ 2 - (bulkTau p W φ β ⟨q.1, q.2⟩).im ^ 2) -
          (-(bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) *
          (2 * ((bulkTau p W φ β ⟨q.1, q.2⟩).re * (bulkTau p W φ β ⟨q.1, q.2⟩).im)) := by
      ext q; rw [sq];
        simp only [Cx.mul_re, Cx.mul_im, Cx.sub_re, Cx.sub_im, Cx.one_re, Cx.one_im, zero_sub]; ring
    rw [heq]
    exact ((continuousOn_const.sub hD_cont.1).mul ((hτ_cont.1.pow 2).sub (hτ_cont.2.pow 2))).sub
      (hD_cont.2.neg.mul (continuousOn_const.mul (hτ_cont.1.mul hτ_cont.2)))
  have hP_im :
    ContinuousOn (fun q : ℝ × ℝ =>
    ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
      (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).im) {q | 0 < q.2} := by
    have heq :
      (fun q : ℝ × ℝ =>
      ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).im) =
        fun q => (1 -
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) *
          (2 * ((bulkTau p W φ β ⟨q.1, q.2⟩).re * (bulkTau p W φ β ⟨q.1, q.2⟩).im)) +
          (-(bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) *
          ((bulkTau p W φ β ⟨q.1, q.2⟩).re ^ 2 - (bulkTau p W φ β ⟨q.1, q.2⟩).im ^ 2) := by
      ext q; rw [sq];
        simp only [Cx.mul_re, Cx.mul_im, Cx.sub_re, Cx.sub_im, Cx.one_re, Cx.one_im, zero_sub]; ring
    rw [heq]
    exact ((continuousOn_const.sub hD_cont.1).mul
      (continuousOn_const.mul (hτ_cont.1.mul hτ_cont.2))).add
      (hD_cont.2.neg.mul ((hτ_cont.1.pow 2).sub (hτ_cont.2.pow 2)))
  have hP_ns := (hP_re.pow 2).add (hP_im.pow 2)
  have hS'_eq : ∀ q : ℝ × ℝ, bulkS' p W φ β ⟨q.1, q.2⟩ =
      ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2)⁻¹ := fun q => by
    unfold bulkS'; rw [div_eq_mul_inv, mul_inv]
  refine ⟨hS_re, hS_im, ?_, ?_⟩
  · have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).re) = fun q =>
        ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
          (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).re /
        ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
          (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).normSq := by
      ext q; rw [hS'_eq q, Cx.inv_re]
    rw [heq]; exact hP_re.div hP_ns hden_ne
  · have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).im) = fun q =>
        -(((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
          (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).im) /
        ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
          (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).normSq := by
      ext q; rw [hS'_eq q, Cx.inv_im]
    rw [heq]; exact hP_im.neg.div hP_ns hden_ne

/-- Uniform tail bounds on `bulkS` on `ℂ⁺`: `|S(z)| ≤ (1 + √φ)/|z|`, and for `|z| ≥ R₁`:
`|1 + z S(z)| ≤ C₁ / |z|` and `Im S(x + iη) ≤ 2 (1 + √φ)^2 η / |z|^2`. -/
lemma bulkS_tail_bounds {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    (∀ z : Cx, 0 < z.im → (bulkS p W φ β z).abs ≤ (1 + Real.sqrt φ) / z.abs) ∧
    (∀ z : Cx, 0 < z.im → R₁ ≤ z.abs →
      (1 + z * bulkS p W φ β z).abs ≤ (2 * (1 + Real.sqrt φ) / β) / z.abs ∧
      (bulkS p W φ β z).im ≤ 2 * (1 + Real.sqrt φ) ^ 2 * z.im / z.normSq) := by
  intro R₁
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  have hglobal : ∀ z : Cx, 0 < z.im → (bulkS p W φ β z).abs ≤ (1 + Real.sqrt φ) / z.abs := by
    intro z hz
    have hτ := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
    have hS := bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
    set s := bulkS p W φ β z
    set τ := bulkTau p W φ β z
    have him := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ hτ.1
    rw [← hτ.2] at him
    have hE2_le1 : φ *
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) ≤ 1 := by
      have h1 : τ.im *
        (φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq)) ≤
        τ.im * 1 := by
        linarith
      exact le_of_mul_le_mul_left h1 hτ.1
    let G : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
      (s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))
    have hG_eq : ∀ b g, G b g = Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal a * τ) :=
      fun b g =>
      cx_bulk_ratio_eq ha hτ.1
    have hG_abs : ∀ b g, (G b g).abs = W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ).abs :=
      fun b g => by
      rw [hG_eq b g, Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
    have hG_pg : ∀ b, PolyGrowth (C + k) (fun g => (G b g).re) ∧
      PolyGrowth (C + k) (fun g => (G b g).im) ∧
        PolyGrowth (C + k) (fun g => (G b g).abs) := fun b => by
      have hden_ne : ∀ g, (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq ≠ 0 := fun g =>
        (Cx.normSq_pos (cx_sub_ofReal_mul_ne_zero ha hτ.1)).ne'
      have hden_cont : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
        have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
            fun g => (W b g - a * τ.re) ^ 2 + (a * τ.im) ^ 2 := by ext g; unfold Cx.normSq; simp
        rw [heq]; exact (((hW_cont b).sub continuous_const).pow 2).add continuous_const
      have hτ_im : 0 < τ.im := hτ.1
      have hbd : ∀ g, (G b g).abs ≤ (a * τ.im)⁻¹ := fun g => by
        rw [hG_abs b g, ← one_div]
        exact div_le_div₀ zero_le_one (hW1 b g) (by positivity) (cx_sub_ofReal_mul_abs_ge ha hτ_im)
      have hcre : Continuous (fun g => (G b g).re) := by
        have heq : (fun g => (G b g).re) = fun g =>
          W b g * (W b g - a * τ.re) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
          ext g; rw [hG_eq b g, Cx.div_re]; simp
        rw [heq]; exact ((hW_cont b).mul ((hW_cont b).sub continuous_const)).div hden_cont hden_ne
      have hcim : Continuous (fun g => (G b g).im) := by
        have heq : (fun g => (G b g).im) = fun g =>
          W b g * (a * τ.im) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
          ext g; rw [hG_eq b g, Cx.div_im]; simp
        rw [heq]; exact ((hW_cont b).mul continuous_const).div hden_cont hden_ne
      have hcabs : Continuous (fun g => (G b g).abs) := by
        unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcre.pow 2).add (hcim.pow 2))
      exact ⟨polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcre (by
        positivity) fun g => (Cx.abs_re_le _).trans (hbd g),
        polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcim (by
          positivity) fun g => (Cx.abs_im_le _).trans (hbd g),
        polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcabs (by
          positivity) fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hbd g⟩
    have h1zs : (1 + z * s).abs ≤ Real.sqrt φ := by
      have heq := congrArg Cx.abs hS.2
      rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ] at heq
      rw [heq]
      have h1 :=
        abs_cmixExpect_le hp (fun b => (hG_pg b).1) (fun b => (hG_pg b).2.1) (fun b =>
        (hG_pg b).2.2)
      have hcs := mixExpect_cs hp (fun b => (hG_pg b).2.2) (fun _ => polyGrowth_const (1 : ℝ))
      simp only [mul_one, one_pow] at hcs
      rw [mixExpect_const (C := C) hp_sum 1, mul_one] at hcs
      have hG2_eq : mixExpect p (fun b g => (G b g).abs ^ 2) =
          mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) :=
        mixExpect_congr fun b g => by rw [hG_abs b g, div_pow, Cx.abs_sq]
      rw [hG2_eq] at hcs
      have h1' : (cmixExpect p G).abs ^ 2 ≤
        mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) :=
        (pow_le_pow_left₀ (Cx.abs_nonneg _) h1 2).trans hcs
      exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; nlinarith [hE2_le1])
    have hzs : (z * s).abs ≤ 1 + Real.sqrt φ := by
      have htri := Cx.abs_add_le (1 + z * s) (-1)
      have hrew : (1 + z * s) + (-1) = z * s := by ring
      rw [hrew, Cx.abs_neg, show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at htri
      linarith
    rw [Cx.abs_mul] at hzs
    have hz_pos : 0 < z.abs := Cx.abs_pos fun h0 => by rw [h0, Cx.zero_im] at hz; linarith
    rw [le_div_iff₀ hz_pos, mul_comm]; exact hzs
  refine ⟨hglobal, fun z hz hzR => ?_⟩
  set s := bulkS p W φ β z
  set τ := bulkTau p W φ β z
  have hτ := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  have hS := bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  have hs_le : s.abs ≤ (1 + Real.sqrt φ) / z.abs := hglobal z hz
  have hz_pos : 0 < z.abs := lt_of_lt_of_le (by dsimp only [R₁]; positivity) hzR
  have hR1_big : 2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / a ≤ z.abs :=
    (le_trans (by linarith) (le_max_right 2 _)).trans hzR
  have hs_half : s.abs ≤ a / 2 := by
    have h1 : 2 * (1 + Real.sqrt φ) / a ≤ z.abs := by
      have hnum : 2 * (1 + Real.sqrt φ) ≤ 2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) := by
        nlinarith [Real.sqrt_nonneg φ, Real.sqrt_nonneg (2 * φ)]
      exact (div_le_div_of_nonneg_right hnum ha.le).trans hR1_big
    have h2 : 2 * (1 + Real.sqrt φ) ≤ z.abs * a := (div_le_iff₀ ha).mp h1
    have h3 : (1 + Real.sqrt φ) / z.abs ≤ a / 2 := by rw [div_le_div_iff₀ hz_pos two_pos]; linarith
    exact hs_le.trans h3
  have hasw_ge : ∀ b g, a / 2 ≤ (Cx.ofReal a + s * Cx.ofReal (W b g)).abs := fun b g => by
    have htri := Cx.abs_sub_abs_le (Cx.ofReal a) (-(s * Cx.ofReal (W b g)))
    rw [sub_neg_eq_add, Cx.abs_neg, Cx.abs_ofReal, abs_of_pos ha, Cx.abs_mul, Cx.abs_ofReal,
      abs_of_nonneg (hW0 b g)] at htri
    have hsw : s.abs * W b g ≤ a / 2 := by
      calc s.abs * W b g ≤ (a / 2) * 1 := mul_le_mul hs_half (hW1 b g) (hW0 b g) (by positivity)
        _ = a / 2 := mul_one _
    linarith
  let G : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
    (s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))
  have hG_bd : ∀ b g, (G b g).abs ≤ 2 * s.abs / a := fun b g => by
    dsimp only [G]
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
    have hnum : s.abs * W b g ≤ s.abs := by
      calc s.abs * W b g ≤ s.abs * 1 := mul_le_mul_of_nonneg_left (hW1 b g) (Cx.abs_nonneg _)
        _ = s.abs := mul_one _
    calc s.abs * W b g / (Cx.ofReal a + s * Cx.ofReal (W b g)).abs
        ≤ s.abs / (a / 2) := div_le_div₀ (Cx.abs_nonneg _) hnum (by positivity) (hasw_ge b g)
      _ = 2 * s.abs / a := by field_simp [ha.ne']
  have hG_abs_tau : ∀ b g, (G b g).abs = W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ).abs :=
    fun b g => by
    have hrew : G b g = Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal a * τ) :=
      cx_bulk_ratio_eq ha hτ.1
    rw [hrew, Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
  have hG_pg : ∀ b, PolyGrowth (C + k) (fun g => (G b g).re) ∧
    PolyGrowth (C + k) (fun g => (G b g).im) ∧
      PolyGrowth (C + k) (fun g => (G b g).abs) := fun b => by
    have hden_cont : Continuous (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) := by
      have heq : (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) =
          fun g => (a + s.re * W b g) ^ 2 + (s.im * W b g) ^ 2 := by ext g; unfold Cx.normSq; simp
      rw [heq]; exact ((continuous_const.add (continuous_const.mul (hW_cont b))).pow 2).add
        ((continuous_const.mul (hW_cont b)).pow 2)
    have hden_ne : ∀ g, (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq ≠ 0 := fun g =>
      (Cx.normSq_pos (Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (by
        positivity) (hasw_ge b g))))).ne'
    have hcre : Continuous (fun g => (G b g).re) := by
      have heq : (fun g => (G b g).re) = fun g =>
        ((s.re * W b g) * (a + s.re * W b g) + (s.im * W b g) * (s.im * W b g)) /
          (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq := by
            ext g; dsimp only [G]; rw [Cx.div_re]; simp
      rw [heq];
        exact (((continuous_const.mul (hW_cont b)).mul
        (continuous_const.add (continuous_const.mul (hW_cont b)))).add
        ((continuous_const.mul (hW_cont b)).mul (continuous_const.mul (hW_cont b)))).div hden_cont
          hden_ne
    have hcim : Continuous (fun g => (G b g).im) := by
      have heq : (fun g => (G b g).im) = fun g =>
        ((s.im * W b g) * (a + s.re * W b g) - (s.re * W b g) * (s.im * W b g)) /
          (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq := by
            ext g; dsimp only [G]; rw [Cx.div_im]; simp
      rw [heq];
        exact (((continuous_const.mul (hW_cont b)).mul
        (continuous_const.add (continuous_const.mul (hW_cont b)))).sub
        ((continuous_const.mul (hW_cont b)).mul (continuous_const.mul (hW_cont b)))).div hden_cont
          hden_ne
    have hcabs : Continuous (fun g => (G b g).abs) := by
      unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcre.pow 2).add (hcim.pow 2))
    have hMnn : 0 ≤ 2 * s.abs / a := div_nonneg (mul_nonneg two_pos.le (Cx.abs_nonneg _)) ha.le
    exact ⟨polyGrowth_of_bounded (M := 2 * s.abs / a) hcre hMnn fun g =>
      (Cx.abs_re_le _).trans (hG_bd b g),
      polyGrowth_of_bounded (M := 2 * s.abs / a) hcim hMnn fun g =>
        (Cx.abs_im_le _).trans (hG_bd b g),
      polyGrowth_of_bounded (M := 2 * s.abs / a) hcabs hMnn fun g =>
        by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hG_bd b g⟩
  constructor
  · have heq := congrArg Cx.abs hS.2
    rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ] at heq
    rw [heq]
    have h1 :=
      (abs_cmixExpect_le hp (fun b => (hG_pg b).1) (fun b => (hG_pg b).2.1) (fun b =>
      (hG_pg b).2.2)).trans
      (mixExpect_mono hp (fun b => (hG_pg b).2.2) (fun _ => polyGrowth_const _) hG_bd)
    rw [mixExpect_const (C := C) hp_sum] at h1
    calc φ * (cmixExpect p G).abs ≤ φ * (2 * s.abs / a) := mul_le_mul_of_nonneg_left h1 hφ.le
      _ ≤ φ * (2 * ((1 + Real.sqrt φ) / z.abs) / a) := by gcongr
      _ = (2 * (1 + Real.sqrt φ) / β) / z.abs := by
        dsimp only [a]; field_simp [hβ.ne', hφ.ne', hz_pos.ne']
  · have hE2_half : φ *
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) ≤ 1 / 2 :=
      by
      have hrew :
        mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
          mixExpect p (fun b g => (G b g).abs ^ 2) :=
        mixExpect_congr fun b g => by rw [hG_abs_tau b g, div_pow, Cx.abs_sq]
      rw [hrew]
      have hmono :=
        mixExpect_mono hp (fun b => by simpa [sq] using polyGrowth_mul (hG_pg b).2.2 (hG_pg b).2.2)
        (fun _ => polyGrowth_const ((2 * s.abs / a) ^ 2)) fun b g =>
          pow_le_pow_left₀ (Cx.abs_nonneg _) (hG_bd b g) 2
      rw [mixExpect_const (C := C) hp_sum] at hmono
      have h2sa : 2 * s.abs / a ≤ (Real.sqrt (2 * φ))⁻¹ := by
        have h1 : 2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ) / a ≤ z.abs := by
          have hnum : 2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ) ≤
            2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) := by
            nlinarith [Real.sqrt_nonneg φ, Real.sqrt_nonneg (2 * φ)]
          exact (div_le_div_of_nonneg_right hnum ha.le).trans hR1_big
        have h2 : 2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ) ≤ z.abs * a := (div_le_iff₀ ha).mp h1
        have h3 : 2 * ((1 + Real.sqrt φ) / z.abs) / a ≤ (Real.sqrt (2 * φ))⁻¹ := by
          rw [← one_div, div_le_div_iff₀ ha (Real.sqrt_pos.mpr (by positivity))]
          have : 2 * ((1 + Real.sqrt φ) / z.abs) * Real.sqrt (2 * φ) =
              (2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ)) / z.abs := by ring
          rw [this, one_mul, div_le_iff₀ hz_pos]; linarith
        exact (div_le_div_of_nonneg_right (by linarith) ha.le).trans h3
      have hsq_bd : (2 * s.abs / a) ^ 2 ≤ (2 * φ)⁻¹ := by
        have h1 :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg two_pos.le (Cx.abs_nonneg _)) ha.le) h2sa 2
        rwa [inv_pow, Real.sq_sqrt (by positivity)] at h1
      calc φ * mixExpect p (fun b g => (G b g).abs ^ 2) ≤ φ * (2 * s.abs / a) ^ 2 :=
        mul_le_mul_of_nonneg_left hmono hφ.le
        _ ≤ φ * (2 * φ)⁻¹ := mul_le_mul_of_nonneg_left hsq_bd hφ.le
        _ = 1 / 2 := by field_simp [hφ.ne']
    have him := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ hτ.1
    rw [← hτ.2] at him
    have hτ_le : τ.im ≤ 2 * z.im := by
      have h1 := mul_le_mul_of_nonneg_left hE2_half hτ.1.le
      linarith
    have hs_im_eq : s.im = τ.im * s.normSq := by
      have hns : (-τ⁻¹).normSq = τ.normSq⁻¹ := by
        rw [← Cx.abs_sq, Cx.abs_neg, Cx.abs_inv, inv_pow, Cx.abs_sq]
      change (-(τ⁻¹)).im = τ.im * (-(τ⁻¹)).normSq
      rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg, hns, div_eq_mul_inv]
    have hs_ns : s.normSq ≤ (1 + Real.sqrt φ) ^ 2 / z.normSq := by
      rw [← Cx.abs_sq, ← Cx.abs_sq z, ← div_pow]
      exact pow_le_pow_left₀ (Cx.abs_nonneg _) hs_le 2
    rw [hs_im_eq]
    calc τ.im * s.normSq ≤ (2 * z.im) * ((1 + Real.sqrt φ) ^ 2 / z.normSq) :=
          mul_le_mul hτ_le hs_ns (Cx.normSq_nonneg _) (by positivity)
      _ = 2 * (1 + Real.sqrt φ) ^ 2 * z.im / z.normSq := by ring

/-! ### 7.3 Cauchy Representation, Helly Selection, and Existence/Uniqueness of the Effective Bulk
Law -/

/-- For every Borel probability law `F` and `z ∈ ℂ⁺`, `Im S_F(z) > 0`. -/
lemma ProbLaw.stieltjes_im_pos (F : ProbLaw) {z : Cx} (hz : 0 < z.im) :
    0 < (F.stieltjes z).im := by
  rcases z with ⟨x, η⟩
  change 0 < impInt (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im)
  have hη : 0 < η := hz
  have hker_eq : ∀ t : ℝ, ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im =
      2 * η * (t - x) / ((t - x) ^ 2 + η ^ 2) ^ 2 := fun t => (inv_sq_sub_re_im t x η).2
  let f : ℝ → ℝ := fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im
  have hker_c : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
    have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
        fun t => 2 * η * (t - x) / ((t - x) ^ 2 + η ^ 2) ^ 2 := funext hker_eq
    rw [heq]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
      fun t => ne_of_gt (by positivity)
  have htail_f : ∃ M ≥ 0, ∀ t : ℝ, 1 ≤ |t| → |f t| ≤ M / t ^ 2 := by
    set R₀ : ℝ := max 1 (2 * |x| + 1)
    refine ⟨max 4 (R₀ ^ 2 / η ^ 2), by positivity, fun t ht => ?_⟩
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
    have hker_bd : |((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im| ≤ ((t - x) ^ 2 + η ^ 2)⁻¹ := by
      have h1 := Cx.abs_im_le (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹)
      have h2 : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
        rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
      rwa [h2] at h1
    have hf1 : F.cdf t * |((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im| ≤ ((t - x) ^ 2 + η ^ 2)⁻¹ :=
      (mul_le_mul (F.cdf_le_one t) hker_bd (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    by_cases hbig : R₀ ≤ |t|
    · have htx : |t| / 2 ≤ |t - x| := by
        have h1 : 2 * |x| + 1 ≤ |t| := (le_max_right 1 _).trans hbig
        have h2 := abs_sub_abs_le_abs_sub t x
        linarith
      have hsq : t ^ 2 / 4 ≤ (t - x) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) htx 2
        rw [div_pow, sq_abs, sq_abs] at h1; linarith
      have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
      have hinv : ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ 4 / t ^ 2 := by
        calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by
          linarith [sq_nonneg η])
          _ = 4 / t ^ 2 := by field_simp [ht2.ne']
      exact hf1.trans (hinv.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht2.le))
    · push Not at hbig
      have ht2_le : t ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hbig.le 2
      have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
      have hinv : ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (R₀ ^ 2 / η ^ 2) / t ^ 2 := by
        calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (η ^ 2)⁻¹ := inv_anti₀ (by positivity) (by
          linarith [sq_nonneg (t - x)])
          _ = (η ^ 2)⁻¹ * (t ^ 2 / t ^ 2) := by rw [div_self ht2.ne', mul_one]
          _ ≤ (η ^ 2)⁻¹ * (R₀ ^ 2 / t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht2_le ht2.le) (by positivity)
          _ = (R₀ ^ 2 / η ^ 2) / t ^ 2 := by ring
      exact hf1.trans (hinv.trans (div_le_div_of_nonneg_right (le_max_right _ _) ht2.le))
  obtain ⟨Mf, hMf, hMf_bd⟩ := htail_f
  have hshift := impInt_add_const_of_tail (f := f) x hMf
    (fun a b hab => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hker_c.continuousOn)
    (fun a c b hac hcb =>
      rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _) hker_c.continuousOn)
    hMf_bd
  -- Pick U ≥ 1 with F(x + U) ≥ 3/4 and F(x - U) ≤ 1/4
  have htop := (Metric.tendsto_nhds.mp F.tendsto_top) (1 / 4 : ℝ) (by norm_num)
  have hbot := (Metric.tendsto_nhds.mp F.tendsto_bot) (1 / 4 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at htop; rw [Filter.eventually_atBot] at hbot
  obtain ⟨A₁, hA₁⟩ := htop; obtain ⟨A₂, hA₂⟩ := hbot
  set U : ℝ := max 1 (max (A₁ - x) (x - A₂))
  have hU1 : 1 ≤ U := le_max_left _ _
  have hFU_hi : (3 / 4 : ℝ) ≤ F.cdf (x + U) := by
    have h1 := hA₁ (x + U) (by linarith [(le_max_left (A₁ - x) (x - A₂)).trans (le_max_right 1 _)])
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hFU_lo : F.cdf (x - U) ≤ (1 / 4 : ℝ) := by
    have h1 := hA₂ (x - U) (by linarith [(le_max_right (A₁ - x) (x - A₂)).trans (le_max_right 1 _)])
    rw [Real.dist_eq, sub_zero] at h1; linarith [(abs_lt.mp h1).2]
  set c₀ : ℝ := η * U / ((U + 1) ^ 2 + η ^ 2) ^ 2
  have hc₀ : 0 < c₀ := by positivity
  -- Show for all R ≥ U + 1, c₀ ≤ rInt (-R) R (fun u => f (u + x))
  have hR_low : ∀ R : ℝ, U + 1 ≤ R → c₀ ≤ rInt (-R) R (fun u => f (u + x)) := by
    intro R hR
    let k : ℝ → ℝ := fun u => 2 * η * u / (u ^ 2 + η ^ 2) ^ 2
    have hkc : Continuous k :=
      (continuous_const.mul continuous_id).div (((continuous_pow 2).add continuous_const).pow 2)
        fun u => ne_of_gt (by positivity)
    have hfx_eq : ∀ u : ℝ, f (u + x) = F.cdf (x + u) * k u := fun u => by
      dsimp only [f, k]; rw [hker_eq (u + x)]
      have h1 : u + x = x + u := add_comm u x
      have h2 : x + u - x = u := by ring
      rw [h1, h2]
    have hFp_m : Monotone (fun u => F.cdf (x + u)) := fun u v huv => F.mono (by linarith)
    have hFm_m : Monotone (fun u => -(F.cdf (x - u))) :=
      fun u v huv => neg_le_neg (F.mono (by linarith))
    have hsplit_0 : rInt (-R) 0 (fun u => F.cdf (x + u) * k u) +
      rInt 0 R (fun u => F.cdf (x + u) * k u) =
        rInt (-R) R (fun u => F.cdf (x + u) * k u) :=
      rInt_add_adjacent_of_mono_mul_continuousOn (by linarith) (by
        linarith) (hFp_m.monotoneOn _) hkc.continuousOn
    have hneg_part : HasRInt (fun u => (-F.cdf (x - u)) * k u) 0 R
        (rInt (-R) 0 (fun u => F.cdf (x + u) * k u)) := by
      have h_int := rIntegrable_mono_mul_continuousOn (by
        linarith : -R ≤ 0) (hFp_m.monotoneOn _) hkc.continuousOn
      have h1 := hasRInt_neg_arg (a := 0) (b := R) (by simpa using hasRInt_rInt h_int)
      refine hasRInt_congr (by linarith) (fun u _ => ?_) h1
      dsimp only [k]
      have hsub : x + -u = x - u := by ring
      rw [hsub, neg_sq]; ring
    have hcomb : HasRInt (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) 0 R
        (rInt (-R) R (fun u => f (u + x))) := by
      have hadd :=
        hasRInt_add (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith : (0 : ℝ) ≤ R)
        (hFp_m.monotoneOn _) hkc.continuousOn)) hneg_part
      have hcongr_R : rInt (-R) R (fun u => F.cdf (x + u) * k u) =
        rInt (-R) R (fun u => f (u + x)) :=
        (rInt_eq_of_hasRInt (hasRInt_congr (by linarith) (fun u _ => (hfx_eq u).symm)
          (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by
            linarith : -R ≤ R) (hFp_m.monotoneOn _) hkc.continuousOn)))).symm
      rw [add_comm, hsplit_0, hcongr_R] at hadd
      exact hasRInt_congr (by linarith) (fun u _ => by ring) hadd
    -- Split [0, R] at U and U + 1
    have hint_diff : ∀ a b : ℝ, a ≤ b →
      RIntegrable (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) a b := fun a b hab => by
      have h1 :=
        hasRInt_rInt (rIntegrable_mono_mul_continuousOn hab (hFp_m.monotoneOn _) hkc.continuousOn)
      have h2 :=
        hasRInt_rInt (rIntegrable_mono_mul_continuousOn hab (hFm_m.monotoneOn _) hkc.continuousOn)
      exact ⟨_, hasRInt_congr hab (fun u _ => by ring) (hasRInt_add h1 h2)⟩
    have hadd_diff : ∀ a c b : ℝ, a ≤ c → c ≤ b →
        rInt a c (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) +
        rInt c b (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) =
        rInt a b (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) := fun a c b hac hcb => by
      have hsp : ∀ p q : ℝ, p ≤ q →
          rInt p q (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) =
          rInt p q (fun u => F.cdf (x + u) * k u) + rInt p q (fun u => (-F.cdf (x - u)) * k u) :=
            fun p q hpq => by
        have h1 :=
          hasRInt_rInt (rIntegrable_mono_mul_continuousOn hpq (hFp_m.monotoneOn _) hkc.continuousOn)
        have h2 :=
          hasRInt_rInt (rIntegrable_mono_mul_continuousOn hpq (hFm_m.monotoneOn _) hkc.continuousOn)
        exact rInt_eq_of_hasRInt (hasRInt_congr hpq (fun u _ => by ring) (hasRInt_add h1 h2))
      rw [hsp a c hac, hsp c b hcb, hsp a b (hac.trans hcb)]
      have s1 :=
        rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (hFp_m.monotoneOn _) hkc.continuousOn
      have s2 :=
        rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (hFm_m.monotoneOn _) hkc.continuousOn
      linarith
    have hnn_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        0 ≤ rInt a b (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) := fun a b ha hab => by
      simpa using hasRInt_mono hab (hasRInt_const 0 a b) (hasRInt_rInt (hint_diff a b hab)) fun u
        hu =>
        mul_nonneg (sub_nonneg.mpr (F.mono (by linarith [hu.1])))
          (div_nonneg (by nlinarith [hu.1, hη]) (by positivity))
    have hmid_ge : c₀ ≤ rInt U (U + 1) (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) := by
      have hconst := hasRInt_const c₀ U (U + 1)
      have hlen : c₀ * (U + 1 - U) = c₀ := by ring
      rw [hlen] at hconst
      refine hasRInt_mono (by
        linarith) hconst (hasRInt_rInt (hint_diff U (U + 1) (by linarith))) fun u hu => ?_
      have hFdiff : (1 / 2 : ℝ) ≤ F.cdf (x + u) - F.cdf (x - u) := by
        have h1 : F.cdf (x + U) ≤ F.cdf (x + u) := F.mono (by linarith [hu.1])
        have h2 : F.cdf (x - u) ≤ F.cdf (x - U) := F.mono (by linarith [hu.1])
        linarith
      have hk_ge : 2 * c₀ ≤ k u := by
        dsimp only [c₀, k]
        have hUpos : 0 < U := by linarith
        have hupos : 0 < u := by linarith [hu.1]
        have hnum : 2 * (η * U) ≤ 2 * η * u := by nlinarith [hu.1]
        have hden : (u ^ 2 + η ^ 2) ^ 2 ≤ ((U + 1) ^ 2 + η ^ 2) ^ 2 := by
          have h1 : u ^ 2 ≤ (U + 1) ^ 2 := by nlinarith [hu.1, hu.2]
          nlinarith [sq_nonneg u, sq_nonneg (U + 1), sq_nonneg η]
        have h1 : 2 * (η * U) / ((U + 1) ^ 2 + η ^ 2) ^ 2 ≤ 2 * η * u / (u ^ 2 + η ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        linarith [show 2 * (η * U / ((U + 1) ^ 2 + η ^ 2) ^ 2) =
          2 * (η * U) / ((U + 1) ^ 2 + η ^ 2) ^ 2 by ring]
      calc c₀ = (1 / 2 : ℝ) * (2 * c₀) := by ring
        _ ≤ (F.cdf (x + u) - F.cdf (x - u)) * k u := mul_le_mul hFdiff hk_ge (by positivity) (by
          linarith)
    have hsp1 := hadd_diff 0 U (U + 1) (by linarith) (by linarith)
    have hsp2 := hadd_diff 0 (U + 1) R (by linarith) hR
    have heq := rInt_eq_of_hasRInt hcomb
    linarith [hnn_int 0 U le_rfl (by linarith), hnn_int (U + 1) R (by linarith) hR]
  have hle :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hshift.2 ((eventually_ge_atTop (U + 1)).mono hR_low)
  exact hc₀.trans_le hle

/-! #### Basic `HasCxDerivAt` combinators and asymptotic Cauchy-rectangle helpers -/

lemma hasCxDerivAt_add {f g : Cx → Cx} {df dg z : Cx}
    (hf : HasCxDerivAt f df z) (hg : HasCxDerivAt g dg z) :
    HasCxDerivAt (fun w => f w + g w) (df + dg) z := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := hg (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => ?_⟩
  have heq : (f w + g w) - (f z + g z) - (df + dg) * (w - z) =
      (f w - f z - df * (w - z)) + (g w - g z - dg * (w - z)) := by ring
  rw [heq]
  have hb1 := h1 w (hw.trans_le (min_le_left _ _))
  have hb2 := h2 w (hw.trans_le (min_le_right _ _))
  linarith [Cx.abs_add_le (f w - f z - df * (w - z)) (g w - g z - dg * (w - z))]

lemma hasCxDerivAt_const_mul (c : Cx) {f : Cx → Cx} {df z : Cx}
    (hf : HasCxDerivAt f df z) :
    HasCxDerivAt (fun w => c * f w) (c * df) z := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hf (ε / (c.abs + 1)) (by positivity [Cx.abs_nonneg c])
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have heq : c * f w - c * f z - c * df * (w - z) = c * (f w - f z - df * (w - z)) := by ring
  rw [heq, Cx.abs_mul]
  have hb := h1 w hw
  have hle : c.abs * (ε / (c.abs + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity [Cx.abs_nonneg c])]
    nlinarith [Cx.abs_nonneg c]
  calc c.abs * (f w - f z - df * (w - z)).abs
      ≤ c.abs * (ε / (c.abs + 1) * (w - z).abs) := mul_le_mul_of_nonneg_left hb (Cx.abs_nonneg c)
    _ = (c.abs * (ε / (c.abs + 1))) * (w - z).abs := by ring
    _ ≤ ε * (w - z).abs := mul_le_mul_of_nonneg_right hle (Cx.abs_nonneg _)

lemma hasCxDerivAt_sub {f g : Cx → Cx} {df dg z : Cx}
    (hf : HasCxDerivAt f df z) (hg : HasCxDerivAt g dg z) :
    HasCxDerivAt (fun w => f w - g w) (df - dg) z := by
  have h1 := hasCxDerivAt_add hf (hasCxDerivAt_const_mul (-1) hg)
  convert h1 using 1 <;> [ext w; skip] <;> ring

lemma hasCxDerivAt_const (c z : Cx) : HasCxDerivAt (fun _ => c) 0 z := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun w _ => ?_⟩
  have h0 : c - c - 0 * (w - z) = 0 := by ring
  rw [h0, show (0 : Cx).abs = 0 by simp [Cx.abs, Cx.normSq]]
  exact mul_nonneg hε.le (Cx.abs_nonneg _)

lemma hasCxDerivAt_shift {f : Cx → Cx} {df z c : Cx}
    (hf : HasCxDerivAt f df (z + c)) :
    HasCxDerivAt (fun w => f (w + c)) df z := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hf ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have heq : (w + c) - (z + c) = w - z := by ring
  have h2 := h1 (w + c) (by rwa [heq])
  rwa [heq] at h2

lemma hasCxDerivAt_inv_sub {a z : Cx} (hne : z - a ≠ 0) :
    HasCxDerivAt (fun w => (w - a)⁻¹) (-((z - a) ^ 2)⁻¹) z := by
  intro ε hε
  set d₀ : ℝ := (z - a).abs
  have hd₀ : 0 < d₀ := Cx.abs_pos hne
  refine ⟨min (d₀ / 2) (ε * d₀ ^ 3 / 2), lt_min (by positivity) (by positivity), fun w hw => ?_⟩
  have hge : d₀ / 2 ≤ (w - a).abs := by
    have h1 := Cx.abs_sub_abs_le (z - a) (w - a)
    have hrew : (z - a) - (w - a) = -(w - z) := by ring
    rw [hrew, Cx.abs_neg] at h1
    linarith [hw.trans_le (min_le_left _ _)]
  have hwnz : w - a ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
  have hdiff : (w - a)⁻¹ - (z - a)⁻¹ - -((z - a) ^ 2)⁻¹ * (w - z) =
      (w - z) ^ 2 / ((w - a) * (z - a) ^ 2) := by
    field_simp [hne, hwnz]; ring
  rw [hdiff, Cx.abs_div, sq, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
  have hden : d₀ ^ 3 / 2 ≤ (w - a).abs * (d₀ * d₀) := by
    linarith [mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ d₀ * d₀)]
  have hlt2 : (w - z).abs < ε * d₀ ^ 3 / 2 := hw.trans_le (min_le_right _ _)
  have hwnn : 0 ≤ (w - z).abs := Cx.abs_nonneg _
  calc (w - z).abs * (w - z).abs / ((w - a).abs * (d₀ * d₀))
      ≤ (w - z).abs * (w - z).abs / (d₀ ^ 3 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hwnn hwnn) (by positivity) hden
    _ ≤ (ε * d₀ ^ 3 / 2) * (w - z).abs / (d₀ ^ 3 / 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt2.le hwnn) (by positivity)
    _ = ε * (w - z).abs := by field_simp [show d₀ ^ 3 / 2 ≠ 0 by positivity]

lemma hasCxDerivAt_div_sub {f : Cx → Cx} {df a z : Cx}
    (hf : HasCxDerivAt f df z) (hne : z - a ≠ 0) :
    HasCxDerivAt (fun w => f w / (w - a)) ((df * (z - a) - f z) / (z - a) ^ 2) z := by
  intro ε hε
  set d₀ : ℝ := (z - a).abs
  have hd₀ : 0 < d₀ := Cx.abs_pos hne
  obtain ⟨δ₁, hδ₁, h1⟩ := hf (ε * d₀ / 6) (by positivity)
  set C₁ : ℝ := 2 * (df.abs * d₀ + (f z).abs) / d₀ ^ 3 + 2 * (ε * d₀ / 6) / d₀ ^ 2 + 1
  have hC₁ : 0 < C₁ := by positivity [Cx.abs_nonneg df, Cx.abs_nonneg (f z)]
  refine ⟨min δ₁ (min (d₀ / 2) (ε / (3 * C₁))),
    lt_min hδ₁ (lt_min (by positivity) (by positivity)), fun w hw => ?_⟩
  have hge : d₀ / 2 ≤ (w - a).abs := by
    have hsub := Cx.abs_sub_abs_le (z - a) (w - a)
    have hrew : (z - a) - (w - a) = -(w - z) := by ring
    rw [hrew, Cx.abs_neg] at hsub
    linarith [hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hwnz : w - a ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
  have hrem : f w / (w - a) - f z / (z - a) - ((df * (z - a) - f z) / (z - a) ^ 2) * (w - z) =
      (f w - f z - df * (w - z)) / (w - a) +
      (w - z) * (w - z) * (f z - df * (z - a)) / ((w - a) * (z - a) ^ 2) := by
    field_simp [hne, hwnz]; ring
  rw [hrem]
  have htri := Cx.abs_add_le ((f w - f z - df * (w - z)) / (w - a))
    ((w - z) * (w - z) * (f z - df * (z - a)) / ((w - a) * (z - a) ^ 2))
  have ht1 : ((f w - f z - df * (w - z)) / (w - a)).abs ≤ (ε / 3) * (w - z).abs := by
    rw [Cx.abs_div]
    have hb1 := h1 w (hw.trans_le (min_le_left _ _))
    calc (f w - f z - df * (w - z)).abs / (w - a).abs
        ≤ (ε * d₀ / 6 * (w - z).abs) / (d₀ / 2) := div_le_div₀ (by
          positivity [Cx.abs_nonneg (w - z)]) hb1 (by positivity) hge
      _ = (ε / 3) * (w - z).abs := by field_simp [hd₀.ne']; ring
  have ht2 : ((w - z) * (w - z) * (f z - df * (z - a)) / ((w - a) * (z - a) ^ 2)).abs ≤
    (ε / 3) * (w - z).abs := by
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
    have hnum_c : (f z - df * (z - a)).abs ≤ df.abs * d₀ + (f z).abs := by
      have h := Cx.abs_add_le (f z) (-(df * (z - a)))
      rw [← sub_eq_add_neg, Cx.abs_neg, Cx.abs_mul] at h; linarith
    have hden : d₀ ^ 3 / 2 ≤ (w - a).abs * (d₀ * d₀) := by
      linarith [mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ d₀ * d₀)]
    have hlt_w : (w - z).abs < ε / (3 * C₁) :=
      hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hcoef : 2 * (df.abs * d₀ + (f z).abs) / d₀ ^ 3 ≤ C₁ := by
      dsimp only [C₁]; linarith [show 0 ≤ 2 * (ε * d₀ / 6) / d₀ ^ 2 by positivity]
    have hwnn : 0 ≤ (w - z).abs := Cx.abs_nonneg _
    have hnum : (w - z).abs * (w - z).abs * (f z - df * (z - a)).abs ≤
        (w - z).abs * (w - z).abs * (df.abs * d₀ + (f z).abs) :=
      mul_le_mul_of_nonneg_left hnum_c (mul_nonneg hwnn hwnn)
    calc (w - z).abs * (w - z).abs * (f z - df * (z - a)).abs / ((w - a).abs * (d₀ * d₀))
        ≤ (w - z).abs * (w - z).abs * (df.abs * d₀ + (f z).abs) / (d₀ ^ 3 / 2) :=
          div_le_div₀ (by positivity [Cx.abs_nonneg df, Cx.abs_nonneg (f z)]) hnum (by
            positivity) hden
      _ = (2 * (df.abs * d₀ + (f z).abs) / d₀ ^ 3) * (w - z).abs * (w - z).abs := by
        field_simp [hd₀.ne']
      _ ≤ C₁ * (ε / (3 * C₁)) * (w - z).abs :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcoef hlt_w.le hwnn hC₁.le) hwnn
      _ = (ε / 3) * (w - z).abs := by field_simp [hC₁.ne']
  nlinarith [Cx.abs_nonneg (w - z)]


end EffectiveBulkTheory
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
