module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker
Manifolds",
Hexagon 2612.01057v1 (30 November 2026), https://hexagonmath.org/2612.01057v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060
-/

public import Papers.tucker_crlb.Part11

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
12)

Part 12 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section IntrinsicCRLB
open Filter Topology

/-- Exact `cov(A_h, D_h) → 0` orthogonality limit when `Z ⊥ II`. -/
lemma bhattacharyya_covAD_limit {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) (T₀ Z V W II : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hZ_orth_II : frobInner Z II = 0)
    (η : ℝ → Tensor d) (S : ℝ → ℝ → Tensor d)
    (hη_jet : ∀ idx : TensorIdx d, HasParityJet (fun s _ => η s idx) (T₀ idx) (Z idx) 0 0)
    (hS_jet : ∀ idx : TensorIdx d,
      HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx)) :
    Tendsto (fun h : ℝ => cov T₀ σ
      (weightedLik (n :=
        n) T₀ σ (fun a : Bool => bSgn a / (2 * h)) (fun a : Bool => η (bSgn a * h)))
      (weightedLik (n := n) T₀ σ (fun p : Bool × Bool => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2))
        (fun p : Bool × Bool => S (bSgn p.1 * h) (bSgn p.2 * h)))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨⟨Cη, hCη_nn, hdisp_η⟩, _, hη_p00_lim, hη_p10_lim, _, _⟩ :=
    parityJet_disp_and_limits T₀ Z 0 0 (fun s _ => η s) hη_jet
  obtain ⟨⟨CS, hCS_nn, hdisp_S⟩, hS_p00_lim, _, hS_p10_lim, hS_p01_lim, hS_p11_lim⟩ :=
    parityJet_disp_and_limits T₀ V W II S hS_jet
  let C : ℝ := max Cη CS
  have hC_nn : 0 ≤ C := le_trans hCη_nn (le_max_left _ _)
  obtain ⟨h₀, K_err, hh₀_pos, _, hgram_err⟩ := gramKernel_taylor2 hd T₀ hσ n hC_nn
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let wA : ℝ → Bool → ℝ := fun h a => bSgn a / (2 * h)
  let PA : ℝ → Bool → Tensor d := fun h a => η (bSgn a * h)
  let wD : ℝ → (Bool × Bool) → ℝ := fun h p => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2)
  let PD : ℝ → (Bool × Bool) → Tensor d := fun h p => S (bSgn p.1 * h) (bSgn p.2 * h)
  have hwA_sum : ∀ h : ℝ, ∑ a : Bool, wA h a = 0 := fun h => by simp [wA, bSgn]; ring
  have hwD_sum : ∀ h : ℝ, ∑ p : Bool × Bool, wD h p = 0 := fun h => by
    rw [Fintype.sum_prod_type]; simp [wD, bSgn]; ring
  have havgA_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ a : Bool, wA h a * (PA h a idx - T₀ idx) = p10 (fun s _ => η s idx) h / h := fun h idx => by
    simp only [wA, PA, bSgn, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]; ring
  have havgD_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ p : Bool × Bool, wD h p * (PD h p idx - T₀ idx) = p11 (fun s t => S s t idx) h / h ^ 2 :=
        fun h idx => by
    rw [Fintype.sum_prod_type]
    simp only [wD, PD, bSgn, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]; ring
  have havgA_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ =>
        ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 0) := fun idx₁ idx₂ => by
    have h1 := (hη_p00_lim idx₁).mul (hid_lim.mul (hη_p10_lim idx₂))
    have h2 := (hid_lim.mul (hη_p10_lim idx₁)).mul (hη_p00_lim idx₂)
    have hsum := h1.add h2
    simp only [zero_mul, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have heq : ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)) =
        ((p00 (fun s _ => η s idx₁) h - T₀ idx₁) * (p10 (fun s _ => η s idx₂) h) +
         (p10 (fun s _ => η s idx₁) h) * (p00 (fun s _ => η s idx₂) h - T₀ idx₂)) / h := by
      simp only [wA, PA, bSgn, p00, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
        neg_one_mul]; ring
    rw [heq]; field_simp [hh.ne']
  have havgD_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ =>
        ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 (V idx₁ * W idx₂ + W idx₁ * V idx₂)) := fun idx₁ idx₂ => by
    have ht1 :
      Tendsto (fun h =>
      (p00 (fun s t => S s t idx₁) h - T₀ idx₁) * (p11 (fun s t => S s t idx₂) h / h ^ 2))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p00_lim idx₁).mul (hS_p11_lim idx₂)
    have ht2 :
      Tendsto (fun h =>
      (p11 (fun s t => S s t idx₁) h / h ^ 2) * (p00 (fun s t => S s t idx₂) h - T₀ idx₂))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p11_lim idx₁).mul (hS_p00_lim idx₂)
    have ht3 := (hS_p10_lim idx₁).mul (hS_p01_lim idx₂)
    have ht4 := (hS_p01_lim idx₁).mul (hS_p10_lim idx₂)
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simp only [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have heq : ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)) =
        ((p00 (fun s t => S s t idx₁) h - T₀ idx₁) * p11 (fun s t => S s t idx₂) h +
         p11 (fun s t => S s t idx₁) h * (p00 (fun s t => S s t idx₂) h - T₀ idx₂) +
         p10 (fun s t => S s t idx₁) h * p01 (fun s t => S s t idx₂) h +
         p01 (fun s t => S s t idx₁) h * p10 (fun s t => S s t idx₂) h) / h ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [wD, PD, bSgn, p00, p10, p01, p11, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_one_mul]; ring
    rw [heq]; field_simp [hh.ne']
  have hQ_lim : Tendsto (fun h : ℝ => ∑ a : Bool, ∑ p : Bool × Bool,
      wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx)) * (∑ p, wD h p * (PD h p idx - T₀ idx)))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finsetSum Finset.univ fun idx _ => (hη_p10_lim idx).mul (hS_p11_lim idx)
      rw [← frobInner, hZ_orth_II] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ =>
        by rw [havgA_lin h idx, havgD_lin h idx]
    have h2 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx) ^ 2) * (∑ p, wD h p * (PD h p idx - T₀ idx) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hs :=
        tendsto_finsetSum Finset.univ fun idx _ =>
        (havgA_prod_lim idx idx).mul (havgD_prod_lim idx idx)
      simp only [zero_mul, Finset.sum_const_zero] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by simp_rw [sq]
    have h3 : Tendsto (fun h : ℝ => ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ a, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂))) *
        (∑ p, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂))))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finsetSum Finset.univ fun idx₁ _ =>
        tendsto_finsetSum Finset.univ fun idx₂ _ =>
          (havgA_prod_lim idx₁ idx₂).mul (havgD_prod_lim idx₁ idx₂)
      simp only [zero_mul, Finset.sum_const_zero] at hs
      exact hs
    have hcomb := ((h1.const_mul ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ)))).add
      (h2.const_mul ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))))).add
      (h3.const_mul ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)))
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb.congr fun h =>
      (gramPoly0_double_sum_factor T₀ σ n (wA h) (PA h) (wD h) (PD h) (hwD_sum h)).symm
  have hrem : Tendsto (fun h : ℝ => cov T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h))
      (weightedLik (n := n) T₀ σ (wD h) (PD h)) -
      ∑ a : Bool, ∑ p : Bool × Bool,
        wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p)) (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖cov T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) (weightedLik (n :=
          n) T₀ σ (wD h) (PD h)) -
          ∑ a : Bool, ∑ p : Bool × Bool,
            wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p)‖ ≤ K_err * h ^ 3 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hh₀_pos)] with h hh
      have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_left _ _)
      have hh0 : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_right _ _)
      rw [cov_weightedLik_weightedLik hd T₀ hσ (wA h) (PA h) (hwA_sum h) (wD h) (PD h) (hwD_sum h)]
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc |∑ a : Bool, (∑ p : Bool × Bool, wA h a * wD h p * gramKernel T₀ σ n (PA h a) (PD h p) -
              ∑ p : Bool × Bool, wA h a * wD h p * gramPoly0 T₀ σ n (PA h a) (PD h p))|
          ≤ ∑ a : Bool, ∑ p : Bool × Bool, |wA h a| * |wD h p| *
              |gramKernel T₀ σ n (PA h a) (PD h p) - gramPoly0 T₀ σ n (PA h a) (PD h p)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
            rw [← mul_sub, abs_mul, abs_mul]
        _ ≤ ∑ a : Bool, ∑ p : Bool × Bool, (1 / (2 * h)) * (1 / (4 * h ^ 2)) * (K_err * |h| ^ 6) :=
          by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun p _ => ?_
            have hw1 : |wA h a| = 1 / (2 * h) := by
              simp only [wA, abs_div, show |bSgn a| = 1 by cases a <;> simp [bSgn],
                abs_of_pos (mul_pos two_pos hh.1)]
            have hw2 : |wD h p| = 1 / (4 * h ^ 2) := by
              simp only [wD, abs_div, abs_mul, show |bSgn p.1| = 1 by cases p.1 <;> simp [bSgn],
                show |bSgn p.2| = 1 by cases p.2 <;> simp [bSgn], one_mul,
                abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hh.1))]
            rw [hw1, hw2]
            have h1 : ∀ idx, |PA h a idx - T₀ idx| ≤ C * |h| := fun idx =>
              le_trans (hdisp_η h hh1 a true idx)
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h))
            have h2 : ∀ idx, |PD h p idx - T₀ idx| ≤ C * |h| := fun idx =>
              le_trans (hdisp_S h hh1 p.1 p.2 idx)
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg h))
            have hh_pos : 0 < h := hh.1
            exact mul_le_mul_of_nonneg_left (hgram_err (PA h a) (PD h p) h hh0 h1 h2)
              (by positivity)
        _ = K_err * h ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              nsmul_eq_mul, abs_of_pos hh.1]
            field_simp [hh.1.ne']; ring
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 3).const_mul K_err)
  have htot := hQ_lim.add hrem
  rw [add_zero] at htot
  exact htot.congr fun h => add_sub_cancel _ _

/-- Exact `var(D_h)` limit along the corrected 2-parameter surface `S(±h, ±h)`. -/
lemma bhattacharyya_varD_limit {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) (T₀ V W II : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (S : ℝ → ℝ → Tensor d)
    (hS_jet : ∀ idx : TensorIdx d,
      HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx)) :
    Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ
      (fun p : Bool × Bool => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2))
      (fun p : Bool × Bool => S (bSgn p.1 * h) (bSgn p.2 * h)))) (𝓝[>] 0)
      (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
        (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
        ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
          (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2))) := by
  obtain ⟨⟨C, hC_nn, hdisp_S⟩, hS_p00_lim, _, hS_p10_lim, hS_p01_lim, hS_p11_lim⟩ :=
    parityJet_disp_and_limits T₀ V W II S hS_jet
  obtain ⟨h₀, K_err, hh₀_pos, _, hgram_err⟩ := gramKernel_taylor2 hd T₀ hσ n hC_nn
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let wD : ℝ → (Bool × Bool) → ℝ := fun h p => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2)
  let PD : ℝ → (Bool × Bool) → Tensor d := fun h p => S (bSgn p.1 * h) (bSgn p.2 * h)
  have hwD_sum : ∀ h : ℝ, ∑ p : Bool × Bool, wD h p = 0 := fun h => by
    rw [Fintype.sum_prod_type]; simp [wD, bSgn]; ring
  have havgD_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ p : Bool × Bool, wD h p * (PD h p idx - T₀ idx) = p11 (fun s t => S s t idx) h / h ^ 2 :=
        fun h idx => by
    rw [Fintype.sum_prod_type]
    simp only [wD, PD, bSgn, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]; ring
  have havgD_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ =>
        ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 (V idx₁ * W idx₂ + W idx₁ * V idx₂)) := fun idx₁ idx₂ => by
    have ht1 :
      Tendsto (fun h =>
      (p00 (fun s t => S s t idx₁) h - T₀ idx₁) * (p11 (fun s t => S s t idx₂) h / h ^ 2))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p00_lim idx₁).mul (hS_p11_lim idx₂)
    have ht2 :
      Tendsto (fun h =>
      (p11 (fun s t => S s t idx₁) h / h ^ 2) * (p00 (fun s t => S s t idx₂) h - T₀ idx₂))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hS_p11_lim idx₁).mul (hS_p00_lim idx₂)
    have ht3 := (hS_p10_lim idx₁).mul (hS_p01_lim idx₂)
    have ht4 := (hS_p01_lim idx₁).mul (hS_p10_lim idx₂)
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simp only [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have heq : ∑ p : Bool × Bool, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂)) =
        ((p00 (fun s t => S s t idx₁) h - T₀ idx₁) * p11 (fun s t => S s t idx₂) h +
         p11 (fun s t => S s t idx₁) h * (p00 (fun s t => S s t idx₂) h - T₀ idx₂) +
         p10 (fun s t => S s t idx₁) h * p01 (fun s t => S s t idx₂) h +
         p01 (fun s t => S s t idx₁) h * p10 (fun s t => S s t idx₂) h) / h ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [wD, PD, bSgn, p00, p10, p01, p11, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_one_mul]; ring
    rw [heq]; field_simp [hh.ne']
  set denom : ℝ :=
    ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
    (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
    ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
      (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)
  have hQ_lim : Tendsto (fun h : ℝ => ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
      wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂)) (𝓝[>] 0) (𝓝 denom) := by
    have h1 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ p, wD h p * (PD h p idx - T₀ idx)) * (∑ p, wD h p * (PD h p idx - T₀ idx)))
        (𝓝[>] 0) (𝓝 (frobNormSq II)) := by
      have hs := tendsto_finsetSum Finset.univ fun idx _ => (hS_p11_lim idx).mul (hS_p11_lim idx)
      rw [frobNormSq, frobInner]
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by rw [havgD_lin h idx]
    have h2 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ p, wD h p * (PD h p idx - T₀ idx) ^ 2) * (∑ p, wD h p * (PD h p idx - T₀ idx) ^ 2))
        (𝓝[>] 0) (𝓝 (4 * frobNormSq (hadamard V W))) := by
      have hs :=
        tendsto_finsetSum Finset.univ fun idx _ =>
        (havgD_prod_lim idx idx).mul (havgD_prod_lim idx idx)
      have hval : ∑ idx : TensorIdx d,
        (V idx * W idx + W idx * V idx) * (V idx * W idx + W idx * V idx) =
          4 * frobNormSq (hadamard V W) := by
        simp only [frobNormSq, frobInner, hadamard, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      rw [hval] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by simp_rw [sq]
    have h3 : Tendsto (fun h : ℝ => ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ p, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂))) *
        (∑ p, wD h p * ((PD h p idx₁ - T₀ idx₁) * (PD h p idx₂ - T₀ idx₂))))
        (𝓝[>] 0) (𝓝 (2 * (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2))) := by
      have hs := tendsto_finsetSum Finset.univ fun idx₁ _ =>
        tendsto_finsetSum Finset.univ fun idx₂ _ =>
          (havgD_prod_lim idx₁ idx₂).mul (havgD_prod_lim idx₁ idx₂)
      have hval : ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
            (V idx₁ * W idx₂ + W idx₁ * V idx₂) * (V idx₁ * W idx₂ + W idx₁ * V idx₂) =
          2 * (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2) := by
        have hexp : ∀ idx₁ idx₂ : TensorIdx d,
            (V idx₁ * W idx₂ + W idx₁ * V idx₂) * (V idx₁ * W idx₂ + W idx₁ * V idx₂) =
            (V idx₁ * V idx₁) * (W idx₂ * W idx₂) + (W idx₁ * W idx₁) * (V idx₂ * V idx₂) +
            2 * ((V idx₁ * W idx₁) * (V idx₂ * W idx₂)) := fun idx₁ idx₂ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        simp only [frobNormSq, frobInner]; ring
      rwa [hval] at hs
    have hcomb := ((h1.const_mul ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ)))).add
      (h2.const_mul ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))))).add
      (h3.const_mul ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)))
    have hden_eq : ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
        ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * (4 * frobNormSq (hadamard V W)) +
        ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
          (2 * (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)) = denom := by
      dsimp only [denom]; ring
    rw [hden_eq] at hcomb
    exact hcomb.congr fun h =>
      (gramPoly0_double_sum_factor T₀ σ n (wD h) (PD h) (wD h) (PD h) (hwD_sum h)).symm
  have hrem : Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) -
      ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
        wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂))
      (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖var T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) -
          ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
            wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂)‖ ≤
          K_err * h ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hh₀_pos)] with h hh
      have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_left _ _)
      have hh0 : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_right _ _)
      have hvar_eq : var T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) =
          cov T₀ σ (weightedLik (n := n) T₀ σ (wD h) (PD h)) (weightedLik (n :=
            n) T₀ σ (wD h) (PD h)) := by
        unfold var cov; refine expect_congr T₀ σ fun z => sq _
      rw [hvar_eq,
        cov_weightedLik_weightedLik hd T₀ hσ (wD h) (PD h) (hwD_sum h) (wD h) (PD h) (hwD_sum h)]
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc |∑ p₁ : Bool × Bool,
        (∑ p₂ : Bool × Bool, wD h p₁ * wD h p₂ * gramKernel T₀ σ n (PD h p₁) (PD h p₂) -
              ∑ p₂ : Bool × Bool, wD h p₁ * wD h p₂ * gramPoly0 T₀ σ n (PD h p₁) (PD h p₂))|
          ≤ ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool, |wD h p₁| * |wD h p₂| *
              |gramKernel T₀ σ n (PD h p₁) (PD h p₂) - gramPoly0 T₀ σ n (PD h p₁) (PD h p₂)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p₁ _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p₂ _ => ?_)
            rw [← mul_sub, abs_mul, abs_mul]
        _ ≤ ∑ p₁ : Bool × Bool, ∑ p₂ : Bool × Bool,
          (1 / (4 * h ^ 2)) * (1 / (4 * h ^ 2)) * (K_err * |h| ^ 6) := by
            refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ => ?_
            have hw1 : |wD h p₁| = 1 / (4 * h ^ 2) := by
              simp only [wD, abs_div, abs_mul, show |bSgn p₁.1| = 1 by cases p₁.1 <;> simp [bSgn],
                show |bSgn p₁.2| = 1 by cases p₁.2 <;> simp [bSgn], one_mul,
                abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hh.1))]
            have hw2 : |wD h p₂| = 1 / (4 * h ^ 2) := by
              simp only [wD, abs_div, abs_mul, show |bSgn p₂.1| = 1 by cases p₂.1 <;> simp [bSgn],
                show |bSgn p₂.2| = 1 by cases p₂.2 <;> simp [bSgn], one_mul,
                abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hh.1))]
            rw [hw1, hw2]
            exact mul_le_mul_of_nonneg_left
              (hgram_err (PD h p₁) (PD h p₂) h hh0 (hdisp_S h hh1 p₁.1 p₁.2)
                (hdisp_S h hh1 p₂.1 p₂.2)) (by positivity)
        _ = K_err * h ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              nsmul_eq_mul, abs_of_pos hh.1]
            field_simp [hh.1.ne']; ring
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul K_err)
  have htot := hQ_lim.add hrem
  rw [add_zero] at htot
  exact htot.congr fun h => add_sub_cancel _ _

/-- **Part II — Exact Nonasymptotic Curvature-Tightened Second-Order Bhattacharyya CRLB on `M_r`:**
For every `m ≥ 2`, arbitrary ambient dimensions `d`, arbitrary feasible multilinear rank
`1 ≤ r_j ≤ d_j`, every `T₀ ∈ M_r`, every linear functional query `I`, every sample size `n ≥ 1`,
every noise level `σ > 0`, every globally unbiased `L²(P_{T₀})` estimator `g`, and every pair of
tangent vectors `V, W ∈ T_{T₀} M_r`:
`Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F² + ⟨II_{T₀}(V, W), I⟩² / ( (n / (σ² d*)) ‖II_{T₀}(V,
W)‖_F² + (2n / (σ⁴ d*)) ‖V ⊙ W‖_F² + (n(n-1) / (σ⁴ (d*)²)) (‖V‖_F² ‖W‖_F² + ⟨V, W⟩²) )`. -/
theorem secondOrder_bhattacharyya_crlb {m : ℕ} {d r : Fin m → ℕ}
    (hm : 2 ≤ m) (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (I : Tensor d)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hgL2 : IsL2 T₀ σ g)
    (hunb : IsUnbiased r I n σ g)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) +
      (frobInner (secondFundForm r T₀ V W) I) ^ 2 /
        (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq (secondFundForm r T₀ V W) +
         (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
         ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
           (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)) ≤
      var T₀ σ g := by
  have hm0 : 0 < m := by omega
  have hd : ∀ j, 0 < d j := fun j => lt_of_lt_of_le (hr1 j) (hr2 j)
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set Z : Tensor d := projTangent r T₀ I
  set II : Tensor d := secondFundForm r T₀ V W
  set denom : ℝ :=
    ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II +
    (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
    ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
      (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)
  have hdenom_nn : 0 ≤ denom := by
    dsimp only [denom]
    have h1 : 0 ≤ ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II :=
      mul_nonneg (by positivity) (frobNormSq_nonneg II)
    have h2 : 0 ≤ (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) :=
      mul_nonneg (by positivity) (frobNormSq_nonneg _)
    have h3 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
        (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2) :=
      mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (frobNormSq_nonneg V) (frobNormSq_nonneg W)) (sq_nonneg _))
    linarith
  by_cases hden0 : denom = 0
  · have hII_sq0 : frobNormSq II = 0 := by
      have h1 : 0 ≤ ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II :=
        mul_nonneg (by positivity) (frobNormSq_nonneg II)
      have h2 : 0 ≤ (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) :=
        mul_nonneg (by positivity) (frobNormSq_nonneg _)
      have h3 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
          (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2) :=
        mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (frobNormSq_nonneg V) (frobNormSq_nonneg W)) (sq_nonneg _))
      have h0 : ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq II = 0 := by linarith
      have hc_pos : 0 < (n : ℝ) / (σ ^ 2 * (dStar d : ℝ)) := by positivity
      exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
    have hII0 : II = 0 := (frobNormSq_eq_zero_iff II).mp hII_sq0
    rw [hden0, hII0, frobInner_zero_left, zero_pow (by norm_num), div_zero, add_zero]
    exact firstOrder_crlb_locallyUnbiased hm hr1 hr2 hT₀ I hn hσ hgL2
      (isUnbiased_imp_locallyUnbiased hT₀ hunb)
  have hdenom_pos : 0 < denom := lt_of_le_of_ne hdenom_nn (Ne.symm hden0)
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  have hZ_mem : Z ∈ tangentSpace r T₀ := projSubspace_mem (tangentSpace r T₀) I
  have hZI : frobInner Z I = frobNormSq Z := by
    have horth := projSubspace_orth (tangentSpace r T₀) I hZ_mem
    rw [frobInner_sub_left] at horth
    change frobInner I Z - frobInner Z Z = 0 at horth
    rw [frobInner_comm, frobNormSq]; linarith
  have hZ_orth_II : frobInner Z II = 0 := by
    rw [frobInner_comm]; exact secondFundForm_orth_tangent hm0 hr1 hT₀ V W hZ_mem
  have hV_g : V ∈ tuckerTangentSubspace td := by
    rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  have hW_g : W ∈ tuckerTangentSubspace td := by
    rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  have hZ_g : Z ∈ tuckerTangentSubspace td := by
    rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  rcases hV_g with ⟨gV, hgV⟩
  rcases hW_g with ⟨gW, hgW⟩
  rcases hZ_g with ⟨gZ, hgZ⟩
  obtain ⟨ddU, hddU_orth, hddU_eq⟩ := exists_tangential_correction hm0 hr1 hT₀ td gV gW
  have hII_eq : secondFundFormGauge td gV gW = II := by
    dsimp only [II]; rw [← hgV, ← hgW, secondFundForm_eq_gauge hm0 hr1 hT₀ td gV gW]
  let S : ℝ → ℝ → Tensor d := corrPolySurface td gV gW ddU
  let η : ℝ → Tensor d := polyCurve td gZ
  have hS_jet : ∀ idx : TensorIdx d,
    HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx) := fun idx => by
    simpa [S, hgV, hgW, hII_eq] using corrPolySurface_hasParityJet td gV gW ddU hddU_eq idx
  have hη_jet : ∀ idx : TensorIdx d, HasParityJet (fun s _ => η s idx) (T₀ idx) (Z idx) 0 0 :=
    fun idx => by
    simpa [η, hgZ] using polyCurve_hasParityJet td gZ idx
  obtain ⟨_, _, _, hη_p10_lim, _, _⟩ := parityJet_disp_and_limits T₀ Z 0 0 (fun s _ => η s) hη_jet
  obtain ⟨_, _, _, _, _, hS_p11_lim⟩ := parityJet_disp_and_limits T₀ V W II S hS_jet
  obtain ⟨δS, hδS_pos, hS_mem⟩ :=
    corrPolySurface_mem_tuckerManifold hm0 hr1 hT₀ td gV gW ddU hddU_orth
  have hη_mem_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a : Bool, η (bSgn a * h) ∈ tuckerManifold r := by
    have hcur := (polyCurve_isSmoothCurveIn hm0 hr1 hT₀ td gZ).2.2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hcur
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh a
    refine hδ_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      show |bSgn a| = 1 by cases a <;> simp [bSgn], one_mul, abs_of_pos hh.1]
    exact hh.2
  have hS_mem_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b₁ b₂ : Bool,
    S (bSgn b₁ * h) (bSgn b₂ * h) ∈ tuckerManifold r := by
    filter_upwards [Ioo_mem_nhdsGT hδS_pos] with h hh b₁ b₂
    have hs1 : |bSgn b₁ * h| < δS := by
      rw [abs_mul, show |bSgn b₁| = 1 by cases b₁ <;> simp [bSgn], one_mul, abs_of_pos hh.1];
        exact hh.2
    have hs2 : |bSgn b₂ * h| < δS := by
      rw [abs_mul, show |bSgn b₂| = 1 by cases b₂ <;> simp [bSgn], one_mul, abs_of_pos hh.1];
        exact hh.2
    exact hS_mem _ _ hs1 hs2
  let wA : ℝ → Bool → ℝ := fun h a => bSgn a / (2 * h)
  let PA : ℝ → Bool → Tensor d := fun h a => η (bSgn a * h)
  let wD : ℝ → (Bool × Bool) → ℝ := fun h p => (bSgn p.1 * bSgn p.2) / (4 * h ^ 2)
  let PD : ℝ → (Bool × Bool) → Tensor d := fun h p => S (bSgn p.1 * h) (bSgn p.2 * h)
  have hwA_sum : ∀ h : ℝ, ∑ a : Bool, wA h a = 0 := fun h => by simp [wA, bSgn]; ring
  have hwD_sum : ∀ h : ℝ, ∑ p : Bool × Bool, wD h p = 0 := fun h => by
    rw [Fintype.sum_prod_type]; simp [wD, bSgn]; ring
  let Ah : ℝ → Sample d n → ℝ := fun h => weightedLik T₀ σ (wA h) (PA h)
  let Dh : ℝ → Sample d n → ℝ := fun h => weightedLik T₀ σ (wD h) (PD h)
  have hcovA_lim : Tendsto (fun h : ℝ => cov T₀ σ g (Ah h)) (𝓝[>] 0) (𝓝 (frobNormSq Z)) := by
    have hsum := tendsto_finsetSum Finset.univ fun idx _ => (hη_p10_lim idx).mul_const (I idx)
    rw [← frobInner, hZI] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hη_mem_ev] with h (hh : 0 < h) hmem
    rw [cov_weightedLik_right hd T₀ hσ hgL2 (wA h) (PA h) (hwA_sum h)]
    have hunb_a : ∀ a : Bool, expect (PA h a) σ g = frobInner (PA h a) I := fun a => hunb _ (hmem a)
    simp_rw [hunb_a, frobInner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [wA, PA, bSgn, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]
    field_simp [hh.ne']; ring
  have hcovD_lim : Tendsto (fun h : ℝ => cov T₀ σ g (Dh h)) (𝓝[>] 0) (𝓝 (frobInner II I)) := by
    have hsum := tendsto_finsetSum Finset.univ fun idx _ => (hS_p11_lim idx).mul_const (I idx)
    rw [← frobInner] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hS_mem_ev] with h (hh : 0 < h) hmem
    rw [cov_weightedLik_right hd T₀ hσ hgL2 (wD h) (PD h) (hwD_sum h)]
    have hunb_p : ∀ p : Bool × Bool, expect (PD h p) σ g = frobInner (PD h p) I :=
      fun p => hunb _ (hmem p.1 p.2)
    simp_rw [hunb_p, frobInner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [wD, PD, bSgn, p11, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]
    field_simp [hh.ne']; ring
  have hvarA_lim : Tendsto (fun h : ℝ => var T₀ σ (Ah h)) (𝓝[>] 0)
      (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z)) :=
    bhattacharyya_varA_limit hd T₀ Z n hσ η hη_jet
  have hcovAD_lim : Tendsto (fun h : ℝ => cov T₀ σ (Ah h) (Dh h)) (𝓝[>] 0) (𝓝 0) :=
    bhattacharyya_covAD_limit hd T₀ Z V W II n hσ hZ_orth_II η S hη_jet hS_jet
  have hvarD_lim : Tendsto (fun h : ℝ => var T₀ σ (Dh h)) (𝓝[>] 0) (𝓝 denom) :=
    bhattacharyya_varD_limit hd T₀ V W II n hσ S hS_jet
  let α : ℝ := σ ^ 2 * (dStar d : ℝ) / (n : ℝ)
  let β : ℝ := frobInner II I / denom
  let B : ℝ := α * frobNormSq Z + (frobInner II I) ^ 2 / denom
  by_cases hB0 : B = 0
  · change B ≤ var T₀ σ g; rw [hB0]; exact var_nonneg hσ hgL2
  have hB_nn : 0 ≤ B :=
    add_nonneg (mul_nonneg (by positivity) (frobNormSq_nonneg Z))
    (div_nonneg (sq_nonneg _) hdenom_pos.le)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  have hLHS :
    Tendsto (fun h : ℝ =>
    (cov T₀ σ g (fun z => α * Ah h z + β * Dh h z)) ^ 2) (𝓝[>] 0) (𝓝 (B ^ 2)) := by
    have hcov_comb : Tendsto (fun h : ℝ => α * cov T₀ σ g (Ah h) + β * cov T₀ σ g (Dh h))
        (𝓝[>] 0) (𝓝 (α * frobNormSq Z + β * frobInner II I)) :=
      (hcovA_lim.const_mul α).add (hcovD_lim.const_mul β)
    have hval : α * frobNormSq Z + β * frobInner II I = B := by dsimp only [B, β]; ring
    rw [hval] at hcov_comb
    refine (hcov_comb.pow 2).congr fun h => ?_
    have hAh := weightedLik_isL2 (n := n) T₀ hσ (wA h) (PA h)
    have hDh := weightedLik_isL2 (n := n) T₀ hσ (wD h) (PD h)
    rw [cov_add_right T₀ hσ hgL2 (isL2_smul hσ α hAh) (isL2_smul hσ β hDh),
      cov_smul_right T₀ hσ α hgL2 hAh, cov_smul_right T₀ hσ β hgL2 hDh]
  have hRHS : Tendsto (fun h : ℝ => var T₀ σ g * var T₀ σ (fun z => α * Ah h z + β * Dh h z))
      (𝓝[>] 0) (𝓝 (var T₀ σ g * B)) := by
    have hvar_comb : Tendsto (fun h : ℝ =>
        α ^ 2 * var T₀ σ (Ah h) + 2 * α * β * cov T₀ σ (Ah h) (Dh h) + β ^ 2 * var T₀ σ (Dh h))
        (𝓝[>] 0) (𝓝 (α ^ 2 * (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z) +
          2 * α * β * 0 + β ^ 2 * denom)) :=
      ((hvarA_lim.const_mul (α ^ 2)).add (hcovAD_lim.const_mul (2 * α *
        β))).add (hvarD_lim.const_mul (β ^ 2))
    have hval : α ^ 2 * (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z) +
        2 * α * β * 0 + β ^ 2 * denom = B := by
      dsimp only [B, α, β]
      field_simp [hσ.ne', hdStar_pos.ne', hn_pos.ne', hdenom_pos.ne']; ring
    rw [hval] at hvar_comb
    refine (hvar_comb.const_mul (var T₀ σ g)).congr fun h => ?_
    have hAh := weightedLik_isL2 (n := n) T₀ hσ (wA h) (PA h)
    have hDh := weightedLik_isL2 (n := n) T₀ hσ (wD h) (PD h)
    rw [var_linear_comb T₀ hσ α β hAh hDh]
  have hpt : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (cov T₀ σ g (fun z => α * Ah h z + β * Dh h z)) ^ 2 ≤
        var T₀ σ g * var T₀ σ (fun z => α * Ah h z + β * Dh h z) := by
    filter_upwards [self_mem_nhdsWithin] with h _
    have hAh := weightedLik_isL2 (n := n) T₀ hσ (wA h) (PA h)
    have hDh := weightedLik_isL2 (n := n) T₀ hσ (wD h) (PD h)
    exact cov_sq_le_var_mul_var T₀ hσ hgL2 (isL2_add hσ (isL2_smul hσ α hAh) (isL2_smul hσ β hDh))
  have hlim := le_of_tendsto_of_tendsto hLHS hRHS hpt
  have hsq : B * B ≤ B * var T₀ σ g := by linarith [sq B]
  exact le_of_mul_le_mul_left hsq hB_pos

end IntrinsicCRLB

/-! ## Section 4: Rank-1 Recovery (Swijsen Cor. 6.2.4), Explicit General-Rank Witnesses, and
Master Theorem -/

section ComplementaryTheorems

/-! ### Exact Recovery of Swijsen (2022) Cor. 6.2.4 at Rank 1 (`r = (1, ..., 1)`) -/

/-- **Exact Recovery of Rank-1 (Segre) Sectional Curvature Bounds (Swijsen 2022, Cor. 6.2.4):**
When `r_j = 1` for every mode `j`, the purely general-rank core-factor blocks `H_j` vanish
identically and every pair of unit tangent vectors `V, W ∈ T_{T₀} M_{(1,...,1)}` satisfies
`-1 / ‖T₀‖_F² ≤ K_{T₀}(V, W) ≤ 0`. -/
theorem rankOne_sectionalCurvature_bounds {m : ℕ} {d r : Fin m → ℕ}
    (hm : 1 ≤ m) (hr1 : ∀ j, r j = 1)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀)
    (hV1 : frobNormSq V = 1) (hW1 : frobNormSq W = 1) :
    -(1 / frobNormSq T₀) ≤ sectionalCurvature r T₀ V W ∧
    sectionalCurvature r T₀ V W ≤ 0 := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hr_ge1 : ∀ j, 1 ≤ r j := fun j => by rw [hr1 j]
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr_ge1 hT₀ td] at hV hW
  rcases hV with ⟨g₁, rfl⟩
  rcases hW with ⟨g₂, rfl⟩
  -- Unique index α₀ : TensorIdx r and unique mode-j index z j : Fin (r j)
  let z : ∀ j : Fin m, Fin (r j) := fun j => ⟨0, by rw [hr1 j]; exact Nat.zero_lt_one⟩
  have hz_uniq : ∀ (j : Fin m) (a : Fin (r j)), a = z j := fun j a => by
    ext; exact Nat.lt_one_iff.mp (lt_of_lt_of_eq a.isLt (hr1 j))
  let α₀ : TensorIdx r := fun j => z j
  have hα_uniq : ∀ α : TensorIdx r, α = α₀ := fun α => funext fun j => hz_uniq j (α j)
  set c : ℝ := td.core α₀
  -- Show frobNormSq T₀ = c ^ 2 and c ≠ 0
  have hT₀_norm : frobNormSq T₀ = c ^ 2 := by
    rw [← td.reconstruct, frobNormSq,
      frobInner_tuckerProd_orthonormal td.core td.core td.factor td.orthonormal,
      frobInner, Finset.sum_eq_single α₀]
    · simp only [c, sq]
    · intro α _ hne; exact absurd (hα_uniq α) hne
    · intro h; exact absurd (Finset.mem_univ α₀) h
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hcore0 : td.core = 0 := funext fun α => by rw [hα_uniq α]; exact hc0
    have hj0 : Fin m := ⟨0, hm0⟩
    have hrk := td.core_rank hj0
    rw [hr1 hj0] at hrk
    have hM0 : modeUnfold hj0 td.core = 0 := by ext a b; simp [modeUnfold, hcore0]
    have hrk0 : modeRank hj0 td.core = 0 := by
      simp [modeRank, matRank, hM0]
    omega
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  -- Show ker(modeUnfold j td.core) = ⊥, hence projRowsKer = 0 and secondFundFormCorePart = 0
  have hcore_part_zero : ∀ (ga gb : TangentGauge td) (j : Fin m),
      secondFundFormCorePart td ga gb j = 0 := by
    intro ga gb j
    let β₀ : ModeComplIdx r j := fun k => z k.val
    have hβ_uniq : ∀ β : ModeComplIdx r j, β = β₀ := fun β => funext fun k => hz_uniq k.val (β k)
    have hker_zero : ∀ (q : ModeComplIdx r j → ℝ), (modeUnfold j td.core).mulVec q = 0 → q = 0 := by
      intro q hq
      have h0 := congrFun hq (z j)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single β₀] at h0
      · have hjoin : joinIdx j (z j) β₀ = α₀ := hα_uniq _
        simp only [modeUnfold, hjoin] at h0
        have hq0 : q β₀ = 0 := (mul_eq_zero.mp h0).resolve_left hc_ne
        ext β; rw [hβ_uniq β]; exact hq0
      · intro β _ hne; exact absurd (hβ_uniq β) hne
      · intro h; exact absurd (Finset.mem_univ β₀) h
    have hproj0 : ∀ M, projRowsKer td j M = 0 := fun M => by
      ext a β
      have hq0 := hker_zero (projRowsKer td j M a) (projRowsKer_mem_ker td j M a)
      exact congrFun hq0 β
    ext idx
    simp [secondFundFormCorePart, hproj0, modeFold]
  -- Simplify secondFundFormGauge to sum over unordered pairs j < ℓ
  let B : TangentGauge td → TangentGauge td → Fin m → Fin m → Tensor d := fun ga gb j ℓ =>
    secondFundFormFactorPart td ga gb j ℓ + secondFundFormFactorPart td ga gb ℓ j
  have hII_decomp : ∀ ga gb : TangentGauge td,
      secondFundFormGauge td ga gb =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B ga gb j ℓ := by
    intro ga gb
    rw [secondFundFormGauge, Finset.sum_eq_zero fun j _ => hcore_part_zero ga gb j, zero_add]
    have hsplit_er : ∀ j : Fin m,
        ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td ga gb j ℓ =
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), secondFundFormFactorPart td ga gb j ℓ) +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), secondFundFormFactorPart td ga gb j ℓ) := by
      intro j
      have hdisj :
        Disjoint (Finset.univ.filter (fun ℓ => j < ℓ)) (Finset.univ.filter (fun ℓ => ℓ < j)) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Finset.univ.filter (fun ℓ => j < ℓ) ∪ Finset.univ.filter (fun ℓ => ℓ < j) =
          Finset.univ.erase j := by
        ext ℓ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_erase]
        exact ⟨fun h => by rcases h with h | h <;> [exact ne_of_gt h; exact ne_of_lt h],
          fun h => lt_or_gt_of_ne h.symm⟩
      rw [← hunion, Finset.sum_union hdisj]
    simp_rw [hsplit_er, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
      secondFundFormFactorPart td ga gb j ℓ =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          secondFundFormFactorPart td ga gb ℓ j := by
      calc ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
        secondFundFormFactorPart td ga gb j ℓ
          = ∑ j : Fin m, ∑ ℓ : Fin m, if ℓ < j then secondFundFormFactorPart td ga gb j ℓ else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ ℓ : Fin m, ∑ j : Fin m, if ℓ < j then secondFundFormFactorPart td ga gb j ℓ else 0 :=
            Finset.sum_comm
        _ = ∑ ℓ : Fin m, ∑ j ∈ Finset.univ.filter (fun j => ℓ < j),
          secondFundFormFactorPart td ga gb j ℓ :=
            Finset.sum_congr rfl fun ℓ _ => (Finset.sum_filter _ _).symm
    rw [hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_add_distrib).symm
  -- Pairwise orthogonality of B blocks across distinct pairs {j, ℓ} ≠ {j', ℓ'}
  have hB_orth : ∀ (ga gb gc gd : TangentGauge td) (j ℓ j' ℓ' : Fin m),
      j < ℓ → j' < ℓ' → (j ≠ j' ∨ ℓ ≠ ℓ') → frobInner (B ga gb j ℓ) (B gc gd j' ℓ') = 0 := by
    intro ga gb gc gd j ℓ j' ℓ' hjℓ hj'ℓ' hne
    have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
      by_cases h1 : j = j'
      · subst h1; exact Or.inr ⟨ne_of_gt hjℓ, hne.resolve_left (not_not.mpr rfl)⟩
      · by_cases h2 : j = ℓ'
        · subst h2; exact Or.inr ⟨ne_of_gt (lt_trans hj'ℓ' hjℓ), ne_of_gt hjℓ⟩
        · exact Or.inl ⟨h1, h2⟩
    have hFF : ∀ (gx gy gz gw : TangentGauge td) (a b p q : Fin m), a ≠ b → p ≠ q →
        ((a ≠ p ∧ a ≠ q) ∨ (b ≠ p ∧ b ≠ q)) →
        frobInner (secondFundFormFactorPart td gx gy a b) (secondFundFormFactorPart td gz gw p q) =
          0 := by
      intro gx gy gz gw a b p q hab hpq hp
      rcases hp with ⟨hap, haq⟩ | ⟨hbp, hbq⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ a ?_
        rw [Function.update_of_ne hab, Function.update_self, Function.update_of_ne haq,
          Function.update_of_ne hap]
        have hT := congrArg Matrix.transpose (gx.orth a); simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ b ?_
        rw [Function.update_self, Function.update_of_ne hbq, Function.update_of_ne hbp]
        have hT := congrArg Matrix.transpose (gy.orth b); simpa [Matrix.transpose_mul] using hT
    simp only [B, frobInner_add_left, frobInner_add_right]
    rw [hFF ga gb gc gd j ℓ j' ℓ' (ne_of_lt hjℓ) (ne_of_lt hj'ℓ') hex,
        hFF ga gb gc gd j ℓ ℓ' j' (ne_of_lt hjℓ) (ne_of_gt hj'ℓ')
          (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h2, h1⟩
              · exact Or.inr ⟨h2, h1⟩),
        hFF ga gb gc gd ℓ j j' ℓ' (ne_of_gt hjℓ) (ne_of_lt hj'ℓ')
          (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩),
        hFF ga gb gc gd ℓ j ℓ' j' (ne_of_gt hjℓ) (ne_of_gt hj'ℓ')
          (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩)]
    ring
  -- Define vector norms and inner products in each mode j:
  let v : ∀ j : Fin m, Fin (d j) → ℝ := fun j a => g₁.dFactor j a (z j)
  let w : ∀ j : Fin m, Fin (d j) → ℝ := fun j a => g₂.dFactor j a (z j)
  let xv : Fin m → ℝ := fun j => ∑ a : Fin (d j), v j a ^ 2
  let yw : Fin m → ℝ := fun j => ∑ a : Fin (d j), w j a ^ 2
  let ip : Fin m → ℝ := fun j => ∑ a : Fin (d j), v j a * w j a
  have hxv_nn : ∀ j, 0 ≤ xv j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hyw_nn : ∀ j, 0 ≤ yw j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hip_cs : ∀ j, ip j ^ 2 ≤ xv j * yw j := fun j =>
    sum_mul_sq_le_sq_mul_sq_finset Finset.univ (v j) (w j)
  -- Norm constraint from ‖V‖² = 1 and ‖W‖² = 1: c² ∑ xv ≤ 1 and c² ∑ yw ≤ 1
  have hmat_eq : ∀ (g : TangentGauge td) (j : Fin m),
      matFrobSq (g.dFactor j * modeUnfold j td.core) = c ^ 2 * ∑ a : Fin (d j),
        (g.dFactor j a (z j)) ^ 2 := by
    intro g j
    let β₀ : ModeComplIdx r j := fun k => z k.val
    have hβ_uniq : ∀ β : ModeComplIdx r j, β = β₀ := fun β => funext fun k => hz_uniq k.val (β k)
    simp only [matFrobSq, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single β₀, Finset.sum_eq_single (z j)]
    · have hjoin : joinIdx j (z j) β₀ = α₀ := hα_uniq _
      simp only [modeUnfold, hjoin]; ring
    · intro α _ hne; exact absurd (hz_uniq j α) hne
    · intro h; exact absurd (Finset.mem_univ (z j)) h
    · intro β _ hne; exact absurd (hβ_uniq β) hne
    · intro h; exact absurd (Finset.mem_univ β₀) h
  have hsum_xv : c ^ 2 * ∑ j : Fin m, xv j ≤ 1 := by
    have hV := frobNormSq_gaugeToTangent td g₁
    rw [hV1] at hV
    simp_rw [hmat_eq g₁, ← Finset.mul_sum] at hV
    linarith [frobNormSq_nonneg g₁.dCore]
  have hsum_yw : c ^ 2 * ∑ j : Fin m, yw j ≤ 1 := by
    have hW := frobNormSq_gaugeToTangent td g₂
    rw [hW1] at hW
    simp_rw [hmat_eq g₂, ← Finset.mul_sum] at hW
    linarith [frobNormSq_nonneg g₂.dCore]
  -- Exact inner product of two factor parts on the SAME pair {j, ℓ} (j < ℓ)
  have hF_inner : ∀ (ga gb gc gd : TangentGauge td) (j ℓ : Fin m), j ≠ ℓ →
      frobInner (secondFundFormFactorPart td ga gb j ℓ) (secondFundFormFactorPart td gc gd j ℓ) =
        c ^ 2 * (∑ a : Fin (d j), ga.dFactor j a (z j) * gc.dFactor j a (z j)) *
          (∑ b : Fin (d ℓ), gb.dFactor ℓ b (z ℓ) * gd.dFactor ℓ b (z ℓ)) := by
    intro ga gb gc gd j ℓ hjℓ
    rw [secondFundFormFactorPart, secondFundFormFactorPart, frobInner_tuckerProd,
      Finset.sum_eq_single α₀]
    · rw [Finset.sum_eq_single α₀]
      · have hprod_split :
            ∏ k : Fin m,
              ((Function.update (Function.update td.factor j (ga.dFactor j)) ℓ (gb.dFactor ℓ) k)ᵀ *
              Function.update (Function.update td.factor j (gc.dFactor j)) ℓ (gd.dFactor ℓ) k)
                (α₀ k) (α₀ k) =
            (((ga.dFactor j)ᵀ * gc.dFactor j) (z j) (z j)) *
            (((gb.dFactor ℓ)ᵀ * gd.dFactor ℓ) (z ℓ) (z ℓ)) := by
          have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjℓ.symm, Finset.mem_univ ℓ⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
            Function.update_of_ne hjℓ, Function.update_self, Function.update_self,
            Function.update_of_ne hjℓ, Function.update_self, Function.update_self, ← mul_assoc]
          have hrest : ∏ k ∈ (Finset.univ.erase j).erase ℓ,
              ((Function.update (Function.update td.factor j (ga.dFactor j)) ℓ (gb.dFactor ℓ) k)ᵀ *
                Function.update (Function.update td.factor j (gc.dFactor j)) ℓ (gd.dFactor ℓ) k)
                  (α₀ k) (α₀ k) = 1 :=
            Finset.prod_eq_one fun k hk => by
              have hkℓ := (Finset.mem_erase.mp hk).1
              have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [Function.update_of_ne hkℓ, Function.update_of_ne hkj,
                Function.update_of_ne hkℓ, Function.update_of_ne hkj, td.orthonormal k,
                  Matrix.one_apply_eq]
          rw [hrest, mul_one]
        rw [hprod_split]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, c]; ring
      · intro β _ hne; exact absurd (hα_uniq β) hne
      · intro h; exact absurd (Finset.mem_univ α₀) h
    · intro α _ hne; exact absurd (hα_uniq α) hne
    · intro h; exact absurd (Finset.mem_univ α₀) h
  -- Compute exact Gauss-equation block contribution for each j < ℓ
  have hB_same : ∀ (ga gb : TangentGauge td) (j ℓ : Fin m), j < ℓ →
      secondFundFormFactorPart td ga gb ℓ j = secondFundFormFactorPart td gb ga j ℓ :=
        fun ga gb j ℓ hjℓ => by
    simp only [secondFundFormFactorPart]; congr 1; exact Function.update_comm (ne_of_gt hjℓ) _ _ _
  have hK_block : ∀ (j ℓ : Fin m), j < ℓ →
      frobInner (B g₁ g₁ j ℓ) (B g₂ g₂ j ℓ) - frobNormSq (B g₁ g₂ j ℓ) =
        c ^ 2 * (2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ) := by
    intro j ℓ hjℓ
    have h1 : frobInner (B g₁ g₁ j ℓ) (B g₂ g₂ j ℓ) = 4 * c ^ 2 * ip j * ip ℓ := by
      simp only [B, hB_same g₁ g₁ j ℓ hjℓ, hB_same g₂ g₂ j ℓ hjℓ, frobInner_add_left,
        frobInner_add_right,
        hF_inner g₁ g₁ g₂ g₂ j ℓ (ne_of_lt hjℓ)]
      dsimp only [ip, v, w]; ring
    have h2 : frobNormSq (B g₁ g₂ j ℓ) = c ^ 2 * (xv j * yw ℓ + yw j * xv ℓ + 2 * ip j * ip ℓ) := by
      simp only [frobNormSq, B, hB_same g₁ g₂ j ℓ hjℓ, frobInner_add_left, frobInner_add_right,
        hF_inner g₁ g₂ g₁ g₂ j ℓ (ne_of_lt hjℓ), hF_inner g₂ g₁ g₂ g₁ j ℓ (ne_of_lt hjℓ),
        hF_inner g₁ g₂ g₂ g₁ j ℓ (ne_of_lt hjℓ), hF_inner g₂ g₁ g₁ g₂ j ℓ (ne_of_lt hjℓ)]
      have hcomm_j : (∑ a : Fin (d j), g₂.dFactor j a (z j) * g₁.dFactor j a (z j)) = ip j :=
        Finset.sum_congr rfl fun a _ => mul_comm _ _
      have hcomm_ℓ : (∑ b : Fin (d ℓ), g₂.dFactor ℓ b (z ℓ) * g₁.dFactor ℓ b (z ℓ)) = ip ℓ :=
        Finset.sum_congr rfl fun b _ => mul_comm _ _
      have hsq_vj : (∑ a : Fin (d j), g₁.dFactor j a (z j) * g₁.dFactor j a (z j)) = xv j :=
        Finset.sum_congr rfl fun a _ => (sq _).symm
      have hsq_wj : (∑ a : Fin (d j), g₂.dFactor j a (z j) * g₂.dFactor j a (z j)) = yw j :=
        Finset.sum_congr rfl fun a _ => (sq _).symm
      have hsq_vℓ : (∑ b : Fin (d ℓ), g₁.dFactor ℓ b (z ℓ) * g₁.dFactor ℓ b (z ℓ)) = xv ℓ :=
        Finset.sum_congr rfl fun b _ => (sq _).symm
      have hsq_wℓ : (∑ b : Fin (d ℓ), g₂.dFactor ℓ b (z ℓ) * g₂.dFactor ℓ b (z ℓ)) = yw ℓ :=
        Finset.sum_congr rfl fun b _ => (sq _).symm
      rw [hcomm_j, hcomm_ℓ, hsq_vj, hsq_wj, hsq_vℓ, hsq_wℓ]
      dsimp only [ip, v, w]; ring
    rw [h1, h2]; ring
  -- Sum over all j < ℓ via block orthogonality
  have hinner_orth : ∀ (ga gb gc gd : TangentGauge td),
      frobInner (secondFundFormGauge td ga gb) (secondFundFormGauge td gc gd) =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          frobInner (B ga gb j ℓ) (B gc gd j ℓ) := by
    intro ga gb gc gd
    rw [hII_decomp ga gb, hII_decomp gc gd, frobInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_sum_left]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hjℓ : j < ℓ := (Finset.mem_filter.mp hℓ).2
    rw [frobInner_sum_right, Finset.sum_eq_single j]
    · rw [frobInner_sum_right, Finset.sum_eq_single ℓ]
      · intro ℓ' hℓ' hne;
          exact hB_orth ga gb gc gd j ℓ j ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inr hne.symm)
      · intro h; exact absurd hℓ h
    · intro j' _ hj'j
      rw [frobInner_sum_right]
      exact Finset.sum_eq_zero fun ℓ' hℓ' =>
        hB_orth ga gb gc gd j ℓ j' ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inl hj'j.symm)
    · intro h; exact absurd (Finset.mem_univ j) h
  have hK_eq : sectionalCurvature r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂) =
      c ^ 2 * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        (2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ) := by
    rw [sectionalCurvature,
      secondFundForm_eq_gauge hm0 hr_ge1 hT₀ td g₁ g₁,
      secondFundForm_eq_gauge hm0 hr_ge1 hT₀ td g₂ g₂,
      secondFundForm_eq_gauge hm0 hr_ge1 hT₀ td g₁ g₂,
      hinner_orth g₁ g₁ g₂ g₂, frobNormSq, hinner_orth g₁ g₂ g₁ g₂,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    exact hK_block j ℓ (Finset.mem_filter.mp hℓ).2
  rw [hK_eq, hT₀_norm]
  constructor
  · -- Lower bound: -1 / c² ≤ K
    have hsum_id : 2 * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
        2 * ((∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ) - (∑ j : Fin m, ip j) ^ 2 -
          ∑ j : Fin m, (xv j * yw j - ip j ^ 2)) := by
      have hfull : ∑ j : Fin m, ∑ ℓ : Fin m, (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
          2 * (∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ) - 2 * (∑ j : Fin m, ip j) ^ 2 := by
        have h1 : ∀ j ℓ : Fin m, xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ =
            xv j * yw ℓ + yw j * xv ℓ - 2 * (ip j * ip ℓ) := fun j ℓ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring
      have hpart : ∀ j : Fin m, ∑ ℓ : Fin m, (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
          (2 * (xv j * yw j - ip j ^ 2)) +
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
            (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ)) +
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
            (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ)) := by
        intro j
        have hd1 : Disjoint ({j} : Finset (Fin m)) (Finset.univ.filter (fun ℓ => j < ℓ)) := by simp
        have hd2 :
          Disjoint ({j} ∪ Finset.univ.filter (fun ℓ => j < ℓ)) (Finset.univ.filter (fun ℓ =>
          ℓ < j)) := by
          rw [Finset.disjoint_left]; intro ℓ h1 h2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at h1 h2
          rcases h1 with rfl | hlt
          · exact lt_irrefl _ h2
          · exact lt_asymm hlt h2
        have hun :
          ({j} ∪ Finset.univ.filter (fun ℓ => j < ℓ)) ∪ Finset.univ.filter (fun ℓ => ℓ < j) =
          Finset.univ := by
          ext ℓ; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          rcases lt_trichotomy ℓ j with h | rfl | h
          · exact Or.inr h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h)
        conv_lhs => rw [← hun]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        congr 2; ring
      have hsym : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
            (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) =
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
            (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) := by
        calc _ = ∑ j : Fin m, ∑ ℓ : Fin m,
          if ℓ < j then (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) else 0 :=
              Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
          _ = ∑ ℓ : Fin m, ∑ j : Fin m,
            if ℓ < j then (xv ℓ * yw j + yw ℓ * xv j - 2 * ip ℓ * ip j) else 0 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ =>
                Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
          _ = _ := Finset.sum_congr rfl fun ℓ _ => (Finset.sum_filter _ _).symm
      simp_rw [hpart, Finset.sum_add_distrib] at hfull
      rw [hsym, ← Finset.mul_sum] at hfull
      linarith
    have hdiag_nn : 0 ≤ ∑ j : Fin m, (xv j * yw j - ip j ^ 2) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hip_cs j)
    have hupper : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ) ≤
          (∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ) := by
      nlinarith only [hsum_id, hdiag_nn, sq_nonneg (∑ j : Fin m, ip j)]
    have hneg_eq : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        (2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ) =
        -(∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          (xv j * yw ℓ + yw j * xv ℓ - 2 * ip j * ip ℓ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    have hprod_le : c ^ 2 * ((∑ j : Fin m, xv j) * (∑ ℓ : Fin m, yw ℓ)) ≤ 1 / c ^ 2 := by
      have h1 : (c ^ 2 * ∑ j : Fin m, xv j) * (c ^ 2 * ∑ ℓ : Fin m, yw ℓ) ≤ 1 := by
        have hx0 : 0 ≤ c ^ 2 * ∑ j : Fin m, xv j :=
          mul_nonneg hc2_pos.le (Finset.sum_nonneg fun j _ => hxv_nn j)
        have hy0 : 0 ≤ c ^ 2 * ∑ ℓ : Fin m, yw ℓ :=
          mul_nonneg hc2_pos.le (Finset.sum_nonneg fun ℓ _ => hyw_nn ℓ)
        nlinarith only [hsum_xv, hsum_yw, hx0, hy0]
      rw [le_div_iff₀ hc2_pos]
      nlinarith only [h1]
    have hmul := mul_le_mul_of_nonneg_left hupper hc2_pos.le
    rw [hneg_eq, mul_neg]
    linarith
  · -- Upper bound: K ≤ 0 (every pair block is ≤ 0 by Cauchy–Schwarz + AM–GM)
    have hblock_nonpos : ∀ j ℓ : Fin m, 2 * ip j * ip ℓ - xv j * yw ℓ - yw j * xv ℓ ≤ 0 :=
      fun j ℓ => by
      have h1 : (ip j * ip ℓ) ^ 2 ≤ (xv j * yw ℓ) * (yw j * xv ℓ) := by
        have hm := mul_le_mul (hip_cs j) (hip_cs ℓ) (sq_nonneg _) (mul_nonneg (hxv_nn j) (hyw_nn j))
        linarith [show (ip j * ip ℓ) ^ 2 = ip j ^ 2 * ip ℓ ^ 2 by ring,
          show (xv j * yw ℓ) * (yw j * xv ℓ) = (xv j * yw j) * (xv ℓ * yw ℓ) by ring]
      have ham : 4 * ((xv j * yw ℓ) * (yw j * xv ℓ)) ≤ (xv j * yw ℓ + yw j * xv ℓ) ^ 2 := by
        nlinarith only [sq_nonneg (xv j * yw ℓ - yw j * xv ℓ)]
      have hsum_nn : 0 ≤ xv j * yw ℓ + yw j * xv ℓ :=
        add_nonneg (mul_nonneg (hxv_nn j) (hyw_nn ℓ)) (mul_nonneg (hyw_nn j) (hxv_nn ℓ))
      nlinarith only [h1, ham, hsum_nn]
    exact mul_nonpos_of_nonneg_of_nonpos hc2_pos.le
      (Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun ℓ _ => hblock_nonpos j ℓ)

/-! ### Helper for Computing `sigmaMin` of Isotropic-Core Tucker Tensors -/

lemma sigmaMin_eq_of_core_gram {m : ℕ} {d r : Fin m → ℕ} (hm : 0 < m)
    (hr1 : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (td : TuckerDecomp r T₀) {s : ℝ} (hs : 0 < s)
    (hgram : ∀ j : Fin m, modeUnfold j td.core * (modeUnfold j td.core)ᵀ = (s ^ 2) • 1) :
    sigmaMin hm T₀ = s := by
  have hmode : ∀ j : Fin m, modeMinSV j T₀ = s := by
    intro j
    have hUnfold : modeUnfold j T₀ =
      td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
      have h := congrArg (modeUnfold j) td.reconstruct
      rw [modeUnfold_tuckerProd] at h; exact h.symm
    let S := { x : ℝ | ∃ u : Fin (d j) → ℝ,
      u ∈ LinearMap.range (modeUnfold j T₀).mulVecLin ∧
      (∑ i, u i ^ 2 = 1) ∧
      x = Real.sqrt (∑ b, ((modeUnfold j T₀)ᵀ.mulVec u b) ^ 2) }
    have hS_eq : S = {s} := by
      ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, ⟨w, hw⟩, hu1, rfl⟩
        -- u = td.factor j * v where v = (C_(j) * K_jᵀ) w
        let v : Fin (r j) → ℝ := (modeUnfold j td.core * (kronCompl j td.factor)ᵀ).mulVec w
        have huv : u = (td.factor j).mulVec v := by
          rw [← hw]; change (modeUnfold j T₀).mulVec w = _;
            rw [hUnfold, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        have hv1 : ∑ α : Fin (r j), v α ^ 2 = 1 := by
          have hdot : dotProduct ((td.factor j).mulVec v) ((td.factor j).mulVec v) =
            dotProduct v v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              td.orthonormal j, Matrix.one_mulVec]
          rw [← huv] at hdot
          have hdot' : ∑ i : Fin (d j), u i ^ 2 = ∑ α : Fin (r j), v α ^ 2 := by
            simpa [dotProduct, sq] using hdot
          exact hdot'.symm.trans hu1
        have hMTu : ∑ b : ModeComplIdx d j, ((modeUnfold j T₀)ᵀ.mulVec u b) ^ 2 = s ^ 2 := by
          have hT : (modeUnfold j T₀)ᵀ =
            kronCompl j td.factor * (modeUnfold j td.core)ᵀ * (td.factor j)ᵀ := by
            rw [hUnfold, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_assoc]
          have hUTu : (td.factor j)ᵀ.mulVec u = v := by
            rw [huv, Matrix.mulVec_mulVec, td.orthonormal j, Matrix.one_mulVec]
          have hvec : (modeUnfold j T₀)ᵀ.mulVec u =
            (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec v) := by
            rw [hT, ← Matrix.mulVec_mulVec, hUTu, ← Matrix.mulVec_mulVec]
          have hdot : dotProduct ((modeUnfold j T₀)ᵀ.mulVec u) ((modeUnfold j T₀)ᵀ.mulVec u) =
              dotProduct v ((modeUnfold j td.core * (modeUnfold j td.core)ᵀ).mulVec v) := by
            rw [hvec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.one_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
          have hv1' : dotProduct v v = 1 := by simpa [dotProduct, sq] using hv1
          rw [hgram j, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv1',
            mul_one] at hdot
          simpa [dotProduct, sq] using hdot
        rw [hMTu, Real.sqrt_sq hs.le]
      · intro hxs; rw [hxs]
        let e0 : Fin (r j) → ℝ := Pi.single ⟨0, hr1 j⟩ 1
        let u : Fin (d j) → ℝ := (td.factor j).mulVec e0
        -- Show u ∈ range (modeUnfold j T₀) using C_(j) C_(j)ᵀ = s² I
        let w : ModeComplIdx d j → ℝ :=
          (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec ((s ^ 2)⁻¹ • e0))
        have hu_range : u ∈ LinearMap.range (modeUnfold j T₀).mulVecLin := by
          refine ⟨w, ?_⟩
          change (modeUnfold j T₀).mulVec w = u
          rw [hUnfold, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          dsimp only [w, u]
          congr 1
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
            kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one,
            Matrix.mulVec_mulVec, hgram j, Matrix.smul_mulVec, Matrix.one_mulVec,
            smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hs).ne', one_smul]
        have hu1 : ∑ i : Fin (d j), u i ^ 2 = 1 := by
          have hdot : dotProduct u u = dotProduct e0 e0 := by
            dsimp only [u]
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              td.orthonormal j, Matrix.one_mulVec]
          have he0 : dotProduct e0 e0 = 1 := by
            simp [dotProduct, e0, Pi.single_apply]
          simpa [dotProduct, sq] using hdot.trans he0
        have hMTu : ∑ b : ModeComplIdx d j, ((modeUnfold j T₀)ᵀ.mulVec u b) ^ 2 = s ^ 2 := by
          have hT : (modeUnfold j T₀)ᵀ =
            kronCompl j td.factor * (modeUnfold j td.core)ᵀ * (td.factor j)ᵀ := by
            rw [hUnfold, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_assoc]
          have hUTu : (td.factor j)ᵀ.mulVec u = e0 := by
            dsimp only [u]; rw [Matrix.mulVec_mulVec, td.orthonormal j, Matrix.one_mulVec]
          have hvec : (modeUnfold j T₀)ᵀ.mulVec u =
            (kronCompl j td.factor).mulVec ((modeUnfold j td.core)ᵀ.mulVec e0) := by
            rw [hT, ← Matrix.mulVec_mulVec, hUTu, ← Matrix.mulVec_mulVec]
          have hdot : dotProduct ((modeUnfold j T₀)ᵀ.mulVec u) ((modeUnfold j T₀)ᵀ.mulVec u) =
              dotProduct e0 ((modeUnfold j td.core * (modeUnfold j td.core)ᵀ).mulVec e0) := by
            rw [hvec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.one_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, dotProduct_comm]
          have he0 : dotProduct e0 e0 = 1 := by simp [dotProduct, e0, Pi.single_apply]
          rw [hgram j, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, he0,
            mul_one] at hdot
          simpa [dotProduct, sq] using hdot
        exact ⟨u, hu_range, hu1, by rw [hMTu, Real.sqrt_sq hs.le]⟩
    change sInf S = s
    rw [hS_eq, csInf_singleton]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold sigmaMin
  simp_rw [hmode]
  exact Finset.inf'_const Finset.univ_nonempty s

/-! ### Finite-Sum Equivalences for Order-3 Witnesses -/

/-- Equivalence between `Fin a × Fin b × Fin c` and 3-mode tensor indices `![a, b, c]`. -/
def equivTensorIdx3 (a b c : ℕ) :
    (Fin a × Fin b × Fin c) ≃ TensorIdx (![a, b, c] : Fin 3 → ℕ) where
  toFun p j := match j with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  invFun α := (α 0, α 1, α 2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv α := funext fun j => by fin_cases j <;> rfl

lemma equivTensorIdx3_0 (a b c : ℕ) (p : Fin a × Fin b × Fin c) :
    equivTensorIdx3 a b c p 0 = p.1 := rfl
lemma equivTensorIdx3_1 (a b c : ℕ) (p : Fin a × Fin b × Fin c) :
    equivTensorIdx3 a b c p 1 = p.2.1 := rfl
lemma equivTensorIdx3_2 (a b c : ℕ) (p : Fin a × Fin b × Fin c) :
    equivTensorIdx3 a b c p 2 = p.2.2 := rfl

lemma sum_tensorIdx3 {a b c : ℕ} (f : TensorIdx (![a, b, c] : Fin 3 → ℕ) → ℝ) :
    ∑ α : TensorIdx (![a, b, c] : Fin 3 → ℕ), f α =
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, f (equivTensorIdx3 a b c (i, j, k)) := by
  rw [← Equiv.sum_comp (equivTensorIdx3 a b c), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

/-- Equivalence between `Fin b × Fin c` and mode-0 complementary indices of `![a, b, c]`. -/
def equivCompl0 (a b c : ℕ) :
    (Fin b × Fin c) ≃ ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 0 where
  toFun p k := match k with
    | ⟨⟨0, _⟩, hk⟩ => absurd rfl hk
    | ⟨⟨1, _⟩, _⟩ => p.1
    | ⟨⟨2, _⟩, _⟩ => p.2
  invFun β := (β ⟨1, by decide⟩, β ⟨2, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv β := funext fun ⟨k, hk⟩ => by
    fin_cases k
    · exact absurd rfl hk
    · rfl
    · rfl

lemma equivCompl0_1 (a b c : ℕ) (p : Fin b × Fin c) :
    equivCompl0 a b c p ⟨1, by decide⟩ = p.1 := rfl
lemma equivCompl0_2 (a b c : ℕ) (p : Fin b × Fin c) :
    equivCompl0 a b c p ⟨2, by decide⟩ = p.2 := rfl

lemma sum_compl0 {a b c : ℕ} (f : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 0 → ℝ) :
    ∑ β : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 0, f β =
    ∑ j : Fin b, ∑ k : Fin c, f (equivCompl0 a b c (j, k)) := by
  rw [← Equiv.sum_comp (equivCompl0 a b c), Fintype.sum_prod_type]

/-- Equivalence between `Fin a × Fin c` and mode-1 complementary indices of `![a, b, c]`. -/
def equivCompl1 (a b c : ℕ) :
    (Fin a × Fin c) ≃ ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 1 where
  toFun p k := match k with
    | ⟨⟨0, _⟩, _⟩ => p.1
    | ⟨⟨1, _⟩, hk⟩ => absurd rfl hk
    | ⟨⟨2, _⟩, _⟩ => p.2
  invFun β := (β ⟨0, by decide⟩, β ⟨2, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv β := funext fun ⟨k, hk⟩ => by
    fin_cases k
    · rfl
    · exact absurd rfl hk
    · rfl

lemma equivCompl1_0 (a b c : ℕ) (p : Fin a × Fin c) :
    equivCompl1 a b c p ⟨0, by decide⟩ = p.1 := rfl
lemma equivCompl1_2 (a b c : ℕ) (p : Fin a × Fin c) :
    equivCompl1 a b c p ⟨2, by decide⟩ = p.2 := rfl

lemma sum_compl1 {a b c : ℕ} (f : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 1 → ℝ) :
    ∑ β : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 1, f β =
    ∑ i : Fin a, ∑ k : Fin c, f (equivCompl1 a b c (i, k)) := by
  rw [← Equiv.sum_comp (equivCompl1 a b c), Fintype.sum_prod_type]

/-- Equivalence between `Fin a × Fin b` and mode-2 complementary indices of `![a, b, c]`. -/
def equivCompl2 (a b c : ℕ) :
    (Fin a × Fin b) ≃ ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 2 where
  toFun p k := match k with
    | ⟨⟨0, _⟩, _⟩ => p.1
    | ⟨⟨1, _⟩, _⟩ => p.2
    | ⟨⟨2, _⟩, hk⟩ => absurd rfl hk
  invFun β := (β ⟨0, by decide⟩, β ⟨1, by decide⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv β := funext fun ⟨k, hk⟩ => by
    fin_cases k
    · rfl
    · rfl
    · exact absurd rfl hk

lemma equivCompl2_0 (a b c : ℕ) (p : Fin a × Fin b) :
    equivCompl2 a b c p ⟨0, by decide⟩ = p.1 := rfl
lemma equivCompl2_1 (a b c : ℕ) (p : Fin a × Fin b) :
    equivCompl2 a b c p ⟨1, by decide⟩ = p.2 := rfl

lemma sum_compl2 {a b c : ℕ} (f : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 2 → ℝ) :
    ∑ β : ModeComplIdx (![a, b, c] : Fin 3 → ℕ) 2, f β =
    ∑ i : Fin a, ∑ j : Fin b, f (equivCompl2 a b c (i, j)) := by
  rw [← Equiv.sum_comp (equivCompl2 a b c), Fintype.sum_prod_type]

lemma prod_ne_zero_fin3 (f : {k : Fin 3 // k ≠ 0} → ℝ) :
    ∏ k : {k : Fin 3 // k ≠ 0}, f k = f ⟨1, by decide⟩ * f ⟨2, by decide⟩ := by
  have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨k, hk⟩; fin_cases k
    · exact absurd rfl hk
    · simp
    · simp
  rw [huniv, Finset.prod_pair (by decide)]

/-! ### Explicit Witness 1 & Witness 3 on `3 × 3 × 3`, Rank `r = (2, 2, 2)` (`T₀ = e_{000} +
e_{111}`) -/

/-- Diagonal `2 × 2 × 2` core tensor `e_{000} + e_{111}`. -/
def diagCore3 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
  fun α => if (α 0).val = (α 1).val ∧ (α 1).val = (α 2).val then 1 else 0

/-- Truncated `3 × 2` identity factor matrix for each mode of a `3 × 3 × 3` tensor. -/
def truncId32 (j : Fin 3) :
  Matrix (Fin ((![3, 3, 3] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α => if a.val = α.val then 1 else 0

/-- Diagonal `3 × 3 × 3` rank-`(2, 2, 2)` witness tensor `e_{000} + e_{111}`. -/
def diagTensor3 : Tensor (![3, 3, 3] : Fin 3 → ℕ) :=
  tuckerProd diagCore3 truncId32

lemma diagCore3_gram (j : Fin 3) :
    modeUnfold j diagCore3 * (modeUnfold j diagCore3)ᵀ =
      (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) _ ℝ) := by
  have h0 : modeUnfold 0 diagCore3 * (modeUnfold 0 diagCore3)ᵀ =
    (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 0)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, diagCore3,
        Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl0];
       simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_two])
  have h1 : modeUnfold 1 diagCore3 * (modeUnfold 1 diagCore3)ᵀ =
    (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 1)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, diagCore3,
        Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl1];
       simp [joinIdx, equivCompl1_0, equivCompl1_2, Fin.sum_univ_two])
  have h2 : modeUnfold 2 diagCore3 * (modeUnfold 2 diagCore3)ᵀ =
    (1 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 2)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, diagCore3,
        Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl2];
       simp [joinIdx, equivCompl2_0, equivCompl2_1, Fin.sum_univ_two])
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

lemma truncId32_orth (j : Fin 3) : (truncId32 j)ᵀ * truncId32 j = 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
     simp only [truncId32, Matrix.one_apply]
     change (∑ x : Fin 3, _) = _; rw [Fin.sum_univ_three]; norm_num [Fin.ext_iff])

lemma diagTensor3_mem : diagTensor3 ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) := by
  intro j
  have hUnf : modeUnfold j diagTensor3 =
    truncId32 j * modeUnfold j diagCore3 * (kronCompl j truncId32)ᵀ :=
    modeUnfold_tuckerProd diagCore3 truncId32 j
  have hsurj : Function.Surjective (modeUnfold j diagCore3).mulVecLin := by
    intro v
    refine ⟨(modeUnfold j diagCore3)ᵀ.mulVec v, ?_⟩
    change (modeUnfold j diagCore3).mulVec ((modeUnfold j diagCore3)ᵀ.mulVec v) = v
    rw [Matrix.mulVec_mulVec, diagCore3_gram j, one_smul, Matrix.one_mulVec]
  have hcrk : modeRank j diagCore3 = (![2, 2, 2] : Fin 3 → ℕ) j := by
    rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Fintype.card_fin]
  have hback : modeUnfold j diagCore3 =
    (truncId32 j)ᵀ * modeUnfold j diagTensor3 * kronCompl j truncId32 := by
    rw [hUnf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, truncId32_orth j, Matrix.one_mul,
      Matrix.mul_assoc, kronCompl_transpose_mul_self j truncId32 truncId32_orth, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · rw [modeRank, hUnf]
    exact le_trans (matRank_mul_le_left _ _)
      (le_trans (matRank_mul_le_right _ _) (by rw [← modeRank, hcrk]))
  · rw [← hcrk, modeRank, hback]
    exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)

/-- Orthonormal Tucker decomposition of `diagTensor3`. -/
def diagTD3 : TuckerDecomp (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 :=
  { core := diagCore3
    factor := truncId32
    orthonormal := truncId32_orth
    core_rank := fun j => by
      have hsurj : Function.Surjective (modeUnfold j diagCore3).mulVecLin := by
        intro v
        refine ⟨(modeUnfold j diagCore3)ᵀ.mulVec v, ?_⟩
        change (modeUnfold j diagCore3).mulVec ((modeUnfold j diagCore3)ᵀ.mulVec v) = v
        rw [Matrix.mulVec_mulVec, diagCore3_gram j, one_smul, Matrix.one_mulVec]
      rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
        Fintype.card_fin]
    reconstruct := rfl }


end ComplementaryTheorems
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
