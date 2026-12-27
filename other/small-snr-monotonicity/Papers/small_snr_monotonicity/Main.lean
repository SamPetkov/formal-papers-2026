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

public import Papers.small_snr_monotonicity.Part16

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Main Theorems)

Part 17 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section CounterexampleB_PosDef

/-- Leaf 1 for large-`β` Counterexample B: `bFunc(9/10) > 1` (independent of `ε`). -/
lemma counterexampleB_large_beta_bFunc :
    ∃ β_b > 0, ∀ β : ℝ, 0 < β → β_b ≤ β →
      ∀ ε : ℝ, 1 < bFunc pB (fWeight Mode.I cB αB (GB ε) β) φB (9 / 10) := by
  have hlim_gt1 : 1 < φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by
    dsimp only [φB]; norm_num
  set gap : ℝ := φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 - 1
  have hgap : 0 < gap := sub_pos.mpr hlim_gt1
  let B_b : ℝ := 82
  set R_b : ℝ := Real.sqrt (4 * φB * B_b / gap) + 1
  have hRb : 0 < R_b := by positivity
  have htail_b : φB * (2 * B_b / R_b ^ 2) < gap / 2 := by
    have hR2 : 4 * φB * B_b / gap < R_b ^ 2 := by
      have h1 : Real.sqrt (4 * φB * B_b / gap) < R_b := by dsimp only [R_b]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity [φB_pos])] at h2
    rw [div_lt_iff₀ hgap] at hR2
    rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hRb)]
    nlinarith [φB_pos]
  set ε_b : ℝ := gap / (4 * φB)
  have hεb : 0 < ε_b := by positivity [φB_pos]
  have hβ_b_ev : ∀ᶠ β in atTop, ∀ x y : ℝ, |x| ≤ R_b → |y| ≤ R_b →
      |coneSoftmax 1 β x y - (1 + 2 : ℝ)⁻¹| ≤ ε_b / 400 :=
    coneSoftmax_large_beta (m := 1) le_rfl R_b hRb (ε_b / 400) (by positivity)
  rw [Filter.eventually_atTop] at hβ_b_ev
  obtain ⟨β_b, hβ_b⟩ := hβ_b_ev
  refine ⟨max β_b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β hβ hβ_ge ε => ?_⟩
  have hcs_b := hβ_b β ((le_max_left _ _).trans hβ_ge)
  rw [bFunc_GB_eq ε hβ (by norm_num) (by norm_num)]
  let F : ℝ → ℝ → ℝ := fun x y =>
    ((9 / 10 : ℝ) *
      (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2 -
    ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2
  have hq_cont : Continuous (fun p : ℝ × ℝ =>
      (9 / 10 : ℝ) *
        (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) :=
    (continuous_const.mul (w1_cont β)).div
      (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
        ne_of_gt (by linarith [w1_le_one β p.1 p.2])
  have hq_sq_cont : Continuous (fun p : ℝ × ℝ =>
      ((9 / 10 : ℝ) *
        (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) ^ 2) :=
    hq_cont.pow 2
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hq_sq_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_b := fun x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have h1 : 0 ≤
      (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) :=
      div_nonneg (by linarith) (by linarith)
    have h2 : (9 / 10 : ℝ) *
      (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) ≤ 9 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hc : ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 = 1 / 81 := by norm_num
    dsimp only [F, B_b]; rw [hc, abs_le]; constructor <;> nlinarith
  have hcomp : ∀ x y, |x| ≤ R_b → |y| ≤ R_b → |F x y| ≤ ε_b := fun x y hx hy => by
    have hcs := hcs_b x y hx hy
    have h13 : (1 + 2 : ℝ)⁻¹ = 1 / 3 := by norm_num
    rw [h13] at hcs
    have hs0 := (coneSoftmax1_pos β x y).le
    have hs1 := coneSoftmax1_le_one β x y
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have hw_diff : |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| ≤ 2 * |coneSoftmax 1 β x y - 1 / 3| :=
      by
      have hrew : (coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ) =
        (coneSoftmax 1 β x y + 1 / 3) * (coneSoftmax 1 β x y - 1 / 3) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    set a1 :=
      (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2)
    set a2 := (9 / 10 : ℝ) * (1 / 9 : ℝ) / (1 - (9 / 10 : ℝ) * (1 / 9 : ℝ))
    have ha1_0 : 0 ≤ a1 := div_nonneg (by linarith) (by linarith)
    have ha1_9 : a1 ≤ 9 := by dsimp only [a1]; rw [div_le_iff₀ (by linarith)]; linarith
    have ha2_val : a2 = 1 / 9 := by dsimp only [a2]; norm_num
    have hdiff_a : |a1 - a2| ≤ 10 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := by
      have heq : a1 - a2 = (9 / 10 : ℝ) * ((coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)) /
          ((1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) * (1 - (9 / 10 : ℝ) * (1 / 9 : ℝ))) := by
        dsimp only [a1, a2];
          rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by norm_num))]; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10),
        abs_of_pos (mul_pos (show 0 < 1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 by linarith)
          (show 0 < 1 - (9 / 10 : ℝ) * (1 / 9 : ℝ) by norm_num))]
      calc (9 / 10 : ℝ) * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| /
              ((1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) * (1 - (9 / 10 : ℝ) * (1 / 9 : ℝ)))
          ≤ (9 / 10 : ℝ) * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| / ((1 / 10) * (9 / 10)) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num)
              (mul_le_mul (by linarith) (by norm_num) (by norm_num) (by linarith))
        _ = 10 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := by ring
    dsimp only [F]; change |a1 ^ 2 - a2 ^ 2| ≤ ε_b
    rw [show a1 ^ 2 - a2 ^ 2 = (a1 + a2) * (a1 - a2) by ring, abs_mul,
      abs_of_nonneg (by rw [ha2_val]; linarith only [ha1_0])]
    have h1 : |a1 - a2| ≤ ε_b / 20 := by
      calc |a1 - a2| ≤ 10 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := hdiff_a
        _ ≤ 10 * (2 * |coneSoftmax 1 β x y - 1 / 3|) := by linarith only [hw_diff]
        _ ≤ 10 * (2 * (ε_b / 400)) := by linarith only [hcs]
        _ = ε_b / 20 := by ring
    calc (a1 + a2) * |a1 - a2| ≤ 10 * (ε_b / 20) :=
          mul_le_mul (by rw [ha2_val]; linarith only [ha1_9]) h1 (abs_nonneg _) (by norm_num)
      _ = ε_b / 2 := by ring
      _ ≤ ε_b := by linarith only [hεb]
  have hbd :=
    (gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_b) hεb.le hRb hglob hcomp).1
  have hpg_sq : PolyGrowth 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
      (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) :=
    polyGrowth_of_bounded (M := 81) (continuous_of_prod_fin (0 : Fin 2) 1 hq_sq_cont) (by
      norm_num) fun u => by
      have hw0 := w1_nonneg β (u 0) (u 1)
      have hw1 := w1_le_one β (u 0) (u 1)
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤
        (9 / 10 : ℝ) *
        (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2) :=
        div_nonneg (by linarith) (by linarith)
      have h2 : (9 / 10 : ℝ) *
        (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2) ≤ 9 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith
  have hsub_eq : gaussExpect 2 (fun u => F (u 0) (u 1)) =
      gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
      ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by
    dsimp only [F]; rw [gaussExpect_sub hpg_sq (polyGrowth_const _), gaussExpect_const]
  rw [hsub_eq] at hbd
  have hlow := (abs_le.mp hbd).1
  have hmul := mul_le_mul_of_nonneg_left hlow φB_pos.le
  have hφ_ε : φB * ε_b = gap / 4 := by dsimp only [ε_b]; field_simp [φB_pos.ne']
  have hmul' : -(φB * ε_b) - φB * (2 * B_b / R_b ^ 2) ≤
      φB * gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
      φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by
    have h1 : φB * -(ε_b + 2 * B_b / R_b ^ 2) = -(φB * ε_b) - φB * (2 * B_b / R_b ^ 2) := by ring
    have h2 : φB * (gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
        ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2) =
      φB * gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
      φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by ring
    linarith only [hmul, h1, h2]
  have hgap_def : φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 = 1 + gap := by
    dsimp only [gap]; ring
  dsimp only
  linarith only [hmul', htail_b, hφ_ε, hgap, hgap_def]

/-- Leaf 2 for large-`β` Counterexample B: `|lam0B|, |lam1B| < 1/400` uniformly in `t ∈ [0,
9/10]`. -/
lemma counterexampleB_large_beta_lam :
    ∃ β_l > 0, ∀ β : ℝ, 0 < β → β_l ≤ β →
      ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 10 → |lam0B β t| < 1 / 400 ∧ |lam1B β t| < 1 / 400 := by
  let η_l : ℝ := 1 / 400
  let B_l : ℝ := 20
  set R_l : ℝ := Real.sqrt (24 * B_l / η_l) + 1
  have hRl : 0 < R_l := by positivity
  have htail_l : 6 * B_l / R_l ^ 2 < η_l / 4 := by
    have hR2 : 24 * B_l / η_l < R_l ^ 2 := by
      have h1 : Real.sqrt (24 * B_l / η_l) < R_l := by dsimp only [R_l]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h2
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < η_l)] at hR2
    rw [div_lt_iff₀ (sq_pos_of_pos hRl)]
    dsimp only [B_l, η_l] at hR2 ⊢; linarith
  have hβ_l_ev : ∀ᶠ β in atTop, ∀ x y : ℝ, |x| ≤ R_l → |y| ≤ R_l →
      |coneSoftmax 1 β x y - (1 + 2 : ℝ)⁻¹| ≤ η_l / 2000 :=
    coneSoftmax_large_beta (m := 1) le_rfl R_l hRl (η_l / 2000) (by positivity)
  rw [Filter.eventually_atTop] at hβ_l_ev
  obtain ⟨β_l, hβ_l⟩ := hβ_l_ev
  refine ⟨max β_l 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β _ hβ_ge t ht0 ht9 => ?_⟩
  have hcs_l := hβ_l β ((le_max_left _ _).trans hβ_ge)
  let c_t : ℝ := (1 / 9 : ℝ) / (1 - t * (1 / 9 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x y =>
    (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) - c_t
  have htw_le : ∀ x y, t * (coneSoftmax 1 β x y) ^ 2 ≤ 9 / 10 := fun x y =>
    (mul_le_mul ht9 (w1_le_one β x y) (w1_nonneg β x y) (by norm_num)).trans (by norm_num)
  have htc_le : t * (1 / 9 : ℝ) ≤ 1 / 10 := by linarith
  have hqt_cont : Continuous (fun p : ℝ × ℝ =>
      (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - t * (coneSoftmax 1 β p.1 p.2) ^ 2)) :=
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by linarith [htw_le p.1 p.2])
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hqt_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_l := fun x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have htw := htw_le x y
    have h1 : 0 ≤ (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) :=
      div_nonneg hw0 (by linarith)
    have h2 : (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ c_t := div_nonneg (by norm_num) (by linarith only [htc_le])
    have h4 : c_t ≤ 10 := by
      dsimp only [c_t]; rw [div_le_iff₀ (by linarith only [htc_le])]; linarith only [htc_le]
    dsimp only [F, B_l]; rw [abs_le]; constructor <;> linarith
  have hcomp : ∀ x y, |x| ≤ R_l → |y| ≤ R_l → |F x y| ≤ η_l / 8 := fun x y hx hy => by
    have hcs := hcs_l x y hx hy
    have h13 : (1 + 2 : ℝ)⁻¹ = 1 / 3 := by norm_num
    rw [h13] at hcs
    have hs0 := (coneSoftmax1_pos β x y).le
    have hs1 := coneSoftmax1_le_one β x y
    have htw := htw_le x y
    have hw_diff : |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| ≤ 2 * |coneSoftmax 1 β x y - 1 / 3| :=
      by
      have hrew : (coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ) =
        (coneSoftmax 1 β x y + 1 / 3) * (coneSoftmax 1 β x y - 1 / 3) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hd1 : 1 / 10 ≤ 1 - t * (coneSoftmax 1 β x y) ^ 2 := by linarith only [htw]
    have hd2 : 1 / 10 ≤ 1 - t * (1 / 9 : ℝ) := by linarith only [htc_le]
    have heq : F x y = ((coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)) /
        ((1 - t * (coneSoftmax 1 β x y) ^ 2) * (1 - t * (1 / 9 : ℝ))) := by
      dsimp only [F, c_t];
        rw [div_sub_div _ _ (ne_of_gt (by linarith only [hd1])) (ne_of_gt (by
        linarith only [hd2]))]; ring
    rw [heq, abs_div,
      abs_of_pos (mul_pos (show 0 <
      1 - t * (coneSoftmax 1 β x y) ^ 2 by linarith only [hd1]) (show 0 <
      1 - t * (1 / 9 : ℝ) by linarith only [hd2]))]
    calc |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| /
            ((1 - t * (coneSoftmax 1 β x y) ^ 2) * (1 - t * (1 / 9 : ℝ)))
        ≤ |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| / ((1 / 10) * (1 / 10)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by
            norm_num) (mul_le_mul hd1 hd2 (by norm_num) (by linarith only [hd1]))
      _ = 100 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := by ring
      _ ≤ 200 * |coneSoftmax 1 β x y - 1 / 3| := by linarith only [hw_diff]
      _ ≤ 200 * (η_l / 2000) := by linarith only [hcs]
      _ ≤ η_l / 8 := by dsimp only [η_l]; norm_num
  have hbd := gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_l) (by
    positivity : (0 : ℝ) ≤ η_l / 8) hRl hglob hcomp
  have hpg_r :
    PolyGrowth 2 (fun u =>
    (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) :=
    polyGrowth_of_bounded (M := 10) (continuous_of_prod_fin (0 : Fin 2) 1 hqt_cont) (by
      norm_num) fun u => by
      have hw0 := w1_nonneg β (u 0) (u 1)
      have hw1 := w1_le_one β (u 0) (u 1)
      have htw := htw_le (u 0) (u 1)
      rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), div_le_iff₀ (by linarith)]; linarith
  have hzero_j : ∀ j : Fin 2, gaussExpect 2 (fun u => c_t * ((u j) ^ 2 - 1)) = 0 := fun j => by
    have hpg_j : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u j) ^ 2 - 1) :=
      polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q :=
        2) j)) (polyGrowth_const 1)
    rw [gaussExpect_const_mul c_t hpg_j,
      gaussExpect_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q :=
        2) j)) (polyGrowth_const 1),
      gaussExpect_coord_sq j, gaussExpect_const]; ring
  have heq0 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1)) = lam0B β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 0) ^ 2 - 1) =
        ((coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) *
          ((u 0) ^ 2 - 1) -
        c_t * ((u 0) ^ 2 - 1) := fun u => by dsimp only [F]; ring
    rw [gaussExpect_congr hrew, gaussExpect_sub
      (polyGrowth_mul hpg_r (polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
        2) 0)) (polyGrowth_const 1)))
      (polyGrowth_const_mul c_t (polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
        2) 0)) (polyGrowth_const 1))),
      hzero_j 0, sub_zero]; rfl
  have heq1 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1)) = lam1B β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 1) ^ 2 - 1) =
        ((coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) *
          ((u 1) ^ 2 - 1) -
        c_t * ((u 1) ^ 2 - 1) := fun u => by dsimp only [F]; ring
    rw [gaussExpect_congr hrew, gaussExpect_sub
      (polyGrowth_mul hpg_r (polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q :=
        2) 1)) (polyGrowth_const 1)))
      (polyGrowth_const_mul c_t (polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q :=
        2) 1)) (polyGrowth_const 1))),
      hzero_j 1, sub_zero]; rfl
  rw [heq0] at hbd
  rw [heq1] at hbd
  exact ⟨by linarith [hbd.2.1], by linarith [hbd.2.2]⟩

/-- **Strictly Positive-Definite Non-Degenerate Refutation for `O_I`:**
There exists a strictly positive-definite feasible Gram matrix `G ≻ 0` (realized with distinct
orthonormal parameters `x_j` and nonzero class mean `μ_1 ≠ 0`) with `C, k ≥ 1`, `p_b > 0`,
`∑ p_b = 1`, `φ > 0` that refutes BOTH the small-SNR no-outlier regime AND SNR-monotonicity
for `O_I`. -/
theorem disproof_O_I_posDef :
    ∃ (C k : ℕ) (p : Fin k → ℝ) (c : Fin k → Fin C) (α : Fin C) (φ : ℝ)
      (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
      (hp_pos : ∀ b, 0 < p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ),
      1 ≤ C ∧ 1 ≤ k ∧ IsFeasibleGram G ∧ IsPosDefMat G ∧
      (∃ (d : ℕ) (x : Matrix (Fin d) (Fin C) ℝ) (μ : Matrix (Fin d) (Fin k) ℝ),
        G = (joinCols x μ)ᵀ * joinCols x μ ∧ ∀ b, (fun r => μ r b) ≠ 0) ∧
      (∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
        (effectiveRightOutliers Mode.I p c α φ β G (fun b =>
          (hp_pos b).le) hp_sum hφ hβ).Nonempty) ∧
      (¬ ∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
        effectiveRightOutliers Mode.I p c α φ β G (fun b => (hp_pos b).le) hp_sum hφ hβ = ∅) ∧
      (∃ β₁ β₂ : ℝ, ∃ (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂), β₁ < β₂ ∧
        (effectiveRightOutliers Mode.I p c α φ β₁ G (fun b =>
          (hp_pos b).le) hp_sum hφ hβ₁).Nonempty ∧
        effectiveRightOutliers Mode.I p c α φ β₂ G (fun b => (hp_pos b).le) hp_sum hφ hβ₂ = ∅) := by
  obtain ⟨β_b, hβ_b, hb_prop⟩ := counterexampleB_large_beta_bFunc
  obtain ⟨β_l, hβ_l, hl_prop⟩ := counterexampleB_large_beta_lam
  set β₂ : ℝ := max β_b β_l
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ_b (le_max_left _ _)
  set ε : ℝ := (10000 * (Real.sqrt β₂ + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hB9 : 1 < bFunc pB (fWeight Mode.I cB αB (GB ε) β₂) φB (9 / 10) :=
    hb_prop β₂ hβ₂ (le_max_left _ _) ε
  have hlam_small : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 10 → |lam0B β₂ t| < 1 / 400 ∧ |lam1B β₂ t| < 1 / 400 :=
    hl_prop β₂ hβ₂ (le_max_right _ _)
  have hempty_β₂ :
    effectiveRightOutliers Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂ = ∅ := by
    have hβε2 : β₂ * ε ^ 2 ≤ 1 / 100000000 := by
      have h1 : Real.sqrt β₂ * ε ≤ 1 / 10000 := by
        dsimp only [ε]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.sqrt_nonneg β₂]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt hβ₂.le] at h2
      norm_num at h2 ⊢; exact h2
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx_mem
    have hx_gt :
      sSup (effectiveBulkLaw Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂).support <
      x := hx_mem.2.2
    have hbdd :=
      (effectiveBulkLaw_support_bounded Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂).1
    set t :=
      -(effectiveBulkLaw Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂).stieltjesReal x
      / (β₂ * φB)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr
      ((effectiveBulkLaw Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos
        hβ₂).stieltjesReal_neg hbdd hx_gt))
      (mul_pos hβ₂ φB_pos)
    have ht_lt9 : t < 9 / 10 :=
      effectiveBulkLaw_t_lt_of_bFunc_gt_one Mode.I pB cB αB φB β₂ (9 / 10) (9 / 10) (GB ε)
      pB_nonneg pB_sum φB_pos hβ₂ (by norm_num) (by norm_num)
      (fun b g => by linarith [fWeight_le_one Mode.I cB αB (GB ε) β₂ b g]) hB9 x hx_gt
    have hdet0 := (mem_effectiveRightOutliers_iff_det_delta Mode.I pB cB αB φB β₂ x (9 / 10) (GB ε)
      pB_nonneg pB_sum φB_pos hβ₂ hx_gt (by norm_num)
      (fun b g => by change t * fWeight Mode.I cB αB (GB ε) β₂ b g ≤ 9 / 10
                     exact (mul_le_mul ht_lt9.le (fWeight_le_one Mode.I cB αB (GB ε) β₂ b g)
                       (fWeight_nonneg Mode.I cB αB (GB ε) β₂ b g) (by norm_num)).trans (by
                         norm_num))).mp hx_mem
    rw [det_counterexampleB hε hβ₂ ht_pos.le (by linarith)] at hdet0
    obtain ⟨hl0, hl1⟩ := hlam_small t ht_pos.le ht_lt9.le
    obtain ⟨halp0, halp1, hgam⟩ :=
      alp0B_gam0B_bounds (β := β₂) (t := t) (c₀ := 9 / 10) ht_pos.le ht_lt9.le (by norm_num)
    have hφt_le : φB * t ≤ 90 := by dsimp only [φB]; linarith
    have ha0 : 3 / 4 < 1 - φB * t * lam0B β₂ t := by
      have : |φB * t * lam0B β₂ t| < 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos φB_pos, abs_of_pos ht_pos]
        have h1 : (φB * t) * |lam0B β₂ t| ≤ 90 * |lam0B β₂ t| :=
          mul_le_mul_of_nonneg_right hφt_le (abs_nonneg _)
        linarith
      linarith [(abs_lt.mp this).2]
    have ha1 : 3 / 4 < 1 - φB * t * lam1B β₂ t := by
      have : |φB * t * lam1B β₂ t| < 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos φB_pos, abs_of_pos ht_pos]
        have h1 : (φB * t) * |lam1B β₂ t| ≤ 90 * |lam1B β₂ t| :=
          mul_le_mul_of_nonneg_right hφt_le (abs_nonneg _)
        linarith
      linarith [(abs_lt.mp this).2]
    have ha3 : 3 / 4 < 1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t := by
      have halp10 : alp0B β₂ t ≤ 10 := by norm_num at halp1; exact halp1
      have h1 : (β₂ * ε ^ 2) * alp0B β₂ t ≤ (1 / 100000000) * 10 :=
        mul_le_mul hβε2 halp10 halp0 (by norm_num)
      have h2 : (φB * t) * ((β₂ * ε ^ 2) * alp0B β₂ t) ≤ 90 * ((1 / 100000000) * 10) :=
        mul_le_mul hφt_le h1 (by positivity) (by norm_num)
      linarith [show φB * t * β₂ * ε ^ 2 * alp0B β₂ t =
        (φB * t) * ((β₂ * ε ^ 2) * alp0B β₂ t) by ring]
    have hc2 : (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2 < 1 / 4 := by
      have hgam20 : |gam0B β₂ t| ≤ 20 := by norm_num at hgam; exact hgam
      have hgam_sq : (gam0B β₂ t) ^ 2 ≤ 400 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hgam20 2
        rw [sq_abs] at this; norm_num at this; exact this
      have hφt2 : (φB * t) ^ 2 ≤ 8100 := by
        have := pow_le_pow_left₀ (mul_nonneg φB_pos.le ht_pos.le) hφt_le 2
        norm_num at this; exact this
      have h1 : (β₂ * ε ^ 2) * (gam0B β₂ t) ^ 2 ≤ (1 / 100000000) * 400 :=
        mul_le_mul hβε2 hgam_sq (sq_nonneg _) (by norm_num)
      have h2 : (φB * t) ^ 2 * ((β₂ * ε ^ 2) * (gam0B β₂ t) ^ 2) ≤ 8100 * ((1 / 100000000) * 400) :=
        mul_le_mul hφt2 h1 (by positivity) (by norm_num)
      linarith [show (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2 =
        (φB * t) ^ 2 * ((β₂ * ε ^ 2) * (gam0B β₂ t) ^ 2) by ring]
    have hblock : 0 < (1 - φB * t * lam0B β₂ t) * (1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t) -
        (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2 := by
      have hprod : (3 / 4 : ℝ) * (3 / 4) <
        (1 - φB * t * lam0B β₂ t) * (1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t) :=
        mul_lt_mul'' ha0 ha3 (by norm_num) (by norm_num)
      linarith
    have hpos_det : 0 < (1 - φB * t * lam1B β₂ t) *
        ((1 - φB * t * lam0B β₂ t) * (1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t) -
          (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2) := mul_pos (by linarith) hblock
    linarith
  obtain ⟨β₀, hβ₀, hsmall⟩ := counterexampleB_small_beta_nonempty hε
  refine ⟨3, 1, pB, cB, αB, φB, GB ε, pB_pos, pB_sum, φB_pos, by omega, by omega,
    isFeasibleGram_GB ε, isPosDefMat_GB hε, ⟨4, xB, μB ε, GB_eq_gram ε, μB_col_ne_zero hε⟩,
    ⟨β₀, hβ₀, hsmall⟩, ?_, ?_⟩
  · rintro ⟨β₁, hβ₁, hempty⟩
    set β := min β₀ β₁ / 2
    have hβ_pos : 0 < β := by dsimp only [β]; positivity [lt_min hβ₀ hβ₁]
    have hne := hsmall β hβ_pos (by dsimp only [β]; linarith [min_le_left β₀ β₁])
    have he := hempty β hβ_pos (by dsimp only [β]; linarith [min_le_right β₀ β₁])
    rw [he] at hne; exact Set.not_nonempty_empty hne
  · set β₁ := min β₀ β₂ / 2
    have hβ₁ : 0 < β₁ := by dsimp only [β₁]; positivity [lt_min hβ₀ hβ₂]
    exact ⟨β₁, β₂, hβ₁, hβ₂, by dsimp only [β₁]; linarith [min_le_right β₀ β₂],
      hsmall β₁ hβ₁ (by dsimp only [β₁]; linarith [min_le_left β₀ β₂]), hempty_β₂⟩

end CounterexampleB_PosDef

end SolveAll.SmallSNRMonotonicity


end

end Papers.small_snr_monotonicity
