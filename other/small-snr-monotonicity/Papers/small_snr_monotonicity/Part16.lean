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

public import Papers.small_snr_monotonicity.Part15

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 16)

Part 16 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section CounterexampleA

/-- Leaf 2 for large-`β` Counterexample A: `|lam0A|, |lam1A| < 1/160` uniformly in `t ∈ [0, 3]`. -/
lemma counterexampleA_large_beta_lam (M : Mode) :
    ∃ β_l > 0, ∀ β : ℝ, 0 < β → β_l ≤ β →
      ∀ t : ℝ, 0 ≤ t → t ≤ 3 → |lam0A M β t| < 1 / 160 ∧ |lam1A M β t| < 1 / 160 := by
  let c_inf : ℝ := modeWeight M (1 / 4)
  have hc_inf_0 : 0 ≤ c_inf := modeWeight_nonneg M (by norm_num) (by norm_num)
  have hc_inf_4 : c_inf ≤ 1 / 4 := modeWeight_le_quarter M (by norm_num) (by norm_num)
  let η_l : ℝ := 1 / 160
  let B_l : ℝ := 2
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
      |coneSoftmax 2 β x y - (2 + 2 : ℝ)⁻¹| ≤ η_l / 256 :=
    coneSoftmax_large_beta (m := 2) (by norm_num) R_l hRl (η_l / 256) (by positivity)
  rw [Filter.eventually_atTop] at hβ_l_ev
  obtain ⟨β_l, hβ_l⟩ := hβ_l_ev
  refine ⟨max β_l 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β _ hβ_ge t ht0 ht3 => ?_⟩
  have hcs_l := hβ_l β ((le_max_left _ _).trans hβ_ge)
  let c_t : ℝ := c_inf / (1 - t * c_inf)
  let F : ℝ → ℝ → ℝ := fun x y =>
    modeWeight M (coneSoftmax 2 β x y) / (1 - t * modeWeight M (coneSoftmax 2 β x y)) - c_t
  have htw_le : ∀ x y, t * modeWeight M (coneSoftmax 2 β x y) ≤ 3 / 4 := fun x y =>
    (mul_le_mul ht3 (modeWeight_cone2_le_quarter M β x y) (modeWeight_cone2_nonneg M β x y) (by
      norm_num)).trans (by norm_num)
  have htc_le : t * c_inf ≤ 3 / 4 :=
    (mul_le_mul ht3 hc_inf_4 hc_inf_0 (by norm_num)).trans (by norm_num)
  have hqt_cont : Continuous (fun p : ℝ × ℝ =>
      modeWeight M (coneSoftmax 2 β p.1 p.2) / (1 - t * modeWeight M (coneSoftmax 2 β p.1 p.2))) :=
    (modeWeight_cone2_cont M β).div
      (continuous_const.sub (continuous_const.mul (modeWeight_cone2_cont M β))) fun p =>
      ne_of_gt (by linarith [htw_le p.1 p.2])
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hqt_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_l := fun x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    have htw := htw_le x y
    have h1 : 0 ≤
      modeWeight M (coneSoftmax 2 β x y) / (1 - t * modeWeight M (coneSoftmax 2 β x y)) :=
      div_nonneg hw0 (by linarith)
    have h2 : modeWeight M (coneSoftmax 2 β x y) / (1 - t * modeWeight M (coneSoftmax 2 β x y)) ≤
      1 := by
      rw [div_le_one (by linarith)]; linarith
    have h3 : 0 ≤ c_t := div_nonneg hc_inf_0 (by linarith)
    have h4 : c_t ≤ 1 := by dsimp only [c_t]; rw [div_le_one (by linarith)]; linarith
    dsimp only [F, B_l]; rw [abs_le]; constructor <;> linarith
  have hcomp : ∀ x y, |x| ≤ R_l → |y| ≤ R_l → |F x y| ≤ η_l / 8 := fun x y hx hy => by
    have hcs := hcs_l x y hx hy
    have h22 : (2 + 2 : ℝ)⁻¹ = 1 / 4 := by norm_num
    rw [h22] at hcs
    have htw := htw_le x y
    have hw_diff := modeWeight_lipschitz M (s₂ := 1 / 4) (coneSoftmax2_pos β x y).le
      ((coneSoftmax2_le_half β x y).trans (by norm_num)) (by norm_num) (by norm_num)
    have hd1 : 1 / 4 ≤ 1 - t * modeWeight M (coneSoftmax 2 β x y) := by linarith
    have hd2 : 1 / 4 ≤ 1 - t * c_inf := by linarith
    have heq : F x y = (modeWeight M (coneSoftmax 2 β x y) - c_inf) /
        ((1 - t * modeWeight M (coneSoftmax 2 β x y)) * (1 - t * c_inf)) := by
      dsimp only [F, c_t]; rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))];
        ring
    rw [heq, abs_div,
      abs_of_pos (mul_pos (show 0 <
      1 - t * modeWeight M (coneSoftmax 2 β x y) by linarith) (show 0 < 1 - t * c_inf by linarith))]
    calc |modeWeight M (coneSoftmax 2 β x y) - c_inf| /
            ((1 - t * modeWeight M (coneSoftmax 2 β x y)) * (1 - t * c_inf))
        ≤ |modeWeight M (coneSoftmax 2 β x y) - c_inf| / ((1 / 4) * (1 / 4)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by
            norm_num) (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
      _ = 16 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| := by ring
      _ ≤ 32 * |coneSoftmax 2 β x y - 1 / 4| := by linarith
      _ ≤ 32 * (η_l / 256) := by linarith
      _ = η_l / 8 := by ring
  have hbd := gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_l) (by
    positivity : (0 : ℝ) ≤ η_l / 8) hRl hglob hcomp
  have hpg_r : PolyGrowth 2 (fun u => modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
      (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) :=
    polyGrowth_of_bounded (M := 1)
      (continuous_of_prod_fin (0 : Fin 2) 1 hqt_cont)
      zero_le_one fun u => by
        have hw0 := modeWeight_cone2_nonneg M β (u 0) (u 1)
        have hw4 := modeWeight_cone2_le_quarter M β (u 0) (u 1)
        have htw := htw_le (u 0) (u 1)
        rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), div_le_one (by linarith)]; linarith
  have hzero_j : ∀ j : Fin 2, gaussExpect 2 (fun u => c_t * ((u j) ^ 2 - 1)) = 0 := fun j => by
    have hpg_j : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u j) ^ 2 - 1) :=
      polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q := 2) j))
        (polyGrowth_const 1)
    rw [gaussExpect_const_mul c_t hpg_j,
      gaussExpect_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q := 2) j))
        (polyGrowth_const 1),
      gaussExpect_coord_sq j, gaussExpect_const]; ring
  have heq0 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1)) = lam0A M β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 0) ^ 2 - 1) =
        (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
          (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) * ((u 0) ^ 2 - 1) -
        c_t * ((u 0) ^ 2 - 1) := fun u => by dsimp only [F]; ring
    rw [gaussExpect_congr hrew, gaussExpect_sub
      (polyGrowth_mul hpg_r (polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
        2) 0)) (polyGrowth_const 1)))
      (polyGrowth_const_mul c_t (polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
        2) 0)) (polyGrowth_const 1))),
      hzero_j 0, sub_zero]; rfl
  have heq1 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1)) = lam1A M β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 1) ^ 2 - 1) =
        (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
          (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) * ((u 1) ^ 2 - 1) -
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

/-- Large-`β` outlier emptiness for Counterexample A (both `Mode.H` and `Mode.I`). -/
lemma counterexampleA_large_beta_empty (M : Mode) :
    ∃ β₂ > 0, ∀ β : ℝ, (hβ : 0 < β) → β₂ ≤ β →
      effectiveRightOutliers M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ = ∅ := by
  obtain ⟨β_b, hβ_b, hb_prop⟩ := counterexampleA_large_beta_bFunc M
  obtain ⟨β_l, hβ_l, hl_prop⟩ := counterexampleA_large_beta_lam M
  refine ⟨max β_b β_l, lt_of_lt_of_le hβ_b (le_max_left _ _), fun β hβ hβ_ge => ?_⟩
  have hB3 := hb_prop β hβ ((le_max_left _ _).trans hβ_ge)
  have hlam_small := hl_prop β hβ ((le_max_right _ _).trans hβ_ge)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx_mem
  have hx_gt : sSup (effectiveBulkLaw M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).support < x :=
    hx_mem.2.2
  have hbdd := (effectiveBulkLaw_support_bounded M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).1
  set t := -(effectiveBulkLaw M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).stieltjesReal x /
    (β * φA)
  have ht_pos : 0 < t :=
    div_pos
    (neg_pos.mpr
    ((effectiveBulkLaw M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).stieltjesReal_neg hbdd hx_gt))
    (mul_pos hβ φA_pos)
  have ht_lt3 : t < 3 := effectiveBulkLaw_t_lt_of_bFunc_gt_one M pA cA αA φA β 3 (3 / 4) GA
    pA_nonneg pA_sum φA_pos hβ (by norm_num) (by norm_num)
    (fun b g => by
      fin_cases b
      change 3 * fWeight M cA αA GA β 0 g ≤ 3 / 4
      linarith [fWeight_GA_le_quarter M hβ g]) hB3 x hx_gt
  have hdet0 := (mem_effectiveRightOutliers_iff_det_delta M pA cA αA φA β x (3 / 4) GA
    pA_nonneg pA_sum φA_pos hβ hx_gt (by norm_num)
    (fun b g => by fin_cases b; change t * fWeight M cA αA GA β 0 g ≤ 3 / 4
                   exact (mul_le_mul ht_lt3.le (fWeight_GA_le_quarter M hβ g)
                     (fWeight_nonneg M cA αA GA β 0 g) (by norm_num)).trans (by
                     norm_num))).mp hx_mem
  rw [det_counterexampleA M hβ ht_pos.le (by linarith)] at hdet0
  obtain ⟨hl0, hl1⟩ := hlam_small t ht_pos.le ht_lt3.le
  have hfac0 : 0 < 1 - φA * t * lam0A M β t := by
    have : |φA * t * lam0A M β t| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos φA_pos, abs_of_pos ht_pos]
      have h1 : φA * t ≤ 75 := by dsimp only [φA]; linarith
      nlinarith [abs_nonneg (lam0A M β t)]
    linarith [(abs_lt.mp this).2]
  have hfac1 : 0 < 1 - φA * t * lam1A M β t := by
    have : |φA * t * lam1A M β t| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos φA_pos, abs_of_pos ht_pos]
      have h1 : φA * t ≤ 75 := by dsimp only [φA]; linarith
      nlinarith [abs_nonneg (lam1A M β t)]
    linarith [(abs_lt.mp this).2]
  nlinarith

/-- **Main Refutation Theorem (All Four Claims):**
There exists a single feasible problem instance `(C, k, p, c, α, φ, G)` with `C, k ≥ 1`,
`p_b > 0`, `∑ p_b = 1`, `φ > 0`, and `IsFeasibleGram G` that simultaneously refutes BOTH
the small-SNR no-outlier regime AND monotonicity of right-outlier existence in `β`, for BOTH
the Hessian mode `Mode.H` (`O_H`) and the Fisher/gradient-covariance mode `Mode.I` (`O_I`). -/
theorem disproof_all_four :
    ∃ (C k : ℕ) (p : Fin k → ℝ) (c : Fin k → Fin C) (α : Fin C) (φ : ℝ)
      (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
      (hp_pos : ∀ b, 0 < p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ),
      1 ≤ C ∧ 1 ≤ k ∧ IsFeasibleGram G ∧
      ∀ M : Mode,
        (∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
          (effectiveRightOutliers M p c α φ β G (fun b => (hp_pos b).le) hp_sum hφ hβ).Nonempty) ∧
        (¬ ∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
          effectiveRightOutliers M p c α φ β G (fun b => (hp_pos b).le) hp_sum hφ hβ = ∅) ∧
        (∃ β₁ β₂ : ℝ, ∃ (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂), β₁ < β₂ ∧
          (effectiveRightOutliers M p c α φ β₁ G (fun b => (hp_pos b).le) hp_sum hφ hβ₁).Nonempty ∧
          effectiveRightOutliers M p c α φ β₂ G (fun b => (hp_pos b).le) hp_sum hφ hβ₂ = ∅) := by
  refine ⟨4, 1, pA, cA, αA, φA, GA, pA_pos, pA_sum, φA_pos, by omega, by omega, isFeasibleGram_GA,
    fun M => ?_⟩
  obtain ⟨β₀, hβ₀, hsmall⟩ := counterexampleA_small_beta_nonempty M
  obtain ⟨β₂, hβ₂, hlarge⟩ := counterexampleA_large_beta_empty M
  refine ⟨⟨β₀, hβ₀, hsmall⟩, ?_, ?_⟩
  · rintro ⟨β₁, hβ₁, hempty⟩
    set β := min β₀ β₁ / 2
    have hβ_pos : 0 < β := by dsimp only [β]; positivity [lt_min hβ₀ hβ₁]
    have hne := hsmall β hβ_pos (by dsimp only [β]; linarith [min_le_left β₀ β₁])
    have he := hempty β hβ_pos (by dsimp only [β]; linarith [min_le_right β₀ β₁])
    rw [he] at hne; exact Set.not_nonempty_empty hne
  · set β₁ := min β₀ β₂ / 2
    have hβ₁ : 0 < β₁ := by dsimp only [β₁]; positivity [lt_min hβ₀ hβ₂]
    exact ⟨β₁, β₂, hβ₁, hβ₂, by dsimp only [β₁]; linarith [min_le_right β₀ β₂],
      hsmall β₁ hβ₁ (by dsimp only [β₁]; linarith [min_le_left β₀ β₂]),
      hlarge β₂ hβ₂ le_rfl⟩

end CounterexampleA

/-! ## Section 9: Non-Degenerate Strictly Positive-Definite Counterexample B
(`disproof_O_I_posDef`) -/

section CounterexampleB_PosDef

/-- Concrete Counterexample B data: `C = 3, k = 1, p = ![1], c = ![1], α = 0, φ = 100`. -/
def pB : Fin 1 → ℝ := fun _ => 1
/-- Auxiliary definition `cB`. -/
def cB : Fin 1 → Fin 3 := fun _ => ⟨1, by decide⟩
/-- Auxiliary definition `αB`. -/
def αB : Fin 3 := 0
/-- Auxiliary definition `φB`. -/
def φB : ℝ := 100

/-- Auxiliary definition `xB`. -/
def xB : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Auxiliary definition `μB`. -/
def μB (ε : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![0], ![0], ![0], ![ε]]

/-- Auxiliary definition `GB`. -/
def GB (ε : ℝ) : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ :=
  Matrix.diagonal ![1, 1, 1, ε ^ 2]

lemma pB_pos : ∀ b : Fin 1, 0 < pB b := fun _ => zero_lt_one
lemma pB_nonneg : ∀ b : Fin 1, 0 ≤ pB b := fun _ => zero_le_one
lemma pB_sum : ∑ b : Fin 1, pB b = 1 := by simp [pB]
lemma φB_pos : 0 < φB := by norm_num [φB]

lemma GB_eq_gram (ε : ℝ) : GB ε = (joinCols xB (μB ε))ᵀ * joinCols xB (μB ε) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GB, joinCols, xB, μB, Matrix.mul_apply, Fin.sum_univ_four, sq]

lemma isFeasibleGram_GB (ε : ℝ) : IsFeasibleGram (GB ε) :=
  ⟨4, xB, μB ε, GB_eq_gram ε⟩

lemma μB_col_ne_zero {ε : ℝ} (hε : 0 < ε) (b : Fin 1) : (fun r : Fin 4 => μB ε r b) ≠ 0 := by
  fin_cases b
  intro h0
  have h3 := congrFun h0 ⟨3, by decide⟩
  simp [μB] at h3
  linarith

lemma isPosDefMat_GB {ε : ℝ} (hε : 0 < ε) : IsPosDefMat (GB ε) := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [GB]
  · have hq : v ⬝ᵥ (GB ε *ᵥ v) = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + ε ^ 2 * (v 3) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, GB]; ring
    rw [hq]
    have hex : ∃ i : Fin 4, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    have h0 : 0 ≤ (v 0) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ε ^ 2 * (v 3) ^ 2 := by positivity
    fin_cases i
    · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi; linarith
    · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi; linarith
    · have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hi; linarith
    · have : 0 < ε ^ 2 * (v 3) ^ 2 := mul_pos (sq_pos_of_pos hε) (sq_pos_of_ne_zero hi); linarith

lemma topLeftBlock_GB (ε : ℝ) : topLeftBlock (GB ε) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [topLeftBlock, GB, idxX]

lemma psdSqrt_topLeftBlock_GB (ε : ℝ) : psdSqrt (topLeftBlock (GB ε)) = 1 := by
  rw [topLeftBlock_GB]
  have h1psd : IsPsd (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine ⟨Matrix.isSymm_one, fun v => ?_⟩
    have : v ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      simp [dotProduct, Matrix.one_mulVec, Fin.sum_univ_three]; ring
    rw [this]; positivity
  rw [psdSqrt_eq_iff h1psd h1psd, Matrix.mul_one]

lemma psdSqrt_GB {ε : ℝ} (hε : 0 < ε) :
    psdSqrt (GB ε) = Matrix.diagonal ![1, 1, 1, ε] := by
  have hGpsd : IsPsd (GB ε) := isPsd_of_isFeasibleGram (isFeasibleGram_GB ε)
  have hRpsd : IsPsd (Matrix.diagonal (![1, 1, 1, ε] : Fin 4 → ℝ)) := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have : v ⬝ᵥ (Matrix.diagonal (![1, 1, 1, ε] : Fin 4 → ℝ) *ᵥ v) =
          (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + ε * (v 3) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [this]; positivity
  rw [psdSqrt_eq_iff hGpsd hRpsd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GB, Matrix.mul_apply, Fin.sum_univ_four, sq]

lemma muColX_GB (ε : ℝ) (i : Fin 3) : muColX (GB ε) (0 : Fin 1) i = 0 := by
  fin_cases i <;> simp [muColX, GB, idxX, idxMu]

/-- Explicit 4×4 orthogonal change of coordinates for Counterexample B. -/
noncomputable def QB : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![2 / Real.sqrt 6, 0, 1 / Real.sqrt 3, 0],
  ![-(1 / Real.sqrt 6), 1 / Real.sqrt 2, 1 / Real.sqrt 3, 0],
  ![-(1 / Real.sqrt 6), -(1 / Real.sqrt 2), 1 / Real.sqrt 3, 0],
  ![0, 0, 0, 1]
]

lemma QB_orth : QBᵀ * QB = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp only [QB, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.transpose_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [h2ne, h3ne, h6ne]; nlinarith [hs2, hs3, hs6])

lemma QB_mulVec_muCol {ε : ℝ} (hε : 0 < ε) :
    QBᵀ *ᵥ (fun i : Fin 4 => psdSqrt (GB ε) i (idxMu (0 : Fin 1))) = ![0, 0, 0, ε] := by
  ext i
  rw [psdSqrt_GB hε]
  fin_cases i <;> simp [QB, Matrix.mulVec, dotProduct, Fin.sum_univ_four, idxMu]

/-- Exact softmax reduction for Counterexample B under `g = QB *ᵥ u`. -/
lemma softmax_GB_QB (ε : ℝ) {β : ℝ} (hβ : 0 < β) (u : Fin 4 → ℝ) :
    softmax αB (softmaxArg (GB ε) β 0 (QB *ᵥ u)) = coneSoftmax 1 β (u 0) (u 1) := by
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2β : Real.sqrt (2 * β) = Real.sqrt 2 * Real.sqrt β := Real.sqrt_mul (by norm_num) β
  set z0 := (2 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 3) * u 2
  set z1 := -(1 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  set z2 := -(1 / Real.sqrt 6) * u 0 - (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  have harg : ∀ j : Fin 3, softmaxArg (GB ε) β 0 (QB *ᵥ u) j =
      (match j with | ⟨0, _⟩ => z0 | ⟨1, _⟩ => z1 | ⟨2, _⟩ => z2) / Real.sqrt β := by
    intro j
    unfold softmaxArg
    rw [muColX_GB, zero_add, psdSqrt_topLeftBlock_GB, Matrix.one_mulVec]
    congr 1
    fin_cases j <;>
      simp [headX, idxX, QB, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0, z1, z2]
    ring
  unfold softmax αB
  rw [Fin.sum_univ_three, harg 0, harg 1, harg 2]
  have hpos := rexp_pos (z0 / Real.sqrt β)
  have hdiff1 : z1 / Real.sqrt β - z0 / Real.sqrt β =
    -(Real.sqrt 3 * u 0 - u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z1]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  have hdiff2 : z2 / Real.sqrt β - z0 / Real.sqrt β =
    -(Real.sqrt 3 * u 0 + u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z2]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  unfold coneSoftmax
  rw [← hdiff1, ← hdiff2, rexp_sub, rexp_sub]
  have hden : 1 + rexp (z1 / Real.sqrt β) / rexp (z0 / Real.sqrt β) +
      rexp (z2 / Real.sqrt β) / rexp (z0 / Real.sqrt β) ≠ 0 := by
    have := rexp_pos (z1 / Real.sqrt β)
    have := rexp_pos (z2 / Real.sqrt β)
    positivity
  rw [inv_eq_one_div, div_eq_div_iff (by
    linarith [rexp_pos (z1 / Real.sqrt β), rexp_pos (z2 / Real.sqrt β)]) hden]
  field_simp [hpos.ne']

lemma fWeight_GB_QB (ε : ℝ) {β : ℝ} (hβ : 0 < β) (u : Fin 4 → ℝ) :
    fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u) = (coneSoftmax 1 β (u 0) (u 1)) ^ 2 := by
  unfold fWeight
  rw [softmax_GB_QB ε hβ u]
  have hne : cB 0 ≠ αB := by decide
  simp [hne]

lemma coneSoftmax1_pos (β x y : ℝ) : 0 < coneSoftmax 1 β x y :=
  coneSoftmax_pos (m := 1) zero_lt_one x y

lemma coneSoftmax1_le_one (β x y : ℝ) : coneSoftmax 1 β x y ≤ 1 := by
  simpa using coneSoftmax_le_inv (m := 1) zero_lt_one x y

lemma w1_cont (β : ℝ) : Continuous (fun p : ℝ × ℝ => (coneSoftmax 1 β p.1 p.2) ^ 2) :=
  (coneSoftmax_continuous (m := 1) (β := β) zero_lt_one).pow 2

lemma w1_nonneg (β x y : ℝ) : 0 ≤ (coneSoftmax 1 β x y) ^ 2 := sq_nonneg _

lemma w1_le_one (β x y : ℝ) : (coneSoftmax 1 β x y) ^ 2 ≤ 1 := by
  have h0 := (coneSoftmax1_pos β x y).le
  have h1 := coneSoftmax1_le_one β x y
  nlinarith

/-- 2D spectral kernel functions for Counterexample B (all independent of `ε`). -/
noncomputable def lam0B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    (w / (1 - t * w)) * ((u 0) ^ 2 - 1))

/-- Auxiliary definition `lam1B`. -/
noncomputable def lam1B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    (w / (1 - t * w)) * ((u 1) ^ 2 - 1))

/-- Auxiliary definition `gam0B`. -/
noncomputable def gam0B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    (w / (1 - t * w)) * (u 0))

/-- Auxiliary definition `alp0B`. -/
noncomputable def alp0B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    w / (1 - t * w))

lemma gaussExpect4_drop_tail (f : ℝ → ℝ → ℝ) :
    gaussExpect 4 (fun u => f (u 0) (u 1)) = gaussExpect 2 (fun u => f (u 0) (u 1)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one, gaussExpect1D_const]

lemma gaussExpect4_tail_sq_sub_one (f : ℝ → ℝ → ℝ) :
    gaussExpect 4 (fun u => f (u 0) (u 1) * ((u ⟨2, by decide⟩) ^ 2 - 1)) = 0 := by
  have hint_sq : ImpIntegrable (fun t => t ^ 2 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun t => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs t]; linarith
  have hint_1 : ImpIntegrable (fun t => (1 : ℝ) * gaussPdf t) :=
    impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun t => by simp
  obtain ⟨I1, hI1⟩ := hint_sq
  obtain ⟨I2, hI2⟩ := hint_1
  have h1d : ∀ c : ℝ, gaussExpect1D (fun t => c * (t ^ 2 - 1)) = 0 := fun c => by
    have hsub : ImpIntegrable (fun t => (t ^ 2 - 1) * gaussPdf t) := by
      have : (fun t => (t ^ 2 - 1) * gaussPdf t) = fun t =>
        t ^ 2 * gaussPdf t - (1 : ℝ) * gaussPdf t := funext fun t => by ring
      rw [this]; exact ⟨I1 - I2, hasImpInt_sub hI1 hI2⟩
    rw [gaussExpect1D_const_mul c hsub, gaussExpect1D_sub ⟨I1, hI1⟩ ⟨I2, hI2⟩, gaussExpect1D_sq,
      gaussExpect1D_const]; ring
  have h2 : (⟨2, by decide⟩ : Fin 4) = Fin.succ (Fin.succ 0) := rfl
  simp only [gaussExpect, h2, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const, h1d]

/-- Exact 4×4 block determinant identity for `[[a0, 0, 0, c], [0, a1, 0, 0], [0, 0, 1, 0], [c, 0,
0, a3]]`. -/
lemma det_block4 (a0 a1 a3 c : ℝ) :
    Matrix.det (Matrix.of ![![a0, 0, 0, c], ![0, a1, 0, 0], ![0, 0, 1, 0], ![c, 0, 0, a3]] :
      Matrix (Fin 4) (Fin 4) ℝ) =
      a1 * (a0 * a3 - c ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h1 : (Fin.succAbove (1 : Fin 4) 0) = 0 := by decide
  have h2 : (Fin.succAbove (1 : Fin 4) 1) = 2 := by decide
  have h3 : (Fin.succAbove (1 : Fin 4) 2) = 3 := by decide
  have h4 : (Fin.succAbove (2 : Fin 4) 0) = 0 := by decide
  have h5 : (Fin.succAbove (2 : Fin 4) 1) = 1 := by decide
  have h6 : (Fin.succAbove (2 : Fin 4) 2) = 3 := by decide
  have h7 : (Fin.succAbove (3 : Fin 4) 0) = 0 := by decide
  have h8 : (Fin.succAbove (3 : Fin 4) 1) = 1 := by decide
  have h9 : (Fin.succAbove (3 : Fin 4) 2) = 2 := by decide
  simp [Matrix.det_fin_three, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-- Exact block-diagonalization of `deltaMatrix` for Counterexample B by `QB`. -/
lemma deltaMatrix_GB_conj {ε β t : ℝ} (hε : 0 < ε) (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    QBᵀ * deltaMatrix Mode.I pB cB αB (GB ε) β t * QB =
      Matrix.of ![
        ![lam0B β t, 0, 0, Real.sqrt β * ε * gam0B β t],
        ![0, lam1B β t, 0, 0],
        ![0, 0, 0, 0],
        ![Real.sqrt β * ε * gam0B β t, 0, 0, β * ε ^ 2 * alp0B β t]
      ] := by
  have htW : ∀ g, t * fWeight Mode.I cB αB (GB ε) β 0 g ≤ t := fun g => by
    have := mul_le_mul_of_nonneg_left (fWeight_le_one Mode.I cB αB (GB ε) β 0 g) ht0; linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let ρ : ℝ → ℝ → ℝ := fun x y =>
    let w := (coneSoftmax 1 β x y) ^ 2
    w / (1 - t * w)
  have hρ_even : ∀ x y, ρ x (-y) = ρ x y := fun x y => by dsimp only [ρ]; rw [coneSoftmax_even]
  have hρ_cont : Continuous (fun p : ℝ × ℝ => ρ p.1 p.2) :=
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by have := mul_le_mul_of_nonneg_left (w1_le_one β p.1 p.2) ht0; linarith)
  have hρ_bd : ∀ x y, |ρ x y| ≤ (1 - t)⁻¹ := fun x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have htw : t * (coneSoftmax 1 β x y) ^ 2 ≤ t := by
      have := mul_le_mul_of_nonneg_left hw1 ht0; linarith
    dsimp only [ρ]; rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), ← one_div]
    exact div_le_div₀ zero_le_one hw1 h1t (by linarith)
  have hρ_c4 : Continuous (fun u : Fin 4 → ℝ => ρ (u 0) (u 1)) :=
    continuous_of_prod_fin (0 : Fin 4) 1 hρ_cont
  have hρ_pg4 : PolyGrowth 4 (fun u => ρ (u 0) (u 1)) :=
    polyGrowth_of_bounded (M := (1 - t)⁻¹) hρ_c4 (by positivity) fun u => hρ_bd (u 0) (u 1)
  have hint_id : ImpIntegrable (fun s => s * gaussPdf s) :=
    impIntegrable_poly_gaussPdf continuous_id (C := 1) (m := 1) zero_le_one fun s => by simp
  have hint_sq : ImpIntegrable (fun s => s ^ 2 * gaussPdf s) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun s => by
      rw [abs_of_nonneg (sq_nonneg s), ← sq_abs s]; linarith
  have hint_1 : ImpIntegrable (fun s => (1 : ℝ) * gaussPdf s) :=
    impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun s => by simp
  have hquad1d : ∀ a b c : ℝ, gaussExpect1D (fun s => a * (s ^ 2 - 1) + b * s + c) = c :=
    fun a b c => by
    obtain ⟨I1, hI1⟩ := hint_sq
    obtain ⟨I2, hI2⟩ := hint_id
    obtain ⟨I3, hI3⟩ := hint_1
    have ha : ImpIntegrable (fun s => (a * (s ^ 2 - 1)) * gaussPdf s) := by
      have : (fun s => (a * (s ^ 2 - 1)) * gaussPdf s) = fun s =>
        a * (s ^ 2 * gaussPdf s - (1 : ℝ) * gaussPdf s) := funext fun s => by ring
      rw [this]; exact ⟨a * (I1 - I3), hasImpInt_const_mul a (hasImpInt_sub hI1 hI3)⟩
    have hb : ImpIntegrable (fun s => (b * s) * gaussPdf s) := by
      have : (fun s => (b * s) * gaussPdf s) = fun s => b * (s * gaussPdf s) :=
        funext fun s => by ring
      rw [this]; exact ⟨b * I2, hasImpInt_const_mul b hI2⟩
    have hc : ImpIntegrable (fun s => c * gaussPdf s) := by
      have : (fun s => c * gaussPdf s) = fun s => c * ((1 : ℝ) * gaussPdf s) :=
        funext fun s => by ring
      rw [this]; exact ⟨c * I3, hasImpInt_const_mul c hI3⟩
    obtain ⟨Ia, hIa⟩ := ha
    obtain ⟨Ib, hIb⟩ := hb
    have hab : ImpIntegrable (fun s => (a * (s ^ 2 - 1) + b * s) * gaussPdf s) := by
      have : (fun s => (a * (s ^ 2 - 1) + b * s) * gaussPdf s) =
          fun s => (a * (s ^ 2 - 1)) * gaussPdf s + (b * s) * gaussPdf s := funext fun s => by ring
      rw [this]; exact ⟨Ia + Ib, hasImpInt_add hIa hIb⟩
    have hsub_int : ImpIntegrable (fun s => (s ^ 2 - 1) * gaussPdf s) := by
      have : (fun s => (s ^ 2 - 1) * gaussPdf s) = fun s =>
        s ^ 2 * gaussPdf s - (1 : ℝ) * gaussPdf s := funext fun s => by ring
      rw [this]; exact ⟨I1 - I3, hasImpInt_sub hI1 hI3⟩
    rw [gaussExpect1D_add hab hc, gaussExpect1D_add ⟨Ia, hIa⟩ ⟨Ib, hIb⟩,
      gaussExpect1D_const_mul a hsub_int, gaussExpect1D_sub ⟨I1, hI1⟩ ⟨I3, hI3⟩,
      gaussExpect1D_sq, gaussExpect1D_const, gaussExpect1D_const_mul b ⟨I2, hI2⟩, gaussExpect1D_id,
      gaussExpect1D_const]
    ring
  -- Helper: oddness kills E[ρ(u 0, u 1) * u a * u b] whenever a ≠ b
  have hoff_zero : ∀ a b : Fin 4, a ≠ b →
    gaussExpect 4 (fun u => ρ (u 0) (u 1) * (u a * u b)) = 0 := fun a b hab => by
    have hpg : PolyGrowth 4 (fun u => ρ (u 0) (u 1) * (u a * u b)) :=
      polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord a) (polyGrowth_coord b))
    have hflip : ∃ k : Fin 4, (k = a ∨ k = b) ∧ k ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨b, Or.inr rfl, fun hb0 => hab (ha0.trans hb0.symm)⟩
      · exact ⟨a, Or.inl rfl, ha0⟩
    obtain ⟨k, hkab, hk0⟩ := hflip
    have hneg := gaussExpect_neg_coord k hpg
    have hodd : ∀ u : Fin 4 → ℝ,
        ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) *
          (Function.update u k (-u k) a * Function.update u k (-u k) b) =
        (-1 : ℝ) * (ρ (u 0) (u 1) * (u a * u b)) := fun u => by
      have h0 : Function.update u k (-u k) 0 = u 0 := Function.update_of_ne hk0.symm _ _
      have hρ_eq : ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) =
        ρ (u 0) (u 1) := by
        rw [h0]
        by_cases hk1 : k = 1
        · subst hk1; simp [hρ_even]
        · rw [Function.update_of_ne (Ne.symm hk1)]
      rw [hρ_eq]
      rcases hkab with rfl | rfl
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]; ring
      · rw [Function.update_self, Function.update_of_ne hab]; ring
    rw [gaussExpect_congr hodd, gaussExpect_const_mul (-1) hpg] at hneg
    linarith
  -- Helper: E[ρ(u 0, u 1) * u k] = 0 for k ∈ {1, 2}
  have hodd_single : ∀ k : Fin 4, k ≠ 0 → gaussExpect 4 (fun u => ρ (u 0) (u 1) * u k) = 0 :=
    fun k hk0 => by
    have hpg : PolyGrowth 4 (fun u => ρ (u 0) (u 1) * u k) :=
      polyGrowth_mul hρ_pg4 (polyGrowth_coord k)
    have hneg := gaussExpect_neg_coord k hpg
    have hodd : ∀ u : Fin 4 → ℝ,
        ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) *
          Function.update u k (-u k) k =
        (-1 : ℝ) * (ρ (u 0) (u 1) * u k) := fun u => by
      have h0 : Function.update u k (-u k) 0 = u 0 := Function.update_of_ne hk0.symm _ _
      have hρ_eq : ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) =
        ρ (u 0) (u 1) := by
        rw [h0]
        by_cases hk1 : k = 1
        · subst hk1; simp [hρ_even]
        · rw [Function.update_of_ne (Ne.symm hk1)]
      rw [hρ_eq, Function.update_self]; ring
    rw [gaussExpect_congr hodd, gaussExpect_const_mul (-1) hpg] at hneg
    linarith
  ext a b
  change (QBᵀ * deltaMatrix Mode.I (fun _ => 1) cB αB (GB ε) β t * QB) a b = _
  rw [deltaMatrix_conj_orth_one Mode.I cB αB (GB ε) β t t QB QB_orth ht1 htW a b]
  have hrew : ∀ u : Fin 4 → ℝ,
      (let fb := fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u)
       let w := QBᵀ *ᵥ (fun i => psdSqrt (GB ε) i (idxMu (0 : Fin 1)))
       (fb / (1 - t * fb)) * (u a * u b - (if a = b then (1 : ℝ) else 0) +
         Real.sqrt β * (u a * w b + w a * u b) + β * w a * w b)) =
      ρ (u 0) (u 1) * (u a * u b - (if a = b then (1 : ℝ) else 0) +
        Real.sqrt β * (u a * (![0, 0, 0, ε] : Fin 4 → ℝ) b + (![0, 0, 0, ε] : Fin 4 → ℝ) a * u b) +
        β * (![0, 0, 0, ε] : Fin 4 → ℝ) a * (![0, 0, 0, ε] : Fin 4 → ℝ) b) := fun u => by
    dsimp only; rw [QB_mulVec_muCol hε, fWeight_GB_QB ε hβ u]
  rw [gaussExpect_congr hrew]
  fin_cases a <;> fin_cases b <;> dsimp only
  · -- (0, 0)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) * (u 0 * u 0 - 1 + Real.sqrt β * (u 0 * 0 + 0 * u 0) + β * 0 * 0)) = lam0B β t
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 0 * u 0 - 1 + Real.sqrt β * (u 0 * 0 + 0 * u 0) + β * 0 * 0) =
        ρ (u 0) (u 1) * ((u 0) ^ 2 - 1))]
    exact gaussExpect4_drop_tail (fun x y => ρ x y * (x ^ 2 - 1))
  · -- (0, 1)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) * (u 0 * u 1 - 0 + Real.sqrt β * (u 0 * 0 + 0 * u 1) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 0 * u 1 - 0 + Real.sqrt β * (u 0 * 0 + 0 * u 1) + β * 0 * 0) =
        ρ (u 0) (u 1) * (u 0 * u 1))]
    exact hoff_zero 0 1 (by decide)
  · -- (0, 2)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u 0 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 0 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) *
        (u 0 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 0 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u 0 * u ⟨2, by decide⟩))]
    exact hoff_zero 0 ⟨2, by decide⟩ (by decide)
  · -- (0, 3)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u 0 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 0 * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε)) =
      Real.sqrt β * ε * gam0B β t
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) *
          (u 0 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 0 * ε + 0 * u ⟨3, by decide⟩) +
          β * 0 * ε) =
        ρ (u 0) (u 1) * (u 0 * u ⟨3, by decide⟩) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 0) :=
          fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add
        (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord 0) (polyGrowth_coord ⟨3,
        by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))),
      hoff_zero 0 ⟨3, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))]
    congr 1
    exact gaussExpect4_drop_tail (fun x y => ρ x y * x)
  · -- (1, 0)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) * (u 1 * u 0 - 0 + Real.sqrt β * (u 1 * 0 + 0 * u 0) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 1 * u 0 - 0 + Real.sqrt β * (u 1 * 0 + 0 * u 0) + β * 0 * 0) =
        ρ (u 0) (u 1) * (u 1 * u 0))]
    exact hoff_zero 1 0 (by decide)
  · -- (1, 1)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) * (u 1 * u 1 - 1 + Real.sqrt β * (u 1 * 0 + 0 * u 1) + β * 0 * 0)) = lam1B β t
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 1 * u 1 - 1 + Real.sqrt β * (u 1 * 0 + 0 * u 1) + β * 0 * 0) =
        ρ (u 0) (u 1) * ((u 1) ^ 2 - 1))]
    exact gaussExpect4_drop_tail (fun x y => ρ x y * (y ^ 2 - 1))
  · -- (1, 2)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u 1 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 1 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) *
        (u 1 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 1 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u 1 * u ⟨2, by decide⟩))]
    exact hoff_zero 1 ⟨2, by decide⟩ (by decide)
  · -- (1, 3)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u 1 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 1 * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) *
          (u 1 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 1 * ε + 0 * u ⟨3, by decide⟩) +
          β * 0 * ε) =
        ρ (u 0) (u 1) * (u 1 * u ⟨3, by decide⟩) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 1) :=
          fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add
        (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord 1) (polyGrowth_coord ⟨3,
        by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1))),
      hoff_zero 1 ⟨3, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1)),
      hodd_single 1 (by decide), mul_zero]
  · -- (2, 0)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨2, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 0) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) *
        (u ⟨2, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 0) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 0))]
    exact hoff_zero ⟨2, by decide⟩ 0 (by decide)
  · -- (2, 1)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨2, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 1) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) *
        (u ⟨2, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 1) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 1))]
    exact hoff_zero ⟨2, by decide⟩ 1 (by decide)
  · -- (2, 2)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨2, by decide⟩ * u ⟨2, by decide⟩ - 1 +
      Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) *
        (u ⟨2, by decide⟩ * u ⟨2, by decide⟩ - 1 +
        Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0) =
      ρ (u 0) (u 1) * ((u ⟨2, by decide⟩) ^ 2 - 1))]
    exact gaussExpect4_tail_sq_sub_one ρ
  · -- (2, 3)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨2, by decide⟩ * u ⟨3, by decide⟩ - 0 +
      Real.sqrt β * (u ⟨2, by decide⟩ * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) *
          (u ⟨2, by decide⟩ * u ⟨3, by decide⟩ - 0 +
          Real.sqrt β * (u ⟨2, by decide⟩ * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε) =
        ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨3, by decide⟩) +
          (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u ⟨2, by decide⟩) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨2,
        by decide⟩) (polyGrowth_coord ⟨3, by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩))),
      hoff_zero ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩)),
      hodd_single ⟨2, by decide⟩ (by decide), mul_zero]
  · -- (3, 0)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨3, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 0) + β * ε * 0)) =
      Real.sqrt β * ε * gam0B β t
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) *
          (u ⟨3, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 0) +
          β * ε * 0) =
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 0) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 0) :=
          fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨3,
        by decide⟩) (polyGrowth_coord 0)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))),
      hoff_zero ⟨3, by decide⟩ 0 (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))]
    congr 1
    exact gaussExpect4_drop_tail (fun x y => ρ x y * x)
  · -- (3, 1)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨3, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 1) + β * ε * 0)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) *
          (u ⟨3, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 1) +
          β * ε * 0) =
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 1) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 1) :=
          fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨3,
        by decide⟩) (polyGrowth_coord 1)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1))),
      hoff_zero ⟨3, by decide⟩ 1 (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1)),
      hodd_single 1 (by decide), mul_zero]
  · -- (3, 2)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨3, by decide⟩ * u ⟨2, by decide⟩ - 0 +
      Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u ⟨2, by decide⟩) + β * ε * 0)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) *
          (u ⟨3, by decide⟩ * u ⟨2, by decide⟩ - 0 +
          Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u ⟨2, by decide⟩) + β * ε * 0) =
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨2, by decide⟩) +
          (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u ⟨2, by decide⟩) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨3,
        by decide⟩) (polyGrowth_coord ⟨2, by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩))),
      hoff_zero ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩)),
      hodd_single ⟨2, by decide⟩ (by decide), mul_zero]
  · -- (3, 3)
    change (gaussExpect 4 fun u =>
      ρ (u 0) (u 1) *
      (u ⟨3, by decide⟩ * u ⟨3, by decide⟩ - 1 +
      Real.sqrt β * (u ⟨3, by decide⟩ * ε + ε * u ⟨3, by decide⟩) + β * ε * ε)) =
      β * ε ^ 2 * alp0B β t
    have h3 : (⟨3, by decide⟩ : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
    have hinner : ∀ x0 x1 : ℝ,
        gaussExpect1D (fun s => ρ x0 x1 * (s * s - 1 + Real.sqrt β * (s * ε + ε * s) + β * ε * ε)) =
          ρ x0 x1 * (β * ε ^ 2) := fun x0 x1 => by
      have hrew : (fun s : ℝ => ρ x0 x1 * (s * s - 1 + Real.sqrt β * (s * ε + ε * s) + β * ε * ε)) =
          fun s => ρ x0 x1 * (s ^ 2 - 1) + (2 * ρ x0 x1 * Real.sqrt β * ε) * s +
            ρ x0 x1 * (β * ε ^ 2) :=
        funext fun s => by ring
      rw [hrew]; exact hquad1d _ _ _
    have hstep : gaussExpect 4 (fun u => ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨3, by decide⟩ - 1 +
          Real.sqrt β * (u ⟨3, by decide⟩ * ε + ε * u ⟨3, by decide⟩) + β * ε * ε)) =
        gaussExpect 2 (fun u => (β * ε ^ 2) * ρ (u 0) (u 1)) := by
      simp only [gaussExpect, h3, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, hinner,
        gaussExpect1D_const]
      refine gaussExpect1D_congr fun x0 => gaussExpect1D_congr fun x1 => by ring
    rw [hstep, gaussExpect_const_mul (β * ε ^ 2)
      (polyGrowth_of_bounded (M := (1 - t)⁻¹) (continuous_of_prod_fin (0 : Fin 2) 1 hρ_cont) (by
        positivity) fun u => hρ_bd (u 0) (u 1))]
    rfl

lemma det_counterexampleB {ε β t : ℝ} (hε : 0 < ε) (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Matrix.det ((1 : Matrix (Fin 4) (Fin 4) ℝ) -
      (φB * t) • deltaMatrix Mode.I pB cB αB (GB ε) β t) =
      (1 - φB * t * lam1B β t) *
        ((1 - φB * t * lam0B β t) * (1 - φB * t * β * ε ^ 2 * alp0B β t) -
          (φB * t) ^ 2 * β * ε ^ 2 * (gam0B β t) ^ 2) := by
  rw [← det_conj_orth QB_orth]
  have hconj : QBᵀ *
    ((1 : Matrix (Fin 4) (Fin 4) ℝ) - (φB * t) • deltaMatrix Mode.I pB cB αB (GB ε) β t) * QB =
      Matrix.of ![
        ![1 - φB * t * lam0B β t, 0, 0, -(φB * t * Real.sqrt β * ε * gam0B β t)],
        ![0, 1 - φB * t * lam1B β t, 0, 0],
        ![0, 0, 1, 0],
        ![-(φB * t * Real.sqrt β * ε * gam0B β t), 0, 0, 1 - φB * t * β * ε ^ 2 * alp0B β t]
      ] := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, QB_orth, Matrix.mul_smul, Matrix.smul_mul,
      deltaMatrix_GB_conj hε hβ ht0 ht1]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hconj, det_block4]
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  linear_combination -(1 - φB * t * lam1B β t) * (φB * t) ^ 2 * ε ^ 2 * (gam0B β t) ^ 2 * hsq

lemma bFunc_GB_eq (ε : ℝ) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    bFunc pB (fWeight Mode.I cB αB (GB ε) β) φB t =
      φB * gaussExpect 2 (fun u =>
        let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
        (t * w / (1 - t * w)) ^ 2) := by
  unfold bFunc mixExpect
  simp only [Fin.sum_univ_one, pB, one_mul]
  congr 1
  have htW : ∀ b g, t * fWeight Mode.I cB αB (GB ε) β b g ≤ t := fun b g => by
    have := mul_le_mul_of_nonneg_left (fWeight_le_one Mode.I cB αB (GB ε) β b g) ht0; linarith
  have hpg := polyGrowth_real_bTerm (continuous_fWeight Mode.I cB αB (GB ε) β)
    (fWeight_nonneg Mode.I cB αB (GB ε) β) (fWeight_le_one Mode.I cB αB (GB ε) β) ht0 ht1 htW 0
  have hpg_sq :
    PolyGrowth 4 (fun g =>
    (t * fWeight Mode.I cB αB (GB ε) β 0 g / (1 - t * fWeight Mode.I cB αB (GB ε) β 0 g)) ^ 2) := by
    have h1 := polyGrowth_mul hpg hpg
    convert h1 using 1; ext g; rw [sq]
  rw [← gaussExpect_orth QB_orth hpg_sq]
  have hrew : ∀ u : Fin 4 → ℝ,
      (t * fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u) /
        (1 - t * fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u))) ^ 2 =
      (t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2 :=
        fun u => by
    rw [fWeight_GB_QB ε hβ u]
  rw [gaussExpect_congr hrew]
  exact gaussExpect4_drop_tail (fun x y =>
    (t * (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2)) ^ 2)

/-- Uniform bounds on `alp0B` and `gam0B` for `0 ≤ t ≤ c₀ < 1`. -/
lemma alp0B_gam0B_bounds {β t c₀ : ℝ} (ht0 : 0 ≤ t) (htc : t ≤ c₀) (hc₀ : c₀ < 1) :
    0 ≤ alp0B β t ∧ alp0B β t ≤ (1 - c₀)⁻¹ ∧ |gam0B β t| ≤ 2 * (1 - c₀)⁻¹ := by
  have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
  have htw : ∀ x y, t * (coneSoftmax 1 β x y) ^ 2 ≤ c₀ := fun x y =>
    (mul_le_mul htc (w1_le_one β x y) (w1_nonneg β x y) (ht0.trans htc)).trans (by linarith)
  have hqt_cont :
    Continuous (fun p : ℝ × ℝ =>
    (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - t * (coneSoftmax 1 β p.1 p.2) ^ 2)) :=
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by linarith [htw p.1 p.2])
  have hq_bd : ∀ x y, 0 ≤ (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) ∧
      (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) ≤ (1 - c₀)⁻¹ := fun x y => by
    have h1 := htw x y
    refine ⟨div_nonneg (w1_nonneg β x y) (by linarith), ?_⟩
    rw [← one_div]; exact div_le_div₀ zero_le_one (w1_le_one β x y) h1c (by linarith)
  have hpg_q :
    PolyGrowth 2 (fun u =>
    (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) :=
    polyGrowth_of_bounded (M := (1 - c₀)⁻¹) (continuous_of_prod_fin (0 : Fin 2) 1 hqt_cont) (by
      positivity) fun u => by
      rw [abs_of_nonneg (hq_bd (u 0) (u 1)).1]; exact (hq_bd (u 0) (u 1)).2
  refine ⟨?_, ?_, ?_⟩
  · have h := gaussExpect_mono (polyGrowth_const (q := 2) 0) hpg_q fun u => (hq_bd (u 0) (u 1)).1
    rwa [gaussExpect_const] at h
  · have h :=
      gaussExpect_mono hpg_q (polyGrowth_const (q := 2) (1 - c₀)⁻¹) fun u => (hq_bd (u 0) (u 1)).2
    rwa [gaussExpect_const] at h
  · have hpg_u : PolyGrowth 2 (fun u : Fin 2 → ℝ => (1 - c₀)⁻¹ * ((u 0) ^ 2 + 1)) :=
      polyGrowth_const_mul _ (polyGrowth_add (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
        2) 0)) (polyGrowth_const 1))
    have hpt : ∀ u : Fin 2 →
      ℝ, |((coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) * u 0| ≤
        (1 - c₀)⁻¹ * ((u 0) ^ 2 + 1) := fun u => by
      rw [abs_mul, abs_of_nonneg (hq_bd (u 0) (u 1)).1]
      have hu : |u 0| ≤ (u 0) ^ 2 + 1 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (u 0 + 1)], by nlinarith [sq_nonneg (u 0 - 1)]⟩
      exact mul_le_mul (hq_bd (u 0) (u 1)).2 hu (abs_nonneg _) (by positivity)
    have h1 :=
      gaussExpect_mono (polyGrowth_mul hpg_q (polyGrowth_coord 0)) hpg_u fun u =>
      (le_abs_self _).trans (hpt u)
    have h2 :=
      gaussExpect_mono (polyGrowth_const_mul (-1) hpg_u)
      (polyGrowth_mul hpg_q (polyGrowth_coord 0)) fun u => by
      have := (abs_le.mp (hpt u)).1; linarith
    rw [gaussExpect_const_mul (-1) hpg_u] at h2
    have hval : gaussExpect 2 (fun u : Fin 2 → ℝ => (1 - c₀)⁻¹ * ((u 0) ^ 2 + 1)) =
      2 * (1 - c₀)⁻¹ := by
      rw [gaussExpect_const_mul _ (polyGrowth_add (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
        2) 0)) (polyGrowth_const 1)),
        gaussExpect_add (by
          simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
          2) 0)) (polyGrowth_const 1),
        gaussExpect_coord_sq (0 : Fin 2), gaussExpect_const]; ring
    rw [hval] at h1 h2
    dsimp only [gam0B]
    exact abs_le.mpr ⟨by linarith, h1⟩

/-- Continuity of `lam0B β`, `alp0B β`, `gam0B β` on `[0, 1/8]`. -/
lemma counterexampleB_coeff_cont (β : ℝ) :
    ContinuousOn (lam0B β) (Set.Icc 0 (1 / 8)) ∧
    ContinuousOn (alp0B β) (Set.Icc 0 (1 / 8)) ∧
    ContinuousOn (gam0B β) (Set.Icc 0 (1 / 8)) := by
  let w : (Fin 2 → ℝ) → ℝ := fun u => (coneSoftmax 1 β (u 0) (u 1)) ^ 2
  have hw_c : Continuous w := continuous_of_prod_fin (0 : Fin 2) 1 (w1_cont β)
  have hw0 : ∀ u, 0 ≤ w u := fun u => w1_nonneg β (u 0) (u 1)
  have hw1 : ∀ u, w u ≤ 1 := fun u => w1_le_one β (u 0) (u 1)
  have hpg_q : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8), PolyGrowth 2 (fun u => w u / (1 - t * w u)) :=
    fun t ht =>
    polyGrowth_of_bounded (M := 2)
      (hw_c.div (continuous_const.sub (continuous_const.mul hw_c)) fun u =>
        ne_of_gt (by have := mul_le_mul ht.2 (hw1 u) (hw0 u) (by norm_num); linarith))
      (by norm_num) fun u => by
        have htw : t * w u ≤ 1 / 8 := (mul_le_mul ht.2 (hw1 u) (hw0 u) (by norm_num)).trans (by
          norm_num)
        rw [abs_of_nonneg (div_nonneg (hw0 u) (by linarith)), div_le_iff₀ (by linarith)];
          linarith [hw1 u]
  have hpt_q : ∀ t₁ ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ t₂ ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ u : Fin 2 → ℝ,
      |w u / (1 - t₁ * w u) - w u / (1 - t₂ * w u)| ≤ 2 * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ u => by
    have htw1 : t₁ * w u ≤ 1 / 8 := (mul_le_mul ht₁.2 (hw1 u) (hw0 u) (by norm_num)).trans (by
      norm_num)
    have htw2 : t₂ * w u ≤ 1 / 8 := (mul_le_mul ht₂.2 (hw1 u) (hw0 u) (by norm_num)).trans (by
      norm_num)
    have heq : w u / (1 - t₁ * w u) - w u / (1 - t₂ * w u) =
        (t₁ - t₂) * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u)) := by
      rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (w u)),
      abs_of_pos (mul_pos (show 0 < 1 - t₁ * w u by linarith) (show 0 < 1 - t₂ * w u by linarith))]
    have hw2 : w u ^ 2 ≤ 1 := by nlinarith [hw0 u, hw1 u]
    calc |t₁ - t₂| * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u))
        ≤ (|t₁ - t₂| * 1) / ((7 / 8) * (7 / 8)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)) (by norm_num)
            (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
      _ = (64 / 49) * |t₁ - t₂| := by ring
      _ ≤ 2 * |t₁ - t₂| := by linarith [abs_nonneg (t₁ - t₂)]
  have hpg_x2 : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 + 1) :=
    polyGrowth_add (by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
      2) 0)) (polyGrowth_const 1)
  have hval_x2 : gaussExpect 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 + 1) = 2 := by
    rw [gaussExpect_add (by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
      2) 0)) (polyGrowth_const 1),
      gaussExpect_coord_sq (0 : Fin 2), gaussExpect_const]; norm_num
  have hcont_of_lip : ∀ (f : ℝ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ t₁ ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ t₂ ∈ Set.Icc (0 : ℝ) (1 / 8),
        |f t₁ - f t₂| ≤ L * |t₁ - t₂|) →
      ContinuousOn f (Set.Icc 0 (1 / 8)) := fun f L hL hlip t₀ ht₀ => by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt : |t - t₀| * (L + 1) < ε := (lt_div_iff₀ (by positivity)).mp hdist
    nlinarith [hlip t ht t₀ ht₀, abs_nonneg (t - t₀)]
  refine ⟨hcont_of_lip _ 4 (by norm_num) fun t₁ ht₁ t₂ ht₂ => ?_,
    hcont_of_lip _ 2 (by norm_num) fun t₁ ht₁ t₂ ht₂ => ?_,
    hcont_of_lip _ 4 (by norm_num) fun t₁ ht₁ t₂ ht₂ => ?_⟩
  · have hpg_s : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 - 1) :=
      polyGrowth_sub (by
        simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
        2) 0)) (polyGrowth_const 1)
    unfold lam0B
    rw [← gaussExpect_sub (polyGrowth_mul (hpg_q t₁ ht₁) hpg_s)
      (polyGrowth_mul (hpg_q t₂ ht₂) hpg_s)]
    have hpt : ∀ u : Fin 2 →
      ℝ, |(w u / (1 - t₁ * w u)) * ((u 0) ^ 2 - 1) - (w u / (1 - t₂ * w u)) * ((u 0) ^ 2 - 1)| ≤
        (2 * |t₁ - t₂|) * ((u 0) ^ 2 + 1) := fun u => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hpt_q t₁ ht₁ t₂ ht₂ u) (abs_le.mpr ⟨by nlinarith,
        by nlinarith⟩) (abs_nonneg _) (by positivity)
    have h1 :=
      gaussExpect_mono
      (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) hpg_s) (polyGrowth_mul (hpg_q t₂ ht₂) hpg_s))
      (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2) fun u => (le_abs_self _).trans (hpt u)
    have h2 :=
      gaussExpect_mono (polyGrowth_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2))
      (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) hpg_s) (polyGrowth_mul (hpg_q t₂ ht₂) hpg_s))
        fun u => by
      have := (abs_le.mp (hpt u)).1; linarith
    rw [gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h1
    rw [gaussExpect_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2),
      gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · unfold alp0B
    rw [← gaussExpect_sub (hpg_q t₁ ht₁) (hpg_q t₂ ht₂)]
    have h1 :=
      gaussExpect_mono (polyGrowth_sub (hpg_q t₁ ht₁) (hpg_q t₂ ht₂)) (polyGrowth_const (q :=
      2) (2 * |t₁ - t₂|))
      fun u => (le_abs_self _).trans (hpt_q t₁ ht₁ t₂ ht₂ u)
    have h2 :=
      gaussExpect_mono (polyGrowth_const (q :=
      2) (-(2 * |t₁ - t₂|))) (polyGrowth_sub (hpg_q t₁ ht₁) (hpg_q t₂ ht₂))
      fun u => by have := (abs_le.mp (hpt_q t₁ ht₁ t₂ ht₂ u)).1; linarith
    rw [gaussExpect_const] at h1 h2
    exact abs_le.mpr ⟨h2, h1⟩
  · unfold gam0B
    rw [← gaussExpect_sub (polyGrowth_mul (hpg_q t₁ ht₁) (polyGrowth_coord 0))
      (polyGrowth_mul (hpg_q t₂ ht₂) (polyGrowth_coord 0))]
    have hpt : ∀ u : Fin 2 → ℝ, |(w u / (1 - t₁ * w u)) * u 0 - (w u / (1 - t₂ * w u)) * u 0| ≤
        (2 * |t₁ - t₂|) * ((u 0) ^ 2 + 1) := fun u => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hpt_q t₁ ht₁ t₂ ht₂ u)
        (abs_le.mpr ⟨by nlinarith [sq_nonneg (u 0 + 1)],
          by nlinarith [sq_nonneg (u 0 - 1)]⟩) (abs_nonneg _) (by positivity)
    have h1 :=
      gaussExpect_mono
      (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) (polyGrowth_coord 0))
      (polyGrowth_mul (hpg_q t₂ ht₂) (polyGrowth_coord 0)))
      (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2) fun u => (le_abs_self _).trans (hpt u)
    have h2 :=
      gaussExpect_mono (polyGrowth_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2))
      (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) (polyGrowth_coord 0))
        (polyGrowth_mul (hpg_q t₂ ht₂) (polyGrowth_coord 0))) fun u => by
      have := (abs_le.mp (hpt u)).1; linarith
    rw [gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h1
    rw [gaussExpect_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2),
      gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Small-`β` outlier existence for Counterexample B (for any fixed `ε > 0`). -/
lemma counterexampleB_small_beta_nonempty {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ > 0, ∀ β : ℝ, (hβ : 0 < β) → β < β₀ →
      (effectiveRightOutliers Mode.I pB cB αB φB β (GB ε) pB_nonneg pB_sum φB_pos hβ).Nonempty := by
  have hlip_r : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ 1 → 0 ≤ s₂ → s₂ ≤ 1 →
      |s₁ ^ 2 / (1 - (1 / 8 : ℝ) * s₁ ^ 2) - s₂ ^ 2 / (1 - (1 / 8 : ℝ) * s₂ ^ 2)| ≤
        3 * |s₁ - s₂| := by
    intro s₁ s₂ h10 h11 h20 h21
    have hsq1 : s₁ ^ 2 ≤ 1 := by nlinarith
    have hsq2 : s₂ ^ 2 ≤ 1 := by nlinarith
    have hd1 : 7 / 8 ≤ 1 - (1 / 8 : ℝ) * s₁ ^ 2 := by linarith
    have hd2 : 7 / 8 ≤ 1 - (1 / 8 : ℝ) * s₂ ^ 2 := by linarith
    have heq : s₁ ^ 2 / (1 - (1 / 8 : ℝ) * s₁ ^ 2) - s₂ ^ 2 / (1 - (1 / 8 : ℝ) * s₂ ^ 2) =
        (s₁ + s₂) * (s₁ - s₂) / ((1 - (1 / 8 : ℝ) * s₁ ^ 2) * (1 - (1 / 8 : ℝ) * s₂ ^ 2)) := by
      rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg (by linarith),
      abs_of_pos (mul_pos (show 0 < 1 - (1 / 8 : ℝ) * s₁ ^ 2 by linarith) (show 0 <
        1 - (1 / 8 : ℝ) * s₂ ^ 2 by linarith))]
    calc (s₁ + s₂) * |s₁ - s₂| / ((1 - (1 / 8 : ℝ) * s₁ ^ 2) * (1 - (1 / 8 : ℝ) * s₂ ^ 2))
        ≤ (2 * |s₁ - s₂|) / ((7 / 8) * (7 / 8)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (by
            norm_num)
            (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
      _ = (128 / 49) * |s₁ - s₂| := by ring
      _ ≤ 3 * |s₁ - s₂| := by linarith [abs_nonneg (s₁ - s₂)]
  have hr_bd : ∀ β x y : ℝ,
      0 ≤ (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) ∧
      (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) ≤ 8 / 7 :=
        fun β x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    refine ⟨div_nonneg hw0 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  have hr_cont : ∀ β : ℝ, Continuous (fun p : ℝ × ℝ =>
      (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) := fun β =>
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by linarith [w1_le_one β p.1 p.2])
  -- Limit 1: bFunc(1/8) → 100/147 < 1
  have hb_lim : Tendsto (fun β => gaussExpect 2 (fun u =>
      ((1 / 8 : ℝ) *
        (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 49 : ℝ) / 3)) := by
    refine gaussExpect2D_cone_const_limit
      (h := fun β x y =>
        ((1 / 8 : ℝ) *
        (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2)
      (M := 1 / 49) (c₀ := 1 / 49) (by norm_num)
      (fun β _ => by
        have hrew : (fun p : ℝ × ℝ => ((1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2 /
            (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) ^ 2) =
            fun p => ((1 / 8 : ℝ) * ((coneSoftmax 1 β p.1 p.2) ^ 2 /
              (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2))) ^ 2 := funext fun p => by ring
        rw [hrew]; exact (continuous_const.mul (hr_cont β)).pow 2)
      (fun β _ x y => by
        obtain ⟨hr0, hr1⟩ := hr_bd β x y
        have hrew : (1 / 8 : ℝ) *
          (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) =
            (1 / 8) *
              ((coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) := by ring
        rw [hrew, abs_of_nonneg (sq_nonneg _)]; nlinarith) ?_ ?_
    · intro δ hδ ε₁ hε₁
      filter_upwards [coneSoftmax_in_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by
        positivity)] with β hβ x y hxy
      have h1 :=
        hlip_r (coneSoftmax 1 β x y) 1 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y)
        zero_le_one le_rfl
      have h2 := hβ x y hxy
      set r := (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      have h1' : |r - 8 / 7| ≤ 3 * |coneSoftmax 1 β x y - 1| := by
        dsimp only [r]; norm_num at h1 ⊢; exact h1
      have h2' : |coneSoftmax 1 β x y - 1| ≤ ε₁ / 3 := by simpa using h2
      have hrew :
        ((1 / 8 : ℝ) *
        (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2 - 1 / 49 =
          ((1 / 64 : ℝ) * (r + 8 / 7)) * (r - 8 / 7) := by dsimp only [r]; ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (r - 8 / 7)]
    · intro δ hδ ε₁ hε₁
      filter_upwards [coneSoftmax_out_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by
        positivity)] with β hβ x y hxy
      have h1 :=
        hlip_r (coneSoftmax 1 β x y) 0 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y)
        le_rfl zero_le_one
      have h2 := hβ x y hxy
      set r := (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      have h1' : r ≤ 3 * |coneSoftmax 1 β x y| := by
        have : |r| ≤ 3 * |coneSoftmax 1 β x y| := by dsimp only [r]; norm_num at h1 ⊢; exact h1
        rwa [abs_of_nonneg hr0] at this
      have hrew :
        ((1 / 8 : ℝ) *
        (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2 =
          (1 / 64 : ℝ) * r ^ 2 := by dsimp only [r]; ring
      rw [hrew, abs_of_nonneg (by positivity)]
      nlinarith
  -- Limit 2: lam0B β (1/8) → (8/7) * √3 / (2 Z_G²)
  have hlam_lim :
    Tendsto (fun β =>
    lam0B β (1 / 8)) (𝓝[>] (0 : ℝ)) (𝓝 ((8 / 7 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2))) := by
    refine gaussExpect2D_cone_limit
      (h := fun β x y => (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2))
      (M := 8 / 7) (c₀ := 8 / 7) (by norm_num)
      (fun β _ => hr_cont β)
      (fun β _ x y => by obtain ⟨hr0, hr1⟩ := hr_bd β x y; rw [abs_of_nonneg hr0]; exact hr1)
      (fun δ hδ ε₁ hε₁ => by
        filter_upwards [coneSoftmax_in_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by
          positivity)] with β hβ x y hxy
        have h1 :=
          hlip_r (coneSoftmax 1 β x y) 1 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y)
          zero_le_one le_rfl
        have h2 : |coneSoftmax 1 β x y - 1| ≤ ε₁ / 3 := by simpa using hβ x y hxy
        have h1' : |(coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) -
          8 / 7| ≤
            3 * |coneSoftmax 1 β x y - 1| := by norm_num at h1 ⊢; exact h1
        linarith)
      (fun δ hδ ε₁ hε₁ => by
        filter_upwards [coneSoftmax_out_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by
          positivity)] with β hβ x y hxy
        have h1 :=
          hlip_r (coneSoftmax 1 β x y) 0 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y)
          le_rfl zero_le_one
        have h1' : |(coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)| ≤
            3 * |coneSoftmax 1 β x y| := by norm_num at h1 ⊢; exact h1
        linarith [hβ x y hxy])
  have hb_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      φB * gaussExpect 2 (fun u =>
        ((1 / 8 : ℝ) *
          (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
          (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) < 1 := by
    have hlim' := hb_lim.const_mul φB
    have hlt : φB * ((1 / 49 : ℝ) / 3) < 1 := by norm_num [φB]
    exact hlim'.eventually (Iio_mem_nhds hlt)
  have hlam_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ), 1 < φB * (1 / 8) * lam0B β (1 / 8) := by
    have hlim' := hlam_lim.const_mul (φB * (1 / 8))
    have hgt : 1 < (φB * (1 / 8)) * ((8 / 7 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) := by
      have heq : (φB * (1 / 8)) * ((8 / 7 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) =
        50 * Real.sqrt 3 / (7 * gaussZ ^ 2) := by
        dsimp only [φB]; ring
      rw [heq]; exact counterexampleB_ratio_gt_one
    exact hlim'.eventually (Ioi_mem_nhds hgt)
  have hboth := hb_ev.and hlam_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨β₀', hβ₀', hβ₀'_prop⟩ := hboth
  set β₀ : ℝ := min β₀' (1 / (50 * ε ^ 2))
  have hβ₀ : 0 < β₀ := lt_min hβ₀' (by positivity)
  refine ⟨β₀, hβ₀, fun β hβ hβ_lt => ?_⟩
  have hdist : dist β 0 < β₀' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hβ]
    exact hβ_lt.trans_le (min_le_left _ _)
  obtain ⟨hB_lt1, hlam_gt1⟩ := hβ₀'_prop hdist hβ
  have hB1 : bFunc pB (fWeight Mode.I cB αB (GB ε) β) φB (1 / 8) < 1 := by
    rw [bFunc_GB_eq ε hβ (by norm_num) (by norm_num)]; exact hB_lt1
  let gB : ℝ → ℝ := fun t =>
    (1 - φB * t * lam0B β t) * (1 - φB * t * β * ε ^ 2 * alp0B β t) -
      (φB * t) ^ 2 * β * ε ^ 2 * (gam0B β t) ^ 2
  have hgB_cont : ContinuousOn gB (Set.Icc 0 (1 / 8)) := by
    obtain ⟨hc1, hc2, hc3⟩ := counterexampleB_coeff_cont β
    have h1 : ContinuousOn (fun t : ℝ => 1 - φB * t * lam0B β t) (Set.Icc 0 (1 / 8)) :=
      continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul hc1)
    have h2 : ContinuousOn (fun t : ℝ => 1 - φB * t * β * ε ^ 2 * alp0B β t) (Set.Icc 0 (1 / 8)) :=
      continuousOn_const.sub
        (((((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul
        continuousOn_const).mul hc2))
    have h3 :
      ContinuousOn (fun t : ℝ => (φB * t) ^ 2 * β * ε ^ 2 * (gam0B β t) ^ 2) (Set.Icc 0 (1 / 8)) :=
      ((((continuousOn_const.mul continuousOn_id).pow 2).mul continuousOn_const).mul
        continuousOn_const).mul (hc3.pow 2)
    exact (h1.mul h2).sub h3
  have hgB0 : gB 0 = 1 := by simp [gB]
  have hgB1 : gB (1 / 8) < 0 := by
    have halp :=
      (alp0B_gam0B_bounds (β := β) (t := 1 / 8) (c₀ := 1 / 8) (by norm_num) le_rfl (by
      norm_num)).2.1
    have hβ_eps : β * ε ^ 2 < 1 / 50 := by
      have hlt : β < 1 / (50 * ε ^ 2) := hβ_lt.trans_le (min_le_right _ _)
      have h1 := (lt_div_iff₀ (by positivity : 0 < 50 * ε ^ 2)).mp hlt
      linarith
    have ha3 : 1 / 2 < 1 - φB * (1 / 8) * β * ε ^ 2 * alp0B β (1 / 8) := by
      have hhalp : alp0B β (1 / 8) ≤ 8 / 7 := by norm_num at halp; exact halp
      have hmul : β * ε ^ 2 * alp0B β (1 / 8) ≤ (1 / 50) * (8 / 7) :=
        mul_le_mul hβ_eps.le hhalp (alp0B_gam0B_bounds (β := β) (t := 1 / 8) (c₀ := 1 / 8) (by
          norm_num) le_rfl (by norm_num)).1 (by norm_num)
      have hφ : φB = 100 := rfl
      rw [hφ]; linarith
    have ha0 : 1 - φB * (1 / 8) * lam0B β (1 / 8) < 0 := by linarith
    have hc2 : 0 ≤ (φB * (1 / 8)) ^ 2 * β * ε ^ 2 * (gam0B β (1 / 8)) ^ 2 := by positivity
    dsimp only [gB]; nlinarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (gB (1 / 8)) (gB 0) := ⟨hgB1.le, by linarith [hgB0]⟩
  obtain ⟨t_star, ht_mem, ht_eq⟩ := intermediate_value_Icc' (by
    norm_num : (0 : ℝ) ≤ 1 / 8) hgB_cont hmem0
  have ht_pos : 0 < t_star :=
    lt_of_le_of_ne ht_mem.1 fun h0 => by rw [← h0, hgB0] at ht_eq; norm_num at ht_eq
  have ht_lt : t_star < 1 / 8 := lt_of_le_of_ne ht_mem.2 fun h1 => by rw [h1] at ht_eq; linarith
  refine ⟨zZero pB (fWeight Mode.I cB αB (GB ε) β) φB β t_star, ?_⟩
  rw [zZero_mem_effectiveRightOutliers_iff Mode.I pB cB αB φB β t_star (1 / 8) (1 /
    8) (GB ε) pB_nonneg pB_sum φB_pos hβ
    ht_pos ht_lt (by norm_num)
    (fun b g => by linarith [fWeight_le_one Mode.I cB αB (GB ε) β b g]) hB1]
  rw [det_counterexampleB hε hβ ht_pos.le (by linarith)]
  have hfac : (1 - φB * t_star * lam0B β t_star) * (1 - φB * t_star * β * ε ^ 2 * alp0B β t_star) -
      (φB * t_star) ^ 2 * β * ε ^ 2 * (gam0B β t_star) ^ 2 = 0 := ht_eq
  rw [hfac, mul_zero]


end CounterexampleB_PosDef
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
