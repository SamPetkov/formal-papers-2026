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

public import Papers.small_snr_monotonicity.Part03

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 4)

Part 4 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section OneDimIntegration

/-- Even function improper integral on `ℝ` equals twice its improper integral on `[0, ∞)`. -/
lemma hasImpInt_of_even_ici {f : ℝ → ℝ} {I : ℝ} (heven : ∀ x, f (-x) = f x)
    (hint : ∀ R : ℝ, 0 < R → RIntegrable f (-R) R)
    (hadd : ∀ R : ℝ, 0 < R → rInt (-R) 0 f + rInt 0 R f = rInt (-R) R f)
    (hici : HasImpIntIci 0 f I) : HasImpInt f (2 * I) := by
  have hneg_eq : ∀ R : ℝ, 0 < R → rInt (-R) 0 f = rInt 0 R f := fun R hR => by
    have h1 := hasRInt_neg_arg (a := -R) (b := 0) (by simpa using hasRInt_rInt (hici.1 R hR.le))
    have h2 : (fun x => f (-x)) = f := funext heven
    rw [h2] at h1
    exact rInt_eq_of_hasRInt h1
  refine ⟨hint, ?_⟩
  refine (hici.2.const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h1 := hadd R hR
  have h2 := hneg_eq R hR
  linarith

end OneDimIntegration

/-! ## Section 5: Multivariate Gaussian Expectation, O(q) Invariance, and 2D Cone Limits -/

section GaussianExpectation

/-! ### 5.1 Basic Improper Integral Operations & Cauchy Constant -/

lemma hasImpInt_congr {f g : ℝ → ℝ} {I : ℝ} (hfg : ∀ x, f x = g x) (hf : HasImpInt f I) :
    HasImpInt g I := by
  have hEq : f = g := funext hfg
  rwa [← hEq]

lemma abs_hasRInt_le_of_le {f g : ℝ → ℝ} {a b I J : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (hg : HasRInt g a b J) (hfg : ∀ x ∈ Set.Icc a b, |f x| ≤ g x) :
    |I| ≤ J := by
  rw [abs_le]
  constructor
  · have hneg : HasRInt (fun x => -g x) a b (-J) := by simpa using hasRInt_const_mul (-1) hg
    exact hasRInt_mono hab hneg hf fun x hx => by linarith [(abs_le.mp (hfg x hx)).1]
  · exact hasRInt_mono hab hf hg fun x hx => (abs_le.mp (hfg x hx)).2

lemma abs_hasImpInt_le_of_le {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J)
    (hfg : ∀ x, |f x| ≤ g x) : |I| ≤ J := by
  rw [abs_le]
  exact ⟨hasImpInt_mono (hasImpInt_neg hg) hf fun x => (abs_le.mp (hfg x)).1,
    hasImpInt_mono hf hg fun x => (abs_le.mp (hfg x)).2⟩

lemma impInt_add {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g) :
    impInt (fun x => f x + g x) = impInt f + impInt g :=
  impInt_eq_of_hasImpInt (hasImpInt_add (hasImpInt_impInt hf) (hasImpInt_impInt hg))

lemma impInt_sub {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g) :
    impInt (fun x => f x - g x) = impInt f - impInt g :=
  impInt_eq_of_hasImpInt (hasImpInt_sub (hasImpInt_impInt hf) (hasImpInt_impInt hg))

lemma impInt_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ImpIntegrable f) :
    impInt (fun x => c * f x) = c * impInt f :=
  impInt_eq_of_hasImpInt (hasImpInt_const_mul c (hasImpInt_impInt hf))

lemma impInt_mono {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g)
    (hfg : ∀ x, f x ≤ g x) : impInt f ≤ impInt g :=
  hasImpInt_mono (hasImpInt_impInt hf) (hasImpInt_impInt hg) hfg

lemma abs_impInt_le {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g)
    (hfg : ∀ x, |f x| ≤ g x) : |impInt f| ≤ impInt g :=
  abs_hasImpInt_le_of_le (hasImpInt_impInt hf) (hasImpInt_impInt hg) hfg

lemma impIntegrable_of_continuous_tail {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Continuous f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    ImpIntegrable f ∧ ∀ R : ℝ, 1 ≤ R → |impInt f - rInt (-R) R f| ≤ 2 * M / R :=
  impIntegrable_of_tail_inv_sq hM
    (fun _ _ hab => rIntegrable_of_continuousOn hab hf.continuousOn)
    (fun _ _ _ hac hcb => rInt_add_adjacent_of_continuousOn hac hcb hf.continuousOn)
    htail

lemma impInt_add_const_of_continuous_tail {f : ℝ →
  ℝ} {M : ℝ} (d : ℝ) (hM : 0 ≤ M) (hf : Continuous f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    HasImpInt (fun x => f (x + d)) (impInt f) :=
  impInt_add_const_of_tail d hM
    (fun _ _ hab => rIntegrable_of_continuousOn hab hf.continuousOn)
    (fun _ _ _ hac hcb => rInt_add_adjacent_of_continuousOn hac hcb hf.continuousOn)
    htail

/-- The Cauchy normalization constant `C_π := ∫_{-∞}^∞ (1 + x^2)⁻¹ dx` (equals `π`, kept
symbolic). -/
noncomputable def cauchyConst : ℝ := impInt (fun x => (1 + x ^ 2)⁻¹)

lemma hasImpInt_inv_one_add_sq : HasImpInt (fun x : ℝ => (1 + x ^ 2)⁻¹) cauchyConst := by
  have hc : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun x => by dsimp; positivity
  have htail : ∀ x : ℝ, 1 ≤ |x| → |(1 + x ^ 2)⁻¹| ≤ 1 / x ^ 2 := fun x hx => by
    rw [abs_of_pos (by positivity), one_div]
    have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
    exact inv_anti₀ hx2 (by linarith)
  exact hasImpInt_impInt (impIntegrable_of_continuous_tail zero_le_one hc htail).1

lemma cauchyConst_pos : 0 < cauchyConst := by
  have hge : ∀ R : ℝ, 1 ≤ R → (1 / 2 : ℝ) ≤ rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) := by
    intro R hR
    have hc : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun x => by dsimp; positivity
    have h1 := rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by
      linarith) hc.continuousOn
    have h2 :=
      rInt_add_adjacent_of_continuousOn (a := 0) (c := 1) (b := R) zero_le_one hR hc.continuousOn
    have hnn1 : 0 ≤ rInt (-R) 0 (fun x => (1 + x ^ 2)⁻¹) := by
      have h0 := hasRInt_const (0 : ℝ) (-R) 0
      simpa using hasRInt_mono (by linarith) h0
        (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) hc.continuousOn)) (fun x _ =>
          by positivity)
    have hnn2 : 0 ≤ rInt 1 R (fun x => (1 + x ^ 2)⁻¹) := by
      have h0 := hasRInt_const (0 : ℝ) 1 R
      simpa using hasRInt_mono hR h0
        (hasRInt_rInt (rIntegrable_of_continuousOn hR hc.continuousOn)) (fun x _ => by positivity)
    have h01 : (1 / 2 : ℝ) ≤ rInt 0 1 (fun x => (1 + x ^ 2)⁻¹) := by
      have h0 := hasRInt_const (1 / 2 : ℝ) 0 1
      have hmono := hasRInt_mono zero_le_one h0
        (hasRInt_rInt (rIntegrable_of_continuousOn zero_le_one hc.continuousOn))
        (fun x hx => by
          have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          rw [one_div]; exact inv_anti₀ (by positivity) (by linarith))
      linarith
    linarith
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
    (eventually_ge_atTop (1 : ℝ) |>.mono hge)
  linarith

/-- Parametric continuity of improper integrals with a locally uniform `M / y^2` tail bound. -/
lemma continuous_impInt_param {H : ℝ × ℝ → ℝ} (hH : Continuous H)
    (htail : ∀ x₀ : ℝ, ∃ M ≥ 0, ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1),
      ∀ y : ℝ, 1 ≤ |y| → |H (x, y)| ≤ M / y ^ 2) :
    Continuous (fun x => impInt (fun y => H (x, y))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM, hM_bd⟩ := htail x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R : ℝ := max 1 (6 * M / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_err : 2 * M / R < ε / 3 := by
    have hRpos : 0 < R := by linarith
    have hR_big : 6 * M / ε < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have hmul : 6 * M < R * ε := (div_lt_iff₀ hε).mp hR_big
    rw [div_lt_iff₀ hRpos]; linarith
  have hcont_rInt :
    ContinuousOn (fun x => rInt (-R) R (fun y => H (x, y))) (Set.Icc (x₀ - 1) (x₀ + 1)) :=
    continuousOn_rInt_param (by linarith) (by linarith) hH.continuousOn
  have hca : ContinuousAt (fun x => rInt (-R) R (fun y => H (x, y))) x₀ :=
    hcont_rInt.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨δ, hδ, hδ_prop⟩ := hca (ε / 3) (by positivity)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx_mem : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
    have h1 : |x - x₀| < 1 := hx.trans_le (min_le_left _ _)
    rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
  have hx0_mem : x₀ ∈ Set.Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have hx_slice : Continuous (fun y => H (x, y)) := hH.comp (continuous_const.prodMk continuous_id)
  have hx0_slice : Continuous (fun y => H (x₀, y)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  have herr_x := (impIntegrable_of_continuous_tail hM hx_slice (hM_bd x hx_mem)).2 R hR1
  have herr_x0 := (impIntegrable_of_continuous_tail hM hx0_slice (hM_bd x₀ hx0_mem)).2 R hR1
  have hmid : |rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))| < ε / 3 := by
    simpa [Real.dist_eq] using hδ_prop (hx.trans_le (min_le_right _ _))
  have htri : |impInt (fun y => H (x, y)) - impInt (fun y => H (x₀, y))| ≤
      |impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y))| +
      |rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))| +
      |impInt (fun y => H (x₀, y)) - rInt (-R) R (fun y => H (x₀, y))| := by
    have hrew : impInt (fun y => H (x, y)) - impInt (fun y => H (x₀, y)) =
        (impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y))) +
        (rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))) +
        -(impInt (fun y => H (x₀, y)) - rInt (-R) R (fun y => H (x₀, y))) := by ring
    rw [hrew]
    have h1 := abs_add_le
      ((impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y))) +
       (rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))))
      (-(impInt (fun y => H (x₀, y)) - rInt (-R) R (fun y => H (x₀, y))))
    have h2 := abs_add_le
      (impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y)))
      (rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y)))
    rw [abs_neg] at h1; linarith
  linarith

lemma impIntegrable_slice_of_sep_tail {G : ℝ × ℝ → ℝ} (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hGbd : ∀ x y : ℝ, |G (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) :
    Continuous (fun x => impInt (fun y => G (x, y))) ∧
    ImpIntegrable (fun x => impInt (fun y => G (x, y))) ∧
    (∀ x : ℝ, |impInt (fun y => G (x, y))| ≤ M * cauchyConst / (1 + x ^ 2)) := by
  have hinner_cont : Continuous (fun x => impInt (fun y => G (x, y))) := by
    refine continuous_impInt_param hG fun _ => ⟨M, hM, fun x _ y hy => ?_⟩
    have hy2 : 0 < y ^ 2 := by rw [← sq_abs]; positivity
    exact (hGbd x y).trans (div_le_div_of_nonneg_left hM hy2 (by nlinarith [sq_nonneg x]))
  have hinner_bd : ∀ x : ℝ, |impInt (fun y => G (x, y))| ≤ M * cauchyConst / (1 + x ^ 2) := by
    intro x
    have hx_cont : Continuous (fun y => G (x, y)) := hG.comp (continuous_const.prodMk continuous_id)
    have hslice_imp : ImpIntegrable (fun y => G (x, y)) :=
      (impIntegrable_of_continuous_tail hM hx_cont fun y hy => by
        have hy2 : 0 < y ^ 2 := by rw [← sq_abs]; positivity
        exact (hGbd x y).trans (div_le_div_of_nonneg_left hM hy2 (by nlinarith [sq_nonneg x]))).1
    have hdom :
      HasImpInt (fun y => (M / (1 + x ^ 2)) * (1 + y ^ 2)⁻¹) ((M / (1 + x ^ 2)) * cauchyConst) :=
      hasImpInt_const_mul (M / (1 + x ^ 2)) hasImpInt_inv_one_add_sq
    have hle := abs_hasImpInt_le_of_le (hasImpInt_impInt hslice_imp) hdom fun y => by
      have hrew : M / ((1 + x ^ 2) * (1 + y ^ 2)) = (M / (1 + x ^ 2)) * (1 + y ^ 2)⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]
      rw [← hrew]; exact hGbd x y
    have hrew2 : M / (1 + x ^ 2) * cauchyConst = M * cauchyConst / (1 + x ^ 2) := by ring
    rwa [hrew2] at hle
  have houter_imp : ImpIntegrable (fun x => impInt (fun y => G (x, y))) := by
    refine (impIntegrable_of_continuous_tail (mul_nonneg hM cauchyConst_pos.le) hinner_cont fun x
      hx => ?_).1
    have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
    exact (hinner_bd x).trans (div_le_div_of_nonneg_left (mul_nonneg hM cauchyConst_pos.le) hx2 (by
      linarith))
  exact ⟨hinner_cont, houter_imp, hinner_bd⟩

/-- 2D Improper Fubini theorem for continuous kernels dominated by `M / ((1 + x^2)(1 + y^2))`. -/
theorem impInt_swap_of_sep_tail {K : ℝ × ℝ → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x y : ℝ, |K (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) :
    impInt (fun x => impInt (fun y => K (x, y))) =
      impInt (fun y => impInt (fun x => K (x, y))) := by
  have happrox : ∀ (G : ℝ × ℝ → ℝ), Continuous G →
      (∀ x y : ℝ, |G (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) →
      ∀ R : ℝ, 1 ≤ R →
        |impInt (fun x => impInt (fun y => G (x, y))) -
          rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| ≤
        4 * M * cauchyConst / R := by
    intro G hG hGbd R hR
    obtain ⟨hinner_cont, _, hinner_bd⟩ := impIntegrable_slice_of_sep_tail hG hM hGbd
    have houter_tail : ∀ x : ℝ, 1 ≤ |x| →
      |impInt (fun y => G (x, y))| ≤ (M * cauchyConst) / x ^ 2 := by
      intro x hx
      have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
      exact (hinner_bd x).trans
        (div_le_div_of_nonneg_left (mul_nonneg hM cauchyConst_pos.le) hx2 (by linarith))
    have herr1 : |impInt (fun x => impInt (fun y => G (x, y))) -
        rInt (-R) R (fun x => impInt (fun y => G (x, y)))| ≤ 2 * (M * cauchyConst) / R :=
      (impIntegrable_of_continuous_tail (mul_nonneg hM cauchyConst_pos.le) hinner_cont
        houter_tail).2 R hR
    have hrInt_y_cont : ContinuousOn (fun x => rInt (-R) R (fun y => G (x, y))) (Set.Icc (-R) R) :=
      continuousOn_rInt_param (by linarith) (by linarith) hG.continuousOn
    have h1 :=
      hasRInt_rInt (rIntegrable_of_continuousOn (a := -R) (b := R) (by
      linarith) hinner_cont.continuousOn)
    have h2 :=
      hasRInt_rInt (rIntegrable_of_continuousOn (a := -R) (b := R) (by linarith) hrInt_y_cont)
    have hdom_x : HasRInt (fun x => (2 * M / R) * (1 + x ^ 2)⁻¹) (-R) R
        ((2 * M / R) * rInt (-R) R (fun x => (1 + x ^ 2)⁻¹)) :=
      hasRInt_const_mul (2 * M / R) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by linarith)))
    have hpt_err : ∀ x ∈ Set.Icc (-R) R,
        |impInt (fun y => G (x, y)) - rInt (-R) R (fun y => G (x, y))| ≤
          (2 * M / R) * (1 + x ^ 2)⁻¹ := by
      intro x _
      have hx_cont : Continuous (fun y => G (x, y)) :=
        hG.comp (continuous_const.prodMk continuous_id)
      have hMx : 0 ≤ M / (1 + x ^ 2) := by positivity
      have hstail : ∀ y : ℝ, 1 ≤ |y| → |G (x, y)| ≤ (M / (1 + x ^ 2)) / y ^ 2 := fun y hy => by
        have h1 := hGbd x y
        have hy2 : 0 < y ^ 2 := by rw [← sq_abs]; positivity
        have hrew : (M / (1 + x ^ 2)) / y ^ 2 = M / ((1 + x ^ 2) * y ^ 2) := by rw [div_div]
        rw [hrew]
        exact h1.trans (div_le_div_of_nonneg_left hM (by positivity) (by nlinarith [sq_nonneg x]))
      have hres := (impIntegrable_of_continuous_tail hMx hx_cont hstail).2 R hR
      have hrew : 2 * (M / (1 + x ^ 2)) / R = (2 * M / R) * (1 + x ^ 2)⁻¹ := by ring
      rwa [hrew] at hres
    have herr2_raw := abs_hasRInt_le_of_le (a := -R) (b := R) (by
      linarith) (hasRInt_sub h1 h2) hdom_x hpt_err
    have hc_le : rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) ≤ cauchyConst := by
      have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
          rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) ≤ rInt (-R₂) R₂ (fun x => (1 + x ^ 2)⁻¹) := by
        intro R₂ hR₂
        have hc_inv : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
          (continuous_const.add (continuous_pow 2)).inv₀ fun x => by dsimp; positivity
        have ha1 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := -R) (b := R) (by
          linarith) (by linarith) hc_inv.continuousOn
        have ha2 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := R) (b := R₂) (by
          linarith) hR₂ hc_inv.continuousOn
        have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun x => (1 + x ^ 2)⁻¹) := by
          simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
            (hasRInt_rInt (rIntegrable_of_continuousOn (by
              linarith) hc_inv.continuousOn)) (fun _ _ => by positivity)
        have hnn2 : 0 ≤ rInt R R₂ (fun x => (1 + x ^ 2)⁻¹) := by
          simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
            (hasRInt_rInt (rIntegrable_of_continuousOn hR₂ hc_inv.continuousOn)) (fun _ _ =>
              by positivity)
        linarith
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
        ((eventually_ge_atTop R).mono hmono_R)
    have herr2 : |rInt (-R) R (fun x => impInt (fun y => G (x, y))) -
        rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| ≤ 2 * M * cauchyConst / R := by
      have hmul : (2 * M / R) * rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) ≤ (2 * M / R) * cauchyConst :=
        mul_le_mul_of_nonneg_left hc_le (by positivity)
      have hrew : (2 * M / R) * cauchyConst = 2 * M * cauchyConst / R := by ring
      linarith
    have htri : |impInt (fun x => impInt (fun y => G (x, y))) -
        rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| ≤
        |impInt (fun x => impInt (fun y => G (x, y))) -
          rInt (-R) R (fun x => impInt (fun y => G (x, y)))| +
        |rInt (-R) R (fun x => impInt (fun y => G (x, y))) -
          rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| := by
      have hsp : impInt (fun x => impInt (fun y => G (x, y))) -
          rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y))) =
          (impInt (fun x => impInt (fun y => G (x, y))) -
            rInt (-R) R (fun x => impInt (fun y => G (x, y)))) +
          (rInt (-R) R (fun x => impInt (fun y => G (x, y))) -
            rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))) := by ring
      rw [hsp]; exact abs_add_le _ _
    have hadd_eq : 2 * (M * cauchyConst) / R + 2 * M * cauchyConst / R = 4 * M * cauchyConst / R :=
      by ring
    linarith
  have hKswap : Continuous (fun p : ℝ × ℝ => K (p.2, p.1)) := hK.comp continuous_swap
  have hKswap_bd : ∀ y x : ℝ, |K (x, y)| ≤ M / ((1 + y ^ 2) * (1 + x ^ 2)) := fun y x => by
    rw [mul_comm (1 + y ^ 2)]; exact hbd x y
  have hdiff_le : ∀ R : ℝ, 1 ≤ R →
      |impInt (fun x => impInt (fun y => K (x, y))) -
        impInt (fun y => impInt (fun x => K (x, y)))| ≤ 8 * M * cauchyConst / R := by
    intro R hR
    have h1 := happrox K hK hbd R hR
    have h2 := happrox (fun p : ℝ × ℝ => K (p.2, p.1)) hKswap hKswap_bd R hR
    dsimp only at h2
    have hrect : rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))) =
        rInt (-R) R (fun y => rInt (-R) R (fun x => K (x, y))) :=
      rInt_swap_of_continuousOn (by linarith) (by linarith) hK.continuousOn
    rw [← hrect] at h2
    have h2' : |impInt (fun y => impInt (fun x => K (x, y))) -
        rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y)))| ≤ 4 * M * cauchyConst / R := h2
    have htri := abs_sub_le
      (impInt (fun x => impInt (fun y => K (x, y))))
      (rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))))
      (impInt (fun y => impInt (fun x => K (x, y))))
    rw [abs_sub_comm (rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))))] at htri
    have hsum_err : 4 * M * cauchyConst / R + 4 * M * cauchyConst / R = 8 * M * cauchyConst / R :=
      by ring
    linarith [h1, h2', htri, hsum_err]
  have hzero : |impInt (fun x => impInt (fun y => K (x, y))) -
      impInt (fun y => impInt (fun x => K (x, y)))| ≤ 0 := by
    have hlim : Tendsto (fun R : ℝ => 8 * M * cauchyConst / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (8 * M * cauchyConst)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim ((eventually_ge_atTop (1 :
      ℝ)).mono hdiff_le)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-! ### 5.2 Standard 1D Gaussian Kernel, Normalization `gaussZ`, and Moments -/

/-- Auxiliary definition `gaussPdf`. -/
noncomputable def gaussPdf (x : ℝ) : ℝ := rexp (-(x ^ 2) / 2)

lemma gaussPdf_pos (x : ℝ) : 0 < gaussPdf x := rexp_pos _

lemma gaussPdf_nonneg (x : ℝ) : 0 ≤ gaussPdf x := (gaussPdf_pos x).le

lemma gaussPdf_le_one (x : ℝ) : gaussPdf x ≤ 1 := by
  unfold gaussPdf
  rw [← rexp_zero]
  exact rexp_mono (by nlinarith [sq_nonneg x])

lemma gaussPdf_neg (x : ℝ) : gaussPdf (-x) = gaussPdf x := by
  unfold gaussPdf; congr 1; ring

lemma continuous_gaussPdf : Continuous gaussPdf :=
  continuous_rexp.comp (((continuous_pow 2).neg).div_const 2)

lemma hasDerivAt_gaussPdf (x : ℝ) : HasDerivAt gaussPdf (-x * gaussPdf x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hneg := hasDerivAt_const_mul_real (-(1 / 2 : ℝ)) hp
    have hfn : (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) = fun t => -(t ^ 2) / 2 := by ext t; ring
    rw [hfn] at hneg
    convert hneg using 1; ring
  have hc := (hasDerivAt_rexp (-(x ^ 2) / 2)).comp x h1
  have hfn : gaussPdf = rexp ∘ fun t : ℝ => -(t ^ 2) / 2 := rfl
  rw [hfn]; convert hc using 1; dsimp [Function.comp_def]; ring

lemma rexp_ge_one_add_sq {u : ℝ} (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 ≤ rexp u := by
  unfold rexp
  have h := (summable_exp_term u).sum_le_tsum (Finset.range 3) (fun n _ => by positivity)
  have hsum : ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  linarith

/-- Uniform polynomial-times-Gaussian decay bound for any `α > 0`. -/
lemma exp_neg_alpha_sq_poly_bound {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2)) ≤ C := by
  set k : ℕ := m + 1
  set C : ℝ := max 4 (4 * (k.factorial : ℝ) / α ^ k)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · have h1 : 1 + |x| ^ m ≤ 2 := by linarith [pow_le_one₀ (abs_nonneg x) hx (n := m)]
    have h2 : 1 + x ^ 2 ≤ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    have h3 : rexp (-(α * x ^ 2)) ≤ 1 := by
      rw [← rexp_zero]; exact rexp_mono (by nlinarith [sq_nonneg x])
    have h4 : (1 + |x| ^ m) * (1 + x ^ 2) ≤ 4 := by nlinarith
    have h5 : (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2)) ≤ 4 := by
      nlinarith [rexp_pos (-(α * x ^ 2))]
    exact h5.trans (le_max_left _ _)
  · push Not at hx
    have hx1 : 1 ≤ |x| := hx.le
    have hxm : 1 ≤ |x| ^ m := one_le_pow₀ hx1
    have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have h1 : 1 + |x| ^ m ≤ 2 * |x| ^ m := by linarith
    have h2 : 1 + x ^ 2 ≤ 2 * x ^ 2 := by linarith
    have hpow_le : |x| ^ m * x ^ 2 ≤ (x ^ 2) ^ k := by
      have hsq : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ hx1 (by omega)
      have heq : |x| ^ (2 * m) = (x ^ 2) ^ m := by rw [pow_mul, sq_abs]
      have hk : (x ^ 2) ^ k = (x ^ 2) ^ m * x ^ 2 := by dsimp only [k]; rw [pow_succ]
      rw [hk]; rw [heq] at hsq
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
    have hpoly : (1 + |x| ^ m) * (1 + x ^ 2) ≤ 4 * (x ^ 2) ^ k := by
      have hprod : (1 + |x| ^ m) * (1 + x ^ 2) ≤ (2 * |x| ^ m) * (2 * x ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hexp := rexp_ge_pow_div_fact (show 0 ≤ α * x ^ 2 by positivity) k
    have hexp_inv : rexp (-(α * x ^ 2)) ≤ (k.factorial : ℝ) / (α * x ^ 2) ^ k := by
      rw [rexp_neg]
      have hlhs : 0 < (α * x ^ 2) ^ k / (k.factorial : ℝ) := by positivity
      have hinv := inv_anti₀ hlhs hexp
      rwa [inv_div] at hinv
    have hbound : (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2)) ≤
      4 * (k.factorial : ℝ) / α ^ k := by
      calc (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2))
          ≤ (4 * (x ^ 2) ^ k) * ((k.factorial : ℝ) / (α * x ^ 2) ^ k) :=
            mul_le_mul hpoly hexp_inv (rexp_pos _).le (by positivity)
        _ = 4 * (k.factorial : ℝ) / α ^ k := by
            rw [mul_pow]
            have hx2k : (x ^ 2) ^ k ≠ 0 := by positivity
            have hαk : α ^ k ≠ 0 := by positivity
            field_simp [hx2k, hαk]
    exact hbound.trans (le_max_right _ _)

lemma gaussPdf_poly_tail (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, (1 + |x| ^ m) * gaussPdf x ≤ C / (1 + x ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := exp_neg_alpha_sq_poly_bound (show (0 : ℝ) < 1 / 2 by norm_num) m
  refine ⟨C, hC, fun x => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hrew : gaussPdf x = rexp (-(1 / 2 * x ^ 2)) := by unfold gaussPdf; congr 1; ring
  rw [hrew]
  have := hbd x
  linarith

lemma impIntegrable_poly_gaussPdf {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ m)) :
    ImpIntegrable (fun x => f x * gaussPdf x) := by
  obtain ⟨K, hK, hKbd⟩ := gaussPdf_poly_tail m
  refine (impIntegrable_of_continuous_tail (mul_nonneg hC hK.le) (hf.mul continuous_gaussPdf) ?_).1
  intro x hx
  change |f x * gaussPdf x| ≤ _
  rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
  have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
  calc |f x| * gaussPdf x ≤ C * (1 + |x| ^ m) * gaussPdf x :=
        mul_le_mul_of_nonneg_right (hbd x) (gaussPdf_nonneg x)
    _ = C * ((1 + |x| ^ m) * gaussPdf x) := by ring
    _ ≤ C * (K / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left (hKbd x) hC
    _ = (C * K) / (1 + x ^ 2) := by ring
    _ ≤ (C * K) / x ^ 2 := div_le_div_of_nonneg_left (mul_nonneg hC hK.le) hx2 (by linarith)

lemma tendsto_pow_mul_gaussPdf_atTop (m : ℕ) :
    Tendsto (fun R : ℝ => R ^ m * gaussPdf R) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := gaussPdf_poly_tail m
  refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR =>
    by positivity [gaussPdf_nonneg R])
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_)
    (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C)
  have hR_pos : 0 < R := by linarith
  have h1 := hbd R
  rw [abs_of_pos hR_pos] at h1
  have h2 : R ^ m * gaussPdf R ≤ (1 + R ^ m) * gaussPdf R := by
    nlinarith [gaussPdf_pos R]
  have h3 : C / (1 + R ^ 2) ≤ C / R := by
    apply div_le_div_of_nonneg_left hC.le hR_pos
    nlinarith
  calc R ^ m * gaussPdf R ≤ (1 + R ^ m) * gaussPdf R := h2
    _ ≤ C / (1 + R ^ 2) := h1
    _ ≤ C / R := h3
    _ = C * R⁻¹ := div_eq_mul_inv C R

/-- Normalization constant `Z_G := ∫_{-∞}^∞ exp(-x^2/2) dx` (equals `√(2π)`). -/
noncomputable def gaussZ : ℝ := impInt gaussPdf

lemma hasImpInt_gaussPdf : HasImpInt gaussPdf gaussZ := by
  have h :=
    impIntegrable_poly_gaussPdf (f := fun _ => 1) continuous_const (C := 1) (m := 0) zero_le_one
    (fun _ => by norm_num)
  have heq : (fun x => (1 : ℝ) * gaussPdf x) = gaussPdf := by ext x; ring
  rw [heq] at h
  exact hasImpInt_impInt h

lemma gaussZ_pos : 0 < gaussZ := by
  have hge : ∀ R : ℝ, 1 ≤ R → rexp (-(1 / 2 : ℝ)) ≤ rInt (-R) R gaussPdf := by
    intro R hR
    have h1 := rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by
      linarith)
      continuous_gaussPdf.continuousOn
    have h2 := rInt_add_adjacent_of_continuousOn (a := 0) (c := 1) (b := R) zero_le_one hR
      continuous_gaussPdf.continuousOn
    have hnn1 : 0 ≤ rInt (-R) 0 gaussPdf := by
      simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R) 0)
        (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) continuous_gaussPdf.continuousOn))
        (fun x _ => gaussPdf_nonneg x)
    have hnn2 : 0 ≤ rInt 1 R gaussPdf := by
      simpa using hasRInt_mono hR (hasRInt_const 0 1 R)
        (hasRInt_rInt (rIntegrable_of_continuousOn hR continuous_gaussPdf.continuousOn))
        (fun x _ => gaussPdf_nonneg x)
    have h01 : rexp (-(1 / 2 : ℝ)) ≤ rInt 0 1 gaussPdf := by
      have hmono := hasRInt_mono zero_le_one (hasRInt_const (rexp (-(1 / 2 : ℝ))) 0 1)
        (hasRInt_rInt (rIntegrable_of_continuousOn zero_le_one continuous_gaussPdf.continuousOn))
        (fun x hx => by
          unfold gaussPdf; exact rexp_mono (by nlinarith [hx.1, hx.2]))
      linarith
    linarith
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_gaussPdf.2
    ((eventually_ge_atTop (1 : ℝ)).mono hge)
  linarith [rexp_pos (-(1 / 2 : ℝ))]

/-- Upper bound `gaussZ ≤ 1953 / 740 < √7` via `[0, 1]` quadratic Taylor bound + `[1, ∞)` tangent
bound. -/
lemma gaussZ_le : gaussZ ≤ 1953 / 740 := by
  have hbound : ∀ R : ℝ, 1 ≤ R → rInt (-R) R gaussPdf ≤ 1953 / 740 := by
    intro R hR
    have hsplit0 := rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by
      linarith)
      continuous_gaussPdf.continuousOn
    have heven : rInt (-R) 0 gaussPdf = rInt 0 R gaussPdf := by
      have h1 := hasRInt_neg_arg (a := -R) (b := 0)
        (by simpa using hasRInt_rInt (rIntegrable_of_continuousOn (by
              linarith) continuous_gaussPdf.continuousOn))
      have h2 : (fun x => gaussPdf (-x)) = gaussPdf := funext gaussPdf_neg
      rw [h2] at h1
      exact rInt_eq_of_hasRInt h1
    have hsplit1 := rInt_add_adjacent_of_continuousOn (a := 0) (c := 1) (b := R) zero_le_one hR
      continuous_gaussPdf.continuousOn
    -- Bound on [0, 1]: exp(-x^2/2) ≤ 1 - x^2/2 + x^4/8, integral = 103/120
    have h01 : rInt 0 1 gaussPdf ≤ 103 / 120 := by
      let F₁ : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 40
      let f₁ : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 8
      have hF₁d : ∀ x : ℝ, HasDerivAt F₁ (f₁ x) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h3 : HasDerivAt (fun t : ℝ => (1 / 6 : ℝ) * t ^ 3) ((1 / 6 : ℝ) * (3 * x ^ 2)) x := by
          simpa using hasDerivAt_const_mul_real (1 / 6 : ℝ) (hasDerivAt_pow 3 x)
        have h5 : HasDerivAt (fun t : ℝ => (1 / 40 : ℝ) * t ^ 5) ((1 / 40 : ℝ) * (5 * x ^ 4)) x :=
          by
          simpa using hasDerivAt_const_mul_real (1 / 40 : ℝ) (hasDerivAt_pow 5 x)
        have hcomb := hasDerivAt_add_real (hasDerivAt_sub_real h1 h3) h5
        convert hcomb using 1
        · ext t; dsimp only [F₁]; ring
        · dsimp only [f₁]; ring
      have hF₁c : Continuous F₁ :=
        (continuous_id.sub ((continuous_pow 3).div_const 6)).add ((continuous_pow 5).div_const 40)
      have hf₁c : Continuous f₁ :=
        (continuous_const.sub ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 8)
      have hr1 :=
        hasRInt_of_hasDerivAt zero_le_one hf₁c.continuousOn hF₁c.continuousOn (fun x _ => hF₁d x)
      have hle := hasRInt_mono zero_le_one
        (hasRInt_rInt (rIntegrable_of_continuousOn zero_le_one continuous_gaussPdf.continuousOn))
          hr1
        (fun x hx => by
          have hu0 : 0 ≤ x ^ 2 / 2 := by positivity
          have hu1 : x ^ 2 / 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          have hq := rexp_neg_le_quad hu0 hu1
          have hrew : -(x ^ 2 / 2) = -(x ^ 2) / 2 := by ring
          rw [hrew] at hq
          dsimp only [gaussPdf, f₁]; linarith)
      have hval : F₁ 1 - F₁ 0 = 103 / 120 := by dsimp only [F₁]; norm_num
      rwa [hval] at hle
    -- Bound on [1, R]: exp(-x^2/2) ≤ exp(9/8 - 3x/2), integral ≤ (2/3) * exp(-3/8) ≤ 256/555
    have h1R : rInt 1 R gaussPdf ≤ 256 / 555 := by
      let F₂ : ℝ → ℝ := fun x => -(2 / 3 : ℝ) * rexp (9 / 8 - 3 * x / 2)
      let f₂ : ℝ → ℝ := fun x => rexp (9 / 8 - 3 * x / 2)
      have hF₂d : ∀ x : ℝ, HasDerivAt F₂ (f₂ x) x := fun x => by
        have hlin : HasDerivAt (fun t : ℝ => (9 / 8 : ℝ) - (3 / 2 : ℝ) * t) (-(3 / 2 : ℝ)) x := by
          have h1 := hasDerivAt_const x (9 / 8 : ℝ)
          have h2 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t) (3 / 2 : ℝ) x := by
            simpa [mul_one] using hasDerivAt_const_mul_real (3 / 2 : ℝ) (hasDerivAt_id x)
          simpa using hasDerivAt_sub_real h1 h2
        have hlin' : HasDerivAt (fun t : ℝ => 9 / 8 - 3 * t / 2) (-(3 / 2 : ℝ)) x := by
          convert hlin using 1; ext t; ring
        have hcomp := (hasDerivAt_rexp (9 / 8 - 3 * x / 2)).comp x hlin'
        have hmul := hasDerivAt_const_mul_real (-(2 / 3 : ℝ)) hcomp
        have hF₂eq : F₂ = fun t => -(2 / 3 : ℝ) * (rexp ∘ fun t : ℝ => 9 / 8 - 3 * t / 2) t := rfl
        rw [hF₂eq]; convert hmul using 1; dsimp [f₂]; ring
      have hf₂c : Continuous f₂ :=
        continuous_rexp.comp
          (continuous_const.sub ((continuous_const.mul continuous_id).div_const 2))
      have hF₂c : Continuous F₂ := continuous_const.mul hf₂c
      have hr2 := hasRInt_of_hasDerivAt hR hf₂c.continuousOn hF₂c.continuousOn (fun x _ => hF₂d x)
      have hle := hasRInt_mono hR
        (hasRInt_rInt (rIntegrable_of_continuousOn hR continuous_gaussPdf.continuousOn)) hr2
        (fun x _ => by
          dsimp only [gaussPdf, f₂]
          exact rexp_mono (by nlinarith [sq_nonneg (x - 3 / 2)]))
      have hrexp_bd : rexp (-(3 / 8 : ℝ)) ≤ 128 / 185 := by
        have hge := rexp_ge_one_add_sq (show (0 : ℝ) ≤ 3 / 8 by norm_num)
        have hge' : (185 / 128 : ℝ) ≤ rexp (3 / 8) := by norm_num at hge ⊢; linarith
        rw [rexp_neg]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 185 / 128) hge'
        norm_num at hinv ⊢; linarith
      have hF₂R : F₂ R ≤ 0 := by
        dsimp only [F₂]; linarith [rexp_pos (9 / 8 - 3 * R / 2)]
      have hF₂1 : -F₂ 1 = (2 / 3 : ℝ) * rexp (-(3 / 8 : ℝ)) := by
        dsimp only [F₂]; ring_nf
      linarith
    linarith
  exact le_of_tendsto hasImpInt_gaussPdf.2 ((eventually_ge_atTop (1 : ℝ)).mono hbound)

lemma gaussZ_sq_lt_seven : gaussZ ^ 2 < 7 := by
  have h1 : 0 < gaussZ := gaussZ_pos
  have h2 : gaussZ ≤ 1953 / 740 := gaussZ_le
  nlinarith

/-- Standard 1D Gaussian expectation `E[f(Z)] = Z_G⁻¹ ∫ f(x) exp(-x^2/2) dx`. -/
noncomputable def gaussExpect1D (f : ℝ → ℝ) : ℝ :=
  gaussZ⁻¹ * impInt (fun x => f x * gaussPdf x)

lemma gaussExpect1D_congr {f g : ℝ → ℝ} (hfg : ∀ x, f x = g x) :
    gaussExpect1D f = gaussExpect1D g := by
  unfold gaussExpect1D; congr 1; congr 1; ext x; rw [hfg x]

lemma gaussExpect1D_const (c : ℝ) : gaussExpect1D (fun _ => c) = c := by
  unfold gaussExpect1D
  rw [impInt_const_mul c ⟨gaussZ, hasImpInt_gaussPdf⟩, impInt_eq_of_hasImpInt hasImpInt_gaussPdf]
  field_simp [gaussZ_pos.ne']

lemma gaussExpect1D_one : gaussExpect1D (fun _ => 1) = 1 := gaussExpect1D_const 1

lemma gaussExpect1D_add {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x)) :
    gaussExpect1D (fun x => f x + g x) = gaussExpect1D f + gaussExpect1D g := by
  unfold gaussExpect1D
  have heq : (fun x => (f x + g x) * gaussPdf x) = fun x => f x * gaussPdf x + g x * gaussPdf x :=
    by
    ext x; ring
  rw [heq, impInt_add hf hg, mul_add]

lemma gaussExpect1D_sub {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x)) :
    gaussExpect1D (fun x => f x - g x) = gaussExpect1D f - gaussExpect1D g := by
  unfold gaussExpect1D
  have heq : (fun x => (f x - g x) * gaussPdf x) = fun x => f x * gaussPdf x - g x * gaussPdf x :=
    by
    ext x; ring
  rw [heq, impInt_sub hf hg, mul_sub]

lemma gaussExpect1D_const_mul (c : ℝ) {f : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x)) :
    gaussExpect1D (fun x => c * f x) = c * gaussExpect1D f := by
  unfold gaussExpect1D
  have heq : (fun x => (c * f x) * gaussPdf x) = fun x => c * (f x * gaussPdf x) := by ext x; ring
  rw [heq, impInt_const_mul c hf]; ring

lemma gaussExpect1D_mono {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x))
    (hfg : ∀ x, f x ≤ g x) : gaussExpect1D f ≤ gaussExpect1D g := by
  unfold gaussExpect1D
  exact mul_le_mul_of_nonneg_left
    (impInt_mono hf hg fun x => mul_le_mul_of_nonneg_right (hfg x) (gaussPdf_nonneg x))
    (by positivity [gaussZ_pos])

lemma abs_gaussExpect1D_le {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x))
    (hfg : ∀ x, |f x| ≤ g x) : |gaussExpect1D f| ≤ gaussExpect1D g := by
  unfold gaussExpect1D
  rw [abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos)]
  exact mul_le_mul_of_nonneg_left
    (abs_impInt_le hf hg fun x => by
      rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
      exact mul_le_mul_of_nonneg_right (hfg x) (gaussPdf_nonneg x))
    (by positivity [gaussZ_pos])

lemma gaussExpect1D_neg_arg {f : ℝ → ℝ} (hf : ImpIntegrable (fun x => f x * gaussPdf x)) :
    gaussExpect1D (fun x => f (-x)) = gaussExpect1D f := by
  unfold gaussExpect1D; congr 1
  have h1 := hasImpInt_neg_arg (hasImpInt_impInt hf)
  have heq : (fun x => f (-x) * gaussPdf (-x)) = fun x => f (-x) * gaussPdf x := by
    ext x; rw [gaussPdf_neg]
  rw [heq] at h1
  exact impInt_eq_of_hasImpInt h1

lemma gaussExpect1D_odd_eq_zero {f : ℝ → ℝ} (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hodd : ∀ x, f (-x) = -f x) : gaussExpect1D f = 0 := by
  have h1 := gaussExpect1D_neg_arg hf
  have h2 : gaussExpect1D (fun x => f (-x)) = -gaussExpect1D f := by
    have hrew : (fun x => f (-x)) = fun x => (-1 : ℝ) * f x := by ext x; rw [hodd x]; ring
    rw [hrew, gaussExpect1D_const_mul (-1) hf]; ring
  linarith

lemma gaussExpect1D_id : gaussExpect1D (fun x => x) = 0 :=
  gaussExpect1D_odd_eq_zero
    (impIntegrable_poly_gaussPdf continuous_id (C := 1) (m := 1) zero_le_one (fun x => by simp))
    (fun _ => rfl)

lemma hasDerivAt_neg_id_mul_gaussPdf (x : ℝ) :
    HasDerivAt (fun t => -t * gaussPdf t) ((x ^ 2 - 1) * gaussPdf x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := hasDerivAt_neg_real (hasDerivAt_id x)
  have hm := hasDerivAt_mul_real h1 (hasDerivAt_gaussPdf x)
  convert hm using 1; ring

lemma gaussExpect1D_sq : gaussExpect1D (fun x => x ^ 2) = 1 := by
  have hint_sq : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one
      (fun x => by rw [abs_of_nonneg (sq_nonneg x), ← sq_abs]; linarith)
  have hint_1 : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) :=
    ⟨gaussZ, by simpa [one_mul] using hasImpInt_gaussPdf⟩
  have hdiff_zero : impInt (fun x => (x ^ 2 - 1) * gaussPdf x) = 0 := by
    have hr : ∀ R : ℝ, 0 < R →
        HasRInt (fun x => (x ^ 2 - 1) * gaussPdf x) (-R) R (-2 * R * gaussPdf R) := fun R hR => by
      have hf : Continuous (fun x => (x ^ 2 - 1) * gaussPdf x) :=
        ((continuous_pow 2).sub continuous_const).mul continuous_gaussPdf
      have hF : Continuous (fun x => -x * gaussPdf x) := continuous_id.neg.mul continuous_gaussPdf
      have hftc := hasRInt_of_hasDerivAt (a := -R) (b := R) (by
        linarith) hf.continuousOn hF.continuousOn
        (fun x _ => hasDerivAt_neg_id_mul_gaussPdf x)
      convert hftc using 1
      rw [gaussPdf_neg]; ring
    have hlim : Tendsto (fun R : ℝ => -2 * R * gaussPdf R) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_mul_gaussPdf_atTop 1).const_mul (-2 : ℝ)
      simpa [mul_assoc] using h1
    have himp : HasImpInt (fun x => (x ^ 2 - 1) * gaussPdf x) 0 := by
      refine ⟨fun R hR => ⟨_, hr R hR⟩, hlim.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (rInt_eq_of_hasRInt (hr R hR)).symm
    exact impInt_eq_of_hasImpInt himp
  have hsub := gaussExpect1D_sub hint_sq hint_1
  rw [gaussExpect1D_one] at hsub
  have h0 : gaussExpect1D (fun x => x ^ 2 - 1) = 0 := by
    unfold gaussExpect1D; rw [hdiff_zero, mul_zero]
  linarith

lemma gaussExpect1D_pow4 : gaussExpect1D (fun x => x ^ 4) = 3 := by
  have hint_4 : ImpIntegrable (fun x => x ^ 4 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 4) (C := 1) (m := 4) zero_le_one
      (fun x => by rw [abs_of_nonneg (by positivity), show |x| ^ 4 = x ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]; linarith)
  have hint_3 : ImpIntegrable (fun x => (3 : ℝ) * gaussPdf x) :=
    ⟨3 * gaussZ, hasImpInt_const_mul 3 hasImpInt_gaussPdf⟩
  have hdiff_zero : impInt (fun x => (x ^ 4 - 3) * gaussPdf x) = 0 := by
    have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t => -(t ^ 3 + 3 * t) * gaussPdf t) ((x ^ 4 - 3) * gaussPdf x) x := by
      intro x
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      have hp1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
        simpa [mul_one] using hasDerivAt_const_mul_real 3 (hasDerivAt_id x)
      have hneg := hasDerivAt_neg_real (hasDerivAt_add_real hp3 hp1)
      have hm := hasDerivAt_mul_real hneg (hasDerivAt_gaussPdf x)
      convert hm using 1; ring
    have hr : ∀ R : ℝ, 0 < R →
        HasRInt (fun x => (x ^ 4 - 3) * gaussPdf x) (-R) R (-2 * (R ^ 3 + 3 * R) * gaussPdf R) :=
          fun R hR => by
      have hf : Continuous (fun x => (x ^ 4 - 3) * gaussPdf x) :=
        ((continuous_pow 4).sub continuous_const).mul continuous_gaussPdf
      have hF : Continuous (fun x => -(x ^ 3 + 3 * x) * gaussPdf x) :=
        (((continuous_pow 3).add (continuous_const.mul continuous_id)).neg).mul continuous_gaussPdf
      have hftc := hasRInt_of_hasDerivAt (a := -R) (b := R) (by
        linarith) hf.continuousOn hF.continuousOn (fun x _ => hderiv x)
      convert hftc using 1
      rw [gaussPdf_neg]; ring
    have hlim : Tendsto (fun R : ℝ => -2 * (R ^ 3 + 3 * R) * gaussPdf R) atTop (𝓝 0) := by
      have h3 := (tendsto_pow_mul_gaussPdf_atTop 3).const_mul (-2 : ℝ)
      have h1 := (tendsto_pow_mul_gaussPdf_atTop 1).const_mul (-6 : ℝ)
      have hs := h3.add h1
      simp only [mul_zero, add_zero] at hs
      refine hs.congr fun R => ?_; ring
    have himp : HasImpInt (fun x => (x ^ 4 - 3) * gaussPdf x) 0 := by
      refine ⟨fun R hR => ⟨_, hr R hR⟩, hlim.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (rInt_eq_of_hasRInt (hr R hR)).symm
    exact impInt_eq_of_hasImpInt himp
  have hsub := gaussExpect1D_sub hint_4 hint_3
  rw [gaussExpect1D_const 3] at hsub
  have h0 : gaussExpect1D (fun x => x ^ 4 - 3) = 0 := by
    unfold gaussExpect1D; rw [hdiff_zero, mul_zero]
  linarith

/-! ### 5.3 2D Gaussian Fubini and 2D Givens Rotation Invariance (LDU Shear) -/

/-- 2D Gaussian Fubini for continuous polynomial-growth functions. -/
lemma gaussExpect1D_swap_of_poly {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m)) :
    gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) =
      gaussExpect1D (fun y => gaussExpect1D (fun x => H (x, y))) := by
  obtain ⟨K, hK, hKbd⟩ := gaussPdf_poly_tail m
  let G : ℝ × ℝ → ℝ := fun p => H p * gaussPdf p.1 * gaussPdf p.2
  have hGc : Continuous G := (hH.mul (continuous_gaussPdf.comp continuous_fst)).mul
    (continuous_gaussPdf.comp continuous_snd)
  have hGbd : ∀ x y : ℝ, |G (x, y)| ≤ (C * K ^ 2) / ((1 + x ^ 2) * (1 + y ^ 2)) := fun x y => by
    dsimp only [G]
    rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x), abs_of_pos (gaussPdf_pos y)]
    calc |H (x, y)| * gaussPdf x * gaussPdf y
        ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m) * gaussPdf x * gaussPdf y := by
          have h1 := mul_le_mul_of_nonneg_right (hbd x y) (gaussPdf_nonneg x)
          exact mul_le_mul_of_nonneg_right h1 (gaussPdf_nonneg y)
      _ = C * ((1 + |x| ^ m) * gaussPdf x) * ((1 + |y| ^ m) * gaussPdf y) := by ring
      _ ≤ C * (K / (1 + x ^ 2)) * (K / (1 + y ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left (hKbd x) hC
          exact mul_le_mul h1 (hKbd y) (by positivity [gaussPdf_nonneg y]) (by positivity)
      _ = (C * K ^ 2) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
          field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity,
            show (1 + y ^ 2 : ℝ) ≠ 0 by positivity]
  have hswap := impInt_swap_of_sep_tail hGc (by positivity) hGbd
  have hinner_imp_x : ImpIntegrable (fun x => impInt (fun y => G (x, y))) :=
    (impIntegrable_slice_of_sep_tail hGc (by positivity) hGbd).2.1
  have hinner_imp_y : ImpIntegrable (fun y => impInt (fun x => G (x, y))) := by
    have hsw := (impIntegrable_slice_of_sep_tail (G := fun p => G (p.2, p.1))
      (hGc.comp continuous_swap) (M := C * K ^ 2) (by positivity)
      (fun y x => by rw [mul_comm (1 + y ^ 2)]; exact hGbd x y)).2.1
    simpa using hsw
  have hlhs : gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) =
      (gaussZ⁻¹) ^ 2 * impInt (fun x => impInt (fun y => G (x, y))) := by
    unfold gaussExpect1D
    have hinner : ∀ x : ℝ, gaussZ⁻¹ * impInt (fun y => H (x, y) * gaussPdf y) * gaussPdf x =
        gaussZ⁻¹ * impInt (fun y => G (x, y)) := fun x => by
      have hi : ImpIntegrable (fun y => H (x, y) * gaussPdf y) :=
        impIntegrable_poly_gaussPdf (hH.comp (continuous_const.prodMk continuous_id))
          (C := C * (1 + |x| ^ m)) (m := m) (by
            positivity) (fun y => by simpa [mul_assoc] using hbd x y)
      have heq : (fun y => G (x, y)) = fun y => gaussPdf x * (H (x, y) * gaussPdf y) := by
        ext y; dsimp only [G]; ring
      rw [heq, impInt_const_mul (gaussPdf x) hi]; ring
    simp_rw [hinner]
    rw [impInt_const_mul gaussZ⁻¹ hinner_imp_x]; ring
  have hrhs : gaussExpect1D (fun y => gaussExpect1D (fun x => H (x, y))) =
      (gaussZ⁻¹) ^ 2 * impInt (fun y => impInt (fun x => G (x, y))) := by
    unfold gaussExpect1D
    have hinner : ∀ y : ℝ, gaussZ⁻¹ * impInt (fun x => H (x, y) * gaussPdf x) * gaussPdf y =
        gaussZ⁻¹ * impInt (fun x => G (x, y)) := fun y => by
      have hi : ImpIntegrable (fun x => H (x, y) * gaussPdf x) :=
        impIntegrable_poly_gaussPdf (hH.comp (continuous_id.prodMk continuous_const))
          (C := C * (1 + |y| ^ m)) (m := m) (by positivity) (fun x => by have := hbd x y; linarith)
      have heq : (fun x => G (x, y)) = fun x => gaussPdf y * (H (x, y) * gaussPdf x) := by
        ext x; dsimp only [G]; ring
      rw [heq, impInt_const_mul (gaussPdf y) hi]; ring
    simp_rw [hinner]
    rw [impInt_const_mul gaussZ⁻¹ hinner_imp_y]; ring
  rw [hlhs, hrhs, hswap]

lemma poly_abs_linear_bound (a b : ℝ) (m : ℕ) :
    ∃ K > 0, ∀ u v : ℝ, 1 + |a * u + b * v| ^ m ≤ K * (1 + |u| ^ m) * (1 + |v| ^ m) := by
  set M : ℝ := max |a| |b| + 1
  have hM : 0 < M := by positivity
  refine ⟨(2 * M) ^ m + 1, by positivity, fun u v => ?_⟩
  have hlin : |a * u + b * v| ≤ M * (|u| + |v|) := by
    have h1 := abs_add_le (a * u) (b * v)
    rw [abs_mul, abs_mul] at h1
    have ha : |a| ≤ M := by linarith [le_max_left |a| |b|]
    have hb : |b| ≤ M := by linarith [le_max_right |a| |b|]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have hsum : |u| + |v| ≤ 2 * max |u| |v| := by
    linarith [le_max_left |u| |v|, le_max_right |u| |v|]
  have hpow : |a * u + b * v| ^ m ≤ (2 * M) ^ m * (max |u| |v|) ^ m := by
    calc |a * u + b * v| ^ m ≤ (2 * M * max |u| |v|) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) (by nlinarith) m
      _ = (2 * M) ^ m * (max |u| |v|) ^ m := mul_pow _ _ _
  have hmax : (max |u| |v|) ^ m ≤ |u| ^ m + |v| ^ m := by
    rcases le_total |u| |v| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg u) m]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg v) m]
  have hprod : 1 + |u| ^ m + |v| ^ m ≤ (1 + |u| ^ m) * (1 + |v| ^ m) := by
    nlinarith [pow_nonneg (abs_nonneg u) m, pow_nonneg (abs_nonneg v) m]
  have h1 : 1 ≤ (1 + |u| ^ m) * (1 + |v| ^ m) := by
    nlinarith [pow_nonneg (abs_nonneg u) m, pow_nonneg (abs_nonneg v) m]
  nlinarith [pow_nonneg (show 0 ≤ 2 * M by positivity) m, pow_nonneg (abs_nonneg u) m,
    pow_nonneg (abs_nonneg v) m]

lemma gaussExpect2D_givens_zero {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m)) {s : ℝ} (hs : s ^ 2 = 1) :
    gaussExpect1D (fun x => gaussExpect1D (fun y => H (0 * x - s * y, s * x + 0 * y))) =
      gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · have hrew : ∀ x y, H (0 * x - 1 * y, 1 * x + 0 * y) = H (-y, x) := fun x y => by simp
    calc gaussExpect1D (fun x => gaussExpect1D (fun y => H (0 * x - 1 * y, 1 * x + 0 * y)))
        = gaussExpect1D (fun x => gaussExpect1D (fun y => H (-y, x))) :=
          gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hrew x y
      _ = gaussExpect1D (fun x => gaussExpect1D (fun y => H (y, x))) := by
          refine gaussExpect1D_congr fun x => ?_
          exact gaussExpect1D_neg_arg (f := fun y => H (y, x))
            (impIntegrable_poly_gaussPdf (hH.comp (continuous_id.prodMk continuous_const))
              (C := C * (1 + |x| ^ m)) (m := m) (by positivity)
              (fun y => (hbd y x).trans_eq (by ring)))
      _ = gaussExpect1D (fun y => gaussExpect1D (fun x => H (y, x))) :=
          gaussExpect1D_swap_of_poly (H := fun p => H (p.2, p.1)) (hH.comp continuous_swap) hC
            (fun x y => (hbd y x).trans_eq (by ring))
  · have hrew : ∀ x y, H (0 * x - (-1) * y, (-1) * x + 0 * y) = H (y, -x) := fun x y => by simp
    have hsw_neg_c : Continuous (fun p : ℝ × ℝ => H (p.2, -p.1)) :=
      hH.comp (continuous_snd.prodMk continuous_fst.neg)
    have hsw_neg_bd : ∀ x y : ℝ, |H (y, -x)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m) := fun x y => by
      have h := hbd y (-x); rw [abs_neg] at h; exact h.trans_eq (by ring)
    calc gaussExpect1D (fun x => gaussExpect1D (fun y => H (0 * x - (-1) * y, (-1) * x + 0 * y)))
        = gaussExpect1D (fun x => gaussExpect1D (fun y => H (y, -x))) :=
          gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hrew x y
      _ = gaussExpect1D (fun y => gaussExpect1D (fun x => H (y, -x))) :=
          gaussExpect1D_swap_of_poly (H := fun p => H (p.2, -p.1)) hsw_neg_c hC hsw_neg_bd
      _ = gaussExpect1D (fun y => gaussExpect1D (fun x => H (y, x))) := by
          refine gaussExpect1D_congr fun y => ?_
          exact gaussExpect1D_neg_arg (f := fun x => H (y, x))
            (impIntegrable_poly_gaussPdf (hH.comp (continuous_const.prodMk continuous_id))
              (C := C * (1 + |y| ^ m)) (m := m) (by positivity)
              (fun x => (hbd y x).trans_eq (by ring)))

lemma gaussExpect2D_givens_step3 {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m))
    {c s : ℝ} (hc0 : c ≠ 0) (u : ℝ) :
    impInt (fun y => |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c)) =
      gaussPdf u * impInt (fun v => H (u, v) * gaussPdf v) := by
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc0
  let gu : ℝ → ℝ := fun v => H (u, v) * gaussPdf u * gaussPdf v
  have hgu_c : Continuous gu :=
    ((hH.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul continuous_gaussPdf
  have hv_int : ImpIntegrable (fun v => H (u, v) * gaussPdf v) :=
    impIntegrable_poly_gaussPdf (hH.comp (continuous_const.prodMk continuous_id))
      (C := C * (1 + |u| ^ m)) (m := m) (by
        positivity) (fun v => by simpa [mul_assoc] using hbd u v)
  obtain ⟨Kv, hKv, hKv_bd⟩ := gaussPdf_poly_tail m
  have hgu_tail : ∀ v : ℝ, 1 ≤ |v| → |gu v| ≤ (C * (1 + |u| ^ m) * gaussPdf u * Kv) / v ^ 2 :=
    fun v hv => by
    dsimp only [gu]
    rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos u), abs_of_pos (gaussPdf_pos v)]
    have hv2 : 0 < v ^ 2 := by rw [← sq_abs]; positivity
    calc |H (u, v)| * gaussPdf u * gaussPdf v
        ≤ C * (1 + |u| ^ m) * (1 + |v| ^ m) * gaussPdf u * gaussPdf v := by
          have h1 := mul_le_mul_of_nonneg_right (hbd u v) (gaussPdf_nonneg u)
          exact mul_le_mul_of_nonneg_right h1 (gaussPdf_nonneg v)
      _ = (C * (1 + |u| ^ m) * gaussPdf u) * ((1 + |v| ^ m) * gaussPdf v) := by ring
      _ ≤ (C * (1 + |u| ^ m) * gaussPdf u) * (Kv / (1 + v ^ 2)) :=
          mul_le_mul_of_nonneg_left (hKv_bd v) (by positivity [gaussPdf_nonneg u])
      _ = (C * (1 + |u| ^ m) * gaussPdf u * Kv) / (1 + v ^ 2) := by ring
      _ ≤ (C * (1 + |u| ^ m) * gaussPdf u * Kv) / v ^ 2 :=
          div_le_div_of_nonneg_left (by positivity [gaussPdf_nonneg u]) hv2 (by linarith)
  have hshift : HasImpInt (fun t => gu (t + s * u / c)) (impInt gu) :=
    impInt_add_const_of_continuous_tail (s * u / c) (by
      positivity [gaussPdf_nonneg u]) hgu_c hgu_tail
  have hscale : HasImpInt (fun y => gu (c⁻¹ * y + s * u / c)) (|c⁻¹|⁻¹ * impInt gu) :=
    hasImpInt_const_mul_arg (f := fun t => gu (t + s * u / c)) (inv_ne_zero hc0) hshift
  have hmul :
    HasImpInt (fun y => |c|⁻¹ * gu (c⁻¹ * y + s * u / c)) (|c|⁻¹ * (|c⁻¹|⁻¹ * impInt gu)) :=
    hasImpInt_const_mul |c|⁻¹ hscale
  have hsimp_val : |c|⁻¹ * (|c⁻¹|⁻¹ * impInt gu) = impInt gu := by
    rw [abs_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hc_abs_pos.ne', one_mul]
  rw [hsimp_val] at hmul
  have hmatch : ∀ y : ℝ, |c|⁻¹ * gu (c⁻¹ * y + s * u / c) =
      |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c) := fun y => by
    dsimp only [gu]
    have harg : c⁻¹ * y + s * u / c = (s * u + y) / c := by field_simp [hc0]; ring
    rw [harg]; ring
  have hG_has :
    HasImpInt (fun y => |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c))
      (impInt gu) := hasImpInt_congr hmatch hmul
  rw [impInt_eq_of_hasImpInt hG_has]
  have hgu_eq : gu = fun v => gaussPdf u * (H (u, v) * gaussPdf v) := by
    ext v; dsimp only [gu]; ring
  rw [hgu_eq, impInt_const_mul (gaussPdf u) hv_int]


end GaussianExpectation
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
