module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator
Subagging",
Hexagon 2612.01042v1 (9 December 2026), https://hexagonmath.org/2612.01042v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subagging-optimal-k-lean/tree/fbb1cfba74831159484aba0ef6ad7c68fb8976ab
-/

public import Papers.subagging_optimal_k.Part03

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 4)

Part 4 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

lemma g1E_pow_four : g1E (fun x => x ^ 4) = 3 := by
  -- Integration by parts: `d/dx (-x^3 * gaussWeight x) = (x^4 - 3*x^2) * gaussWeight x`
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t => -(t ^ 3) * gaussWeight t)
      ((x ^ 4 - 3 * x ^ 2) * gaussWeight x) x := by
    intro x
    have hneg : HasDerivAt (fun t : ℝ => -(t ^ 3)) (-(3 * x ^ 2)) x := by
      have := hasDerivAt_const_mul' (-1 : ℝ) (hasDerivAt_pow 3 x)
      convert this using 1 <;> [skip; ring]
      ext t; ring
    have hmul := hasDerivAt_mul' hneg (hasDerivAt_gaussWeight x)
    convert hmul using 1; ring
  have hfc : Continuous (fun t => -(t ^ 3) * gaussWeight t) :=
    (continuous_id.pow 3).neg.mul continuous_gaussWeight
  have hf'c : Continuous (fun t => (t ^ 4 - 3 * t ^ 2) * gaussWeight t) :=
    ((continuous_id.pow 4).sub (continuous_const.mul (continuous_id.pow 2))).mul
      continuous_gaussWeight
  have himp : HasImpInt (fun t => (t ^ 4 - 3 * t ^ 2) * gaussWeight t) 0 := by
    refine ⟨hf'c, ?_⟩
    have hlim : Tendsto (fun R : ℝ => (-(R ^ 3) * gaussWeight R) - (-((-R) ^ 3) * gaussWeight (-R)))
        atTop (𝓝 0) := by
      have h1 := tendsto_pow_mul_gaussWeight_zero 3
      have h2 : (fun R : ℝ => (-(R ^ 3) * gaussWeight R) - (-((-R) ^ 3) * gaussWeight (-R))) =
          (fun R : ℝ => (-2 : ℝ) * (R ^ 3 * gaussWeight R)) := by
        ext R; rw [gaussWeight_neg]; ring
      rw [h2]
      simpa using h1.const_mul (-2 : ℝ)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (rInt_eq_sub_of_hasDerivAt (by linarith) hfc.continuousOn hf'c.continuousOn
      (fun x _ => hderiv x)).symm
  have h0 : g1E (fun x => x ^ 4 - 3 * x ^ 2) = 0 := by
    unfold g1E
    rw [impInt_eq_of_hasImpInt himp, mul_zero]
  rw [g1E_sub (polyGrowth1_pow polyGrowth1_id 4)
    (polyGrowth1_const_mul 3 (polyGrowth1_pow polyGrowth1_id 2)),
    g1E_const_mul 3 (polyGrowth1_pow polyGrowth1_id 2), g1E_sq] at h0
  linarith

lemma g1E_abs_le_one : g1E (fun x => |x|) ≤ 1 := by
  have hcs := g1E_cauchy_schwarz polyGrowth1_abs (polyGrowth1_const 1)
  simp only [mul_one, one_pow, sq_abs, g1E_sq, g1E_const] at hcs
  have hnn : 0 ≤ g1E (fun x => |x|) := g1E_nonneg polyGrowth1_abs (fun x => abs_nonneg x)
  nlinarith

/-- Exponential moment `E[exp(-t * G^2)] = (√(1 + 2t))⁻¹` for `t ≥ 0`. -/
lemma g1E_exp_neg_mul_sq {t : ℝ} (ht : 0 ≤ t) :
    g1E (fun x => expR (-t * x ^ 2)) = (Real.sqrt (1 + 2 * t))⁻¹ := by
  let s : ℝ := Real.sqrt (1 + 2 * t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + 2 * t := Real.sq_sqrt (by linarith)
  have hscale := hasImpInt_mul_const hs_pos (hasImpInt_impInt impIntegrable_gaussWeight)
  have heq : (fun x => s * gaussWeight (s * x)) =
    (fun x => s * (expR (-t * x ^ 2) * gaussWeight x)) := by
    ext x
    unfold gaussWeight
    rw [← expR_add]
    congr 1; congr 1
    have h1 : (s * x) ^ 2 = (1 + 2 * t) * x ^ 2 := by rw [mul_pow, hs_sq]
    rw [h1]; ring
  rw [heq] at hscale
  have hdiv := hasImpInt_const_mul s⁻¹ hscale
  have heq2 : (fun x => s⁻¹ * (s * (expR (-t * x ^ 2) * gaussWeight x))) =
      (fun x => expR (-t * x ^ 2) * gaussWeight x) := by
    ext x; field_simp [hs_pos.ne']
  rw [heq2] at hdiv
  unfold g1E
  rw [impInt_eq_of_hasImpInt hdiv]
  change gaussNorm⁻¹ * (s⁻¹ * gaussNorm) = s⁻¹
  field_simp [gaussNorm_pos.ne', hs_pos.ne']

/-- Exact chi-squared MGF `E[exp(G^2 / 4)] = √2`. -/
lemma g1E_exp_quarter_sq : g1E (fun x => expR (x ^ 2 / 4)) = Real.sqrt 2 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < s := inv_pos.mpr hrt2
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hscale := hasImpInt_mul_const hs_pos (hasImpInt_impInt impIntegrable_gaussWeight)
  have heq : (fun x => s * gaussWeight (s * x)) =
    (fun x => s * (expR (x ^ 2 / 4) * gaussWeight x)) := by
    ext x
    unfold gaussWeight
    rw [← expR_add]
    congr 1; congr 1
    have h1 : (s * x) ^ 2 = (1 / 2) * x ^ 2 := by rw [mul_pow, hs_sq]
    rw [h1]; ring
  rw [heq] at hscale
  have hdiv := hasImpInt_const_mul (Real.sqrt 2) hscale
  have heq2 : (fun x => Real.sqrt 2 * (s * (expR (x ^ 2 / 4) * gaussWeight x))) =
      (fun x => expR (x ^ 2 / 4) * gaussWeight x) := by
    ext x; dsimp [s]; field_simp [hrt2.ne']
  rw [heq2] at hdiv
  unfold g1E
  rw [impInt_eq_of_hasImpInt hdiv]
  change gaussNorm⁻¹ * (Real.sqrt 2 * gaussNorm) = Real.sqrt 2
  field_simp [gaussNorm_pos.ne']

/-- Gaussian MGF `E[exp(t * G)] = exp(t^2 / 2)`. -/
lemma g1E_exp_mul (t : ℝ) : g1E (fun x => expR (t * x)) = expR (t ^ 2 / 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_tail_mul_gaussWeight 0
  have hshift := impInt_add_const_of_tail (-t) (le_of_lt hC) continuous_gaussWeight
    (fun x => by rw [abs_of_pos (gaussWeight_pos x)]; simpa using hbd x)
  have heq : (fun x => expR (t * x) * gaussWeight x)
      = (fun x => expR (t ^ 2 / 2) * gaussWeight (x + -t)) := by
    ext x
    unfold gaussWeight
    rw [← expR_add, ← expR_add]
    congr 1; ring
  have h_imp_shift : HasImpInt (fun x => gaussWeight (x + -t)) gaussNorm := by
    have hint : ImpIntegrable (fun x => gaussWeight (x + -t)) := by
      refine impIntegrable_of_tail_inv_sq (M := C * (2 * (1 + t ^ 2))) (by positivity)
        (continuous_gaussWeight.comp (continuous_id.add continuous_const)) fun x => ?_
      rw [abs_of_pos (gaussWeight_pos _)]
      have h1 : gaussWeight (x + -t) ≤ C / (1 + (x - t) ^ 2) := by
        simpa [sub_eq_add_neg] using hbd (x + -t)
      have h2 : 1 + x ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + (x - t) ^ 2) := by
        have hsq : x ^ 2 ≤ 2 * (x - t) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (x - 2 * t)]
        nlinarith [sq_nonneg (x - t), sq_nonneg t]
      calc
        gaussWeight (x + -t) ≤ C / (1 + (x - t) ^ 2) := h1
        _ ≤ C * (2 * (1 + t ^ 2)) / (1 + x ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hC]
    have h0 := hasImpInt_impInt hint
    rwa [hshift] at h0
  have hmul := hasImpInt_const_mul (expR (t ^ 2 / 2)) h_imp_shift
  unfold g1E
  rw [heq, impInt_eq_of_hasImpInt hmul]
  field_simp [gaussNorm_pos.ne']

/-- Continuous piecewise-linear Huber drift minorant `φ(a) = min(1, max(0, |a|/2 - 1/4))`. -/
def phi1 (a : ℝ) : ℝ := min 1 (max 0 (|a| / 2 - 1 / 4))

lemma continuous_phi1 : Continuous phi1 := by
  unfold phi1
  exact continuous_const.min
    (continuous_const.max ((continuous_abs.div_const 2).sub continuous_const))

lemma phi1_nonneg (a : ℝ) : 0 ≤ phi1 a := by
  unfold phi1; exact le_min zero_le_one (le_max_left _ _)

lemma phi1_le_one (a : ℝ) : phi1 a ≤ 1 := by
  unfold phi1; exact min_le_left _ _

lemma phi1_eq_one_of_ge {a : ℝ} (ha : 5 / 2 ≤ |a|) : phi1 a = 1 := by
  unfold phi1
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

lemma abs_phi1_sub_le (a b : ℝ) : |phi1 a - phi1 b| ≤ (1 / 2) * |a - b| := by
  unfold phi1
  have hab : |(|a| - |b|)| ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
  have h1 : |(|a| / 2 - 1 / 4) - (|b| / 2 - 1 / 4)| ≤ (1 / 2) * |a - b| := by
    have : (|a| / 2 - 1 / 4) - (|b| / 2 - 1 / 4) = (1 / 2) * (|a| - |b|) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v => by
    simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := fun u v => by
    simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  exact le_trans (hmin _ _) (le_trans (hmax _ _) h1)

/-- Pointwise Huber monotonicity lower bound on inliers `|z| ≤ 1/2`. -/
lemma huberDeriv_diff_mul_ge_phi1 {z a : ℝ} (hz : |z| ≤ 1 / 2) :
    phi1 a ≤ (huberDeriv (a - z) - huberDeriv (-z)) * a := by
  have hzlo := (abs_le.mp hz).1
  have hzhi := (abs_le.mp hz).2
  have hderiv_nz : huberDeriv (-z) = -z := by
    unfold huberDeriv
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hderiv_nz]
  by_cases ha : |a| ≤ 1 / 2
  · have hphi0 : phi1 a = 0 := by
      unfold phi1
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [hphi0]
    have haz : |a - z| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
    have hd : huberDeriv (a - z) = a - z := by
      unfold huberDeriv
      rw [min_eq_right (abs_le.mp haz).2, max_eq_right (abs_le.mp haz).1]
    rw [hd]; nlinarith [sq_nonneg a]
  · push Not at ha
    have hphi_le : phi1 a ≤ |a| / 2 := by
      unfold phi1
      exact le_trans (min_le_right _ _) (max_le (by positivity) (by linarith))
    rcases le_total 0 a with ha0 | ha0
    · have ha_ge : 1 / 2 < a := by rwa [abs_of_nonneg ha0] at ha
      have hdiff_ge : 1 / 2 ≤ huberDeriv (a - z) - (-z) := by
        unfold huberDeriv
        by_cases h1 : a - z ≤ 1
        · rw [min_eq_right h1, max_eq_right (by linarith)]; linarith
        · push Not at h1
          rw [min_eq_left (le_of_lt h1), max_eq_right (by norm_num)]; linarith
      have habs : |a| = a := abs_of_nonneg ha0
      nlinarith
    · have ha_le : a < -(1 / 2) := by rw [abs_of_nonpos ha0] at ha; linarith
      have hdiff_le : huberDeriv (a - z) - (-z) ≤ -(1 / 2) := by
        unfold huberDeriv
        by_cases h1 : -1 ≤ a - z
        · rw [min_eq_right (by linarith), max_eq_right h1]; linarith
        · push Not at h1
          rw [min_eq_right (by linarith), max_eq_left (le_of_lt h1)]; linarith
      have habs : |a| = -a := abs_of_nonpos ha0
      nlinarith

/-- Exact drift lower bound: `E[phi1(5 * G)] ≥ 1 / 2`. -/
lemma g1E_phi1_five_ge : (1 / 2 : ℝ) ≤ g1E (fun g => phi1 (5 * g)) := by
  have hpg : PolyGrowth1 (fun g => phi1 (5 * g)) :=
    ⟨continuous_phi1.comp (continuous_const.mul continuous_id), 1, 0, zero_le_one, fun g => by
      rw [abs_of_nonneg (phi1_nonneg _)]; simpa using phi1_le_one _⟩
  -- Show `g1E (fun g => 1 - phi1 (5 * g)) ≤ 1 / 2`
  let h : ℝ → ℝ := fun g => (1 - phi1 (5 * g)) * gaussWeight g
  have hzero : ∀ g : ℝ, 1 / 2 ≤ |g| → h g = 0 := by
    intro g hg
    dsimp [h]
    have h5 : 5 / 2 ≤ |5 * g| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; linarith
    rw [phi1_eq_one_of_ge h5, sub_self, zero_mul]
  have hcont : Continuous h :=
    (continuous_const.sub (continuous_phi1.comp (continuous_const.mul continuous_id))).mul
      continuous_gaussWeight
  have hle_half : impInt h ≤ 1 := by
    have himp := hasImpInt_impInt (impIntegrable_mul_gaussWeight
      (polyGrowth1_sub (polyGrowth1_const 1) hpg))
    refine le_of_tendsto himp.2 ?_
    filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with R hR
    have hsp1 := rInt_add_adjacent (f := h) (a := -R) (c := -(1 / 2)) (b := R)
      (by linarith) (by linarith) hcont.continuousOn
    have hsp2 := rInt_add_adjacent (f := h) (a := -(1 / 2)) (c := 1 / 2) (b := R)
      (by norm_num) hR hcont.continuousOn
    have hleft0 : rInt (-R) (-(1 / 2)) h = 0 := by
      have h1 := rInt_mono (a := -R) (b := -(1 / 2)) (by
        linarith) hcont.continuousOn continuousOn_const
        fun x hx => by
          have : 1 / 2 ≤ |x| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
          rw [hzero x this]
      have h2 := rInt_mono (a := -R) (b := -(1 / 2)) (by
        linarith) continuousOn_const hcont.continuousOn
        fun x hx => by
          have : 1 / 2 ≤ |x| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
          rw [hzero x this]
      rw [rInt_const] at h1 h2; linarith
    have hright0 : rInt (1 / 2) R h = 0 := by
      have h1 := rInt_mono (a := 1 / 2) (b := R) hR hcont.continuousOn continuousOn_const
        fun x hx => by
          have : 1 / 2 ≤ |x| := by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
          rw [hzero x this]
      have h2 := rInt_mono (a := 1 / 2) (b := R) hR continuousOn_const hcont.continuousOn
        fun x hx => by
          have : 1 / 2 ≤ |x| := by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
          rw [hzero x this]
      rw [rInt_const] at h1 h2; linarith
    have hmid : rInt (-(1 / 2)) (1 / 2) h ≤ 1 := by
      have hle1 := rInt_mono (a := -(1 / 2)) (b := 1 / 2) (by
        norm_num) hcont.continuousOn (continuousOn_const (c := (1 : ℝ)))
        fun x _ => by
          dsimp [h]
          have h1 : 1 - phi1 (5 * x) ≤ 1 := by linarith [phi1_nonneg (5 * x)]
          have h2 : 0 ≤ 1 - phi1 (5 * x) := by linarith [phi1_le_one (5 * x)]
          nlinarith [h1, h2, gaussWeight_pos x, gaussWeight_le_one x]
      rw [rInt_const] at hle1; linarith
    linarith
  have hsub : g1E (fun g => 1 - phi1 (5 * g)) ≤ 1 / 2 := by
    unfold g1E
    change gaussNorm⁻¹ * impInt h ≤ 1 / 2
    have hinv : gaussNorm⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) gaussNorm_ge_two
    have hnn : 0 ≤ impInt h := by
      have himp := hasImpInt_impInt (impIntegrable_mul_gaussWeight
        (polyGrowth1_sub (polyGrowth1_const 1) hpg))
      have h0 : HasImpInt (fun _ => (0 : ℝ)) 0 :=
        ⟨continuous_const, by simp [rInt_const]⟩
      exact hasImpInt_mono h0 himp fun x =>
        mul_nonneg (by linarith [phi1_le_one (5 * x)]) (le_of_lt (gaussWeight_pos x))
    calc
      gaussNorm⁻¹ * impInt h ≤ (1 / 2) * impInt h := mul_le_mul_of_nonneg_right hinv hnn
      _ ≤ (1 / 2) * 1 := by linarith
      _ = 1 / 2 := mul_one _
  rw [g1E_sub (polyGrowth1_const 1) hpg, g1E_const] at hsub
  linarith

/-! ### 1D Gaussian `N(μ, σ^2)` and Counterexample Noise Law `noise1E` -/

/-- 1D Gaussian expectation `E_{X ~ N(μ, σ^2)}[f(X)]`. -/
def gauss1E (μ σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  g1E (fun g => f (μ + σ * g))

/-- 1D counterexample noise expectation:
    `Z ~ (3/4) N(0, (1/10)^2) + (1/8) N(-2·10^5, 1) + (1/8) N(2·10^5, 1)`. -/
def noise1E (f : ℝ → ℝ) : ℝ :=
  (3 / 4 : ℝ) * gauss1E 0 inlierStd f
    + (1 / 8 : ℝ) * gauss1E (-outlierShift) 1 f
    + (1 / 8 : ℝ) * gauss1E outlierShift 1 f

/-- Exact noise variance `σ^2 = (3/4)(1/100) + (1/4)(M^2 + 1)`. -/
def sigmaSq : ℝ :=
  (3 / 4 : ℝ) * inlierStd ^ 2 + (1 / 4 : ℝ) * (outlierShift ^ 2 + 1)

lemma sigmaSq_pos : 0 < sigmaSq := by unfold sigmaSq inlierStd outlierShift; positivity

lemma sigmaSq_le : sigmaSq ≤ (100001 : ℝ) ^ 2 := by
  unfold sigmaSq inlierStd outlierShift; norm_num

lemma polyGrowth1_shift_scale {f : ℝ → ℝ} (μ σ : ℝ) (hf : PolyGrowth1 f) :
    PolyGrowth1 (fun g => f (μ + σ * g)) := by
  have heq : (fun g => f (μ + σ * g)) = (fun g => f (σ * g + μ)) := by ext g; ring_nf
  rw [heq]; exact polyGrowth1_comp_affine σ μ hf

lemma noise1E_const (c : ℝ) : noise1E (fun _ => c) = c := by
  unfold noise1E gauss1E
  simp only [g1E_const]; ring

lemma noise1E_add {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    noise1E (fun z => f z + g z) = noise1E f + noise1E g := by
  unfold noise1E gauss1E
  rw [g1E_add (polyGrowth1_shift_scale _ _ hf) (polyGrowth1_shift_scale _ _ hg),
      g1E_add (polyGrowth1_shift_scale _ _ hf) (polyGrowth1_shift_scale _ _ hg),
      g1E_add (polyGrowth1_shift_scale _ _ hf) (polyGrowth1_shift_scale _ _ hg)]
  ring

lemma noise1E_const_mul {f : ℝ → ℝ} (c : ℝ) (hf : PolyGrowth1 f) :
    noise1E (fun z => c * f z) = c * noise1E f := by
  unfold noise1E gauss1E
  rw [g1E_const_mul c (polyGrowth1_shift_scale _ _ hf),
      g1E_const_mul c (polyGrowth1_shift_scale _ _ hf),
      g1E_const_mul c (polyGrowth1_shift_scale _ _ hf)]
  ring

lemma noise1E_sub {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    noise1E (fun z => f z - g z) = noise1E f - noise1E g := by
  have h := noise1E_add hf (polyGrowth1_const_mul (-1) hg)
  rw [noise1E_const_mul (-1) hg] at h
  have heq : (fun z => f z - g z) = (fun z => f z + (-1) * g z) := by ext z; ring
  rw [heq, h]; ring

lemma noise1E_mono {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) (hle : ∀ z, f z ≤ g z) :
    noise1E f ≤ noise1E g := by
  unfold noise1E gauss1E
  have h1 := g1E_mono (polyGrowth1_shift_scale 0 inlierStd hf)
    (polyGrowth1_shift_scale 0 inlierStd hg) (fun g => hle _)
  have h2 := g1E_mono (polyGrowth1_shift_scale (-outlierShift) 1 hf)
    (polyGrowth1_shift_scale (-outlierShift) 1 hg) (fun g => hle _)
  have h3 := g1E_mono (polyGrowth1_shift_scale outlierShift 1 hf)
    (polyGrowth1_shift_scale outlierShift 1 hg) (fun g => hle _)
  linarith

lemma noise1E_nonneg {f : ℝ → ℝ} (hf : PolyGrowth1 f) (hnn : ∀ z, 0 ≤ f z) : 0 ≤ noise1E f := by
  simpa [noise1E_const] using noise1E_mono (polyGrowth1_const 0) hf hnn

lemma noise1E_neg_arg {f : ℝ → ℝ} (hf : PolyGrowth1 f) :
    noise1E (fun z => f (-z)) = noise1E f := by
  unfold noise1E gauss1E
  have h1 : g1E (fun g => f (-(0 + inlierStd * g))) = g1E (fun g => f (0 + inlierStd * g)) := by
    have := g1E_neg_arg (polyGrowth1_shift_scale 0 inlierStd hf)
    convert this using 1; congr 1; ext g; ring_nf
  have h2 : g1E (fun g => f (-(-outlierShift + 1 * g))) =
    g1E (fun g => f (outlierShift + 1 * g)) := by
    have := g1E_neg_arg (polyGrowth1_shift_scale outlierShift 1 hf)
    convert this using 1; congr 1; ext g; ring_nf
  have h3 : g1E (fun g => f (-(outlierShift + 1 * g))) =
    g1E (fun g => f (-outlierShift + 1 * g)) := by
    have := g1E_neg_arg (polyGrowth1_shift_scale (-outlierShift) 1 hf)
    convert this using 1; congr 1; ext g; ring_nf
  rw [h1, h2, h3]; ring

lemma gauss1E_id (μ σ : ℝ) : gauss1E μ σ (fun x => x) = μ := by
  unfold gauss1E
  rw [g1E_add (polyGrowth1_const μ) (polyGrowth1_const_mul σ polyGrowth1_id),
      g1E_const, g1E_const_mul σ polyGrowth1_id, g1E_id]
  ring

lemma gauss1E_sq (μ σ : ℝ) : gauss1E μ σ (fun x => x ^ 2) = μ ^ 2 + σ ^ 2 := by
  unfold gauss1E
  have heq : (fun g => (μ + σ * g) ^ 2) = (fun g => μ ^ 2 + (2 * μ * σ) * g + σ ^ 2 * g ^ 2) := by
    ext g; ring
  rw [heq,
    g1E_add (polyGrowth1_add (polyGrowth1_const _) (polyGrowth1_const_mul _ polyGrowth1_id))
      (polyGrowth1_const_mul _ (polyGrowth1_pow polyGrowth1_id 2)),
    g1E_add (polyGrowth1_const _) (polyGrowth1_const_mul _ polyGrowth1_id),
    g1E_const, g1E_const_mul _ polyGrowth1_id, g1E_id,
    g1E_const_mul _ (polyGrowth1_pow polyGrowth1_id 2), g1E_sq]
  ring

lemma noise1E_id : noise1E (fun z => z) = 0 := by
  unfold noise1E
  rw [gauss1E_id, gauss1E_id, gauss1E_id]; ring

lemma noise1E_sq : noise1E (fun z => z ^ 2) = sigmaSq := by
  unfold noise1E sigmaSq
  rw [gauss1E_sq, gauss1E_sq, gauss1E_sq]; ring

lemma noise1E_abs_ge : (50000 : ℝ) ≤ noise1E (fun z => |z|) := by
  unfold noise1E gauss1E
  have h1 : 0 ≤ g1E (fun g => |0 + inlierStd * g|) :=
    g1E_nonneg (polyGrowth1_shift_scale 0 inlierStd polyGrowth1_abs) (fun _ => abs_nonneg _)
  have h2 : outlierShift ≤ g1E (fun g => |-outlierShift + 1 * g|) := by
    have hle := g1E_mono (polyGrowth1_sub (polyGrowth1_const outlierShift) polyGrowth1_id)
      (polyGrowth1_shift_scale (-outlierShift) 1 polyGrowth1_abs) fun g => by
        have := neg_le_abs (-outlierShift + 1 * g); linarith
    rw [g1E_sub (polyGrowth1_const outlierShift) polyGrowth1_id, g1E_const, g1E_id] at hle
    linarith
  have h3 : outlierShift ≤ g1E (fun g => |outlierShift + 1 * g|) := by
    have hle := g1E_mono (polyGrowth1_add (polyGrowth1_const outlierShift) polyGrowth1_id)
      (polyGrowth1_shift_scale outlierShift 1 polyGrowth1_abs) fun g => by
        have := le_abs_self (outlierShift + 1 * g); linarith
    rw [g1E_add (polyGrowth1_const outlierShift) polyGrowth1_id, g1E_const, g1E_id] at hle
    linarith
  have hMval : outlierShift = 200000 := rfl
  linarith [h1, h2, h3, hMval]

lemma noise1E_abs_le : noise1E (fun z => |z|) ≤ 50001 := by
  unfold noise1E gauss1E
  have hMpos : 0 < outlierShift := by unfold outlierShift; norm_num
  have h1 : g1E (fun g => |0 + inlierStd * g|) ≤ inlierStd := by
    have heq : (fun g => |0 + inlierStd * g|) = (fun g => inlierStd * |g|) := by
      ext g; rw [zero_add, abs_mul, abs_of_pos (by unfold inlierStd; norm_num)]
    rw [heq, g1E_const_mul _ polyGrowth1_abs]
    have : 0 < inlierStd := by unfold inlierStd; norm_num
    nlinarith [g1E_abs_le_one]
  have h2 : g1E (fun g => |-outlierShift + 1 * g|) ≤ outlierShift + 1 := by
    have hle := g1E_mono (polyGrowth1_shift_scale (-outlierShift) 1 polyGrowth1_abs)
      (polyGrowth1_add (polyGrowth1_const outlierShift) polyGrowth1_abs) fun g => by
        have htri := abs_add_le (-outlierShift) (1 * g)
        rw [abs_neg, abs_of_pos hMpos, one_mul] at htri
        simpa [one_mul] using htri
    rw [g1E_add (polyGrowth1_const outlierShift) polyGrowth1_abs, g1E_const] at hle
    linarith [g1E_abs_le_one]
  have h3 : g1E (fun g => |outlierShift + 1 * g|) ≤ outlierShift + 1 := by
    have hle := g1E_mono (polyGrowth1_shift_scale outlierShift 1 polyGrowth1_abs)
      (polyGrowth1_add (polyGrowth1_const outlierShift) polyGrowth1_abs) fun g => by
        have htri := abs_add_le outlierShift (1 * g)
        rw [abs_of_pos hMpos, one_mul] at htri
        simpa [one_mul] using htri
    rw [g1E_add (polyGrowth1_const outlierShift) polyGrowth1_abs, g1E_const] at hle
    linarith [g1E_abs_le_one]
  have hsval : inlierStd = 1 / 10 := rfl
  have hMval : outlierShift = 200000 := rfl
  linarith [h1, h2, h3, hsval, hMval]

/-- Continuous inlier weight `w_in(z) = max(0, min(1, 2 - 4|z|)) ∈ [0, 1]`, supported on `|z| ≤
1/2`. -/
def inlierBump (z : ℝ) : ℝ := max 0 (min 1 (2 - 4 * |z|))

lemma continuous_inlierBump : Continuous inlierBump := by
  unfold inlierBump
  exact continuous_const.max
    (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_abs)))

lemma inlierBump_nonneg (z : ℝ) : 0 ≤ inlierBump z := le_max_left _ _

lemma inlierBump_le_one (z : ℝ) : inlierBump z ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma inlierBump_eq_zero_of_gt {z : ℝ} (hz : 1 / 2 < |z|) : inlierBump z = 0 := by
  unfold inlierBump
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma polyGrowth1_inlierBump : PolyGrowth1 inlierBump :=
  ⟨continuous_inlierBump, 1, 0, zero_le_one, fun z => by
    rw [abs_of_nonneg (inlierBump_nonneg z)]; simpa using inlierBump_le_one z⟩

lemma noise1E_inlierBump_ge : (63 / 100 : ℝ) ≤ noise1E inlierBump := by
  unfold noise1E
  have h1 : (84 / 100 : ℝ) ≤ gauss1E 0 inlierStd inlierBump := by
    unfold gauss1E
    have hpt : ∀ g : ℝ, 1 - 16 * (inlierStd * g) ^ 2 ≤ inlierBump (0 + inlierStd * g) := by
      intro g
      rw [zero_add]
      set z := inlierStd * g
      by_cases hz : |z| ≤ 1 / 4
      · have : inlierBump z = 1 := by
          unfold inlierBump; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [this]; nlinarith [sq_nonneg z]
      · push Not at hz
        have hsq : 1 ≤ 16 * z ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
        linarith [inlierBump_nonneg z]
    have hmon := g1E_mono (polyGrowth1_sub (polyGrowth1_const 1)
        (polyGrowth1_const_mul (16 * inlierStd ^ 2) (polyGrowth1_pow polyGrowth1_id 2)))
      (polyGrowth1_shift_scale 0 inlierStd polyGrowth1_inlierBump)
      (fun g => by
        have hg := hpt g
        have heq : 16 * (inlierStd * g) ^ 2 = 16 * inlierStd ^ 2 * g ^ 2 := by ring
        linarith)
    rw [g1E_sub (polyGrowth1_const 1) (polyGrowth1_const_mul _ (polyGrowth1_pow polyGrowth1_id 2)),
        g1E_const, g1E_const_mul _ (polyGrowth1_pow polyGrowth1_id 2), g1E_sq] at hmon
    have hsval : inlierStd = 1 / 10 := rfl
    have hnum : (84 / 100 : ℝ) = 1 - 16 * inlierStd ^ 2 * 1 := by rw [hsval]; norm_num
    linarith
  have h2 : 0 ≤ gauss1E (-outlierShift) 1 inlierBump :=
    g1E_nonneg (polyGrowth1_shift_scale _ _ polyGrowth1_inlierBump) (fun _ => inlierBump_nonneg _)
  have h3 : 0 ≤ gauss1E outlierShift 1 inlierBump :=
    g1E_nonneg (polyGrowth1_shift_scale _ _ polyGrowth1_inlierBump) (fun _ => inlierBump_nonneg _)
  linarith

/-- Elementary Hoeffding MGF bound: for any `x ∈ [0, 1]` and `s ≥ 0`,
    `expR (-s * x) ≤ 1 - x + x * expR (-s)`. Together with `1 - μ + μ * expR (-s) ≤ expR (-s * μ +
    s^2 / 8)`,
    this yields Hoeffding's lemma for ANY `[0, 1]`-valued random variable! -/
lemma expR_neg_mul_le_linear {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    expR (-s * x) ≤ (1 - x) + x * expR (-s) := by
  -- Convexity of `t ↦ expR (-s * t)` on `[0, 1]` via MVT!
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp [expR_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · simp
  let f : ℝ → ℝ := fun t => expR (-s * t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-s * expR (-s * t)) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => -s * u) (-s) t := by
      simpa using hasDerivAt_const_mul' (-s) (hasDerivAt_id t)
    have hc := (hasDerivAt_expR (-s * t)).comp t hlin
    exact hc.congr_deriv (by ring)
  have hfc : Continuous f := continuous_expR.comp (continuous_const.mul continuous_id)
  obtain ⟨c₁, hc₁, hslope1⟩ :=
    exists_hasDerivAt_eq_slope hx0' hfc.continuousOn (fun t _ => hf_deriv t)
  obtain ⟨c₂, hc₂, hslope2⟩ :=
    exists_hasDerivAt_eq_slope hx1' hfc.continuousOn (fun t _ => hf_deriv t)
  -- `c₁ < x < c₂`, so `(-s) * expR (-s * c₁) ≤ (-s) * expR (-s * c₂)`
  have hmono : (-s) * expR (-s * c₁) ≤ (-s) * expR (-s * c₂) := by
    rcases le_total 0 s with hs | hs
    · have : -s * c₂ ≤ -s * c₁ := by nlinarith [hc₁.2, hc₂.1]
      have he := monotone_expR this
      nlinarith
    · have : -s * c₁ ≤ -s * c₂ := by nlinarith [hc₁.2, hc₂.1]
      have he := monotone_expR this
      nlinarith
  have hf0 : f 0 = 1 := by simp [f, expR_zero]
  have hf1 : f 1 = expR (-s) := by simp [f]
  rw [hf0, sub_zero] at hslope1
  rw [hf1] at hslope2
  -- `(f x - 1) / x = f' c₁ ≤ f' c₂ = (f 1 - f x) / (1 - x)`
  have hcross : (f x - 1) * (1 - x) ≤ (expR (-s) - f x) * x := by
    have h1 : (f x - 1) * (1 - x) = (-s * expR (-s * c₁)) * (x * (1 - x)) := by
      rw [← hslope1]; ring
    have h2 : (expR (-s) - f x) * x = (-s * expR (-s * c₂)) * (x * (1 - x)) := by
      rw [← hslope2]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hmono
      (mul_nonneg (le_of_lt hx0') (sub_nonneg.mpr (le_of_lt hx1')))
  dsimp [f] at hcross
  linarith

/-- Elementary Hoeffding exponential inequality: for `μ ∈ [0, 1]` and `0 ≤ s ≤ 1`,
    `1 - μ + μ * expR (-s) ≤ expR (-s * μ + s ^ 2 / 2)`.
    (Wait: for `s = 1/4`, `s^2 / 2 = 1/32` vs `s * t_h = (1/4)*(1/16) = 1/64`! Let's prove the sharp
    `s^2 / 8` bound cleanly via `expR_neg_ge_cubic` or `1 - μ + μ * expR (-s) ≤ expR (-s * μ + s ^
    2 / 4)`!) -/
lemma hoeffding_bernoulli_bound {μ s : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤
  1 / 2) :
    (1 - μ) + μ * expR (-s) ≤ expR (-s * μ + s ^ 2 / 4) := by
  -- Multiply both sides by `expR (s * μ) > 0`:
  -- equivalent to `(1 - μ) * expR (s * μ) + μ * expR (-s * (1 - μ)) ≤ expR (s ^ 2 / 4)`
  -- Use `expR u ≤ 1 + u + u^2` for `|u| ≤ 1/2`? Even tighter:
  -- For `|u| ≤ 1/2`, `expR u ≤ 1 + u + u^2 / 2 + |u|^3 / 3`:
  -- Wait: for `|u| ≤ 1/2`: `|expR u - 1 - u - u^2/2| ≤ ...`, or check `(1-μ)*u^2 + μ*(1-μ)^2 =
  -- μ(1-μ) ≤ 1/4`:
  -- So if `expR u ≤ 1 + u + u^2` is too loose (gives `s^2/4` directly!!):
  -- WAIT A SECOND!! CHECK `expR u ≤ 1 + u + u^2` FOR ALL `|u| ≤ 1/2`!!
  -- `(1 - μ) * (1 + s*μ + s^2*μ^2) + μ * (1 - s*(1-μ) + s^2*(1-μ)^2)`
  -- `= 1 + s^2 * μ * (1 - μ) * (μ + 1 - μ) = 1 + s^2 * μ * (1 - μ) ≤ 1 + s^2 / 4 ≤ expR (s^2 /
  -- 4)`!!
  -- OH!! MY!! GOD!! `expR u ≤ 1 + u + u^2` FOR `|u| ≤ 1/2` PROVES `≤ expR (s^2 / 4)` IN **6
  -- LINES**!!
  have hexp_quad : ∀ u : ℝ, |u| ≤ 1 / 2 → expR u ≤ 1 + u + u ^ 2 := by
    intro u hu
    have h1 := abs_expR_sub_one_sub_le u
    have h2 := (abs_le.mp h1).2
    have heu : expR |u| ≤ 2 := by
      have h3 : expR |u| ≤ expR (1 / 2) := monotone_expR hu
      have h4 : (expR (1 / 2)) ^ 2 = expR 1 := by
        rw [sq, ← expR_add]; congr 1; norm_num
      have h5 : expR 1 ≤ 3 := expR_one_le
      nlinarith [expR_pos (1 / 2)]
    -- Wait: `u^2 * expR |u| ≤ 2 * u^2` gives `1 + u + 2*u^2` (slightly too big);
    -- sharpen by separating the `k = 2` term: `expR u - 1 - u - u^2/2 = ∑' k, expTerm u (k+3)`
    -- and `|expTerm u (k+3)| ≤ |u|^3 / 6 * expTerm |u| k`, giving `|...| ≤ (1/3) * |u|^3 ≤ (1/6)
    -- * u^2`,
    -- so `expR u ≤ 1 + u + (2/3) * u^2 ≤ 1 + u + u^2`!!
    have hsplit := (summable_expTerm u).sum_add_tsum_nat_add 3
    have hsub : expR u - 1 - u - u ^ 2 / 2 = ∑' k : ℕ, expTerm u (k + 3) := by
      unfold expR
      rw [← hsplit]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expTerm]
      norm_num [Nat.factorial]; ring
    have hsum_abs : Summable (fun k : ℕ => ‖expTerm u (k + 3)‖) :=
      (summable_nat_add_iff 3).mpr (summable_norm_expTerm u)
    have hsum_abs' : Summable (fun k : ℕ => |expTerm u (k + 3)|) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    have hnorm : |∑' k : ℕ, expTerm u (k + 3)| ≤ ∑' k : ℕ, |expTerm u (k + 3)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
    have hterm : ∀ k : ℕ, |expTerm u (k + 3)| ≤ (|u| ^ 3 / 6) * expTerm |u| k := by
      intro k
      unfold expTerm
      rw [abs_div, abs_pow, abs_of_pos (factorial_pos_real (k + 3)), pow_add]
      have hfac : 6 * (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        have hnat : 6 * k.factorial ≤ (k + 3).factorial := by
          rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ,
              show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          have h6 : 6 ≤ (k + 2 + 1) * ((k + 1 + 1) * (k + 1)) := by
            calc
              6 = 3 * (2 * 1) := by norm_num
              _ ≤ (k + 2 + 1) * ((k + 1 + 1) * (k + 1)) :=
                    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
          have hmul := Nat.mul_le_mul_right k.factorial h6
          simpa [Nat.mul_assoc] using hmul
        exact_mod_cast hnat
      have hinv : (((k + 3).factorial : ℝ))⁻¹ ≤ (6 * (k.factorial : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hfac
      calc
        |u| ^ k * |u| ^ 3 / ((k + 3).factorial : ℝ)
            = |u| ^ k * |u| ^ 3 * (((k + 3).factorial : ℝ))⁻¹ := by ring
        _ ≤ |u| ^ k * |u| ^ 3 * (6 * (k.factorial : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (|u| ^ 3 / 6) * (|u| ^ k / (k.factorial : ℝ)) := by ring
    have htsum : ∑' k : ℕ, |expTerm u (k + 3)| ≤ (|u| ^ 3 / 6) * expR |u| := by
      have h := hsum_abs'.tsum_le_tsum hterm ((summable_expTerm |u|).mul_left _)
      rwa [tsum_mul_left] at h
    have htail : expR u - 1 - u - u ^ 2 / 2 ≤ (|u| ^ 3 / 6) * 2 := by
      have hle := (abs_le.mp (le_trans hnorm htsum)).2
      rw [← hsub] at hle
      have : (|u| ^ 3 / 6) * expR |u| ≤ (|u| ^ 3 / 6) * 2 :=
        mul_le_mul_of_nonneg_left heu (by positivity)
      linarith
    have hu3 : |u| ^ 3 ≤ (1 / 2) * u ^ 2 := by
      rw [pow_succ, sq_abs]
      nlinarith [sq_nonneg u]
    linarith [sq_nonneg u]
  have hu1 : |s * μ| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg hs0 hμ0)]; nlinarith
  have hu2 : |-s * (1 - μ)| ≤ 1 / 2 := by
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hs0 (by linarith))]; nlinarith
  have hq1 := hexp_quad (s * μ) hu1
  have hq2 := hexp_quad (-s * (1 - μ)) hu2
  have hcomb : (1 - μ) * expR (s * μ) + μ * expR (-s * (1 - μ)) ≤ 1 + s ^ 2 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hq1 (by linarith : 0 ≤ 1 - μ)
    have h2 := mul_le_mul_of_nonneg_left hq2 hμ0
    have hident : (1 - μ) * (1 + s * μ + (s * μ) ^ 2) + μ * (1 + -s * (1 - μ) + (-s * (1 - μ)) ^ 2)
        = 1 + s ^ 2 * (μ * (1 - μ)) := by ring
    have hmu : μ * (1 - μ) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
    have hmul : s ^ 2 * (μ * (1 - μ)) ≤ s ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hmu (sq_nonneg s)
    linarith
  have h1le : 1 + s ^ 2 / 4 ≤ expR (s ^ 2 / 4) := add_one_le_expR (s ^ 2 / 4)
  have hprod : ((1 - μ) + μ * expR (-s)) * expR (s * μ) ≤ expR (s ^ 2 / 4) := by
    have heq : ((1 - μ) + μ * expR (-s)) * expR (s * μ)
        = (1 - μ) * expR (s * μ) + μ * expR (-s * (1 - μ)) := by
      rw [add_mul, mul_assoc, ← expR_add]
      congr 2; congr 1; ring
    rw [heq]; linarith
  have hpos : 0 < expR (s * μ) := expR_pos _
  have hrhs : expR (-s * μ + s ^ 2 / 4) * expR (s * μ) = expR (s ^ 2 / 4) := by
    rw [← expR_add]; congr 1; ring
  nlinarith

/-! ### Section 3b-i: Parametric Continuity, Unified 1D Laws, Multi-D Product Expectations, and
Fubini -/

/-- General parametric continuity of `rInt c d` over any topological space `α` (tube lemma). -/
lemma continuous_rInt_param {α : Type} [TopologicalSpace α] {F : α × ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hF : Continuous F) :
    Continuous (fun a : α => rInt c d (fun y => F (a, y))) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hdc0 : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hdc1 : 0 < d - c + 1 := by linarith
  let η : ℝ := ε / (2 * (d - c + 1))
  have hη : 0 < η := by positivity
  have hloc : ∀ y : ℝ, ∃ U ∈ 𝓝 a₀, ∃ V ∈ 𝓝 y,
      ∀ a ∈ U, ∀ y' ∈ V, |F (a, y') - F (a₀, y)| < η := by
    intro y
    have hcont : ContinuousAt F (a₀, y) := hF.continuousAt
    have hball : ∀ᶠ p in 𝓝 (a₀, y), |F p - F (a₀, y)| < η := by
      have h := (Metric.tendsto_nhds.mp hcont) η hη
      simpa [Real.dist_eq] using h
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hball
    rcases hball with ⟨pa, hpa, py, hpy, hpair⟩
    exact ⟨{a | pa a}, hpa, {y' | py y'}, hpy, fun a ha y' hy' => hpair ha hy'⟩
  choose U hU V hV hUV using hloc
  have hcover : Set.Icc c d ⊆ ⋃ y : ℝ, interior (V y) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover (fun y => interior (V y))
    (fun _ => isOpen_interior) hcover
  have hU_mem : (⋂ y ∈ t, U y) ∈ 𝓝 a₀ := (Filter.biInter_finset_mem t).mpr fun y _ => hU y
  filter_upwards [hU_mem] with a ha
  rw [Real.dist_eq]
  have hfa : ContinuousOn (fun y => F (a, y)) (Set.Icc c d) :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hfa0 : ContinuousOn (fun y => F (a₀, y)) (Set.Icc c d) :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [← rInt_sub hcd hfa hfa0]
  have hpt : ∀ y ∈ Set.Icc c d, |F (a, y) - F (a₀, y)| ≤ 2 * η := by
    intro y hy
    have hyu := ht_cov hy
    simp only [Set.mem_iUnion] at hyu
    rcases hyu with ⟨y₀, hy₀t, hy₀V⟩
    have hyV : y ∈ V y₀ := interior_subset hy₀V
    have haU : a ∈ U y₀ := by
      simp only [Set.mem_iInter] at ha
      exact ha y₀ hy₀t
    have ha0U : a₀ ∈ U y₀ := mem_of_mem_nhds (hU y₀)
    have h1 : |F (a, y) - F (a₀, y₀)| < η := hUV y₀ a haU y hyV
    have h2 : |F (a₀, y) - F (a₀, y₀)| < η := hUV y₀ a₀ ha0U y hyV
    have hid : F (a, y) - F (a₀, y) = (F (a, y) - F (a₀, y₀)) - (F (a₀, y) - F (a₀, y₀)) := by ring
    rw [hid]
    have htri := abs_sub (F (a, y) - F (a₀, y₀)) (F (a₀, y) - F (a₀, y₀))
    linarith
  calc
    |rInt c d (fun y => F (a, y) - F (a₀, y))|
        ≤ rInt c d (fun y => |F (a, y) - F (a₀, y)|) := abs_rInt_le hcd (hfa.sub hfa0)
    _ ≤ rInt c d (fun _ => 2 * η) :=
          rInt_mono hcd (continuous_abs.comp_continuousOn (hfa.sub hfa0)) continuousOn_const hpt
    _ = (2 * η) * (d - c) := rInt_const c d _
    _ < ε := by
          dsimp [η]
          have h1 : 2 * (ε / (2 * (d - c + 1))) * (d - c) = ε * (d - c) / (d - c + 1) := by
            field_simp [hdc1.ne']
          rw [h1, div_lt_iff₀ hdc1]
          nlinarith

/-- General parametric continuity of `impInt` under locally uniform inverse-quadratic tail
domination. -/
lemma continuous_impInt_param {α : Type} [TopologicalSpace α] {F : α × ℝ → ℝ} {B : α → ℝ}
    (hF : Continuous F) (hB : Continuous B) (hB0 : ∀ a, 0 ≤ B a)
    (hbound : ∀ a y, |F (a, y)| ≤ B a / (1 + y ^ 2)) :
    Continuous (fun a : α => impInt (fun y => F (a, y))) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := B a₀ + 1
  have hM0 : 0 ≤ M := by linarith [hB0 a₀]
  have hW : {a : α | B a < M} ∈ 𝓝 a₀ := by
    have h := (Metric.tendsto_nhds.mp (hB.continuousAt (x := a₀))) 1 zero_lt_one
    filter_upwards [h] with a ha
    rw [Real.dist_eq] at ha
    dsimp [M]; linarith [(abs_lt.mp ha).2]
  let R : ℝ := max 1 (8 * M / ε + 1)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail : 2 * M / R < ε / 3 := by
    have h1 : 8 * M / ε < R := by linarith [le_max_right (1 : ℝ) (8 * M / ε + 1)]
    rw [div_lt_iff₀ hRpos]
    have := (div_lt_iff₀ hε).mp h1
    nlinarith
  have hcR : Continuous (fun a : α => rInt (-R) R (fun y => F (a, y))) :=
    continuous_rInt_param (by linarith) hF
  have hU : ∀ᶠ a in 𝓝 a₀,
    |rInt (-R) R (fun y => F (a, y)) - rInt (-R) R (fun y => F (a₀, y))| < ε / 3 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hcR.continuousAt (x := a₀)) (ε / 3) (by
      positivity)
  filter_upwards [hW, hU] with a haW haU
  have h1 : |impInt (fun y => F (a, y)) - rInt (-R) R (fun y => F (a, y))| ≤ 2 * M / R := by
    refine abs_impInt_sub_rInt_le hM0 hRpos (hF.comp (continuous_const.prodMk continuous_id)) fun
      y => ?_
    exact le_trans (hbound a y) (div_le_div_of_nonneg_right (le_of_lt haW) (by positivity))
  have h2 : |impInt (fun y => F (a₀, y)) - rInt (-R) R (fun y => F (a₀, y))| ≤ 2 * M / R := by
    refine abs_impInt_sub_rInt_le hM0 hRpos (hF.comp (continuous_const.prodMk continuous_id)) fun
      y => ?_
    exact le_trans (hbound a₀ y) (div_le_div_of_nonneg_right (by dsimp [M]; linarith) (by
      positivity))
  rw [Real.dist_eq]
  have hid : impInt (fun y => F (a, y)) - impInt (fun y => F (a₀, y))
      = (impInt (fun y => F (a, y)) - rInt (-R) R (fun y => F (a, y)))
        + (rInt (-R) R (fun y => F (a, y)) - rInt (-R) R (fun y => F (a₀, y)))
        - (impInt (fun y => F (a₀, y)) - rInt (-R) R (fun y => F (a₀, y))) := by ring
  rw [hid]
  have htri1 := abs_sub
    ((impInt (fun y => F (a, y)) - rInt (-R) R (fun y => F (a, y)))
      + (rInt (-R) R (fun y => F (a, y)) - rInt (-R) R (fun y => F (a₀, y))))
    (impInt (fun y => F (a₀, y)) - rInt (-R) R (fun y => F (a₀, y)))
  have htri2 := abs_add_le
    (impInt (fun y => F (a, y)) - rInt (-R) R (fun y => F (a, y)))
    (rInt (-R) R (fun y => F (a, y)) - rInt (-R) R (fun y => F (a₀, y)))
  linarith

/-- Parametric continuity of `g1E` over any topological space `α`. -/
lemma continuous_g1E_param {α : Type} [TopologicalSpace α] {F : α × ℝ → ℝ} {B : α → ℝ} {m : ℕ}
    (hF : Continuous F) (hB : Continuous B) (hB0 : ∀ a, 0 ≤ B a)
    (hbound : ∀ a x, |F (a, x)| ≤ B a * (1 + |x|) ^ m) :
    Continuous (fun a : α => g1E (fun x => F (a, x))) := by
  obtain ⟨Cw, hCw, hbw⟩ := exists_tail_mul_gaussWeight m
  unfold g1E
  refine continuous_const.mul ?_
  refine continuous_impInt_param (F := fun p => F p * gaussWeight p.2) (B := fun a => Cw * B a)
    (hF.mul (continuous_gaussWeight.comp continuous_snd))
    (continuous_const.mul hB) (fun a => mul_nonneg (le_of_lt hCw) (hB0 a)) fun a x => ?_
  rw [abs_mul, abs_of_pos (gaussWeight_pos x)]
  calc
    |F (a, x)| * gaussWeight x ≤ (B a * (1 + |x|) ^ m) * gaussWeight x :=
      mul_le_mul_of_nonneg_right (hbound a x) (le_of_lt (gaussWeight_pos x))
    _ = B a * ((1 + |x|) ^ m * gaussWeight x) := by ring
    _ ≤ B a * (Cw / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left (hbw x) (hB0 a)
    _ = (Cw * B a) / (1 + x ^ 2) := by ring

lemma continuous_gauss1E_param {α : Type} [TopologicalSpace α] (μ σ : ℝ)
    {F : α × ℝ → ℝ} {B : α → ℝ} {m : ℕ}
    (hF : Continuous F) (hB : Continuous B) (hB0 : ∀ a, 0 ≤ B a)
    (hbound : ∀ a x, |F (a, x)| ≤ B a * (1 + |x|) ^ m) :
    Continuous (fun a : α => gauss1E μ σ (fun x => F (a, x))) := by
  unfold gauss1E
  refine continuous_g1E_param (B := fun a => (1 + |σ| + |μ|) ^ m * B a) (m := m)
    (hF.comp (continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))))
    (continuous_const.mul hB) (fun a => mul_nonneg (by positivity) (hB0 a)) fun a g => ?_
  have hlin : 1 + |μ + σ * g| ≤ (1 + |σ| + |μ|) * (1 + |g|) := by
    have htri : |μ + σ * g| ≤ |μ| + |σ| * |g| := by
      rw [← abs_mul]; exact abs_add_le μ (σ * g)
    nlinarith [abs_nonneg μ, abs_nonneg σ, abs_nonneg g]
  have hpow : (1 + |μ + σ * g|) ^ m ≤ (1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m := by
    calc
      (1 + |μ + σ * g|) ^ m ≤ ((1 + |σ| + |μ|) * (1 + |g|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg (μ + σ * g)]) hlin m
      _ = (1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m := mul_pow _ _ m
  calc
    |F (a, μ + σ * g)| ≤ B a * (1 + |μ + σ * g|) ^ m := hbound a (μ + σ * g)
    _ ≤ B a * ((1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m) := mul_le_mul_of_nonneg_left hpow (hB0 a)
    _ = (1 + |σ| + |μ|) ^ m * B a * (1 + |g|) ^ m := by ring

lemma continuous_noise1E_param {α : Type} [TopologicalSpace α] {F : α × ℝ → ℝ} {B : α → ℝ} {m : ℕ}
    (hF : Continuous F) (hB : Continuous B) (hB0 : ∀ a, 0 ≤ B a)
    (hbound : ∀ a x, |F (a, x)| ≤ B a * (1 + |x|) ^ m) :
    Continuous (fun a : α => noise1E (fun x => F (a, x))) := by
  unfold noise1E
  exact ((continuous_const.mul (continuous_gauss1E_param 0 inlierStd hF hB hB0 hbound)).add
    (continuous_const.mul (continuous_gauss1E_param (-outlierShift) 1 hF hB hB0 hbound))).add
    (continuous_const.mul (continuous_gauss1E_param outlierShift 1 hF hB hB0 hbound))

/-- 2D Fubini for `g1E`. -/
lemma g1E_swap {F : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ} (hF : Continuous F) (hC : 0 ≤ C)
    (hbound : ∀ x y, |F (x, y)| ≤ C * (1 + |x|) ^ m * (1 + |y|) ^ m) :
    g1E (fun x => g1E (fun y => F (x, y))) = g1E (fun y => g1E (fun x => F (x, y))) := by
  obtain ⟨Cw, hCw, hbw⟩ := exists_tail_mul_gaussWeight m
  have hK_cont : Continuous (fun p : ℝ × ℝ => F p * gaussWeight p.1 * gaussWeight p.2) :=
    (hF.mul (continuous_gaussWeight.comp continuous_fst)).mul
      (continuous_gaussWeight.comp continuous_snd)
  have hK_bd : ∀ x y, |F (x, y) * gaussWeight x * gaussWeight y|
      ≤ (C * Cw * Cw) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
    intro x y
    rw [abs_mul, abs_mul, abs_of_pos (gaussWeight_pos x), abs_of_pos (gaussWeight_pos y)]
    have h1 : |F (x, y)| * gaussWeight x * gaussWeight y
        ≤ C * ((1 + |x|) ^ m * gaussWeight x) * ((1 + |y|) ^ m * gaussWeight y) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound x y) (le_of_lt (gaussWeight_pos x)))
        (le_of_lt (gaussWeight_pos y))
      linarith
    have h2 : ((1 + |x|) ^ m * gaussWeight x) * ((1 + |y|) ^ m * gaussWeight y)
        ≤ (Cw / (1 + x ^ 2)) * (Cw / (1 + y ^ 2)) :=
      mul_le_mul (hbw x) (hbw y)
        (mul_nonneg (by positivity) (le_of_lt (gaussWeight_pos y))) (by positivity)
    calc
      |F (x, y)| * gaussWeight x * gaussWeight y
          ≤ C * (((1 + |x|) ^ m * gaussWeight x) * ((1 + |y|) ^ m * gaussWeight y)) := by linarith
      _ ≤ C * ((Cw / (1 + x ^ 2)) * (Cw / (1 + y ^ 2))) := mul_le_mul_of_nonneg_left h2 hC
      _ = (C * Cw * Cw) / ((1 + x ^ 2) * (1 + y ^ 2)) := by rw [div_mul_div_comm]; ring
  have hswap := impInt_swap_of_sep_tail (by positivity) hK_cont hK_bd
  have hpull_left : g1E (fun x => g1E (fun y => F (x, y)))
      = gaussNorm⁻¹ * gaussNorm⁻¹ *
        impInt (fun x => impInt (fun y => F (x, y) * gaussWeight x * gaussWeight y)) := by
    unfold g1E
    have hinner : ∀ x : ℝ, impInt (fun y => F (x, y) * gaussWeight y) * gaussWeight x
        = impInt (fun y => F (x, y) * gaussWeight x * gaussWeight y) := by
      intro x
      have hpg : PolyGrowth1 (fun y => F (x, y)) :=
        ⟨hF.comp (continuous_const.prodMk continuous_id), C * (1 + |x|) ^ m, m, by positivity,
          fun y => hbound x y⟩
      have h1 :=
        hasImpInt_const_mul (gaussWeight x) (hasImpInt_impInt (impIntegrable_mul_gaussWeight hpg))
      have heq : (fun y => gaussWeight x * (F (x, y) * gaussWeight y))
          = (fun y => F (x, y) * gaussWeight x * gaussWeight y) := by ext y; ring
      rw [heq] at h1
      rw [impInt_eq_of_hasImpInt h1]; ring
    have hinner2 :
      (fun x => gaussNorm⁻¹ * impInt (fun y => F (x, y) * gaussWeight y) * gaussWeight x)
        = (fun x => gaussNorm⁻¹ * impInt (fun y => F (x, y) * gaussWeight x * gaussWeight y)) := by
      ext x; rw [mul_assoc, hinner x]
    rw [hinner2]
    have hcont_x :
      Continuous (fun x => impInt (fun y => F (x, y) * gaussWeight x * gaussWeight y)) :=
      continuous_impInt_param_of_sep_tail (by positivity) hK_cont hK_bd
    have htail_x : ∀ x, |impInt (fun y => F (x, y) * gaussWeight x * gaussWeight y)|
        ≤ (4 * (C * Cw * Cw)) / (1 + x ^ 2) := by
      intro x
      have hMx : 0 ≤ (C * Cw * Cw) / (1 + x ^ 2) := by positivity
      have hcy : Continuous (fun y => F (x, y) * gaussWeight x * gaussWeight y) :=
        hK_cont.comp (continuous_const.prodMk continuous_id)
      have hby : ∀ y,
        |F (x, y) * gaussWeight x * gaussWeight y| ≤ ((C * Cw * Cw) / (1 + x ^ 2)) / (1 + y ^ 2) :=
        fun y => by rw [div_div]; exact hK_bd x y
      have hinv_cont : Continuous (fun y : ℝ => 1 / (1 + y ^ 2)) :=
        continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
      have hinv_imp := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (M := 1) zero_le_one hinv_cont
        (fun y => by rw [abs_of_pos (by positivity)]))
      have h1 := hasImpInt_impInt (impIntegrable_of_tail_inv_sq hMx hcy hby)
      have h2 := hasImpInt_const_mul ((C * Cw * Cw) / (1 + x ^ 2)) hinv_imp
      have hp := hasImpInt_mono h1 h2 fun y => by
        have := (abs_le.mp (hby y)).2
        have : ((C * Cw * Cw) / (1 + x ^ 2)) / (1 + y ^ 2) =
          ((C * Cw * Cw) / (1 + x ^ 2)) * (1 / (1 + y ^ 2)) := by ring
        linarith
      have hn := hasImpInt_mono (hasImpInt_const_mul (-1) h1) h2 fun y => by
        have := (abs_le.mp (hby y)).1
        have : ((C * Cw * Cw) / (1 + x ^ 2)) / (1 + y ^ 2) =
          ((C * Cw * Cw) / (1 + x ^ 2)) * (1 / (1 + y ^ 2)) := by ring
        simp only [neg_one_mul]; linarith
      have habs : |impInt (fun y => F (x, y) * gaussWeight x * gaussWeight y)|
          ≤ ((C * Cw * Cw) / (1 + x ^ 2)) * impInt (fun y => 1 / (1 + y ^ 2)) :=
        abs_le.mpr ⟨by linarith, hp⟩
      calc
        |impInt (fun y => F (x, y) * gaussWeight x * gaussWeight y)|
            ≤ ((C * Cw * Cw) / (1 + x ^ 2)) * 4 :=
              le_trans habs (mul_le_mul_of_nonneg_left impInt_inv_one_add_sq_le hMx)
        _ = (4 * (C * Cw * Cw)) / (1 + x ^ 2) := by ring
    have himp_x := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (by positivity) hcont_x htail_x)
    rw [impInt_eq_of_hasImpInt (hasImpInt_const_mul gaussNorm⁻¹ himp_x)]; ring
  have hpull_right : g1E (fun y => g1E (fun x => F (x, y)))
      = gaussNorm⁻¹ * gaussNorm⁻¹ *
        impInt (fun y => impInt (fun x => F (x, y) * gaussWeight x * gaussWeight y)) := by
    unfold g1E
    have hinner : ∀ y : ℝ, impInt (fun x => F (x, y) * gaussWeight x) * gaussWeight y
        = impInt (fun x => F (x, y) * gaussWeight x * gaussWeight y) := by
      intro y
      have hpg : PolyGrowth1 (fun x => F (x, y)) :=
        ⟨hF.comp (continuous_id.prodMk continuous_const), C * (1 + |y|) ^ m, m, by positivity,
          fun x => by have := hbound x y; linarith⟩
      have h1 :=
        hasImpInt_const_mul (gaussWeight y) (hasImpInt_impInt (impIntegrable_mul_gaussWeight hpg))
      have heq : (fun x => gaussWeight y * (F (x, y) * gaussWeight x))
          = (fun x => F (x, y) * gaussWeight x * gaussWeight y) := by ext x; ring
      rw [heq] at h1
      rw [impInt_eq_of_hasImpInt h1]; ring
    have hinner2 :
      (fun y => gaussNorm⁻¹ * impInt (fun x => F (x, y) * gaussWeight x) * gaussWeight y)
        = (fun y => gaussNorm⁻¹ * impInt (fun x => F (x, y) * gaussWeight x * gaussWeight y)) := by
      ext y; rw [mul_assoc, hinner y]
    rw [hinner2]
    have hK_swap_cont :
      Continuous (fun p : ℝ × ℝ => F (p.2, p.1) * gaussWeight p.2 * gaussWeight p.1) :=
      hK_cont.comp (continuous_snd.prodMk continuous_fst)
    have hK_swap_bd : ∀ y x, |F (x, y) * gaussWeight x * gaussWeight y|
        ≤ (C * Cw * Cw) / ((1 + y ^ 2) * (1 + x ^ 2)) := fun y x => by
      rw [mul_comm (1 + y ^ 2)]; exact hK_bd x y
    have hcont_y :
      Continuous (fun y => impInt (fun x => F (x, y) * gaussWeight x * gaussWeight y)) :=
      continuous_impInt_param_of_sep_tail (by positivity) hK_swap_cont hK_swap_bd
    have htail_y : ∀ y, |impInt (fun x => F (x, y) * gaussWeight x * gaussWeight y)|
        ≤ (4 * (C * Cw * Cw)) / (1 + y ^ 2) := by
      intro y
      have hMy : 0 ≤ (C * Cw * Cw) / (1 + y ^ 2) := by positivity
      have hcx : Continuous (fun x => F (x, y) * gaussWeight x * gaussWeight y) :=
        hK_cont.comp (continuous_id.prodMk continuous_const)
      have hbx : ∀ x,
        |F (x, y) * gaussWeight x * gaussWeight y| ≤ ((C * Cw * Cw) / (1 + y ^ 2)) / (1 + x ^ 2) :=
        fun x => by rw [div_div]; exact hK_swap_bd y x
      have hinv_cont : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
        continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
      have hinv_imp := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (M := 1) zero_le_one hinv_cont
        (fun x => by rw [abs_of_pos (by positivity)]))
      have h1 := hasImpInt_impInt (impIntegrable_of_tail_inv_sq hMy hcx hbx)
      have h2 := hasImpInt_const_mul ((C * Cw * Cw) / (1 + y ^ 2)) hinv_imp
      have hp := hasImpInt_mono h1 h2 fun x => by
        have := (abs_le.mp (hbx x)).2
        have : ((C * Cw * Cw) / (1 + y ^ 2)) / (1 + x ^ 2) =
          ((C * Cw * Cw) / (1 + y ^ 2)) * (1 / (1 + x ^ 2)) := by ring
        linarith
      have hn := hasImpInt_mono (hasImpInt_const_mul (-1) h1) h2 fun x => by
        have := (abs_le.mp (hbx x)).1
        have : ((C * Cw * Cw) / (1 + y ^ 2)) / (1 + x ^ 2) =
          ((C * Cw * Cw) / (1 + y ^ 2)) * (1 / (1 + x ^ 2)) := by ring
        simp only [neg_one_mul]; linarith
      have habs : |impInt (fun x => F (x, y) * gaussWeight x * gaussWeight y)|
          ≤ ((C * Cw * Cw) / (1 + y ^ 2)) * impInt (fun x => 1 / (1 + x ^ 2)) :=
        abs_le.mpr ⟨by linarith, hp⟩
      calc
        |impInt (fun x => F (x, y) * gaussWeight x * gaussWeight y)|
            ≤ ((C * Cw * Cw) / (1 + y ^ 2)) * 4 :=
              le_trans habs (mul_le_mul_of_nonneg_left impInt_inv_one_add_sq_le hMy)
        _ = (4 * (C * Cw * Cw)) / (1 + y ^ 2) := by ring
    have himp_y := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (by positivity) hcont_y htail_y)
    rw [impInt_eq_of_hasImpInt (hasImpInt_const_mul gaussNorm⁻¹ himp_y)]; ring
  rw [hpull_left, hpull_right, hswap]

/-- Abstract 1D probability expectation interface (satisfied by `g1E`, `gauss1E μ σ`, and
`noise1E`). -/
structure IsLaw1 (E1 : (ℝ → ℝ) → ℝ) : Prop where
  const_eq : ∀ c, E1 (fun _ => c) = c
  add_eq : ∀ {f g}, PolyGrowth1 f → PolyGrowth1 g → E1 (fun x => f x + g x) = E1 f + E1 g
  const_mul_eq : ∀ c {f}, PolyGrowth1 f → E1 (fun x => c * f x) = c * E1 f
  mono_le : ∀ {f g}, PolyGrowth1 f → PolyGrowth1 g → (∀ x, f x ≤ g x) → E1 f ≤ E1 g
  cont_param : ∀ {α : Type} [TopologicalSpace α] {F : α × ℝ → ℝ} {B : α → ℝ} {m : ℕ},
    Continuous F → Continuous B → (∀ a, 0 ≤ B a) →
    (∀ a x, |F (a, x)| ≤ B a * (1 + |x|) ^ m) →
    Continuous (fun a => E1 (fun x => F (a, x)))

lemma IsLaw1.sub_eq {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {f g : ℝ → ℝ}
    (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    E1 (fun x => f x - g x) = E1 f - E1 g := by
  have h := hE.add_eq hf (polyGrowth1_const_mul (-1) hg)
  rw [hE.const_mul_eq (-1) hg] at h
  have heq : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by ext x; ring
  rw [heq, h]; ring

lemma IsLaw1.nonneg {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {f : ℝ → ℝ}
    (hf : PolyGrowth1 f) (hnn : ∀ x, 0 ≤ f x) : 0 ≤ E1 f := by
  simpa [hE.const_eq] using hE.mono_le (polyGrowth1_const 0) hf hnn

lemma IsLaw1.abs_eval_le {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {f : ℝ → ℝ}
    (hf : PolyGrowth1 f) {C : ℝ} {m : ℕ} (_hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + |x|) ^ m) :
    |E1 f| ≤ C * E1 (fun x => (1 + |x|) ^ m) := by
  have hpm : PolyGrowth1 (fun x : ℝ => (1 + |x|) ^ m) :=
    polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m
  have hup := hE.mono_le hf (polyGrowth1_const_mul C hpm) (fun x => (_root_.abs_le.mp (hb x)).2)
  have hlo := hE.mono_le (polyGrowth1_const_mul (-C) hpm) hf (fun x => by
    have := (_root_.abs_le.mp (hb x)).1; linarith)
  rw [hE.const_mul_eq C hpm] at hup
  rw [hE.const_mul_eq (-C) hpm] at hlo
  exact _root_.abs_le.mpr ⟨by linarith, hup⟩

lemma isLaw1_g1E : IsLaw1 g1E where
  const_eq := g1E_const
  add_eq := g1E_add
  const_mul_eq := fun c {_} hf => g1E_const_mul c hf
  mono_le := g1E_mono
  cont_param := fun hF hB hB0 hb => continuous_g1E_param hF hB hB0 hb

lemma isLaw1_noise1E : IsLaw1 noise1E where
  const_eq := noise1E_const
  add_eq := noise1E_add
  const_mul_eq := fun c {_} hf => noise1E_const_mul c hf
  mono_le := noise1E_mono
  cont_param := fun hF hB hB0 hb => continuous_noise1E_param hF hB hB0 hb

/-- Fubini compatibility between two 1D laws. -/
def Law1Swap (E1 E2 : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ {F : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ}, Continuous F → 0 ≤ C →
    (∀ x y, |F (x, y)| ≤ C * (1 + |x|) ^ m * (1 + |y|) ^ m) →
    E1 (fun x => E2 (fun y => F (x, y))) = E2 (fun y => E1 (fun x => F (x, y)))

lemma law1Swap_symm {E1 E2 : (ℝ → ℝ) → ℝ} (h : Law1Swap E1 E2) : Law1Swap E2 E1 := by
  intro F C m hF hC hb
  have h' := h (F := fun p : ℝ × ℝ => F (p.2, p.1)) (C := C) (m := m)
    (hF.comp (continuous_snd.prodMk continuous_fst)) hC fun x y => by
      have := hb y x; linarith
  exact h'.symm

lemma law1Swap_g1E_g1E : Law1Swap g1E g1E := fun hF hC hb => g1E_swap hF hC hb

lemma law1Swap_g1E_gauss1E (μ σ : ℝ) : Law1Swap g1E (gauss1E μ σ) := by
  intro F C m hF hC hb
  unfold gauss1E
  refine g1E_swap (m := m)
    (hF.comp (continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))))
    (by positivity : 0 ≤ C * (1 + |σ| + |μ|) ^ m) fun x g => ?_
  have hlin : 1 + |μ + σ * g| ≤ (1 + |σ| + |μ|) * (1 + |g|) := by
    have htri : |μ + σ * g| ≤ |μ| + |σ| * |g| := by rw [← abs_mul]; exact abs_add_le μ (σ * g)
    nlinarith [abs_nonneg μ, abs_nonneg σ, abs_nonneg g]
  have hpow : (1 + |μ + σ * g|) ^ m ≤ (1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m := by
    calc
      (1 + |μ + σ * g|) ^ m ≤ ((1 + |σ| + |μ|) * (1 + |g|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg (μ + σ * g)]) hlin m
      _ = (1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m := mul_pow _ _ m
  calc
    |F (x, μ + σ * g)| ≤ C * (1 + |x|) ^ m * (1 + |μ + σ * g|) ^ m := hb x (μ + σ * g)
    _ ≤ C * (1 + |x|) ^ m * ((1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C * (1 + |σ| + |μ|) ^ m * (1 + |x|) ^ m * (1 + |g|) ^ m := by ring

lemma law1Swap_g1E_noise1E : Law1Swap g1E noise1E := by
  intro F C m hF hC hb
  have hpg_g : ∀ μ σ : ℝ, PolyGrowth1 (fun x => gauss1E μ σ (fun y => F (x, y))) := by
    intro μ σ
    refine ⟨continuous_gauss1E_param μ σ (B := fun x => C * (1 + |x|) ^ m) hF
      (continuous_const.mul ((continuous_const.add continuous_abs).pow m))
      (fun x => by positivity) (fun x y => hb x y),
      C * gauss1E μ σ (fun y => (1 + |y|) ^ m), m, ?_, fun x => ?_⟩
    · have hnn : 0 ≤ gauss1E μ σ (fun y => (1 + |y|) ^ m) :=
        g1E_nonneg
          (polyGrowth1_shift_scale μ σ
          (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m))
          (fun _ => by positivity)
      exact mul_nonneg hC hnn
    · have hpm : PolyGrowth1 (fun y : ℝ => (1 + |y|) ^ m) :=
        polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m
      have hfx : PolyGrowth1 (fun y => F (x, y)) :=
        ⟨hF.comp (continuous_const.prodMk continuous_id), C * (1 + |x|) ^ m, m, by positivity,
          fun y => hb x y⟩
      have hup := g1E_mono (polyGrowth1_shift_scale μ σ hfx)
        (polyGrowth1_shift_scale μ σ (polyGrowth1_const_mul (C * (1 + |x|) ^ m) hpm))
        (fun g => (abs_le.mp (hb x (μ + σ * g))).2)
      have hlo := g1E_mono
        (polyGrowth1_shift_scale μ σ (polyGrowth1_const_mul (-(C * (1 + |x|) ^ m)) hpm))
        (polyGrowth1_shift_scale μ σ hfx)
        (fun g => by have := (abs_le.mp (hb x (μ + σ * g))).1; linarith)
      have hm1 : g1E (fun g => C * (1 + |x|) ^ m * (1 + |μ + σ * g|) ^ m)
          = C * (1 + |x|) ^ m * gauss1E μ σ (fun y => (1 + |y|) ^ m) :=
        g1E_const_mul _ (polyGrowth1_shift_scale μ σ hpm)
      have hm2 : g1E (fun g => -(C * (1 + |x|) ^ m) * (1 + |μ + σ * g|) ^ m)
          = -(C * (1 + |x|) ^ m) * gauss1E μ σ (fun y => (1 + |y|) ^ m) :=
        g1E_const_mul _ (polyGrowth1_shift_scale μ σ hpm)
      rw [hm1] at hup; rw [hm2] at hlo
      have hres : |gauss1E μ σ (fun y => F (x, y))|
          ≤ C * (1 + |x|) ^ m * gauss1E μ σ (fun y => (1 + |y|) ^ m) := by
        rw [abs_le]
        unfold gauss1E at hup hlo ⊢
        constructor <;> linarith
      linarith
  unfold noise1E
  rw [g1E_add (polyGrowth1_add (polyGrowth1_const_mul _ (hpg_g 0 inlierStd))
      (polyGrowth1_const_mul _ (hpg_g (-outlierShift) 1)))
      (polyGrowth1_const_mul _ (hpg_g outlierShift 1)),
    g1E_add (polyGrowth1_const_mul _ (hpg_g 0 inlierStd))
      (polyGrowth1_const_mul _ (hpg_g (-outlierShift) 1)),
    g1E_const_mul _ (hpg_g 0 inlierStd),
    g1E_const_mul _ (hpg_g (-outlierShift) 1),
    g1E_const_mul _ (hpg_g outlierShift 1),
    law1Swap_g1E_gauss1E 0 inlierStd hF hC hb,
    law1Swap_g1E_gauss1E (-outlierShift) 1 hF hC hb,
    law1Swap_g1E_gauss1E outlierShift 1 hF hC hb]

lemma law1Swap_noise1E_g1E : Law1Swap noise1E g1E := law1Swap_symm law1Swap_g1E_noise1E

lemma law1Swap_gauss1E_noise1E (μ σ : ℝ) : Law1Swap (gauss1E μ σ) noise1E := by
  intro F C m hF hC hb
  unfold gauss1E
  have hcomp : Continuous (fun p : ℝ × ℝ => F (μ + σ * p.1, p.2)) :=
    hF.comp ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  refine law1Swap_g1E_noise1E (F := fun p : ℝ × ℝ => F (μ + σ * p.1, p.2))
    (C := C * (1 + |σ| + |μ|) ^ m) (m := m) hcomp (by positivity) fun g y => ?_
  have hlin : 1 + |μ + σ * g| ≤ (1 + |σ| + |μ|) * (1 + |g|) := by
    have htri : |μ + σ * g| ≤ |μ| + |σ| * |g| := by rw [← abs_mul]; exact abs_add_le μ (σ * g)
    nlinarith [abs_nonneg μ, abs_nonneg σ, abs_nonneg g]
  have hpow : (1 + |μ + σ * g|) ^ m ≤ (1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m := by
    calc
      (1 + |μ + σ * g|) ^ m ≤ ((1 + |σ| + |μ|) * (1 + |g|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg (μ + σ * g)]) hlin m
      _ = (1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m := mul_pow _ _ m
  calc
    |F (μ + σ * g, y)| ≤ C * (1 + |μ + σ * g|) ^ m * (1 + |y|) ^ m := hb (μ + σ * g) y
    _ ≤ C * ((1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m) * (1 + |y|) ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (by positivity)
    _ = C * (1 + |σ| + |μ|) ^ m * (1 + |g|) ^ m * (1 + |y|) ^ m := by ring


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
