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

public import Papers.adaptive_minimax_testing.Part06

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 7)

Part 7 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section GaussianSequenceModel

lemma withDensityProb_apply {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {L : Ω → ℝ≥0∞} (hLm : Measurable L) (hL1 : lintegral μ L = 1)
    {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    withDensityProb μ hLm hL1 A = lintegral μ (fun ω => if ω ∈ A then L ω else 0) := by
  dsimp only [withDensityProb]
  refine le_antisymm (iInf₂_le_of_le A hA (iInf_le_of_le Set.Subset.rfl
    (lintegral_mono μ fun ω => by by_cases h : ω ∈ A <;> simp [h]))) ?_
  refine le_iInf₂ fun B _ => le_iInf fun hAB => lintegral_mono μ fun ω => ?_
  by_cases h : ω ∈ A
  · rw [ite_eq_left h, ite_eq_left (hAB h)]
  · rw [ite_eq_right h]; exact zero_le

/-- **Lemma L4 (Part 1 — Finite-Support Likelihood Ratio on `seqMeasure`):**
For any finite `J`, any `θ` supported on `J`, and any measurable `f : (ι → ℝ) → ℝ≥0∞`,
`∫⁻ f dℙ_{n,θ} = ∫⁻ (f · L_θ) dℙ_{n,0}`. -/
theorem lintegral_seqMeasure_eq_likelihood {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n)
    (J : Finset ι) {θ : ι → ℝ} (hsupp : ∀ i ∉ J, θ i = 0)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    lintegral (seqMeasure n θ) f =
      lintegral (seqMeasure n 0) (fun y => f y * ENNReal.ofReal (likelihoodRatio n J θ y)) := by
  classical
  have hLm : Measurable (fun y => ENNReal.ofReal (likelihoodRatio n J θ y)) :=
    measurable_ofReal_comp (measurable_likelihoodRatio n J θ)
  have hL1 := lintegral_likelihood_eq_one hn J θ
  let ν := withDensityProb (seqMeasure n 0) hLm hL1
  -- Step 1: `ν` and `seqMeasure n θ` agree on the generating π-system `piIocSystem ι`!
  have heq_pi : ∀ A ∈ piIocSystem ι, seqMeasure n θ A = ν A := by
    rintro A (rfl | ⟨s, a, b, hab, rfl⟩)
    · rw [(seqMeasure n θ).empty, ν.empty]
    · have hA_meas : MeasurableSet {y : ι → ℝ | ∀ i ∈ s, y i ∈ Ioc (a i) (b i)} := by
        have : {y : ι → ℝ | ∀ i ∈ s, y i ∈ Ioc (a i) (b i)} =
            ⋂ i ∈ s, (fun y : ι → ℝ => y i) ⁻¹' Ioc (a i) (b i) := by ext y; simp
        rw [this]
        exact Finset.measurableSet_biInter s fun i _ =>
          measurable_pi_apply i (measurableSet_Ioc_real _ _)
      rw [withDensityProb_apply _ _ _ hA_meas]
      -- Express both sides as products over `K := s ∪ J`
      let K := s ∪ J
      have hLHS : seqMeasure n θ {y | ∀ i ∈ s, y i ∈ Ioc (a i) (b i)} =
          ∏ i ∈ K, if i ∈ s then seqMeasure n θ {y | y i ∈ Ioc (a i) (b i)} else 1 := by
        have h1 : seqMeasure n θ {y | ∀ i ∈ s, y i ∈ Ioc (a i) (b i)} =
            lintegral (seqMeasure n θ) (fun y =>
              ∏ i ∈ K, if i ∈ s then (if y i ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) else 1) := by
          rw [← one_mul (seqMeasure n θ _), ← lintegral_indicator]
          congr 1; ext y
          dsimp only [Set.mem_ofPred_eq]
          by_cases hy : ∀ i ∈ s, y i ∈ Ioc (a i) (b i)
          · rw [ite_eq_left hy]; symm
            refine Finset.prod_eq_one fun i _ => ?_
            split_ifs with his hmem
            · rfl
            · exact absurd (hy i his) hmem
            · rfl
          · rw [ite_eq_right hy]; symm
            push Not at hy; obtain ⟨i₀, hi₀s, hi₀not⟩ := hy
            refine Finset.prod_eq_zero (Finset.mem_union_left J hi₀s) ?_
            simp [hi₀s, hi₀not]
        have hmK : ∀ i ∈ K,
          Measurable (fun x : ℝ =>
          if i ∈ s then (if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) else 1) := by
          intro i _
          by_cases his : i ∈ s
          · simp only [ite_eq_left his]
            rw [measurable_iff_Ioi_ennreal]; intro d
            by_cases hd : d < 1
            · have : {x : ℝ | d < if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0} =
                Ioc (a i) (b i) := by
                ext x; simp only [Set.mem_ofPred_eq]
                by_cases h : x ∈ Ioc (a i) (b i)
                · rw [ite_eq_left h]; exact iff_of_true hd h
                · rw [ite_eq_right h]; exact iff_of_false (not_lt.mpr (zero_le)) h
              rw [this]; exact measurableSet_Ioc_real _ _
            · have : {x : ℝ | d < if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0} = ∅ := by
                ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                by_cases h : x ∈ Ioc (a i) (b i)
                · rw [ite_eq_left h]; exact hd
                · rw [ite_eq_right h]; exact not_lt.mpr (zero_le)
              rw [this]; exact MeasurableSet.empty
          · simp only [ite_eq_right his]; exact measurable_const
        rw [h1, lintegral_seqMeasure_prod n θ K _ hmK]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases his : i ∈ s
        · simp only [ite_eq_left his]
          have hi := lintegral_indicator (seqMeasure n θ) {y : ι → ℝ | y i ∈ Ioc (a i) (b i)} 1
          rw [one_mul] at hi; exact hi
        · simp only [ite_eq_right his, lintegral_const]
      let g : ι → ℝ → ℝ≥0∞ := fun i x =>
        (if i ∈ s then (if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) else 1) *
        (if i ∈ J then ENNReal.ofReal (rexp (n * θ i * x - n * (θ i) ^ 2 / 2)) else 1)
      have hRHS_fn :
        (fun y : ι → ℝ =>
        if y ∈ {y | ∀ i ∈ s,
        y i ∈ Ioc (a i) (b i)} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0) =
          fun y => ∏ i ∈ K, g i (y i) := by
        ext y
        rw [Finset.prod_mul_distrib]
        have hpart1 :
          (∏ i ∈ K, if i ∈ s then (if y i ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) else 1) =
            if ∀ i ∈ s, y i ∈ Ioc (a i) (b i) then 1 else 0 := by
          by_cases hy : ∀ i ∈ s, y i ∈ Ioc (a i) (b i)
          · rw [ite_eq_left hy]
            refine Finset.prod_eq_one fun i _ => ?_
            split_ifs with his hmem <;> first | rfl | exact absurd (hy i his) hmem
          · rw [ite_eq_right hy]
            push Not at hy; obtain ⟨i₀, hi₀s, hi₀not⟩ := hy
            exact Finset.prod_eq_zero (Finset.mem_union_left J hi₀s) (by simp [hi₀s, hi₀not])
        have hpart2 :
          (∏ i ∈ K,
          if i ∈ J then ENNReal.ofReal (rexp (n * θ i * y i - n * (θ i) ^ 2 / 2)) else 1) =
            ENNReal.ofReal (likelihoodRatio n J θ y) := by
          rw [← Finset.prod_filter]
          have hfilt : K.filter (· ∈ J) = J := by
            ext i; simp only [K, Finset.mem_filter, Finset.mem_union]; tauto
          rw [hfilt, likelihoodRatio, ENNReal.ofReal_prod_of_nonneg (fun i _ => rexp_nonneg _)]
        rw [hpart1, hpart2]
        dsimp only [Set.mem_ofPred_eq]
        by_cases hy : ∀ i ∈ s, y i ∈ Ioc (a i) (b i)
        · rw [ite_eq_left hy, ite_eq_left hy, one_mul]
        · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
      have hgm : ∀ i ∈ K, Measurable (g i) := by
        intro i _
        by_cases his : i ∈ s <;> by_cases hiJ : i ∈ J
        · simp only [g, ite_eq_left his, ite_eq_left hiJ]
          have heq :
            (fun x =>
            (if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (rexp (n * θ i * x - n * (θ i) ^ 2 / 2))) =
              fun x => if x ∈ Ioc (a i) (b i) then ENNReal.ofReal (rexp (n * θ i * x -
                n * (θ i) ^ 2 / 2)) else 0 := by
            ext x; split_ifs <;> simp
          rw [heq, measurable_iff_Ioi_ennreal]; intro c
          have hset :
            {x | c <
            if x ∈ Ioc (a i) (b i) then ENNReal.ofReal (rexp (n * θ i * x -
            n * (θ i) ^ 2 / 2)) else 0} =
              Ioc (a i) (b i) ∩ {x | c <
                ENNReal.ofReal (rexp (n * θ i * x - n * (θ i) ^ 2 / 2))} := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
            by_cases h : x ∈ Ioc (a i) (b i)
            · rw [ite_eq_left h]; simp [h]
            · rw [ite_eq_right h]; simp [h]
          rw [hset]
          exact (measurableSet_Ioc_real _ _).inter (measurable_iff_Ioi_ennreal.mp
            (measurable_ofReal_comp ((continuous_measurable_real continuous_rexp).comp
              (measurable_sub_real (measurable_const_mul_real _ measurable_id) measurable_const)))
                c)
        · simp only [g, ite_eq_left his, ite_eq_right hiJ, mul_one]
          rw [measurable_iff_Ioi_ennreal]; intro d
          by_cases hd : d < 1
          · have : {x | d < if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0} = Ioc (a i) (b i) := by
              ext x; simp only [Set.mem_ofPred_eq]
              by_cases h : x ∈ Ioc (a i) (b i)
              · rw [ite_eq_left h]; exact iff_of_true hd h
              · rw [ite_eq_right h]; exact iff_of_false (not_lt.mpr (zero_le)) h
            rw [this]; exact measurableSet_Ioc_real _ _
          · have : {x | d < if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0} = ∅ := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              by_cases h : x ∈ Ioc (a i) (b i)
              · rw [ite_eq_left h]; exact hd
              · rw [ite_eq_right h]; exact not_lt.mpr (zero_le)
            rw [this]; exact MeasurableSet.empty
        · simp only [g, ite_eq_right his, ite_eq_left hiJ, one_mul]
          exact measurable_ofReal_comp ((continuous_measurable_real continuous_rexp).comp
            (measurable_sub_real (measurable_const_mul_real _ measurable_id) measurable_const))
        · simp only [g, ite_eq_right his, ite_eq_right hiJ, mul_one]; exact measurable_const
      rw [hLHS, hRHS_fn, lintegral_seqMeasure_prod n 0 K g hgm]
      refine Finset.prod_congr rfl fun i hiK => ?_
      rw [lintegral_seqMeasure_coord n 0 i (hgm i hiK)]
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
      have hsn_sq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
      by_cases his : i ∈ s
      · rw [ite_eq_left his, seqMeasure_coord_Ioc hn θ i (hab i his).le]
        by_cases hiJ : i ∈ J
        · simp only [g, ite_eq_left his, ite_eq_left hiJ, Pi.zero_apply, zero_add]
          have hrew :
            (fun ω : ℕ → Bool =>
            (if stdGauss1D ω / Real.sqrt n ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (rexp (n * θ i * (stdGauss1D ω / Real.sqrt n) -
                  n * (θ i) ^ 2 / 2))) =
              fun ω => if stdGauss1D ω ∈ Ioc (Real.sqrt n * a i) (Real.sqrt n * b i) then
                ENNReal.ofReal (rexp (n * θ i * (stdGauss1D ω / Real.sqrt n) -
                  n * (θ i) ^ 2 / 2)) else 0 := by
            ext ω
            have hiff : stdGauss1D ω / Real.sqrt n ∈ Ioc (a i) (b i) ↔
                stdGauss1D ω ∈ Ioc (Real.sqrt n * a i) (Real.sqrt n * b i) := by
              simp only [Set.mem_Ioc]
              rw [lt_div_iff₀ hsn, div_le_iff₀ hsn, mul_comm (a i), mul_comm (b i)]
            by_cases h : stdGauss1D ω ∈ Ioc (Real.sqrt n * a i) (Real.sqrt n * b i)
            · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, one_mul]
            · rw [ite_eq_right (fun hm => h (hiff.mp hm)), ite_eq_right h, zero_mul]
          rw [hrew, lintegral_stdGauss1D_Ioc_mul
              (h := fun z => rexp (n * θ i * (z / Real.sqrt n) - n * (θ i) ^ 2 / 2))
              (mul_le_mul_of_nonneg_left (hab i his).le hsn.le)
              (show ContinuousOn
                (fun z => rexp (n * θ i * (z / Real.sqrt n) - n * (θ i) ^ 2 / 2)) _ from
                (continuous_rexp.comp
                  ((continuous_const.mul (continuous_id.div_const _)).sub
                  continuous_const)).continuousOn)
              (fun _ _ => rexp_nonneg _),
            rInt_likelihood_interval hn (hab i his).le]
        · simp only [g, ite_eq_left his, ite_eq_right hiJ, mul_one, Pi.zero_apply, zero_add,
            hsupp i hiJ,
            sub_zero]
          have hrew :
            (fun ω : ℕ → Bool =>
            if stdGauss1D ω / Real.sqrt n ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) =
              fun ω => if stdGauss1D ω ∈ Ioc (Real.sqrt n * a i) (Real.sqrt n *
                b i) then (1 : ℝ≥0∞) else 0 := by
            ext ω
            have hiff : stdGauss1D ω / Real.sqrt n ∈ Ioc (a i) (b i) ↔
                stdGauss1D ω ∈ Ioc (Real.sqrt n * a i) (Real.sqrt n * b i) := by
              simp only [Set.mem_Ioc]
              rw [lt_div_iff₀ hsn, div_le_iff₀ hsn, mul_comm (a i), mul_comm (b i)]
            by_cases h : stdGauss1D ω ∈ Ioc (Real.sqrt n * a i) (Real.sqrt n * b i)
            · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun hm => h (hiff.mp hm)), ite_eq_right h]
          rw [hrew]
          have hi :=
            lintegral_indicator coinProb {ω : ℕ →
            Bool | stdGauss1D ω ∈ Ioc (Real.sqrt n * a i) (Real.sqrt n * b i)} 1
          rw [one_mul,
            coinProb_stdGauss1D_Ioc (mul_le_mul_of_nonneg_left (hab i his).le hsn.le)] at hi
          exact hi.symm
      · rw [ite_eq_right his]
        by_cases hiJ : i ∈ J
        · simp only [g, ite_eq_right his, ite_eq_left hiJ, one_mul, Pi.zero_apply, zero_add]
          have hdiv : n / Real.sqrt n = Real.sqrt n := by rw [div_eq_iff hsn.ne', ← sq, hsn_sq]
          have hsplit :
            (fun ω : ℕ → Bool =>
            ENNReal.ofReal (rexp (n * θ i * (stdGauss1D ω / Real.sqrt n) - n * (θ i) ^ 2 / 2))) =
              fun ω => ENNReal.ofReal (rexp (-(n * (θ i) ^ 2 / 2))) *
                ENNReal.ofReal (rexp ((Real.sqrt n * θ i) * stdGauss1D ω)) := by
            ext ω; rw [← ENNReal.ofReal_mul (rexp_nonneg _), ← rexp_add]; congr 2
            calc n * θ i * (stdGauss1D ω / Real.sqrt n) - n * θ i ^ 2 / 2
                = -(n * θ i ^ 2 / 2) + (n / Real.sqrt n) * θ i * stdGauss1D ω := by ring
              _ = -(n * θ i ^ 2 / 2) + Real.sqrt n * θ i * stdGauss1D ω := by rw [hdiv]
          have hme :
            Measurable (fun ω : ℕ → Bool =>
            ENNReal.ofReal (rexp ((Real.sqrt n * θ i) * stdGauss1D ω))) :=
            measurable_ofReal_comp ((continuous_measurable_real continuous_rexp).comp
              (measurable_const_mul_real _ measurable_stdGauss1D))
          rw [hsplit, lintegral_const_mul coinProb _ hme,
            lintegral_stdGauss1D_exp_mul, ← ENNReal.ofReal_mul (rexp_nonneg _), ← rexp_add]
          have hzero : -(n * (θ i) ^ 2 / 2) + (Real.sqrt n * θ i) ^ 2 / 2 = 0 := by
            rw [mul_pow, hsn_sq]; ring
          rw [hzero, rexp_zero, ENNReal.ofReal_one]
        · simp only [g, ite_eq_right his, ite_eq_right hiJ, mul_one, lintegral_const]
  -- Step 2: By π-λ uniqueness (`ProbMeasure.ext_of_piSystem`), `seqMeasure n θ = ν` on ALL
  -- measurable sets!
  have heq_meas : ∀ A : Set (ι → ℝ), MeasurableSet A →
      seqMeasure n θ A =
        lintegral (seqMeasure n 0) (fun y =>
        if y ∈ A then ENNReal.ofReal (likelihoodRatio n J θ y) else 0) := by
    intro A hA
    rw [← withDensityProb_apply (seqMeasure n 0) hLm hL1 hA]
    exact ProbMeasure.ext_of_piSystem (seqMeasure n θ) ν (isPiSystem_piIocSystem ι)
      (measurableSpace_pi_eq_generateFrom_piIoc ι) heq_pi A hA
  -- Step 3: Lift from indicators to all measurable `f` via `stepApprox` + `lintegral_iSup`!
  have hstep : ∀ k : ℕ, lintegral (seqMeasure n θ) (stepApprox f k) =
      lintegral (seqMeasure n 0) (fun y =>
        stepApprox f k y * ENNReal.ofReal (likelihoodRatio n J θ y)) := by
    intro k
    let M := k * 2 ^ k
    have hL_step : lintegral (seqMeasure n θ) (stepApprox f k) =
        ∑ m ∈ Finset.range (M + 1),
          ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * seqMeasure n θ {y | stepLevel f k y = m} :=
      lintegral_dyadic_step (seqMeasure n θ) k M (stepLevel f k) (stepLevel_le f k)
        (fun m hm => stepLevel_measurableSet_eq hf k m hm)
    have hR_decomp : (fun y => stepApprox f k y * ENNReal.ofReal (likelihoodRatio n J θ y)) =
        fun y => ∑ m ∈ Finset.range (M + 1),
          ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
            (if y ∈ {y | stepLevel f k y =
              m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0) := by
      ext y
      rw [Finset.sum_eq_single (stepLevel f k y)]
      · simp [stepApprox]
      · intro m _ hne; simp [hne.symm]
      · intro hnot;
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (stepLevel_le f k y))) hnot
    have hm_ind : ∀ m ∈ Finset.range (M + 1),
        Measurable (fun y =>
          if y ∈ {y | stepLevel f k y = m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0) :=
          by
      intro m hm
      rw [measurable_iff_Ioi_ennreal]; intro c
      have heq :
        {y | c <
        if y ∈ {y | stepLevel f k y = m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0} =
          {y | stepLevel f k y = m} ∩ {y | c < ENNReal.ofReal (likelihoodRatio n J θ y)} := by
        ext y; by_cases h : stepLevel f k y = m <;> simp [h]
      rw [heq]
      exact (stepLevel_measurableSet_eq hf k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).inter
        (measurable_iff_Ioi_ennreal.mp hLm c)
    have hm_scaled : ∀ m ∈ Finset.range (M + 1),
        Measurable (fun y => ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
          (if y ∈ {y | stepLevel f k y =
            m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)) := by
      intro m hm
      rw [measurable_iff_Ioi_ennreal]; intro c
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hpos : ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) ≠ 0 :=
          ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hm0, ENNReal.pow_ne_top (by norm_num)⟩
        have htop : ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) ≠ ⊤ :=
          ENNReal.div_ne_top (ENNReal.natCast_ne_top m) (pow_ne_zero k (by norm_num))
        have heq : {y | c < ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
              (if y ∈ {y | stepLevel f k y =
                m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)} =
            {y | ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)⁻¹ * c <
              (if y ∈ {y | stepLevel f k y =
                m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)} := by
          ext y; simp only [Set.mem_ofPred_eq]
          constructor
          · intro hlt
            have := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr htop)
              (ENNReal.inv_ne_top.mpr hpos) hlt
            rwa [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul] at this
          · intro hlt
            have := ENNReal.mul_lt_mul_right hpos htop hlt
            rwa [← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul] at this
        rw [heq]; exact measurable_iff_Ioi_ennreal.mp (hm_ind m hm) _
    rw [hL_step, hR_decomp, lintegral_finset_sum (seqMeasure n 0) _ _ hm_scaled]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [heq_meas _
      (stepLevel_measurableSet_eq hf k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))),
      lintegral_const_mul (seqMeasure n 0) _ (hm_ind m hm)]
    congr 2; ext y; by_cases h : stepLevel f k y = m <;> simp [h]
  have hm_prod : ∀ k,
    Measurable (fun y => stepApprox f k y * ENNReal.ofReal (likelihoodRatio n J θ y)) := by
    intro k
    let M := k * 2 ^ k
    have hdecomp : (fun y => stepApprox f k y * ENNReal.ofReal (likelihoodRatio n J θ y)) =
        fun y => ∑ m ∈ Finset.range (M + 1),
          ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
            (if y ∈ {y | stepLevel f k y =
              m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0) := by
      ext y
      rw [Finset.sum_eq_single (stepLevel f k y)]
      · simp [stepApprox]
      · intro m _ hne; simp [hne.symm]
      · intro hnot;
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (stepLevel_le f k y))) hnot
    rw [hdecomp]
    -- Finite sum of measurable `ℝ≥0∞`-valued functions is measurable
    have hm_term : ∀ m ∈ Finset.range (M + 1),
        Measurable (fun y => ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
          (if y ∈ {y | stepLevel f k y =
            m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)) := by
      intro m hm
      have hmi :
        Measurable (fun y =>
        if y ∈ {y | stepLevel f k y = m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0) := by
        rw [measurable_iff_Ioi_ennreal]; intro c
        have heq :
          {y | c <
          if y ∈ {y | stepLevel f k y = m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0} =
            {y | stepLevel f k y = m} ∩ {y | c < ENNReal.ofReal (likelihoodRatio n J θ y)} := by
          ext y; by_cases h : stepLevel f k y = m <;> simp [h]
        rw [heq]
        exact (stepLevel_measurableSet_eq hf k m
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).inter
          (measurable_iff_Ioi_ennreal.mp hLm c)
      rw [measurable_iff_Ioi_ennreal]; intro c
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hpos : ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) ≠ 0 :=
          ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hm0, ENNReal.pow_ne_top (by norm_num)⟩
        have htop : ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) ≠ ⊤ :=
          ENNReal.div_ne_top (ENNReal.natCast_ne_top m) (pow_ne_zero k (by norm_num))
        have heq : {y | c < ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
              (if y ∈ {y | stepLevel f k y =
                m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)} =
            {y | ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)⁻¹ * c <
              (if y ∈ {y | stepLevel f k y =
                m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)} := by
          ext y; simp only [Set.mem_ofPred_eq]
          constructor
          · intro hlt
            have := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr htop)
              (ENNReal.inv_ne_top.mpr hpos) hlt
            rwa [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul] at this
          · intro hlt
            have := ENNReal.mul_lt_mul_right hpos htop hlt
            rwa [← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul] at this
        rw [heq]; exact measurable_iff_Ioi_ennreal.mp hmi _
    generalize hS : Finset.range (M + 1) = S at hm_term ⊢
    clear hS hdecomp
    induction S using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert a t ha ih =>
      have hrew : (fun y => ∑ m ∈ insert a t, ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
          (if y ∈ {y | stepLevel f k y = m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)) =
          fun y => (((a : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
            (if y ∈ {y | stepLevel f k y =
              a} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0)) +
            ∑ m ∈ t, ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
            (if y ∈ {y | stepLevel f k y =
              m} then ENNReal.ofReal (likelihoodRatio n J θ y) else 0) := by
        ext y; exact Finset.sum_insert ha
      rw [hrew]
      exact measurable_ennreal_add (hm_term a (Finset.mem_insert_self _ _))
        (ih fun m hm => hm_term m (Finset.mem_insert_of_mem hm))
  have hL_sup : lintegral (seqMeasure n θ) f = ⨆ k, lintegral (seqMeasure n θ) (stepApprox f k) :=
    by
    conv_lhs =>
      rw [show f = fun y => ⨆ k, stepApprox f k y from funext fun y => (iSup_stepApprox f y).symm]
    exact lintegral_iSup (seqMeasure n θ) (stepApprox_measurable hf) (stepApprox_mono f)
  have hR_sup :
    lintegral (seqMeasure n 0) (fun y => f y * ENNReal.ofReal (likelihoodRatio n J θ y)) =
      ⨆ k, lintegral (seqMeasure n 0) (fun y =>
        stepApprox f k y * ENNReal.ofReal (likelihoodRatio n J θ y)) := by
    have hfn : (fun y => f y * ENNReal.ofReal (likelihoodRatio n J θ y)) =
        fun y => ⨆ k, stepApprox f k y * ENNReal.ofReal (likelihoodRatio n J θ y) := by
      ext y; rw [← ENNReal.iSup_mul, iSup_stepApprox]
    rw [hfn]
    exact lintegral_iSup (seqMeasure n 0) hm_prod
      (fun a b hab y => mul_le_mul_of_nonneg_right (stepApprox_mono f hab y) (zero_le))
  rw [hL_sup, hR_sup]
  exact iSup_congr hstep

end GaussianSequenceModel

/-! ## Section 4: Core Statistical Engines — Lemma L2 (Laurent–Massart), Lemma L3 (Noncentral χ²),
Lemma L4 (Disjoint-Block Rademacher Le Cam) -/

section StatisticalEngines

/-- Quadratic chi-square test statistic `T̂_B(y) = ∑_{i ∈ B} (y_i² - 1/n)`. -/
noncomputable def quadStat {ι : Type*} (n : ℝ) (B : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ B, ((y i) ^ 2 - 1 / n)

lemma measurable_quadStat {ι : Type*} (n : ℝ) (B : Finset ι) :
    Measurable (quadStat n B) :=
  measurable_finset_sum_real B _ fun i _ =>
    measurable_sub_real (measurable_sq_real (measurable_pi_apply i)) measurable_const

/-- 1D Gaussian Chernoff tail bound on any coordinate of `seqMeasure n θ` (used in Lemma L0). -/
lemma seqMeasure_coord_tail_le {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n) (θ : ι → ℝ)
    (i : ι) {σ t : ℝ} (hσ : σ ^ 2 = 1) (ht : 0 ≤ t) :
    seqMeasure n θ {y | t ≤ σ * (y i - θ i)} ≤ ENNReal.ofReal (rexp (-(n * t ^ 2 / 2))) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsn_sq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
  have hsub : {y : ι → ℝ | t ≤ σ * (y i - θ i)} ⊆
      {y | ENNReal.ofReal (rexp (n * t ^ 2)) ≤
        ENNReal.ofReal (rexp (n * t * (σ * (y i - θ i))))} := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    apply rexp_mono
    have hnn : 0 ≤ n * t := mul_nonneg hn.le ht
    have := mul_le_mul_of_nonneg_left hy hnn
    linarith
  have hmarkov := lintegral_markov (seqMeasure n θ)
    (fun y => ENNReal.ofReal (rexp (n * t * (σ * (y i - θ i))))) (ENNReal.ofReal (rexp (n * t ^ 2)))
  have hmgf :
    lintegral (seqMeasure n θ) (fun y => ENNReal.ofReal (rexp (n * t * (σ * (y i - θ i))))) =
      ENNReal.ofReal (rexp (n * t ^ 2 / 2)) := by
    have hmf : Measurable (fun x : ℝ => ENNReal.ofReal (rexp (n * t * (σ * (x - θ i))))) :=
      measurable_ofReal_comp ((continuous_measurable_real continuous_rexp).comp
        (measurable_const_mul_real _
          (measurable_const_mul_real _ (measurable_sub_real measurable_id measurable_const))))
    rw [lintegral_seqMeasure_coord n θ i hmf]
    have hdiv : n / Real.sqrt n = Real.sqrt n := by rw [div_eq_iff hsn.ne', ← sq, hsn_sq]
    have hrew :
      (fun b : ℕ → Bool =>
      ENNReal.ofReal (rexp (n * t * (σ * (θ i + stdGauss1D b / Real.sqrt n - θ i))))) =
        fun b => ENNReal.ofReal (rexp ((σ * Real.sqrt n * t) * stdGauss1D b)) := by
      ext b; congr 2
      calc n * t * (σ * (θ i + stdGauss1D b / Real.sqrt n - θ i))
          = σ * (n / Real.sqrt n) * t * stdGauss1D b := by ring
        _ = (σ * Real.sqrt n * t) * stdGauss1D b := by rw [hdiv]
    rw [hrew, lintegral_stdGauss1D_exp_mul]
    congr 2
    rw [mul_pow, mul_pow, hσ, hsn_sq]; ring
  rw [hmgf] at hmarkov
  have hle : ENNReal.ofReal (rexp (n * t ^ 2)) * seqMeasure n θ {y | t ≤ σ * (y i - θ i)} ≤
      ENNReal.ofReal (rexp (n * t ^ 2 / 2)) :=
    (mul_le_mul_of_nonneg_left ((seqMeasure n θ).mono hsub) (zero_le)).trans hmarkov
  have hmul := mul_le_mul_of_nonneg_left hle (zero_le (a := ENNReal.ofReal (rexp (-(n * t ^ 2)))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (rexp_nonneg _), ← ENNReal.ofReal_mul (rexp_nonneg _),
    ← rexp_add, ← rexp_add] at hmul
  have h1 : -(n * t ^ 2) + n * t ^ 2 = 0 := by ring
  have h2 : -(n * t ^ 2) + n * t ^ 2 / 2 = -(n * t ^ 2 / 2) := by ring
  rw [h1, h2, rexp_zero, ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- **Lemma L2 (Finite-Block χ² Exponential Upper Tail — Laurent–Massart):**
`ℙ_0(T̂_B ≥ (2/n)(√(|B| x) + x)) ≤ exp(-x)` for all `x ≥ 0` and nonempty `B`. -/
theorem laurent_massart_block_tail {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n)
    {B : Finset ι} (hB : B.Nonempty) {x : ℝ} (hx : 0 ≤ x) :
    seqMeasure n 0 {y | (2 / n) * (Real.sqrt ((B.card : ℝ) * x) + x) ≤ quadStat n B y} ≤
      ENNReal.ofReal (rexp (-x)) := by
  have hD : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsn_sq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
  set D : ℝ := (B.card : ℝ)
  set r : ℝ := Real.sqrt (x / D)
  set t : ℝ := r / (1 + 2 * r)
  have hopt := laurent_massart_opt_identity hD hx
  have ht0 : 0 ≤ t := hopt.1
  have ht1 : t < 1 / 2 := hopt.2.1
  have hid : t * (2 * Real.sqrt (D * x) + 2 * x) - D * t ^ 2 / (1 - 2 * t) = x := hopt.2.2
  have hsub : {y : ι → ℝ | (2 / n) * (Real.sqrt (D * x) + x) ≤ quadStat n B y} ⊆
      {y | ENNReal.ofReal (rexp (t * (2 * Real.sqrt (D * x) + 2 * x))) ≤
        ENNReal.ofReal (rexp (t * n * quadStat n B y))} := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    apply rexp_mono
    have hmul := mul_le_mul_of_nonneg_left hy (mul_nonneg ht0 hn.le)
    have hrew : t * n * ((2 / n) * (Real.sqrt (D * x) + x)) =
      t * (2 * Real.sqrt (D * x) + 2 * x) := by
      field_simp [hn.ne']
    linarith
  have hmarkov := lintegral_markov (seqMeasure n 0)
    (fun y => ENNReal.ofReal (rexp (t * n * quadStat n B y)))
    (ENNReal.ofReal (rexp (t * (2 * Real.sqrt (D * x) + 2 * x))))
  have hprod_fn : (fun y : ι → ℝ => ENNReal.ofReal (rexp (t * n * quadStat n B y))) =
      fun y => ∏ i ∈ B, ENNReal.ofReal (rexp (t * (n * (y i) ^ 2 - 1))) := by
    ext y
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => rexp_nonneg _)]
    congr 1
    unfold quadStat
    rw [Finset.mul_sum]
    have hsum_exp : ∀ (S : Finset ι) (f : ι → ℝ), rexp (∑ i ∈ S, f i) = ∏ i ∈ S, rexp (f i) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp [rexp_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rexp_add, ih]
    rw [hsum_exp]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; field_simp [hn.ne']
  have hmeas_i : ∀ i ∈ B, Measurable (fun z : ℝ => ENNReal.ofReal (rexp (t * (n * z ^ 2 - 1)))) :=
    fun _ _ => measurable_ofReal_comp ((continuous_measurable_real continuous_rexp).comp
      (measurable_const_mul_real _
        (measurable_sub_real (measurable_const_mul_real _ (measurable_sq_real measurable_id))
        measurable_const)))
  have hmgf_le :
    lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (rexp (t * n * quadStat n B y))) ≤
      ENNReal.ofReal (rexp (D * t ^ 2 / (1 - 2 * t))) := by
    rw [hprod_fn, lintegral_seqMeasure_prod n 0 B _ hmeas_i]
    have hcoord : ∀ i ∈ B,
      lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (rexp (t * (n * (y i) ^ 2 - 1)))) ≤
        ENNReal.ofReal (rexp (t ^ 2 / (1 - 2 * t))) := by
      intro i hi
      rw [lintegral_seqMeasure_coord n 0 i (hmeas_i i hi)]
      simp only [Pi.zero_apply, zero_add]
      have hsq : ∀ b : ℕ → Bool, n * (stdGauss1D b / Real.sqrt n) ^ 2 = (stdGauss1D b) ^ 2 := by
        intro b; rw [div_pow, hsn_sq]; field_simp [hn.ne']
      simp_rw [hsq]
      rw [lintegral_stdGauss1D_exp_sq_sub_one ht1]
      apply ENNReal.ofReal_le_ofReal
      have h12 : 0 < 1 - 2 * t := by linarith
      have heq_exp : rexp (-t) * (Real.sqrt (1 - 2 * t))⁻¹ =
        rexp (-(1 / 2 : ℝ) * rlog (1 - 2 * t) - t) := by
        have hsq_pos : 0 < Real.sqrt (1 - 2 * t) := Real.sqrt_pos.mpr h12
        rw [← rexp_rlog hsq_pos, ← rexp_neg, ← rexp_add, rlog_sqrt h12]
        congr 1; ring
      rw [heq_exp]
      exact rexp_mono (laurent_massart_log_bound ht0 ht1)
    calc ∏ i ∈ B,
      lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (rexp (t * (n * (y i) ^ 2 - 1))))
        ≤ ∏ _i ∈ B, ENNReal.ofReal (rexp (t ^ 2 / (1 - 2 * t))) := Finset.prod_le_prod hcoord
      _ = ENNReal.ofReal (rexp (t ^ 2 / (1 - 2 * t))) ^ B.card := Finset.prod_const _
      _ = ENNReal.ofReal ((rexp (t ^ 2 / (1 - 2 * t))) ^ B.card) :=
        (ENNReal.ofReal_pow (rexp_nonneg _) B.card).symm
      _ = ENNReal.ofReal (rexp (D * t ^ 2 / (1 - 2 * t))) := by
          rw [← rexp_nat_mul]; congr 2; dsimp only [D]; ring
  have hle : ENNReal.ofReal (rexp (t * (2 * Real.sqrt (D * x) + 2 * x))) *
        seqMeasure n 0 {y | (2 / n) * (Real.sqrt (D * x) + x) ≤ quadStat n B y} ≤
      ENNReal.ofReal (rexp (D * t ^ 2 / (1 - 2 * t))) :=
    (mul_le_mul_of_nonneg_left ((seqMeasure n 0).mono hsub) (zero_le)).trans
      (hmarkov.trans hmgf_le)
  have hmul :=
    mul_le_mul_of_nonneg_left hle (zero_le (a := ENNReal.ofReal (rexp (-(t *
    (2 * Real.sqrt (D * x) + 2 * x))))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (rexp_nonneg _), ← ENNReal.ofReal_mul (rexp_nonneg _),
    ← rexp_add, ← rexp_add] at hmul
  have h1 : -(t * (2 * Real.sqrt (D * x) + 2 * x)) + t * (2 * Real.sqrt (D * x) + 2 * x) = 0 := by
    ring
  have h2 : -(t * (2 * Real.sqrt (D * x) + 2 * x)) + D * t ^ 2 / (1 - 2 * t) = -x := by linarith
  rw [h1, h2, rexp_zero, ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- Helper: `1D` Gaussian integral of `z^p` for `p ∈ {0,1,2,3,4}` converges symmetrically. -/
lemma tendsto_rInt_pow_gaussWeight (p : ℕ) :
    Tendsto (fun M : ℕ => rInt (fun z => z ^ p * gaussWeight z) (-(M : ℝ)) (M : ℝ))
      atTop (𝓝 (gaussNorm * gaussInt (fun z => z ^ p))) := by
  have hC : (0 : ℝ) ≤ (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (1 / 2) := mul_nonneg (by
    positivity) (rexp_nonneg _)
  have h := tendsto_gaussInt_of_exp_decay (continuous_pow p) hC fun x => by
    rw [abs_mul, abs_pow, abs_of_pos (gaussWeight_pos x)]
    have hp := abs_pow_mul_gaussWeight_le p x
    have hrew : (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (1 / 2 - |x| / 2) =
        (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (1 / 2) * rexp (-(|x| / 2)) := by
      rw [sub_eq_add_neg, rexp_add]; ring
    linarith
  have h' := h.const_mul gaussNorm
  simpa [mul_inv_cancel_left₀ gaussNorm_pos.ne'] using h'

/-- 1D centered quadratic variable `a Z + b (Z² - 1)` has equal finite positive/negative parts
under `stdGauss1D`. -/
lemma lintegral_stdGauss1D_poly_pos_eq_neg (a b : ℝ) :
    lintegral coinProb (fun ω =>
      ENNReal.ofReal (max 0 (a * stdGauss1D ω + b * ((stdGauss1D ω) ^ 2 - 1)))) =
      lintegral coinProb (fun ω =>
        ENNReal.ofReal (max 0 (-(a * stdGauss1D ω + b * ((stdGauss1D ω) ^ 2 - 1))))) ∧
    lintegral coinProb (fun ω =>
      ENNReal.ofReal (max 0 (a * stdGauss1D ω + b * ((stdGauss1D ω) ^ 2 - 1)))) ≠ ⊤ := by
  let X : ℝ → ℝ := fun z => a * z + b * (z ^ 2 - 1)
  have hXc : Continuous X :=
    (continuous_const.mul continuous_id).add
    (continuous_const.mul ((continuous_pow 2).sub continuous_const))
  have hpc : Continuous (fun z => max 0 (X z)) := continuous_const.max hXc
  have hnc : Continuous (fun z => max 0 (-X z)) := continuous_const.max hXc.neg
  let C : ℝ := ((|a| + 4 * |b| + |b|) * 2) * rexp (1 / 2)
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (rexp_nonneg _)
  have hdecay_abs : ∀ z : ℝ, |X z| * gaussWeight z ≤ C * rexp (-(|z| / 2)) := by
    intro z
    have hXle : |X z| ≤ |a| * |z| + |b| * |z| ^ 2 + |b| := by
      dsimp only [X]
      calc |a * z + b * (z ^ 2 - 1)| ≤ |a * z| + |b * (z ^ 2 - 1)| := abs_add_le _ _
        _ = |a| * |z| + |b| * |z ^ 2 - 1| := by rw [abs_mul, abs_mul]
        _ ≤ |a| * |z| + |b| * (|z ^ 2| + |1|) := by gcongr; exact abs_sub _ _
        _ = |a| * |z| + |b| * |z| ^ 2 + |b| := by rw [abs_pow, abs_one]; ring
    have h0 := abs_pow_mul_gaussWeight_le 0 z
    have h1 := abs_pow_mul_gaussWeight_le 1 z
    have h2 := abs_pow_mul_gaussWeight_le 2 z
    norm_num [Nat.factorial] at h0 h1 h2
    have hrew : rexp (1 / 2 - |z| / 2) = rexp (1 / 2) * rexp (-(|z| / 2)) := by
      rw [sub_eq_add_neg, rexp_add]
    rw [hrew] at h0 h1 h2
    have hgw := gaussWeight_nonneg z
    have hsum : (|a| * |z| + |b| * |z| ^ 2 + |b|) * gaussWeight z ≤ C * rexp (-(|z| / 2)) := by
      have ha1 : |a| * (|z| * gaussWeight z) ≤ |a| * (2 * (rexp (1 / 2) * rexp (-(|z| / 2)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)
      have hb2 : |b| * (|z| ^ 2 * gaussWeight z) ≤ |b| * (8 * (rexp (1 / 2) * rexp (-(|z| / 2)))) :=
        mul_le_mul_of_nonneg_left (by rw [sq_abs]; linarith) (abs_nonneg b)
      have hb0 : |b| * gaussWeight z ≤ |b| * (rexp (1 / 2) * rexp (-(|z| / 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)
      have hr_nn : 0 ≤ rexp (1 / 2) * rexp (-(|z| / 2)) :=
        mul_nonneg (rexp_nonneg _) (rexp_nonneg _)
      have hC_eq : C * rexp (-(|z| / 2)) =
        (2 * |a| + 10 * |b|) * (rexp (1 / 2) * rexp (-(|z| / 2))) := by
        dsimp only [C]; ring
      rw [hC_eq]
      nlinarith [abs_nonneg b]
    exact (mul_le_mul_of_nonneg_right hXle hgw).trans hsum
  have hlp : lintegral coinProb (fun ω => ENNReal.ofReal (max 0 (X (stdGauss1D ω)))) =
    ENNReal.ofReal (gaussInt (fun z => max 0 (X z))) :=
    lintegral_stdGauss1D_of_exp_decay (h :=
      fun z => max 0 (X z)) hpc (fun _ => le_max_left _ _) hC0 fun z =>
      (mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) (le_abs_self _))
        (gaussWeight_nonneg z)).trans (hdecay_abs z)
  have hln : lintegral coinProb (fun ω => ENNReal.ofReal (max 0 (-X (stdGauss1D ω)))) =
    ENNReal.ofReal (gaussInt (fun z => max 0 (-X z))) :=
    lintegral_stdGauss1D_of_exp_decay (h :=
      fun z => max 0 (-X z)) hnc (fun _ => le_max_left _ _) hC0 fun z =>
      (mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) (neg_le_abs _))
        (gaussWeight_nonneg z)).trans (hdecay_abs z)
  -- Show `gaussInt (max 0 ∘ X) = gaussInt (max 0 ∘ (-X))` by taking `M → ∞` in `rInt (X *
  -- gaussWeight)`
  have htp := tendsto_gaussInt_of_exp_decay hpc hC0 fun z => by
    rw [abs_of_nonneg (mul_nonneg (le_max_left _ _) (gaussWeight_nonneg z))]
    exact (mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) (le_abs_self _))
      (gaussWeight_nonneg z)).trans (hdecay_abs z)
  have htn := tendsto_gaussInt_of_exp_decay hnc hC0 fun z => by
    rw [abs_of_nonneg (mul_nonneg (le_max_left _ _) (gaussWeight_nonneg z))]
    exact (mul_le_mul_of_nonneg_right (max_le (abs_nonneg _) (neg_le_abs _))
      (gaussWeight_nonneg z)).trans (hdecay_abs z)
  have hsub_lim :
    Tendsto (fun M : ℕ => gaussNorm⁻¹ * rInt (fun z => X z * gaussWeight z) (-(M : ℝ)) (M : ℝ))
      atTop (𝓝 (gaussInt (fun z => max 0 (X z)) - gaussInt (fun z => max 0 (-X z)))) := by
    have hdiff := htp.sub htn
    refine hdiff.congr fun M => ?_
    have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hfn : (fun z => X z * gaussWeight z) = fun z =>
      max 0 (X z) * gaussWeight z - max 0 (-X z) * gaussWeight z := by
      ext z; rcases le_total 0 (X z) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [hfn,
      rInt_sub (f := fun z => max 0 (X z) * gaussWeight z)
        (g := fun z => max 0 (-X z) * gaussWeight z) hM
        (hpc.mul continuous_gaussWeight).continuousOn
        (hnc.mul continuous_gaussWeight).continuousOn, mul_sub]
  have hzero_lim :
    Tendsto (fun M : ℕ => gaussNorm⁻¹ * rInt (fun z => X z * gaussWeight z) (-(M : ℝ)) (M : ℝ))
      atTop (𝓝 0) := by
    have h1 := tendsto_rInt_pow_gaussWeight 1
    have h2 := tendsto_rInt_pow_gaussWeight 2
    have h0 := tendsto_gaussNorm
    have hg1 : gaussInt (fun z => z ^ 1) = 0 := gaussInt_odd (continuous_pow 1) (fun z => by ring)
    have hg2 : gaussInt (fun z => z ^ 2) = 1 := gaussInt_sq
    rw [hg1, mul_zero] at h1
    rw [hg2, mul_one] at h2
    have hcomb := ((h1.const_mul a).add ((h2.sub h0).const_mul b)).const_mul gaussNorm⁻¹
    have hlim0 : gaussNorm⁻¹ * (a * 0 + b * (gaussNorm - gaussNorm)) = 0 := by ring
    rw [hlim0] at hcomb
    refine hcomb.congr fun M => ?_
    have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    congr 1
    have hfn : (fun z => X z * gaussWeight z) =
        fun z => a * (z ^ 1 * gaussWeight z) + b * (z ^ 2 * gaussWeight z - gaussWeight z) := by
      ext z; dsimp only [X]; ring
    rw [hfn,
      rInt_add (f := fun z => a * (z ^ 1 * gaussWeight z))
        (g := fun z => b * (z ^ 2 * gaussWeight z - gaussWeight z)) hM
        (continuous_const.mul ((continuous_pow 1).mul continuous_gaussWeight)).continuousOn
        (continuous_const.mul
          (((continuous_pow 2).mul continuous_gaussWeight).sub
          continuous_gaussWeight)).continuousOn,
      rInt_const_mul a (f := fun z => z ^ 1 * gaussWeight z) hM
        ((continuous_pow 1).mul continuous_gaussWeight).continuousOn,
      rInt_const_mul b (f := fun z => z ^ 2 * gaussWeight z - gaussWeight z) hM
        (((continuous_pow 2).mul continuous_gaussWeight).sub continuous_gaussWeight).continuousOn,
      rInt_sub (f := fun z => z ^ 2 * gaussWeight z) (g := gaussWeight) hM
        ((continuous_pow 2).mul continuous_gaussWeight).continuousOn
        continuous_gaussWeight.continuousOn]
  have heq : gaussInt (fun z => max 0 (X z)) - gaussInt (fun z => max 0 (-X z)) = 0 :=
    tendsto_nhds_unique hsub_lim hzero_lim
  rw [hlp, hln, show gaussInt (fun z => max 0 (X z)) = gaussInt (fun z => max 0 (-X z)) by linarith]
  exact ⟨rfl, ENNReal.ofReal_ne_top⟩

/-- 1D exact second moment `𝔼[(a Z + b (Z² - 1))²] = a² + 2 b²`. -/
lemma lintegral_stdGauss1D_poly_sq (a b : ℝ) :
    lintegral coinProb (fun ω =>
      ENNReal.ofReal ((a * stdGauss1D ω + b * ((stdGauss1D ω) ^ 2 - 1)) ^ 2)) =
      ENNReal.ofReal (a ^ 2 + 2 * b ^ 2) := by
  refine lintegral_stdGauss1D_eq (h := fun z => (a * z + b * (z ^ 2 - 1)) ^ 2)
    (((continuous_const.mul continuous_id).add
      (continuous_const.mul ((continuous_pow 2).sub continuous_const))).pow 2)
    (fun _ => sq_nonneg _) ?_
  have h0 := tendsto_gaussNorm
  have h1 := tendsto_rInt_pow_gaussWeight 1
  have h2 := tendsto_rInt_pow_gaussWeight 2
  have h3 := tendsto_rInt_pow_gaussWeight 3
  have h4 := tendsto_rInt_pow_gaussWeight 4
  have hg1 : gaussInt (fun z => z ^ 1) = 0 := gaussInt_odd (continuous_pow 1) (fun z => by ring)
  have hg3 : gaussInt (fun z => z ^ 3) = 0 := gaussInt_odd (continuous_pow 3) (fun z => by ring)
  rw [hg1, mul_zero] at h1
  rw [gaussInt_sq, mul_one] at h2
  rw [hg3, mul_zero] at h3
  rw [gaussInt_pow_four] at h4
  have hcomb := ((((h4.const_mul (b ^ 2)).add (h3.const_mul (2 * a * b))).add
      (h2.const_mul (a ^ 2 -
        2 * b ^ 2))).add (h1.const_mul (-(2 * a * b)))).add (h0.const_mul (b ^ 2))
  have hval : b ^ 2 * (gaussNorm * 3) + 2 * a * b * 0 + (a ^ 2 - 2 * b ^ 2) * gaussNorm +
      -(2 * a * b) * 0 + b ^ 2 * gaussNorm = gaussNorm * (a ^ 2 + 2 * b ^ 2) := by ring
  rw [hval] at hcomb
  refine hcomb.congr fun M => ?_
  have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hfn : (fun z => (a * z + b * (z ^ 2 - 1)) ^ 2 * gaussWeight z) =
      fun z => (((b ^ 2 * (z ^ 4 * gaussWeight z) + 2 * a * b * (z ^ 3 * gaussWeight z)) +
        (a ^ 2 - 2 * b ^ 2) * (z ^ 2 * gaussWeight z)) + -(2 * a * b) * (z ^ 1 * gaussWeight z)) +
        b ^ 2 * gaussWeight z := by
    ext z; ring
  have hc : ∀ p : ℕ, Continuous (fun z : ℝ => z ^ p * gaussWeight z) :=
    fun p => (continuous_pow p).mul continuous_gaussWeight
  rw [hfn,
    rInt_add
      (f := fun z => ((b ^ 2 * (z ^ 4 * gaussWeight z) + 2 * a * b * (z ^ 3 * gaussWeight z)) +
        (a ^ 2 - 2 * b ^ 2) * (z ^ 2 * gaussWeight z)) + -(2 * a * b) * (z ^ 1 * gaussWeight z))
      (g := fun z => b ^ 2 * gaussWeight z) hM
      ((((continuous_const.mul (hc 4)).add (continuous_const.mul (hc 3))).add
        (continuous_const.mul (hc 2))).add (continuous_const.mul (hc 1))).continuousOn
      (continuous_const.mul continuous_gaussWeight).continuousOn,
    rInt_add
      (f := fun z => (b ^ 2 * (z ^ 4 * gaussWeight z) + 2 * a * b * (z ^ 3 * gaussWeight z)) +
        (a ^ 2 - 2 * b ^ 2) * (z ^ 2 * gaussWeight z))
      (g := fun z => -(2 * a * b) * (z ^ 1 * gaussWeight z)) hM
      (((continuous_const.mul (hc 4)).add (continuous_const.mul (hc 3))).add
        (continuous_const.mul (hc 2))).continuousOn (continuous_const.mul (hc 1)).continuousOn,
    rInt_add
      (f := fun z => b ^ 2 * (z ^ 4 * gaussWeight z) + 2 * a * b * (z ^ 3 * gaussWeight z))
      (g := fun z => (a ^ 2 - 2 * b ^ 2) * (z ^ 2 * gaussWeight z)) hM
      ((continuous_const.mul (hc 4)).add (continuous_const.mul (hc 3))).continuousOn
      (continuous_const.mul (hc 2)).continuousOn,
    rInt_add
      (f := fun z => b ^ 2 * (z ^ 4 * gaussWeight z))
      (g := fun z => 2 * a * b * (z ^ 3 * gaussWeight z)) hM
      (continuous_const.mul (hc 4)).continuousOn
      (continuous_const.mul (hc 3)).continuousOn,
    rInt_const_mul (b ^ 2) (f := fun z => z ^ 4 * gaussWeight z) hM (hc 4).continuousOn,
    rInt_const_mul (2 * a * b) (f := fun z => z ^ 3 * gaussWeight z) hM (hc 3).continuousOn,
    rInt_const_mul (a ^ 2 - 2 * b ^ 2) (f := fun z => z ^ 2 * gaussWeight z) hM (hc 2).continuousOn,
    rInt_const_mul (-(2 * a * b)) (f := fun z => z ^ 1 * gaussWeight z) hM (hc 1).continuousOn,
    rInt_const_mul (b ^ 2) (f := gaussWeight) hM continuous_gaussWeight.continuousOn]

/-- Exact noncentral χ² variance `𝔼_θ[(T̂_B - μ_B)²] = 4 μ_B / n + 2 |B| / n²` via nonnegative
splitting. -/
lemma lintegral_quadStat_sub_sq {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n) (θ : ι → ℝ)
    (B : Finset ι) :
    lintegral (seqMeasure n θ) (fun y =>
      ENNReal.ofReal ((quadStat n B y - ∑ i ∈ B, (θ i) ^ 2) ^ 2)) =
      ENNReal.ofReal (4 * (∑ i ∈ B, (θ i) ^ 2) / n + 2 * (B.card : ℝ) / n ^ 2) := by
  classical
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsn_sq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
  let X : ι → ℝ → ℝ := fun i x => x ^ 2 - 1 / n - (θ i) ^ 2
  let P : ι → ℝ → ℝ := fun i x => max 0 (X i x)
  let Q : ι → ℝ → ℝ := fun i x => max 0 (-X i x)
  have hXm : ∀ i, Measurable (X i) := fun i =>
    measurable_sub_real (measurable_sub_real (measurable_sq_real measurable_id) measurable_const)
      measurable_const
  have hPm : ∀ i, Measurable (fun x => ENNReal.ofReal (P i x)) := fun i =>
    measurable_ofReal_comp
      ((continuous_measurable_real (continuous_const.max continuous_id)).comp (hXm i))
  have hQm : ∀ i, Measurable (fun x => ENNReal.ofReal (Q i x)) := fun i =>
    measurable_ofReal_comp
      ((continuous_measurable_real (continuous_const.max continuous_neg)).comp (hXm i))
  -- Single-coordinate mean equality `∫ P_i = ∫ Q_i < ⊤` and variance `∫ X_i² = 4 θ_i²/n + 2/n²`
  have hPQ : ∀ i, lintegral (seqMeasure n θ) (fun y => ENNReal.ofReal (P i (y i))) =
      lintegral (seqMeasure n θ) (fun y => ENNReal.ofReal (Q i (y i))) ∧
      lintegral (seqMeasure n θ) (fun y => ENNReal.ofReal (P i (y i))) ≠ ⊤ := by
    intro i
    rw [lintegral_seqMeasure_coord n θ i (hPm i), lintegral_seqMeasure_coord n θ i (hQm i)]
    have hrew : ∀ z : ℝ,
      X i (θ i + z / Real.sqrt n) = (2 * θ i / Real.sqrt n) * z + (1 / n) * (z ^ 2 - 1) := by
      intro z; dsimp only [X]; rw [add_sq, div_pow, hsn_sq]; ring
    simp_rw [P, Q, hrew]
    exact lintegral_stdGauss1D_poly_pos_eq_neg (2 * θ i / Real.sqrt n) (1 / n)
  have hXsq : ∀ i, lintegral (seqMeasure n θ) (fun y => ENNReal.ofReal ((X i (y i)) ^ 2)) =
      ENNReal.ofReal (4 * (θ i) ^ 2 / n + 2 / n ^ 2) := by
    intro i
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal ((X i x) ^ 2)) :=
      measurable_ofReal_comp (measurable_sq_real (hXm i))
    rw [lintegral_seqMeasure_coord n θ i hm]
    have hrew : ∀ z : ℝ,
      X i (θ i + z / Real.sqrt n) = (2 * θ i / Real.sqrt n) * z + (1 / n) * (z ^ 2 - 1) := by
      intro z; dsimp only [X]; rw [add_sq, div_pow, hsn_sq]; ring
    simp_rw [hrew]
    rw [lintegral_stdGauss1D_poly_sq]
    congr 1; rw [div_pow, mul_pow, hsn_sq]; ring
  -- Nonnegative algebraic identity on `B`:
  -- `(∑ (P_i - Q_i))² + ∑_{i ≠ j} (P_i Q_j + Q_i P_j) = ∑ X_i² + ∑_{i ≠ j} (P_i P_j + Q_i Q_j)`
  let offPairs := (B ×ˢ B).filter (fun p => p.1 ≠ p.2)
  have halg : ∀ y : ι → ℝ,
      ENNReal.ofReal ((quadStat n B y - ∑ i ∈ B, (θ i) ^ 2) ^ 2) +
        ∑ p ∈ offPairs, (ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2)) +
                         ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2))) =
      (∑ i ∈ B, ENNReal.ofReal ((X i (y i)) ^ 2)) +
        ∑ p ∈ offPairs, (ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2)) +
                         ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2))) := by
    intro y
    have hPQ_sub : ∀ i, P i (y i) - Q i (y i) = X i (y i) := fun i => by
      dsimp only [P, Q]; rcases le_total 0 (X i (y i)) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hdiff : quadStat n B y - ∑ i ∈ B, (θ i) ^ 2 = ∑ i ∈ B, X i (y i) := by
      unfold quadStat; rw [← Finset.sum_sub_distrib]
    have hL_sum : ∑ p ∈ offPairs, (ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2)) +
        ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2))) =
        ENNReal.ofReal (∑ p ∈ offPairs,
          (P p.1 (y p.1) * Q p.2 (y p.2) + Q p.1 (y p.1) * P p.2 (y p.2))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
        add_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        (mul_nonneg (le_max_left _ _) (le_max_left _ _)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← ENNReal.ofReal_mul (le_max_left _ _), ← ENNReal.ofReal_mul (le_max_left _ _),
        ← ENNReal.ofReal_add (mul_nonneg (le_max_left _ _) (le_max_left _ _))
          (mul_nonneg (le_max_left _ _) (le_max_left _ _))]
    have hR_sum1 : ∑ i ∈ B,
      ENNReal.ofReal ((X i (y i)) ^ 2) = ENNReal.ofReal (∑ i ∈ B, (X i (y i)) ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    have hR_sum2 : ∑ p ∈ offPairs,
      (ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2)) +
        ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2))) =
        ENNReal.ofReal (∑ p ∈ offPairs,
          (P p.1 (y p.1) * P p.2 (y p.2) + Q p.1 (y p.1) * Q p.2 (y p.2))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
        add_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        (mul_nonneg (le_max_left _ _) (le_max_left _ _)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← ENNReal.ofReal_mul (le_max_left _ _), ← ENNReal.ofReal_mul (le_max_left _ _),
        ← ENNReal.ofReal_add (mul_nonneg (le_max_left _ _) (le_max_left _ _))
          (mul_nonneg (le_max_left _ _) (le_max_left _ _))]
    rw [hL_sum, hR_sum1, hR_sum2,
      ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun p _ =>
        add_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        (mul_nonneg (le_max_left _ _) (le_max_left _ _))),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun p _ =>
        add_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        (mul_nonneg (le_max_left _ _) (le_max_left _ _)))]
    congr 1
    rw [hdiff, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : ∑ p ∈ B ×ˢ B, X p.1 (y p.1) * X p.2 (y p.2) =
        (∑ i ∈ B, (X i (y i)) ^ 2) + ∑ p ∈ offPairs, X p.1 (y p.1) * X p.2 (y p.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (B ×ˢ B) (fun p => p.1 = p.2)]
      congr 1
      · have hdiag : (B ×ˢ B).filter (fun p => p.1 = p.2) = B.image (fun i => (i, i)) := by
          ext ⟨a, b⟩;
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨i, hi, h1, h2⟩ =>
            ⟨⟨h1 ▸ hi, h2 ▸ hi⟩, h1.symm.trans h2⟩⟩
        rw [hdiag, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
        refine Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hsplit, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    linear_combination X p.2 (y p.2) * (hPQ_sub p.1).symm +
      (P p.1 (y p.1) - Q p.1 (y p.1)) * (hPQ_sub p.2).symm
  -- Integrate both sides of `halg`
  have hcross_eq : ∀ p ∈ offPairs,
      lintegral (seqMeasure n θ) (fun y =>
        ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2)) +
          ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2))) =
        lintegral (seqMeasure n θ) (fun y =>
          ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2)) +
          ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2))) ∧
      lintegral (seqMeasure n θ) (fun y =>
        ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2)) +
          ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2))) ≠ ⊤ := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hpair : ∀ (f₁ f₂ : ℝ → ℝ≥0∞), Measurable f₁ → Measurable f₂ →
        lintegral (seqMeasure n θ) (fun y => f₁ (y p.1) * f₂ (y p.2)) =
          lintegral (seqMeasure n θ) (fun y => f₁ (y p.1)) *
            lintegral (seqMeasure n θ) (fun y => f₂ (y p.2)) := by
      intro f₁ f₂ hf₁ hf₂
      let S : Finset ι := {p.1, p.2}
      let F : ι → ℝ → ℝ≥0∞ := fun i x => if i = p.1 then f₁ x else f₂ x
      have hFm : ∀ i ∈ S, Measurable (F i) := fun i _ => by dsimp only [F]; split_ifs <;> assumption
      have hfn : (fun y : ι → ℝ => f₁ (y p.1) * f₂ (y p.2)) = fun y => ∏ i ∈ S, F i (y i) := by
        ext y; simp [S, F, hne, hne.symm]
      rw [hfn, lintegral_seqMeasure_prod n θ S F hFm]
      simp [S, F, hne, hne.symm]
    have hm_mul : ∀ (g₁ g₂ : ℝ → ℝ), Measurable g₁ → Measurable g₂ → (∀ x, 0 ≤ g₁ x) →
      (∀ x, 0 ≤ g₂ x) →
        Measurable (fun y : ι → ℝ => ENNReal.ofReal (g₁ (y p.1)) * ENNReal.ofReal (g₂ (y p.2))) :=
          by
      intro g₁ g₂ hg₁ hg₂ h10 h20
      have : (fun y : ι → ℝ => ENNReal.ofReal (g₁ (y p.1)) * ENNReal.ofReal (g₂ (y p.2))) =
          fun y => ENNReal.ofReal (g₁ (y p.1) * g₂ (y p.2)) := by
        ext y; rw [ENNReal.ofReal_mul (h10 _)]
      rw [this]
      exact measurable_ofReal_comp
        (measurable_mul_real (hg₁.comp (measurable_pi_apply p.1))
        (hg₂.comp (measurable_pi_apply p.2)))
    have hPc : ∀ i, Measurable (P i) :=
      fun i => (continuous_measurable_real (continuous_const.max continuous_id)).comp (hXm i)
    have hQc : ∀ i, Measurable (Q i) :=
      fun i => (continuous_measurable_real (continuous_const.max continuous_neg)).comp (hXm i)
    rw [lintegral_add (seqMeasure n θ) (hm_mul _ _ (hPc p.1) (hQc p.2) (fun _ =>
      le_max_left _ _) (fun _ => le_max_left _ _))
        (hm_mul _ _ (hQc p.1) (hPc p.2) (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)),
      lintegral_add (seqMeasure n θ) (hm_mul _ _ (hPc p.1) (hPc p.2) (fun _ =>
        le_max_left _ _) (fun _ => le_max_left _ _))
        (hm_mul _ _ (hQc p.1) (hQc p.2) (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)),
      hpair _ _ (hPm p.1) (hQm p.2), hpair _ _ (hQm p.1) (hPm p.2),
      hpair _ _ (hPm p.1) (hPm p.2), hpair _ _ (hQm p.1) (hQm p.2),
      (hPQ p.1).1, (hPQ p.2).1]
    refine ⟨rfl,
      ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ((hPQ p.1).1 ▸ (hPQ p.1).2) ((hPQ p.2).1 ▸ (hPQ p.2).2),
      ENNReal.mul_ne_top ((hPQ p.1).1 ▸ (hPQ p.1).2) ((hPQ p.2).1 ▸ (hPQ p.2).2)⟩⟩
  have hmeas_sum_fn : ∀ (g : ι × ι → (ι → ℝ) → ℝ≥0∞), (∀ p ∈ offPairs, Measurable (g p)) →
      Measurable (fun y => ∑ p ∈ offPairs, g p y) := by
    intro g hg
    generalize hS : offPairs = S at hg ⊢; clear hS
    induction S using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert a s ha ih =>
      have hrew : (fun y => ∑ p ∈ insert a s, g p y) = fun y => g a y + ∑ p ∈ s, g p y := by
        ext y; exact Finset.sum_insert ha
      rw [hrew]
      exact measurable_ennreal_add (hg a (Finset.mem_insert_self _ _))
        (ih fun p hp => hg p (Finset.mem_insert_of_mem hp))
  have hPc : ∀ i, Measurable (P i) :=
    fun i => (continuous_measurable_real (continuous_const.max continuous_id)).comp (hXm i)
  have hQc : ∀ i, Measurable (Q i) :=
    fun i => (continuous_measurable_real (continuous_const.max continuous_neg)).comp (hXm i)
  have hm_pair : ∀ (f₁ f₂ : ι → ℝ → ℝ), (∀ i, Measurable (f₁ i)) → (∀ i, Measurable (f₂ i)) →
      (∀ i x, 0 ≤ f₁ i x) → (∀ i x, 0 ≤ f₂ i x) →
      ∀ p : ι × ι,
        Measurable (fun y : ι → ℝ =>
        ENNReal.ofReal (f₁ p.1 (y p.1)) * ENNReal.ofReal (f₂ p.2 (y p.2))) := by
    intro f₁ f₂ hf₁ hf₂ h10 h20 p
    have : (fun y : ι → ℝ => ENNReal.ofReal (f₁ p.1 (y p.1)) * ENNReal.ofReal (f₂ p.2 (y p.2))) =
        fun y => ENNReal.ofReal (f₁ p.1 (y p.1) * f₂ p.2 (y p.2)) := by
      ext y; rw [ENNReal.ofReal_mul (h10 _ _)]
    rw [this]
    exact measurable_ofReal_comp
      (measurable_mul_real ((hf₁ p.1).comp (measurable_pi_apply p.1))
      ((hf₂ p.2).comp (measurable_pi_apply p.2)))
  have hm_offL : ∀ p ∈ offPairs,
    Measurable (fun y : ι → ℝ => ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2)) +
      ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2))) := fun p _ =>
    measurable_ennreal_add (hm_pair P Q hPc hQc (fun _ _ => le_max_left _ _) (fun _ _ =>
      le_max_left _ _) p)
      (hm_pair Q P hQc hPc (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _) p)
  have hm_offR : ∀ p ∈ offPairs,
    Measurable (fun y : ι → ℝ => ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2)) +
      ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2))) := fun p _ =>
    measurable_ennreal_add (hm_pair P P hPc hPc (fun _ _ => le_max_left _ _) (fun _ _ =>
      le_max_left _ _) p)
      (hm_pair Q Q hQc hQc (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _) p)
  have hm_diag_i : ∀ i ∈ B, Measurable (fun y : ι → ℝ => ENNReal.ofReal ((X i (y i)) ^ 2)) :=
    fun i _ =>
    measurable_ofReal_comp (measurable_sq_real ((hXm i).comp (measurable_pi_apply i)))
  have hm_diag : Measurable (fun y : ι → ℝ => ∑ i ∈ B, ENNReal.ofReal ((X i (y i)) ^ 2)) := by
    have hm_i := hm_diag_i
    generalize hS : B = S at hm_i ⊢; clear hS
    induction S using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert a s ha ih =>
      have hrew : (fun y : ι → ℝ => ∑ i ∈ insert a s, ENNReal.ofReal ((X i (y i)) ^ 2)) =
          fun y : ι → ℝ =>
            ENNReal.ofReal ((X a (y a)) ^ 2) + ∑ i ∈ s, ENNReal.ofReal ((X i (y i)) ^ 2) := by
        ext y; exact Finset.sum_insert ha
      rw [hrew]
      exact measurable_ennreal_add (hm_i a (Finset.mem_insert_self _ _))
        (ih fun i hi => hm_i i (Finset.mem_insert_of_mem hi))
  have hm_lhs : Measurable (fun y => ENNReal.ofReal ((quadStat n B y - ∑ i ∈ B, (θ i) ^ 2) ^ 2)) :=
    measurable_ofReal_comp
      (measurable_sq_real (measurable_sub_real (measurable_quadStat n B) measurable_const))
  have hint := congr_arg (lintegral (seqMeasure n θ)) (funext halg)
  rw [lintegral_add (seqMeasure n θ) hm_lhs (hmeas_sum_fn _ hm_offL),
    lintegral_add (seqMeasure n θ) hm_diag (hmeas_sum_fn _ hm_offR),
    lintegral_finset_sum (seqMeasure n θ) offPairs _ hm_offL,
    lintegral_finset_sum (seqMeasure n θ) offPairs _ hm_offR,
    lintegral_finset_sum (seqMeasure n θ) B _ hm_diag_i] at hint
  have hoff_eq :
    (∑ p ∈ offPairs,
    lintegral (seqMeasure n θ) (fun y =>
    ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2)) +
        ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2)))) =
      ∑ p ∈ offPairs,
        lintegral (seqMeasure n θ) (fun y =>
        ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2)) +
        ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2))) :=
    Finset.sum_congr rfl fun p hp => (hcross_eq p hp).1
  have hoff_ne :
    (∑ p ∈ offPairs,
    lintegral (seqMeasure n θ) (fun y =>
    ENNReal.ofReal (P p.1 (y p.1)) * ENNReal.ofReal (P p.2 (y p.2)) +
        ENNReal.ofReal (Q p.1 (y p.1)) * ENNReal.ofReal (Q p.2 (y p.2)))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p hp => (hcross_eq p hp).1 ▸ (hcross_eq p hp).2
  rw [hoff_eq] at hint
  have hcancel := (ENNReal.add_left_inj hoff_ne).mp hint
  rw [hcancel]
  simp_rw [hXsq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  congr 1
  rw [Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Lemma L3 (Noncentral χ² Chebyshev Type II Bound):**
If `μ_B = ∑_{i ∈ B} θ_i² ≥ max(2 τ, 32/(β n), 4 √|B|/(√β n))`, then `ℙ_θ(T̂_B ≤ τ) ≤ β`. -/
theorem noncentral_chi2_typeII {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n) (θ : ι → ℝ)
    {B : Finset ι} (hB : B.Nonempty) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    (h1 : 2 * τ ≤ ∑ i ∈ B, (θ i) ^ 2)
    (h2 : 32 / (β * n) ≤ ∑ i ∈ B, (θ i) ^ 2)
    (h3 : 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) ≤ ∑ i ∈ B, (θ i) ^ 2) :
    seqMeasure n θ {y | quadStat n B y ≤ τ} ≤ ENNReal.ofReal β := by
  set μB := ∑ i ∈ B, (θ i) ^ 2
  have hμ_pos : 0 < μB := lt_of_lt_of_le (by positivity) h2
  have hdiff_pos : 0 < μB - τ := by linarith
  have hhalf : μB / 2 ≤ μB - τ := by linarith
  have hsub : {y : ι → ℝ | quadStat n B y ≤ τ} ⊆
      {y | ENNReal.ofReal ((μB - τ) ^ 2) ≤ ENNReal.ofReal ((quadStat n B y - μB) ^ 2)} := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    have : μB - τ ≤ μB - quadStat n B y := by linarith [show quadStat n B y ≤ τ from hy]
    nlinarith
  have hmarkov := lintegral_markov (seqMeasure n θ)
    (fun y => ENNReal.ofReal ((quadStat n B y - μB) ^ 2)) (ENNReal.ofReal ((μB - τ) ^ 2))
  rw [lintegral_quadStat_sub_sq hn θ B] at hmarkov
  have hle : ENNReal.ofReal ((μB - τ) ^ 2) * seqMeasure n θ {y | quadStat n B y ≤ τ} ≤
      ENNReal.ofReal (4 * μB / n + 2 * (B.card : ℝ) / n ^ 2) :=
    (mul_le_mul_of_nonneg_left ((seqMeasure n θ).mono hsub) (zero_le)).trans hmarkov
  have hvar_bound : 4 * μB / n + 2 * (B.card : ℝ) / n ^ 2 ≤ β * (μB - τ) ^ 2 := by
    have hsq_half : μB ^ 2 / 4 ≤ (μB - τ) ^ 2 := by nlinarith
    have ht1 : 4 * μB / n ≤ (β / 2) * (μB ^ 2 / 4) := by
      have : 32 ≤ μB * (β * n) := (div_le_iff₀ (mul_pos hβ hn)).mp h2
      rw [div_le_iff₀ hn]
      nlinarith
    have ht2 : 2 * (B.card : ℝ) / n ^ 2 ≤ (β / 2) * (μB ^ 2 / 4) := by
      have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      have h3' : 4 * Real.sqrt (B.card : ℝ) ≤ μB * (Real.sqrt β * n) :=
        (div_le_iff₀ (mul_pos hsβ hn)).mp h3
      have hsq : (4 * Real.sqrt (B.card : ℝ)) ^ 2 ≤ (μB * (Real.sqrt β * n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3' 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hβ.le] at hsq
      rw [div_le_iff₀ (sq_pos_of_pos hn)]
      nlinarith
    nlinarith
  have hle2 : ENNReal.ofReal ((μB - τ) ^ 2) * seqMeasure n θ {y | quadStat n B y ≤ τ} ≤
      ENNReal.ofReal ((μB - τ) ^ 2) * ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm ((μB - τ) ^ 2)]
    exact hle.trans (ENNReal.ofReal_le_ofReal hvar_bound)
  have hmul := mul_le_mul_of_nonneg_left hle2 (zero_le (a := ENNReal.ofReal ((μB - τ) ^ 2)⁻¹))
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
    inv_mul_cancel₀ (sq_pos_of_pos hdiff_pos).ne', ENNReal.ofReal_one, one_mul, one_mul] at hmul
  exact hmul

/-! ### Lemma L4 (Part 2): Disjoint-Block Rademacher Le Cam Inequality -/

/-- Rademacher vertex `θ^{(R, ρ, σ)}` supported on `R` with entries `± ρ / √|R|`. -/
noncomputable def radVec {ι : Type*} [DecidableEq ι] (R : Finset ι) (ρ : ℝ) (σ : R →
  Bool) (i : ι) : ℝ :=
  if hi : i ∈ R then (if σ ⟨i, hi⟩ then (1 : ℝ) else -1) * (ρ / Real.sqrt (R.card : ℝ)) else 0

lemma radVec_supp {ι : Type*} [DecidableEq ι] (R : Finset ι) (ρ : ℝ) (σ : R → Bool)
    {i : ι} (hi : i ∉ R) : radVec R ρ σ i = 0 := by
  unfold radVec; rw [dite_eq_right hi]

lemma radVec_sq {ι : Type*} [DecidableEq ι] (R : Finset ι) (ρ : ℝ) (σ : R → Bool)
    {i : ι} (hi : i ∈ R) : (radVec R ρ σ i) ^ 2 = ρ ^ 2 / (R.card : ℝ) := by
  unfold radVec; rw [dite_eq_left hi, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  cases σ ⟨i, hi⟩ <;> simp

lemma radVec_sum_sq {ι : Type*} [DecidableEq ι] {R : Finset ι} (hR : R.Nonempty) (ρ : ℝ) (σ : R →
  Bool) :
    ∑ i ∈ R, (radVec R ρ σ i) ^ 2 = ρ ^ 2 := by
  have hpos : (R.card : ℝ) ≠ 0 := by exact_mod_cast hR.card_pos.ne'
  rw [Finset.sum_congr rfl fun i hi => radVec_sq R ρ σ hi, Finset.sum_const, nsmul_eq_mul]
  field_simp [hpos]

/-- Block-averaged Rademacher likelihood ratio `L_{π_R}(y) = 2^{-|R|} ∑_σ L_{θ^{(R,ρ,σ)}}(y)`. -/
noncomputable def blockLR {ι : Type*} [DecidableEq ι] (n : ℝ) (R : Finset ι) (ρ : ℝ) (y : ι → ℝ) :
  ℝ :=
  ((2 : ℝ) ^ R.card)⁻¹ * ∑ σ : R → Bool, likelihoodRatio n R (radVec R ρ σ) y

lemma blockLR_nonneg {ι : Type*} [DecidableEq ι] (n : ℝ) (R : Finset ι) (ρ : ℝ) (y : ι → ℝ) :
    0 ≤ blockLR n R ρ y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => likelihoodRatio_nonneg _ _ _ _)

lemma measurable_blockLR {ι : Type*} [DecidableEq ι] (n : ℝ) (R : Finset ι) (ρ : ℝ) :
    Measurable (blockLR n R ρ) :=
  measurable_const_mul_real _ (measurable_finset_sum_real Finset.univ _ fun _ _ =>
    measurable_likelihoodRatio n R _)

lemma lintegral_blockLR_eq_one {ι : Type*} [Countable ι] [DecidableEq ι] {n : ℝ} (hn : 0 < n)
    (R : Finset ι) (ρ : ℝ) :
    lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (blockLR n R ρ y)) = 1 := by
  have hfn : (fun y => ENNReal.ofReal (blockLR n R ρ y)) =
      fun y => ENNReal.ofReal ((2 : ℝ) ^ R.card)⁻¹ *
        ∑ σ : R → Bool, ENNReal.ofReal (likelihoodRatio n R (radVec R ρ σ) y) := by
    ext y; unfold blockLR
    rw [ENNReal.ofReal_mul (by
      positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => likelihoodRatio_nonneg _ _ _ _)]
  have hms :
    Measurable (fun y => ∑ σ : R → Bool, ENNReal.ofReal (likelihoodRatio n R (radVec R ρ σ) y)) :=
    by
    have h1 : (fun y => ∑ σ : R → Bool, ENNReal.ofReal (likelihoodRatio n R (radVec R ρ σ) y)) =
        fun y => ENNReal.ofReal (∑ σ : R → Bool, likelihoodRatio n R (radVec R ρ σ) y) := by
      ext y; exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => likelihoodRatio_nonneg _ _ _ _).symm
    rw [h1]
    exact measurable_ofReal_comp (measurable_finset_sum_real Finset.univ _ fun σ _ =>
      measurable_likelihoodRatio n R _)
  rw [hfn, lintegral_const_mul (seqMeasure n 0) _ hms,
    lintegral_finset_sum (seqMeasure n 0) Finset.univ _ (fun σ _ =>
      measurable_ofReal_comp (measurable_likelihoodRatio n R _))]
  simp_rw [lintegral_likelihood_eq_one hn R]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma lintegral_blockLR_mul_disjoint {ι : Type*} [Countable ι] [DecidableEq ι] {n : ℝ} (hn : 0 < n)
    {R₁ R₂ : Finset ι} (hd : Disjoint R₁ R₂) (ρ₁ ρ₂ : ℝ) :
    lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (blockLR n R₁ ρ₁ y * blockLR n R₂ ρ₂ y)) =
      1 := by
  have hfn : (fun y => ENNReal.ofReal (blockLR n R₁ ρ₁ y * blockLR n R₂ ρ₂ y)) =
      fun y => ENNReal.ofReal (((2 : ℝ) ^ R₁.card)⁻¹ * ((2 : ℝ) ^ R₂.card)⁻¹) *
        ∑ p ∈ (Finset.univ : Finset (R₁ → Bool)) ×ˢ (Finset.univ : Finset (R₂ → Bool)),
          ENNReal.ofReal (likelihoodRatio n R₁ (radVec R₁ ρ₁ p.1) y *
            likelihoodRatio n R₂ (radVec R₂ ρ₂ p.2) y) := by
    ext y; unfold blockLR
    have hmul :
      (((2 : ℝ) ^ R₁.card)⁻¹ * ∑ σ₁ : R₁ → Bool, likelihoodRatio n R₁ (radVec R₁ ρ₁ σ₁) y) *
        (((2 : ℝ) ^ R₂.card)⁻¹ * ∑ σ₂ : R₂ → Bool, likelihoodRatio n R₂ (radVec R₂ ρ₂ σ₂) y) =
        (((2 : ℝ) ^ R₁.card)⁻¹ * ((2 : ℝ) ^ R₂.card)⁻¹) *
          ∑ p ∈ (Finset.univ : Finset (R₁ → Bool)) ×ˢ (Finset.univ : Finset (R₂ → Bool)),
            likelihoodRatio n R₁ (radVec R₁ ρ₁ p.1) y *
              likelihoodRatio n R₂ (radVec R₂ ρ₂ p.2) y := by
      rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]; ring
    rw [hmul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        mul_nonneg (likelihoodRatio_nonneg _ _ _ _) (likelihoodRatio_nonneg _ _ _ _))]
  have hms_p : ∀ p : (R₁ → Bool) × (R₂ → Bool),
      Measurable (fun y =>
        ENNReal.ofReal (likelihoodRatio n R₁ (radVec R₁ ρ₁ p.1) y *
        likelihoodRatio n R₂ (radVec R₂ ρ₂ p.2) y)) :=
    fun p => measurable_ofReal_comp
      (measurable_mul_real (measurable_likelihoodRatio n R₁ _) (measurable_likelihoodRatio n R₂ _))
  have hms :
    Measurable (fun y =>
    ∑ p ∈ (Finset.univ : Finset (R₁ → Bool)) ×ˢ (Finset.univ : Finset (R₂ → Bool)),
      ENNReal.ofReal (likelihoodRatio n R₁ (radVec R₁ ρ₁ p.1) y *
        likelihoodRatio n R₂ (radVec R₂ ρ₂ p.2) y)) := by
    have : (fun y => ∑ p ∈ (Finset.univ : Finset (R₁ → Bool)) ×ˢ (Finset.univ : Finset (R₂ → Bool)),
        ENNReal.ofReal (likelihoodRatio n R₁ (radVec R₁ ρ₁ p.1) y *
          likelihoodRatio n R₂ (radVec R₂ ρ₂ p.2) y)) =
        fun y => ENNReal.ofReal (∑ p ∈ (Finset.univ : Finset (R₁ → Bool)) ×ˢ (Finset.univ :
          Finset (R₂ → Bool)),
          likelihoodRatio n R₁ (radVec R₁ ρ₁ p.1) y * likelihoodRatio n R₂ (radVec R₂ ρ₂ p.2) y) :=
            by
      ext y; exact (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg (likelihoodRatio_nonneg _ _ _ _) (likelihoodRatio_nonneg _ _ _ _)).symm
    rw [this]
    exact measurable_ofReal_comp (measurable_finset_sum_real _ _ fun p _ =>
      measurable_mul_real (measurable_likelihoodRatio n R₁ _) (measurable_likelihoodRatio n R₂ _))
  rw [hfn, lintegral_const_mul (seqMeasure n 0) _ hms,
    lintegral_finset_sum (seqMeasure n 0) _ _ (fun p _ => hms_p p)]
  have hterm : ∀ p ∈ (Finset.univ : Finset (R₁ → Bool)) ×ˢ (Finset.univ : Finset (R₂ → Bool)),
      lintegral (seqMeasure n 0) (fun y =>
        ENNReal.ofReal (likelihoodRatio n R₁ (radVec R₁ ρ₁ p.1) y *
        likelihoodRatio n R₂ (radVec R₂ ρ₂ p.2) y)) = 1 := by
    intro ⟨σ₁, σ₂⟩ _
    have hl1 : ∀ y,
      likelihoodRatio n R₁ (radVec R₁ ρ₁ σ₁) y = likelihoodRatio n (R₁ ∪ R₂) (radVec R₁ ρ₁ σ₁) y :=
      by
      intro y; unfold likelihoodRatio
      rw [Finset.prod_union hd]
      have h1 : ∏ i ∈ R₂, rexp (n * radVec R₁ ρ₁ σ₁ i * y i - n * radVec R₁ ρ₁ σ₁ i ^ 2 / 2) = 1 :=
        Finset.prod_eq_one fun i hi => by
          rw [radVec_supp R₁ ρ₁ σ₁ (Finset.disjoint_right.mp hd hi)]; simp [rexp_zero]
      rw [h1, mul_one]
    have hl2 : ∀ y,
      likelihoodRatio n R₂ (radVec R₂ ρ₂ σ₂) y = likelihoodRatio n (R₁ ∪ R₂) (radVec R₂ ρ₂ σ₂) y :=
      by
      intro y; unfold likelihoodRatio
      rw [Finset.prod_union hd]
      have h1 : ∏ i ∈ R₁, rexp (n * radVec R₂ ρ₂ σ₂ i * y i - n * radVec R₂ ρ₂ σ₂ i ^ 2 / 2) = 1 :=
        Finset.prod_eq_one fun i hi => by
          rw [radVec_supp R₂ ρ₂ σ₂ (Finset.disjoint_left.mp hd hi)]; simp [rexp_zero]
      rw [h1, one_mul]
    simp_rw [hl1, hl2]
    rw [lintegral_likelihood_mul hn (R₁ ∪ R₂)]
    have hdot : ∑ i ∈ R₁ ∪ R₂, radVec R₁ ρ₁ σ₁ i * radVec R₂ ρ₂ σ₂ i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ R₁
      · rw [radVec_supp R₂ ρ₂ σ₂ (Finset.disjoint_left.mp hd hi), mul_zero]
      · rw [radVec_supp R₁ ρ₁ σ₁ hi, zero_mul]
    rw [hdot, mul_zero, rexp_zero, ENNReal.ofReal_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, Finset.card_univ,
    Finset.card_univ,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
      nsmul_eq_mul, mul_one,
    ← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  have h1 : (((2 : ℝ) ^ R₁.card)⁻¹ * ((2 : ℝ) ^ R₂.card)⁻¹) *
    ((2 : ℝ) ^ R₁.card * (2 : ℝ) ^ R₂.card) = 1 := by
    field_simp
  rw [h1, ENNReal.ofReal_one]

/-- Exact Rademacher second moment `𝔼_0[L_{π_R}²] = cosh(n ρ² / |R|)^{|R|}`. -/
lemma lintegral_blockLR_sq {ι : Type*} [Countable ι] [DecidableEq ι] {n : ℝ} (hn : 0 < n)
    {R : Finset ι} (hR : R.Nonempty) (ρ : ℝ) :
    lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal ((blockLR n R ρ y) ^ 2)) =
      ENNReal.ofReal ((rcosh (n * ρ ^ 2 / (R.card : ℝ))) ^ R.card) := by
  have hK : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR.card_pos
  have hfn : (fun y => ENNReal.ofReal ((blockLR n R ρ y) ^ 2)) =
      fun y => ENNReal.ofReal ((((2 : ℝ) ^ R.card)⁻¹) ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (R → Bool)) ×ˢ (Finset.univ : Finset (R → Bool)),
          ENNReal.ofReal (likelihoodRatio n R (radVec R ρ p.1) y *
            likelihoodRatio n R (radVec R ρ p.2) y) := by
    ext y; unfold blockLR
    rw [mul_pow, sq (∑ _ : R → Bool, _), Finset.sum_mul_sum, ← Finset.sum_product',
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        mul_nonneg (likelihoodRatio_nonneg _ _ _ _) (likelihoodRatio_nonneg _ _ _ _))]
  have hms :
    Measurable (fun y =>
    ∑ p ∈ (Finset.univ : Finset (R → Bool)) ×ˢ (Finset.univ : Finset (R → Bool)),
      ENNReal.ofReal (likelihoodRatio n R (radVec R ρ p.1) y *
        likelihoodRatio n R (radVec R ρ p.2) y)) := by
    have : (fun y => ∑ p ∈ (Finset.univ : Finset (R → Bool)) ×ˢ (Finset.univ : Finset (R → Bool)),
        ENNReal.ofReal (likelihoodRatio n R (radVec R ρ p.1) y *
          likelihoodRatio n R (radVec R ρ p.2) y)) =
        fun y => ENNReal.ofReal (∑ p ∈ (Finset.univ : Finset (R → Bool)) ×ˢ (Finset.univ :
          Finset (R → Bool)),
          likelihoodRatio n R (radVec R ρ p.1) y * likelihoodRatio n R (radVec R ρ p.2) y) := by
      ext y; exact (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg (likelihoodRatio_nonneg _ _ _ _) (likelihoodRatio_nonneg _ _ _ _)).symm
    rw [this]
    exact measurable_ofReal_comp (measurable_finset_sum_real _ _ fun p _ =>
      measurable_mul_real (measurable_likelihoodRatio n R _) (measurable_likelihoodRatio n R _))
  rw [hfn, lintegral_const_mul (seqMeasure n 0) _ hms,
    lintegral_finset_sum (seqMeasure n 0) _ _ (fun p _ =>
      measurable_ofReal_comp
        (measurable_mul_real (measurable_likelihoodRatio n R _)
        (measurable_likelihoodRatio n R _)))]
  simp_rw [lintegral_likelihood_mul hn R]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => rexp_nonneg _), ← ENNReal.ofReal_mul (by
    positivity)]
  congr 1
  -- Evaluate `4^{-|R|} ∑_{σ, σ'} exp(n ∑_{i ∈ R} radVec σ i * radVec σ' i) = cosh(n ρ² /
  -- |R|)^{|R|}`
  set u := n * ρ ^ 2 / (R.card : ℝ)
  have hdot : ∀ σ₁ σ₂ : R → Bool,
      rexp (n * ∑ i ∈ R, radVec R ρ σ₁ i * radVec R ρ σ₂ i) =
        ∏ i : R, rexp (if σ₁ i = σ₂ i then u else -u) := by
    intro σ₁ σ₂
    have hsum_exp : ∀ (S : Finset R) (f : R → ℝ), rexp (∑ i ∈ S, f i) = ∏ i ∈ S, rexp (f i) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [rexp_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rexp_add, ih]
    rw [← hsum_exp Finset.univ, ← Finset.sum_attach R]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold radVec
    rw [dite_eq_left i.property, dite_eq_left i.property]
    have hsq : (ρ / Real.sqrt (R.card : ℝ)) * (ρ / Real.sqrt (R.card : ℝ)) =
      ρ ^ 2 / (R.card : ℝ) := by
      rw [← sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp [u] <;> linear_combination n * hsq
  rw [Finset.sum_product]
  have hinner : ∀ σ₁ : R → Bool,
      (∑ σ₂ : R → Bool, rexp (n * ∑ i ∈ R, radVec R ρ σ₁ i * radVec R ρ σ₂ i)) =
        (2 * rcosh u) ^ R.card := by
    intro σ₁
    simp_rw [hdot σ₁]
    have hps := Fintype.prod_sum (fun (i : R) (b : Bool) => rexp (if σ₁ i = b then u else -u))
    rw [← hps]
    have hfac : ∀ i : R, (∑ b : Bool, rexp (if σ₁ i = b then u else -u)) = 2 * rcosh u := by
      intro i; unfold rcosh
      cases σ₁ i <;> simp <;> ring
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    nsmul_eq_mul, mul_pow]
  push_cast
  field_simp


end StatisticalEngines
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
