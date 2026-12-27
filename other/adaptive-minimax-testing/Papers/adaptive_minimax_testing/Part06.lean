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

public import Papers.adaptive_minimax_testing.Part05

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 6)

Part 6 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section GaussianSequenceModel

/-- Product `lintegral` for two functions depending on disjoint coordinate subsets of `ℕ → Bool`. -/
theorem lintegral_mul_indep {I J : Set ℕ} (hd : Disjoint I J)
    {f₁ f₂ : (ℕ → Bool) → ℝ≥0∞}
    (h₁ : @Measurable (ℕ → Bool) ℝ≥0∞ (coordSigma I) _ f₁)
    (h₂ : @Measurable (ℕ → Bool) ℝ≥0∞ (coordSigma J) _ f₂) :
    lintegral coinProb (fun b => f₁ b * f₂ b) = lintegral coinProb f₁ * lintegral coinProb f₂ := by
  have h₁_pi : Measurable f₁ := h₁.mono (coordSigma_le_pi I) le_rfl
  have h₂_pi : Measurable f₂ := h₂.mono (coordSigma_le_pi J) le_rfl
  have hstep_meas_I : ∀ k m, m ≤ k * 2 ^ k →
    @MeasurableSet _ (coordSigma I) {b | stepLevel f₁ k b = m} :=
    fun k m hm => @stepLevel_measurableSet_eq (ℕ → Bool) (coordSigma I) f₁ h₁ k m hm
  have hstep_meas_J : ∀ k m, m ≤ k * 2 ^ k →
    @MeasurableSet _ (coordSigma J) {b | stepLevel f₂ k b = m} :=
    fun k m hm => @stepLevel_measurableSet_eq (ℕ → Bool) (coordSigma J) f₂ h₂ k m hm
  -- Exact factorization on `stepApprox f₁ k * stepApprox f₂ k`
  have hstep : ∀ k : ℕ,
      lintegral coinProb (fun b => stepApprox f₁ k b * stepApprox f₂ k b) =
        lintegral coinProb (stepApprox f₁ k) * lintegral coinProb (stepApprox f₂ k) := by
    intro k
    let M := k * 2 ^ k
    let R := Finset.range (M + 1)
    have hdecomp : (fun b => stepApprox f₁ k b * stepApprox f₂ k b) =
        fun b => ∑ p ∈ R ×ˢ R,
          if b ∈ ({b | stepLevel f₁ k b = p.1} ∩ {b | stepLevel f₂ k b = p.2})
          then ((p.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((p.2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0 := by
      ext b
      rw [Finset.sum_eq_single (stepLevel f₁ k b, stepLevel f₂ k b)]
      · simp [stepApprox]
      · rintro ⟨a₁, a₂⟩ _ hne
        have : ¬ (stepLevel f₁ k b = a₁ ∧ stepLevel f₂ k b = a₂) := by
          rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
        simp [this]
      · intro hnot; exfalso; apply hnot
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (stepLevel_le f₁ k b)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (stepLevel_le f₂ k b))⟩
    have hmeas_p : ∀ p ∈ R ×ˢ R,
        Measurable (fun b => if b ∈ ({b | stepLevel f₁ k b = p.1} ∩ {b | stepLevel f₂ k b = p.2})
          then ((p.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((p.2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0) := by
      intro ⟨a₁, a₂⟩ hp
      have hp' := Finset.mem_product.mp hp
      have hm1 :=
        stepLevel_measurableSet_eq h₁_pi k a₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))
      have hm2 :=
        stepLevel_measurableSet_eq h₂_pi k a₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2))
      rw [measurable_iff_Ioi_ennreal]; intro c
      by_cases hc : c < ((a₁ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((a₂ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)
      · have : {b | c < if b ∈ ({b | stepLevel f₁ k b = a₁} ∩ {b | stepLevel f₂ k b = a₂})
            then ((a₁ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((a₂ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0} =
            {b | stepLevel f₁ k b = a₁} ∩ {b | stepLevel f₂ k b = a₂} := by
          ext b; simp only [Set.mem_ofPred_eq]
          by_cases h : b ∈ ({b | stepLevel f₁ k b = a₁} ∩ {b | stepLevel f₂ k b = a₂})
          · rw [ite_eq_left h]; exact iff_of_true hc h
          · rw [ite_eq_right h]; exact iff_of_false (not_lt.mpr (zero_le)) h
        rw [this]; exact hm1.inter hm2
      · have : {b | c < if b ∈ ({b | stepLevel f₁ k b = a₁} ∩ {b | stepLevel f₂ k b = a₂})
            then ((a₁ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((a₂ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0} = ∅ := by
          ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          by_cases h : b ∈ ({b | stepLevel f₁ k b = a₁} ∩ {b | stepLevel f₂ k b = a₂})
          · rw [ite_eq_left h]; exact hc
          · rw [ite_eq_right h]; exact not_lt.mpr (zero_le)
        rw [this]; exact MeasurableSet.empty
    rw [hdecomp, lintegral_finset_sum coinProb _ _ hmeas_p]
    simp_rw [lintegral_indicator]
    have hind : ∑ p ∈ R ×ˢ R,
        (((p.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((p.2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)) *
          coinProb ({b | stepLevel f₁ k b = p.1} ∩ {b | stepLevel f₂ k b = p.2}) =
        (∑ a₁ ∈ R, ((a₁ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * coinProb {b | stepLevel f₁ k b = a₁}) *
        (∑ a₂ ∈ R, ((a₂ : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * coinProb {b | stepLevel f₂ k b = a₂}) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ => ?_
      rw [coinProb_inter_indep hd (hstep_meas_I k a₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)))
        (hstep_meas_J k a₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)))]
      ring
    rw [hind]
    change _ = lintegral coinProb (fun b => (stepLevel f₁ k b : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) *
      lintegral coinProb (fun b => (stepLevel f₂ k b : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)
    rw [lintegral_dyadic_step coinProb k M (stepLevel f₁ k) (stepLevel_le f₁ k)
        (fun m hm => stepLevel_measurableSet_eq h₁_pi k m hm),
      lintegral_dyadic_step coinProb k M (stepLevel f₂ k) (stepLevel_le f₂ k)
        (fun m hm => stepLevel_measurableSet_eq h₂_pi k m hm)]
  -- Pass `k → ∞` by Monotone Convergence Theorem
  have hmeas_prod : ∀ k, Measurable (fun b => stepApprox f₁ k b * stepApprox f₂ k b) := by
    intro k
    let M := k * 2 ^ k
    let R := Finset.range (M + 1)
    rw [measurable_iff_Ioi_ennreal]; intro c
    have heq : {b | c < stepApprox f₁ k b * stepApprox f₂ k b} =
        ⋃ p ∈ (R ×ˢ R).filter (fun p : ℕ × ℕ =>
          c < ((p.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((p.2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)),
          ({b | stepLevel f₁ k b = p.1} ∩ {b | stepLevel f₂ k b = p.2}) := by
      ext b
      simp only [stepApprox, R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Set.mem_inter_iff]
      exact ⟨fun h => ⟨(stepLevel f₁ k b, stepLevel f₂ k b),
          ⟨⟨Nat.lt_succ_of_le (stepLevel_le f₁ k b), Nat.lt_succ_of_le (stepLevel_le f₂ k b)⟩, h⟩,
            rfl, rfl⟩,
        fun ⟨⟨a₁, a₂⟩, ⟨_, h⟩, h1, h2⟩ => by rwa [h1, h2]⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun ⟨a₁, a₂⟩ hp => ?_
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact (stepLevel_measurableSet_eq h₁_pi k a₁
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))).inter
      (stepLevel_measurableSet_eq h₂_pi k a₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2)))
  have hsup_prod : (fun b => f₁ b * f₂ b) = fun b =>
    ⨆ k : ℕ, stepApprox f₁ k b * stepApprox f₂ k b := by
    ext b
    rw [← iSup_stepApprox f₁ b, ← iSup_stepApprox f₂ b]
    refine le_antisymm ?_ (iSup_le fun k => mul_le_mul'
      (le_iSup (fun n => stepApprox f₁ n b) k) (le_iSup (fun n => stepApprox f₂ n b) k))
    rw [ENNReal.iSup_mul, iSup_le_iff]; intro k₁
    rw [ENNReal.mul_iSup, iSup_le_iff]; intro k₂
    exact le_iSup_of_le (max k₁ k₂)
      (mul_le_mul' (stepApprox_mono f₁ (le_max_left _ _) b)
        (stepApprox_mono f₂ (le_max_right _ _) b))
  have hmono_prod : Monotone (fun k b => stepApprox f₁ k b * stepApprox f₂ k b) :=
    fun a b hab ω => mul_le_mul' (stepApprox_mono f₁ hab ω) (stepApprox_mono f₂ hab ω)
  rw [hsup_prod, lintegral_iSup coinProb hmeas_prod hmono_prod]
  simp_rw [hstep]
  have hf1_sup : lintegral coinProb f₁ = ⨆ k, lintegral coinProb (stepApprox f₁ k) := by
    conv_lhs =>
      rw [show f₁ = fun b => ⨆ k, stepApprox f₁ k b from funext fun b =>
      (iSup_stepApprox f₁ b).symm]
    exact lintegral_iSup coinProb (stepApprox_measurable h₁_pi) (stepApprox_mono f₁)
  have hf2_sup : lintegral coinProb f₂ = ⨆ k, lintegral coinProb (stepApprox f₂ k) := by
    conv_lhs =>
      rw [show f₂ = fun b => ⨆ k, stepApprox f₂ k b from funext fun b =>
      (iSup_stepApprox f₂ b).symm]
    exact lintegral_iSup coinProb (stepApprox_measurable h₂_pi) (stepApprox_mono f₂)
  rw [hf1_sup, hf2_sup]
  refine le_antisymm ?_ ?_
  · exact iSup_le fun k => mul_le_mul'
      (le_iSup (fun n => lintegral coinProb (stepApprox f₁ n)) k)
      (le_iSup (fun n => lintegral coinProb (stepApprox f₂ n)) k)
  · rw [ENNReal.iSup_mul, iSup_le_iff]; intro k₁
    rw [ENNReal.mul_iSup, iSup_le_iff]; intro k₂
    exact le_iSup_of_le (max k₁ k₂)
      (mul_le_mul' (lintegral_mono coinProb (stepApprox_mono f₁ (le_max_left _ _)))
                   (lintegral_mono coinProb (stepApprox_mono f₂ (le_max_right _ _))))

lemma coinProb_pullBits {e : ℕ → ℕ} (he : Function.Injective e) :
    ∀ E : Set (ℕ → Bool), MeasurableSet E →
      coinProb ((fun b k => b (e k)) ⁻¹' E) = coinProb E := by
  have hm : Measurable (fun b : ℕ → Bool => fun k : ℕ => b (e k)) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (e k)
  have heq_pi : ∀ C ∈ genCylSystem Set.univ, coinProb.map (fun b k => b (e k)) hm C = coinProb C :=
    by
    rintro _ ⟨F, _, S, rfl⟩
    classical
    let F' := F.image e
    let eqv : F ≃ F' :=
      { toFun := fun k => ⟨e k.val, Finset.mem_image_of_mem e k.property⟩
        invFun := fun k => ⟨Classical.choose (Finset.mem_image.mp k.property),
          (Classical.choose_spec (Finset.mem_image.mp k.property)).1⟩
        left_inv :=
          fun k => Subtype.ext
          (he (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem e k.property))).2)
        right_inv :=
          fun k => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp k.property)).2 }
    let S' : Finset (F' → Bool) := S.image (fun v k => v (eqv.symm k))
    have hpre : (fun b : ℕ → Bool => fun k : ℕ => b (e k)) ⁻¹' genCyl F S = genCyl F' S' := by
      ext b
      simp only [Set.mem_preimage, genCyl, Set.mem_ofPred_eq, S', Finset.mem_image]
      constructor
      · intro h
        refine ⟨fun k => b (e k.val), h, ?_⟩
        ext k
        have hspec := (Classical.choose_spec (Finset.mem_image.mp k.property)).2
        simpa [eqv] using congr_arg b hspec
      · rintro ⟨v, hv, hEq⟩
        have : (fun k : F => b (e k.val)) = v := by
          ext k
          have h1 := congr_fun hEq (eqv k)
          rw [eqv.symm_apply_apply] at h1
          exact h1.symm
        rwa [this]
    change coinProb ((fun b : ℕ → Bool => fun k : ℕ => b (e k)) ⁻¹' genCyl F S) =
      coinProb (genCyl F S)
    rw [hpre, coinProb_genCyl, coinProb_genCyl, Finset.card_image_of_injective F he,
      Finset.card_image_of_injective S (fun v₁ v₂ h => by ext k; simpa using congr_fun h (eqv k))]
  have hpi_eq : (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) = coordSigma Set.univ := by
    refine le_antisymm ?_ (coordSigma_le_pi Set.univ)
    rw [coordSigma, MeasurableSpace.pi, iSup_le_iff]
    rintro k _ ⟨t, _, rfl⟩
    let U : Set ℕ := Set.univ
    exact show ∃ s, @MeasurableSet (U → Bool) MeasurableSpace.pi s ∧
      (fun b (j : U) => b j.val) ⁻¹' s = (fun b : ℕ → Bool => b k) ⁻¹' t from
      ⟨(fun w : U → Bool => w ⟨k, Set.mem_univ k⟩) ⁻¹' t,
        measurable_pi_apply (⟨k, Set.mem_univ k⟩ : U) (show MeasurableSet t from trivial), rfl⟩
  intro E hE
  rw [hpi_eq] at hE
  exact ProbMeasure.ext_of_piSystem (coinProb.map (fun b k => b (e k)) hm) coinProb
    (isPiSystem_genCylSystem Set.univ)
      (hpi_eq.trans (coordSigma_eq_generateFrom_genCylSystem Set.univ))
    heq_pi E (hpi_eq ▸ hE)

lemma lintegral_pullBits {e : ℕ → ℕ} (he : Function.Injective e)
    {f : (ℕ → Bool) → ℝ≥0∞} (hf : Measurable f) :
    lintegral coinProb (fun b => f (fun k => b (e k))) = lintegral coinProb f := by
  unfold lintegral dyadicApprox
  refine iSup_congr fun k => ?_
  congr 1
  refine tsum_congr fun j => ?_
  exact coinProb_pullBits he _ (measurable_iff_Ioi_ennreal.mp hf _)

/-! ### 3.3 1D Gaussian `lintegral` = `gaussInt` Bridge -/

lemma rInt_sum_partition {g : ℝ →
  ℝ} {a c : ℝ} (hac : a ≤ c) (hg : ContinuousOn g (Icc a c)) (k : ℕ) :
    let x : ℕ → ℝ := fun j => a + (j : ℝ) * (c - a) / (2 : ℝ) ^ k
    (∑ j ∈ Finset.range (2 ^ k), rInt g (x j) (x (j + 1))) = rInt g a c := by
  intro x
  have hstep : ∀ m : ℕ, m ≤ 2 ^ k →
      (∑ j ∈ Finset.range m, rInt g (x j) (x (j + 1))) = rInt g a (x m) := by
    intro m hm
    induction m with
    | zero => simp [x, rInt_self]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 : a ≤ x m := by
        dsimp only [x]
        have : 0 ≤ (m : ℝ) * (c - a) / (2 : ℝ) ^ k :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hac)) (by positivity)
        linarith
      have h2 : x m ≤ x (m + 1) := by
        dsimp only [x]
        have : (m : ℝ) * (c - a) / (2 : ℝ) ^ k ≤ ((m + 1 : ℕ) : ℝ) * (c - a) / (2 : ℝ) ^ k := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (sub_nonneg.mpr hac)
        linarith
      have h3 : x (m + 1) ≤ c := by
        dsimp only [x]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hm
        have : ((m + 1 : ℕ) : ℝ) * (c - a) / (2 : ℝ) ^ k ≤ c - a := by
          rw [div_le_iff₀ (by positivity), mul_comm (c - a)]
          exact mul_le_mul_of_nonneg_right hm1 (sub_nonneg.mpr hac)
        linarith
      exact rInt_add_adjacent h1 h2 (hg.mono (Set.Icc_subset_Icc le_rfl h3))
  have hxend : x (2 ^ k) = c := by
    dsimp only [x]; push_cast
    rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]; ring
  rw [hstep (2 ^ k) le_rfl, hxend]

lemma lintegral_stdGauss1D_Ioc_mul {h : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hh : ContinuousOn h (Icc a c)) (h0 : ∀ z ∈ Icc a c, 0 ≤ h z) :
    lintegral coinProb (fun b =>
      if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0) =
      ENNReal.ofReal (gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) a c) := by
  classical
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp [rInt_self, lintegral_zero]
  · -- First show both sides are finite (`≤ M * 1`)
    obtain ⟨zmax, hzmax_mem, hzmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hac) hh
    let M := h zmax
    have hM0 : 0 ≤ M := h0 zmax hzmax_mem
    have hfin_L :
      lintegral coinProb (fun b =>
      if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0) ≠ ⊤ := by
      have hle :
        lintegral coinProb (fun b =>
        if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0) ≤
          ENNReal.ofReal M := by
        calc _ ≤ lintegral coinProb (fun _ => ENNReal.ofReal M) :=
          lintegral_mono coinProb fun b => by
                split_ifs with hb
                · exact ENNReal.ofReal_le_ofReal (hzmax (Set.Ioc_subset_Icc_self hb))
                · exact zero_le
          _ = ENNReal.ofReal M := lintegral_const coinProb _
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hr_nn : 0 ≤ gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) a c :=
      mul_nonneg (inv_nonneg.mpr gaussNorm_pos.le)
        (rInt_nonneg hac (hh.mul continuous_gaussWeight.continuousOn) fun z hz =>
          mul_nonneg (h0 z hz) (gaussWeight_nonneg z))
    rw [← ENNReal.ofReal_toReal hfin_L]
    congr 1
    -- Show `|L.toReal - R| ≤ 2 * ε` for all `ε > 0`
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [Real.dist_eq]
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hh
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
    have htend : Tendsto (fun k : ℕ => (c - a) * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by
          norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa using h1.const_mul (c - a)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
    have hstep_lt : (c - a) / (2 : ℝ) ^ k < δ := by
      have := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (sub_pos.mpr hlt) (by positivity)),
        ← div_eq_mul_inv] at this
      exact this
    let x : ℕ → ℝ := fun j => a + (j : ℝ) * (c - a) / (2 : ℝ) ^ k
    have hx_mono : ∀ j, j < 2 ^ k → x j < x (j + 1) := by
      intro j _
      dsimp only [x]
      have hpos : 0 < (c - a) / (2 : ℝ) ^ k := div_pos (sub_pos.mpr hlt) (by positivity)
      have hdiff : ((j + 1 : ℕ) : ℝ) * (c - a) / (2 : ℝ) ^ k - (j : ℝ) * (c - a) / (2 : ℝ) ^ k =
        (c - a) / (2 : ℝ) ^ k := by
        push_cast; ring
      linarith
    have hx_mem : ∀ j, j ≤ 2 ^ k → x j ∈ Icc a c := by
      intro j hj
      dsimp only [x]
      refine ⟨?_, ?_⟩
      · have : 0 ≤ (j : ℝ) * (c - a) / (2 : ℝ) ^ k :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hac)) (by positivity)
        linarith
      · have hj' : (j : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hj
        have : (j : ℝ) * (c - a) / (2 : ℝ) ^ k ≤ c - a := by
          rw [div_le_iff₀ (by positivity), mul_comm (c - a)]
          exact mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hac)
        linarith
    have hx_end : x (2 ^ k) = c := by
      dsimp only [x]; push_cast
      rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]; ring
    -- Partition `(a, c]` into disjoint subintervals `(x j, x (j + 1)]`
    have hpart_fn :
      (fun b => if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0) =
        fun b => ∑ j ∈ Finset.range (2 ^ k),
          if stdGauss1D b ∈ Ioc (x j) (x (j + 1)) then ENNReal.ofReal (h (stdGauss1D b)) else 0 :=
            by
      ext b
      by_cases hb : stdGauss1D b ∈ Ioc a c
      · rw [ite_eq_left hb]
        -- Pick unique `j` with `x j < stdGauss1D b ≤ x (j + 1)`
        have huniq : ∃ j ∈ Finset.range (2 ^ k), stdGauss1D b ∈ Ioc (x j) (x (j + 1)) := by
          have hex : ∃ m : ℕ, m ≤ 2 ^ k ∧ stdGauss1D b ≤ x m := ⟨2 ^ k, le_rfl, hx_end.symm ▸ hb.2⟩
          let m := Nat.find hex
          have hm := Nat.find_spec hex
          have hm0 : m ≠ 0 := by
            intro h0
            have hle0 : stdGauss1D b ≤ x m := hm.2
            rw [h0] at hle0; simp [x] at hle0; linarith [hb.1]
          have hlt_prev : x (m - 1) < stdGauss1D b := by
            by_contra hle; push Not at hle
            exact Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, hle⟩
          refine ⟨m - 1, Finset.mem_range.mpr (by omega), hlt_prev, ?_⟩
          rw [Nat.sub_add_cancel (by omega)]; exact hm.2
        obtain ⟨j₀, hj₀, hmem₀⟩ := huniq
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left hmem₀]
        · intro j hj hne
          rw [ite_eq_right]; intro hmem
          rcases lt_or_gt_of_ne hne with hltj | hgtj
          · have hle : x (j + 1) ≤ x j₀ := by
              dsimp only [x]
              have : ((j + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ j₀)
              have := mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hac)
              have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
              linarith
            linarith [hmem.2, hmem₀.1]
          · have hle : x (j₀ + 1) ≤ x j := by
              dsimp only [x]
              have : ((j₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : j₀ + 1 ≤ j)
              have := mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hac)
              have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
              linarith
            linarith [hmem₀.2, hmem.1]
        · intro hnot; exact absurd hj₀ hnot
      · rw [ite_eq_right hb]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [ite_eq_right]; intro hmem; apply hb
        have h1 := (hx_mem j (by have := Finset.mem_range.mp hj; omega)).1
        have h2 := (hx_mem (j + 1) (by have := Finset.mem_range.mp hj; omega)).2
        exact ⟨lt_of_le_of_lt h1 hmem.1, hmem.2.trans h2⟩
    have hmeas_j : ∀ j ∈ Finset.range (2 ^ k),
        Measurable (fun b =>
          if stdGauss1D b ∈ Ioc (x j) (x (j + 1)) then ENNReal.ofReal (h (stdGauss1D b)) else 0) :=
          by
      intro j hj
      rw [measurable_iff_Ioi_ennreal]; intro d
      rcases eq_or_ne d ⊤ with rfl | hd
      · have :
          {b | (⊤ : ℝ≥0∞) <
          if stdGauss1D b ∈ Ioc (x j) (x (j + 1)) then ENNReal.ofReal (h (stdGauss1D b)) else 0} =
          ∅ := by
          ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false];
            split_ifs <;> simp
        rw [this]; exact MeasurableSet.empty
      · have heq :
          {b | d <
          if stdGauss1D b ∈ Ioc (x j) (x (j + 1)) then ENNReal.ofReal (h (stdGauss1D b)) else 0} =
            stdGauss1D ⁻¹' (Ioc (x j) (x (j + 1)) ∩ {z | d.toReal < h z ∧ 0 < h z}) := by
          ext b
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
          by_cases hb : stdGauss1D b ∈ Ioc (x j) (x (j + 1))
          · simp only [hb, true_and]
            constructor
            · intro hlt
              have hpos : 0 < h (stdGauss1D b) :=
                ENNReal.ofReal_pos.mp (lt_of_le_of_lt (zero_le) hlt)
              have h2 := (ENNReal.toReal_lt_toReal hd ENNReal.ofReal_ne_top).mpr hlt
              rw [ENNReal.toReal_ofReal hpos.le] at h2
              exact ⟨h2, hpos⟩
            · rintro ⟨h1, h2⟩
              rw [← ENNReal.ofReal_toReal hd]
              exact (ENNReal.ofReal_lt_ofReal_iff h2).mpr h1
          · simp [hb]
        rw [heq]
        -- `Ioc (x j) (x (j+1)) ∩ {z | max d.toReal 0 < h z}` is measurable since `h` is
        -- continuous on `Icc a c`!
        have hopen_rel : ∃ U : Set ℝ, IsOpen U ∧
          Icc a c ∩ {z | d.toReal < h z ∧ 0 < h z} = Icc a c ∩ U := by
          have hsub_open : IsOpen ((Icc a c).domRestrict h ⁻¹' (Ioi d.toReal ∩ Ioi 0)) :=
            (isOpen_Ioi.inter isOpen_Ioi).preimage (continuousOn_iff_continuous_domRestrict.mp hh)
          rw [isOpen_induced_iff] at hsub_open
          obtain ⟨U, hUopen, hUeq⟩ := hsub_open
          refine ⟨U, hUopen, ?_⟩
          ext z
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hz, h1, h2⟩
            refine ⟨hz, ?_⟩
            have : (⟨z, hz⟩ : Icc a c) ∈ Subtype.val ⁻¹' U := by
              rw [hUeq]; exact ⟨h1, h2⟩
            exact this
          · rintro ⟨hz, hzU⟩
            have : (⟨z, hz⟩ : Icc a c) ∈ (Icc a c).domRestrict h ⁻¹' (Ioi d.toReal ∩ Ioi 0) := by
              rw [← hUeq]; exact hzU
            exact ⟨hz, this.1, this.2⟩
        obtain ⟨U, hUopen, hUeq⟩ := hopen_rel
        have hsub_Icc : Ioc (x j) (x (j + 1)) ⊆ Icc a c := by
          intro z hz
          exact ⟨le_trans (hx_mem j (by have := Finset.mem_range.mp hj; omega)).1 hz.1.le,
            hz.2.trans (hx_mem (j + 1) (by have := Finset.mem_range.mp hj; omega)).2⟩
        have hinter : Ioc (x j) (x (j + 1)) ∩ {z | d.toReal < h z ∧ 0 < h z} =
          Ioc (x j) (x (j + 1)) ∩ U := by
          ext z; simp only [Set.mem_inter_iff]
          constructor
          · rintro ⟨hz, h1⟩
            have hz' : z ∈ Icc a c ∩ U := hUeq ▸ ⟨hsub_Icc hz, h1⟩
            exact ⟨hz, hz'.2⟩
          · rintro ⟨hz, hzU⟩
            have hz' : z ∈ Icc a c ∩ {z | d.toReal < h z ∧ 0 < h z} :=
              hUeq.symm ▸ ⟨hsub_Icc hz, hzU⟩
            exact ⟨hz, hz'.2⟩
        rw [hinter]
        exact measurable_stdGauss1D
          ((measurableSet_Ioc_real _ _).inter (measurableSet_of_isOpen hUopen))
    let p : ℕ → ℝ := fun j => gaussCDF (x (j + 1)) - gaussCDF (x j)
    have hp_nn : ∀ j ∈ Finset.range (2 ^ k), 0 ≤ p j := fun j hj =>
      sub_nonneg.mpr (gaussCDF_strictMono.monotone (hx_mono j (Finset.mem_range.mp hj)).le)
    have hp_sum : ∑ j ∈ Finset.range (2 ^ k), p j = gaussCDF c - gaussCDF a := by
      have htel : ∀ m, ∑ j ∈ Finset.range m,
        (gaussCDF (x (j + 1)) - gaussCDF (x j)) = gaussCDF (x m) - gaussCDF (x 0) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htel (2 ^ k), hx_end]; simp [x]
    have hp_sum_le : ∑ j ∈ Finset.range (2 ^ k), p j ≤ 1 := by
      rw [hp_sum]; linarith [gaussCDF_pos a, gaussCDF_lt_one c]
    -- Compare both sums against `S := ∑ j, h (x (j + 1)) * p j`
    let S : ℝ := ∑ j ∈ Finset.range (2 ^ k), h (x (j + 1)) * p j
    have hosc : ∀ j ∈ Finset.range (2 ^ k), ∀ z ∈ Icc (x j) (x (j + 1)),
      |h z - h (x (j + 1))| ≤ ε / 2 := by
      intro j hj z hz
      have hz_mem : z ∈ Icc a c :=
        ⟨(hx_mem j (by have := Finset.mem_range.mp hj; omega)).1.trans hz.1,
         hz.2.trans (hx_mem (j + 1) (by have := Finset.mem_range.mp hj; omega)).2⟩
      have hx_m : x (j + 1) ∈ Icc a c := hx_mem (j + 1) (by have := Finset.mem_range.mp hj; omega)
      have hdist : dist z (x (j + 1)) < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2)]
        have hdiff : x (j + 1) - x j = (c - a) / (2 : ℝ) ^ k := by dsimp only [x]; push_cast; ring
        linarith [hz.1, hstep_lt]
      exact (hδ z hz_mem (x (j + 1)) hx_m hdist).le
    have hL_bound :
      |(lintegral coinProb (fun b =>
      if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0)).toReal - S| ≤
      ε / 2 := by
      have hL_sum :
        lintegral coinProb (fun b =>
        if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0) =
          ∑ j ∈ Finset.range (2 ^ k),
            lintegral coinProb (fun b =>
            if stdGauss1D b ∈ Ioc (x j) (x (j +
            1)) then ENNReal.ofReal (h (stdGauss1D b)) else 0) := by
        rw [hpart_fn, lintegral_finset_sum coinProb _ _ hmeas_j]
      have hterm_le : ∀ j ∈ Finset.range (2 ^ k),
          lintegral coinProb (fun b =>
            if stdGauss1D b ∈ Ioc (x j) (x (j + 1)) then ENNReal.ofReal (h (stdGauss1D b)) else 0) ≤
            ENNReal.ofReal ((h (x (j + 1)) + ε / 2) * p j) := by
        intro j hj
        calc _ ≤
          lintegral coinProb (fun b =>
          if stdGauss1D b ∈ Ioc (x j) (x (j + 1)) then ENNReal.ofReal (h (x (j + 1)) +
          ε / 2) else 0) :=
              lintegral_mono coinProb fun b => by
                split_ifs with hb
                · exact ENNReal.ofReal_le_ofReal (by
                    have := (abs_le.mp (hosc j hj _ (Set.Ioc_subset_Icc_self hb))).2; linarith)
                · exact le_rfl
          _ = ENNReal.ofReal (h (x (j + 1)) + ε / 2) * ENNReal.ofReal (p j) := by
              have h1 :=
                lintegral_indicator coinProb {b : ℕ → Bool | stdGauss1D b ∈ Ioc (x j) (x (j + 1))}
                (ENNReal.ofReal (h (x (j + 1)) + ε / 2))
              rw [coinProb_stdGauss1D_Ioc (hx_mono j (Finset.mem_range.mp hj)).le] at h1
              exact h1
          _ = ENNReal.ofReal ((h (x (j + 1)) + ε / 2) * p j) :=
              (ENNReal.ofReal_mul (by
                linarith [h0 (x (j + 1)) (hx_mem (j + 1) (by
                have := Finset.mem_range.mp hj; omega))])).symm
      have hterm_ge : ∀ j ∈ Finset.range (2 ^ k),
          ENNReal.ofReal (max 0 (h (x (j + 1)) - ε / 2) * p j) ≤
            lintegral coinProb (fun b =>
              if stdGauss1D b ∈ Ioc (x j) (x (j +
              1)) then ENNReal.ofReal (h (stdGauss1D b)) else 0) := by
        intro j hj
        calc ENNReal.ofReal (max 0 (h (x (j + 1)) - ε / 2) * p j)
            = ENNReal.ofReal (max 0 (h (x (j + 1)) - ε / 2)) * ENNReal.ofReal (p j) :=
              ENNReal.ofReal_mul (le_max_left _ _)
          _ = lintegral coinProb (fun b =>
            if stdGauss1D b ∈ Ioc (x j) (x (j +
            1)) then ENNReal.ofReal (max 0 (h (x (j + 1)) - ε / 2)) else 0) := by
              have h1 :=
                lintegral_indicator coinProb {b : ℕ → Bool | stdGauss1D b ∈ Ioc (x j) (x (j + 1))}
                (ENNReal.ofReal (max 0 (h (x (j + 1)) - ε / 2)))
              rw [coinProb_stdGauss1D_Ioc (hx_mono j (Finset.mem_range.mp hj)).le] at h1
              exact h1.symm
          _ ≤ _ := lintegral_mono coinProb fun b => by
              split_ifs with hb
              · apply ENNReal.ofReal_le_ofReal
                exact max_le (h0 _ (Set.Ioc_subset_Icc_self hb |>.imp (hx_mem j (by
                  have := Finset.mem_range.mp hj;
                  omega)).1.trans (fun h =>
                  h.trans (hx_mem (j + 1) (by have := Finset.mem_range.mp hj; omega)).2)))
                  (by have := (abs_le.mp (hosc j hj _ (Set.Ioc_subset_Icc_self hb))).1; linarith)
              · exact le_rfl
      have hup :
        (lintegral coinProb (fun b =>
        if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0)).toReal ≤
        S + ε / 2 := by
        have h1 :
          lintegral coinProb (fun b =>
          if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0) ≤
            ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ k), (h (x (j + 1)) + ε / 2) * p j) := by
          rw [hL_sum,
            ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (by
            linarith [h0 (x (j + 1)) (hx_mem (j + 1) (by
            have := Finset.mem_range.mp hj; omega))]) (hp_nn j hj))]
          exact Finset.sum_le_sum hterm_le
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j hj => mul_nonneg (by
          linarith [h0 (x (j + 1)) (hx_mem (j + 1) (by
          have := Finset.mem_range.mp hj; omega))]) (hp_nn j hj))] at h2
        have hsum_eq : ∑ j ∈ Finset.range (2 ^ k),
          (h (x (j + 1)) + ε / 2) * p j = S + (ε / 2) * ∑ j ∈ Finset.range (2 ^ k), p j := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_eq] at h2; nlinarith
      have hlo : S - ε / 2 ≤
        (lintegral coinProb (fun b =>
        if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0)).toReal := by
        have h1 : ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ k), max 0 (h (x (j + 1)) - ε / 2) * p j) ≤
            lintegral coinProb (fun b =>
              if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0) := by
          rw [hL_sum,
            ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (le_max_left _ _) (hp_nn j hj))]
          exact Finset.sum_le_sum hterm_ge
        have h2 := ENNReal.toReal_mono hfin_L h1
        rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j hj =>
          mul_nonneg (le_max_left _ _) (hp_nn j hj))] at h2
        have h3 : S - (ε / 2) * ∑ j ∈ Finset.range (2 ^ k), p j ≤ ∑ j ∈ Finset.range (2 ^ k),
          max 0 (h (x (j + 1)) - ε / 2) * p j := by
          have : S - (ε / 2) * ∑ j ∈ Finset.range (2 ^ k), p j = ∑ j ∈ Finset.range (2 ^ k),
            (h (x (j + 1)) - ε / 2) * p j := by
            simp_rw [sub_mul]
            conv_rhs => rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [this]
          exact Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hp_nn j hj)
        nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hR_bound : |gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) a c - S| ≤ ε / 2 := by
      have hr_sum := (rInt_sum_partition (g := fun z => h z * gaussWeight z) hac
        (hh.mul continuous_gaussWeight.continuousOn) k).symm
      rw [hr_sum, Finset.mul_sum]
      have hterm_diff : ∀ j ∈ Finset.range (2 ^ k),
          |gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (x j) (x (j + 1)) -
            h (x (j + 1)) * p j| ≤ (ε / 2) * p j := by
        intro j hj
        have hxj := (hx_mono j (Finset.mem_range.mp hj)).le
        have hsub_Icc : Icc (x j) (x (j + 1)) ⊆ Icc a c :=
          Set.Icc_subset_Icc (hx_mem j (by have := Finset.mem_range.mp hj; omega)).1
            (hx_mem (j + 1) (by have := Finset.mem_range.mp hj; omega)).2
        have hp_eq : p j = gaussNorm⁻¹ * rInt gaussWeight (x j) (x (j + 1)) := by
          dsimp only [p]; rw [gaussCDF_sub hxj]
        have hup_j : gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (x j) (x (j + 1)) ≤
          (h (x (j + 1)) + ε / 2) * p j := by
          rw [hp_eq, ← mul_assoc, mul_comm (h (x (j + 1)) + ε / 2) gaussNorm⁻¹, mul_assoc,
            ← rInt_const_mul (h (x (j + 1)) + ε / 2) hxj continuous_gaussWeight.continuousOn]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr gaussNorm_pos.le)
          exact rInt_mono hxj ((hh.mono hsub_Icc).mul continuous_gaussWeight.continuousOn)
            (continuousOn_const.mul continuous_gaussWeight.continuousOn) fun z hz =>
              mul_le_mul_of_nonneg_right (by
                have := (abs_le.mp (hosc j hj z hz)).2; linarith) (gaussWeight_nonneg z)
        have hlo_j : (h (x (j + 1)) - ε / 2) * p j ≤
          gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (x j) (x (j + 1)) := by
          rw [hp_eq, ← mul_assoc, mul_comm (h (x (j + 1)) - ε / 2) gaussNorm⁻¹, mul_assoc,
            ← rInt_const_mul (h (x (j + 1)) - ε / 2) hxj continuous_gaussWeight.continuousOn]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr gaussNorm_pos.le)
          exact rInt_mono hxj (continuousOn_const.mul continuous_gaussWeight.continuousOn)
            ((hh.mono hsub_Icc).mul continuous_gaussWeight.continuousOn) fun z hz =>
              mul_le_mul_of_nonneg_right (by
                have := (abs_le.mp (hosc j hj z hz)).1; linarith) (gaussWeight_nonneg z)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(∑ j ∈ Finset.range (2 ^ k),
        gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (x j) (x (j + 1))) - S|
          = |∑ j ∈ Finset.range (2 ^ k),
            (gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (x j) (x (j + 1)) -
            h (x (j + 1)) * p j)| := by
              dsimp only [S]; rw [Finset.sum_sub_distrib]
        _ ≤ ∑ j ∈ Finset.range (2 ^ k),
          |gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (x j) (x (j + 1)) -
          h (x (j + 1)) * p j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (2 ^ k), (ε / 2) * p j := Finset.sum_le_sum hterm_diff
        _ = (ε / 2) * ∑ j ∈ Finset.range (2 ^ k), p j := (Finset.mul_sum _ _ _).symm
        _ ≤ ε / 2 := by nlinarith
    have htri :=
      abs_sub_le (lintegral coinProb (fun b =>
      if stdGauss1D b ∈ Ioc a c then ENNReal.ofReal (h (stdGauss1D b)) else 0)).toReal S
      (gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) a c)
    rw [abs_sub_comm S] at htri
    linarith

lemma lintegral_stdGauss1D_eq {h : ℝ → ℝ} {L : ℝ} (hh : Continuous h) (h0 : ∀ z, 0 ≤ h z)
    (hL : Tendsto (fun M : ℕ =>
      rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ)) atTop (𝓝 (gaussNorm * L))) :
    lintegral coinProb (fun b => ENNReal.ofReal (h (stdGauss1D b))) = ENNReal.ofReal L := by
  classical
  let f : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun M b =>
    if stdGauss1D b ∈ Ioc (-(M : ℝ)) (M : ℝ) then ENNReal.ofReal (h (stdGauss1D b)) else 0
  have hfm : ∀ M, Measurable (f M) := by
    intro M
    rw [measurable_iff_Ioi_ennreal]; intro c
    rcases eq_or_ne c ⊤ with rfl | hc
    · have : {b | (⊤ : ℝ≥0∞) < f M b} = ∅ := by
        ext b; simp only [f, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false];
          split_ifs <;> simp
      rw [this]; exact MeasurableSet.empty
    · have heq : {b | c < f M b} =
          stdGauss1D ⁻¹' (Ioc (-(M : ℝ)) (M : ℝ) ∩ (h ⁻¹' (Ioi c.toReal ∩ Ioi 0))) := by
        ext b; simp only [f, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi]
        by_cases hb : stdGauss1D b ∈ Ioc (-(M : ℝ)) (M : ℝ)
        · simp only [hb, true_and]
          constructor
          · intro hlt
            have hpos : 0 < h (stdGauss1D b) :=
              ENNReal.ofReal_pos.mp (lt_of_le_of_lt (zero_le) hlt)
            have h2 := (ENNReal.toReal_lt_toReal hc ENNReal.ofReal_ne_top).mpr hlt
            rw [ENNReal.toReal_ofReal hpos.le] at h2
            exact ⟨h2, hpos⟩
          · rintro ⟨h1, h2⟩
            rw [← ENNReal.ofReal_toReal hc]
            exact (ENNReal.ofReal_lt_ofReal_iff h2).mpr h1
        · simp [hb]
      rw [heq]
      exact measurable_stdGauss1D ((measurableSet_Ioc_real _ _).inter
        (measurableSet_of_isOpen ((isOpen_Ioi.inter isOpen_Ioi).preimage hh)))
  have hfmono : Monotone f := by
    intro M₁ M₂ hM b
    dsimp only [f]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hM' : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exact zero_le
    · exact le_rfl
  have hsup : (fun b => ENNReal.ofReal (h (stdGauss1D b))) = fun b => ⨆ M : ℕ, f M b := by
    ext b
    refine le_antisymm ?_ (iSup_le fun M => by dsimp only [f]; split_ifs <;> simp)
    obtain ⟨M, hM⟩ := exists_nat_gt |stdGauss1D b|
    have hmem : stdGauss1D b ∈ Ioc (-(M : ℝ)) (M : ℝ) := by
      have habs := abs_lt.mp hM
      exact ⟨habs.1, habs.2.le⟩
    have hfeq : f M b = ENNReal.ofReal (h (stdGauss1D b)) := ite_eq_left hmem
    exact hfeq ▸ le_iSup (fun n => f n b) M
  rw [hsup, lintegral_iSup coinProb hfm hfmono]
  have heval : ∀ M : ℕ, lintegral coinProb (f M) =
      ENNReal.ofReal (gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ)) :=
        fun M =>
    lintegral_stdGauss1D_Ioc_mul (by
      linarith [Nat.cast_nonneg (α := ℝ) M]) hh.continuousOn (fun z _ => h0 z)
  simp_rw [heval]
  have hseq_mono :
    Monotone (fun M : ℕ => gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ)) :=
    by
    intro M₁ M₂ hM
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr gaussNorm_pos.le)
    have hM' : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
    have hcont : Continuous (fun z => h z * gaussWeight z) := hh.mul continuous_gaussWeight
    have h1 := rInt_add_adjacent (a := -(M₂ : ℝ)) (b := -(M₁ : ℝ)) (c := (M₁ : ℝ))
      (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) M₁]) hcont.continuousOn
    have h2 := rInt_add_adjacent (a := -(M₂ : ℝ)) (b := (M₁ : ℝ)) (c := (M₂ : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) M₁]) hM' hcont.continuousOn
    have hnn1 : 0 ≤ rInt (fun z => h z * gaussWeight z) (-(M₂ : ℝ)) (-(M₁ : ℝ)) :=
      rInt_nonneg (by
        linarith) hcont.continuousOn fun z _ => mul_nonneg (h0 z) (gaussWeight_nonneg z)
    have hnn2 : 0 ≤ rInt (fun z => h z * gaussWeight z) (M₁ : ℝ) (M₂ : ℝ) :=
      rInt_nonneg hM' hcont.continuousOn fun z _ => mul_nonneg (h0 z) (gaussWeight_nonneg z)
    linarith
  have hseq_lim :
    Tendsto (fun M : ℕ =>
    gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ)) atTop (𝓝 L) := by
    have := hL.const_mul gaussNorm⁻¹
    rwa [inv_mul_cancel_left₀ gaussNorm_pos.ne'] at this
  refine le_antisymm ?_ ?_
  · refine iSup_le fun M => ENNReal.ofReal_le_ofReal ?_
    exact ge_of_tendsto hseq_lim (eventually_atTop.mpr ⟨M, fun k hk => hseq_mono hk⟩)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hseq_lim (ε : ℝ) hε_pos
    have hclose := hM M le_rfl
    rw [Real.dist_eq] at hclose
    have hle : L ≤
      gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ) + (ε : ℝ) := by
      have := (abs_lt.mp hclose).1; linarith
    have hnnM : 0 ≤ gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ) :=
      mul_nonneg (inv_nonneg.mpr gaussNorm_pos.le)
        (rInt_nonneg (by
          linarith [Nat.cast_nonneg (α := ℝ) M]) (hh.mul continuous_gaussWeight).continuousOn
          fun z _ => mul_nonneg (h0 z) (gaussWeight_nonneg z))
    calc ENNReal.ofReal L
        ≤ ENNReal.ofReal (gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ) +
          (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ)) +
        (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hnnM hε_pos.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ k : ℕ,
        ENNReal.ofReal (gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(k : ℝ)) (k : ℝ))) +
        (ε : ℝ≥0∞) :=
          add_le_add (le_iSup (fun k : ℕ =>
            ENNReal.ofReal (gaussNorm⁻¹ *
            rInt (fun z => h z * gaussWeight z) (-(k : ℝ)) (k : ℝ))) M) le_rfl

lemma lintegral_stdGauss1D_of_exp_decay {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∀ z, 0 ≤ h z)
    {C : ℝ} (hC : 0 ≤ C) (hdecay : ∀ z, h z * gaussWeight z ≤ C * rexp (-(|z| / 2))) :
    lintegral coinProb (fun b => ENNReal.ofReal (h (stdGauss1D b))) =
      ENNReal.ofReal (gaussInt h) := by
  refine lintegral_stdGauss1D_eq hh h0 ?_
  have h1 := tendsto_gaussInt_of_exp_decay hh hC fun z => by
    rw [abs_of_nonneg (mul_nonneg (h0 z) (gaussWeight_nonneg z))]; exact hdecay z
  have h2 := h1.const_mul gaussNorm
  simpa [mul_inv_cancel_left₀ gaussNorm_pos.ne'] using h2

lemma lintegral_stdGauss1D_exp_mul (a : ℝ) :
    lintegral coinProb (fun b => ENNReal.ofReal (rexp (a * stdGauss1D b))) =
      ENNReal.ofReal (rexp (a ^ 2 / 2)) := by
  refine lintegral_stdGauss1D_eq (h := fun z => rexp (a * z))
    (continuous_rexp.comp (continuous_const.mul continuous_id))
    (fun z => rexp_nonneg _) ?_
  have h1 : ∀ M : ℕ, rInt (fun z => rexp (a * z) * gaussWeight z) (-(M : ℝ)) (M : ℝ) =
      rexp (a ^ 2 / 2) * (gaussNorm * (gaussCDF ((M : ℝ) - a) - gaussCDF (-(M : ℝ) - a))) := by
    intro M
    have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hrew : (fun z => rexp (a * z) * gaussWeight z) =
        fun z => rexp (a ^ 2 / 2) * gaussWeight (1 * z + (-a)) := by
      ext z; unfold gaussWeight; rw [← rexp_add, ← rexp_add]; congr 1; ring
    have hcont : Continuous (fun z => gaussWeight (1 * z + (-a))) :=
      continuous_gaussWeight.comp ((continuous_const.mul continuous_id).add continuous_const)
    rw [hrew, rInt_const_mul (rexp (a ^ 2 / 2)) hM hcont.continuousOn,
      rInt_affine zero_lt_one hM continuous_gaussWeight.continuousOn]
    simp only [inv_one, one_mul, ← sub_eq_add_neg]
    rw [gaussCDF_sub (by linarith : -(M : ℝ) - a ≤ (M : ℝ) - a)]
    field_simp [gaussNorm_pos.ne']
  simp_rw [h1]
  have htop : Tendsto (fun M : ℕ => gaussCDF ((M : ℝ) - a)) atTop (𝓝 1) :=
    tendsto_gaussCDF_atTop.comp ((tendsto_natCast_atTop_atTop (R :=
      ℝ)).atTop_add tendsto_const_nhds)
  have hbot : Tendsto (fun M : ℕ => gaussCDF (-(M : ℝ) - a)) atTop (𝓝 0) :=
    tendsto_gaussCDF_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R :=
      ℝ))).atBot_add tendsto_const_nhds)
  have hlim := ((htop.sub hbot).const_mul gaussNorm).const_mul (rexp (a ^ 2 / 2))
  simpa [sub_zero, mul_one, mul_comm] using hlim

lemma lintegral_stdGauss1D_exp_sq_sub_one {t : ℝ} (ht1 : t < 1 / 2) :
    lintegral coinProb (fun b => ENNReal.ofReal (rexp (t * ((stdGauss1D b) ^ 2 - 1)))) =
      ENNReal.ofReal (rexp (-t) * (Real.sqrt (1 - 2 * t))⁻¹) := by
  refine lintegral_stdGauss1D_eq (h := fun z => rexp (t * (z ^ 2 - 1)))
    (continuous_rexp.comp (continuous_const.mul ((continuous_pow 2).sub continuous_const)))
    (fun z => rexp_nonneg _) ?_
  set c := Real.sqrt (1 - 2 * t)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 1 - 2 * t := Real.sq_sqrt (by linarith)
  have hstep : ∀ M : ℕ, rInt (fun z => rexp (t * (z ^ 2 - 1)) * gaussWeight z) (-(M : ℝ)) (M : ℝ) =
      rexp (-t) * c⁻¹ * (gaussNorm * (gaussCDF (c * (M : ℝ)) - gaussCDF (-(c * (M : ℝ))))) := by
    intro M
    have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hrew : (fun z => rexp (t * (z ^ 2 - 1)) * gaussWeight z) =
        fun z => rexp (-t) * gaussWeight (c * z + 0) := by
      ext z; unfold gaussWeight; rw [← rexp_add, ← rexp_add, add_zero, mul_pow, hc_sq]; congr 1;
        ring
    have hcont : Continuous (fun z => gaussWeight (c * z + 0)) :=
      continuous_gaussWeight.comp ((continuous_const.mul continuous_id).add continuous_const)
    rw [hrew, rInt_const_mul (rexp (-t)) hM hcont.continuousOn,
      rInt_affine hc_pos hM continuous_gaussWeight.continuousOn]
    simp only [add_zero, mul_neg]
    rw [gaussCDF_sub (by nlinarith [Nat.cast_nonneg (α := ℝ) M] : -(c * (M : ℝ)) ≤ c * (M : ℝ))]
    field_simp [gaussNorm_pos.ne']
  simp_rw [hstep]
  have htop : Tendsto (fun M : ℕ => gaussCDF (c * (M : ℝ))) atTop (𝓝 1) :=
    tendsto_gaussCDF_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc_pos)
  have hbot : Tendsto (fun M : ℕ => gaussCDF (-(c * (M : ℝ)))) atTop (𝓝 0) :=
    tendsto_gaussCDF_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R :=
      ℝ)).const_mul_atTop hc_pos))
  have hlim := ((htop.sub hbot).const_mul gaussNorm).const_mul (rexp (-t) * c⁻¹)
  simpa [sub_zero, mul_one, mul_comm, mul_assoc] using hlim

/-! ### 3.4 Infinite Gaussian Sequence Measure `seqMeasure` & Finite-Support Likelihood Ratio -/

/-- Auxiliary definition `encodeNat`. -/
noncomputable def encodeNat (ι : Type*) [Countable ι] : ι → ℕ :=
  Classical.choose (Countable.exists_injective_nat ι)

lemma encodeNat_injective (ι : Type*) [Countable ι] : Function.Injective (encodeNat ι) :=
  Classical.choose_spec (Countable.exists_injective_nat ι)

/-- Auxiliary definition `splitBits`. -/
noncomputable def splitBits {ι : Type*} [Countable ι] (b : ℕ → Bool) (i : ι) (k : ℕ) : Bool :=
  b (Nat.pair (encodeNat ι i) k)

lemma measurable_splitBits_coordSigma {ι : Type*} [Countable ι] (i : ι) :
    @Measurable (ℕ → Bool) (ℕ →
      Bool) (coordSigma {m | (Nat.unpair m).1 = encodeNat ι i}) MeasurableSpace.pi
      (fun b => splitBits b i) := by
  refine @Measurable.of_eval (ℕ → Bool) ℕ (fun _ => Bool)
    (coordSigma {m | (Nat.unpair m).1 = encodeNat ι i}) _ _ fun k => ?_
  have hmem : Nat.pair (encodeNat ι i) k ∈ {m | (Nat.unpair m).1 = encodeNat ι i} := by
    simp [Nat.unpair_pair]
  have hproj : @Measurable (ℕ → Bool) ({m | (Nat.unpair m).1 = encodeNat ι i} → Bool)
      (coordSigma {m | (Nat.unpair m).1 = encodeNat ι i}) MeasurableSpace.pi
      (fun b m => b m.val) :=
    comap_measurable _
  exact (measurable_pi_apply (⟨Nat.pair (encodeNat ι i) k, hmem⟩ :
    {m | (Nat.unpair m).1 = encodeNat ι i})).comp hproj

lemma measurable_splitBits_coordSigma_compl {ι : Type*} [Countable ι] {a i : ι} (hne : i ≠ a) :
    @Measurable (ℕ → Bool) (ℕ →
      Bool) (coordSigma {m | (Nat.unpair m).1 ≠ encodeNat ι a}) MeasurableSpace.pi
      (fun b => splitBits b i) := by
  refine @Measurable.of_eval (ℕ → Bool) ℕ (fun _ => Bool)
    (coordSigma {m | (Nat.unpair m).1 ≠ encodeNat ι a}) _ _ fun k => ?_
  have hmem : Nat.pair (encodeNat ι i) k ∈ {m | (Nat.unpair m).1 ≠ encodeNat ι a} := by
    simp only [Set.mem_ofPred_eq, Nat.unpair_pair]
    exact fun h => hne (encodeNat_injective ι h)
  have hproj : @Measurable (ℕ → Bool) ({m | (Nat.unpair m).1 ≠ encodeNat ι a} → Bool)
      (coordSigma {m | (Nat.unpair m).1 ≠ encodeNat ι a}) MeasurableSpace.pi
      (fun b m => b m.val) :=
    comap_measurable _
  exact (measurable_pi_apply (⟨Nat.pair (encodeNat ι i) k, hmem⟩ :
    {m | (Nat.unpair m).1 ≠ encodeNat ι a})).comp hproj

lemma measurable_splitBits {ι : Type*} [Countable ι] (i : ι) :
    Measurable (fun b : ℕ → Bool => splitBits b i) :=
  (measurable_splitBits_coordSigma i).mono (coordSigma_le_pi _) le_rfl

/-- Realization map of the Gaussian sequence model `Y_i = θ_i + Z_i / √n` from Cantor space `ℕ →
Bool`. -/
noncomputable def gaussMap {ι : Type*} [Countable ι] (n : ℝ) (θ : ι → ℝ) (b : ℕ → Bool) (i : ι) :
  ℝ :=
  θ i + stdGauss1D (splitBits b i) / Real.sqrt n

lemma measurable_gaussMap {ι : Type*} [Countable ι] (n : ℝ) (θ : ι → ℝ) :
    Measurable (gaussMap n θ) :=
  measurable_pi_iff.mpr fun i =>
    (continuous_measurable_real (continuous_const.add (continuous_id.div_const (Real.sqrt n)))).comp
      (measurable_stdGauss1D.comp (measurable_splitBits i))

/-- Genuine σ-additive probability measure `ℙ_{n, θ} = ⨂_{i ∈ ι} N(θ_i, 1/n)` on `(ι → ℝ,
MeasurableSpace.pi)`. -/
noncomputable def seqMeasure {ι : Type*} [Countable ι] (n : ℝ) (θ : ι → ℝ) : ProbMeasure (ι → ℝ) :=
  coinProb.map (gaussMap n θ) (measurable_gaussMap n θ)

lemma seqMeasure_translate {ι : Type*} [Countable ι] (n : ℝ) (θ : ι → ℝ) :
    let T : (ι → ℝ) → (ι → ℝ) := fun y i => y i + θ i
    have hT : Measurable T := measurable_pi_iff.mpr fun i =>
      measurable_add_real (measurable_pi_apply i) measurable_const
    ∀ s : Set (ι → ℝ), (seqMeasure n 0).map T hT s = seqMeasure n θ s := by
  intro T hT s
  change coinProb ((T ∘ gaussMap n 0) ⁻¹' s) = coinProb ((gaussMap n θ) ⁻¹' s)
  have hcomp : T ∘ gaussMap n 0 = gaussMap n θ := by
    ext b i; simp [T, gaussMap, add_comm]
  rw [hcomp]

lemma lintegral_seqMeasure_coord {ι : Type*} [Countable ι] (n : ℝ) (θ : ι → ℝ) (i : ι)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    lintegral (seqMeasure n θ) (fun y => f (y i)) =
      lintegral coinProb (fun b => f (θ i + stdGauss1D b / Real.sqrt n)) := by
  rw [seqMeasure, lintegral_map]
  have hinj : Function.Injective (fun k : ℕ => Nat.pair (encodeNat ι i) k) := fun k₁ k₂ h => by
    have := congr_arg (fun m => (Nat.unpair m).2) h
    simpa [Nat.unpair_pair] using this
  let g : (ℕ → Bool) → ℝ≥0∞ := fun b => f (θ i + stdGauss1D b / Real.sqrt n)
  have hmeas : Measurable g :=
    hf.comp
      ((continuous_measurable_real
      (continuous_const.add (continuous_id.div_const (Real.sqrt n)))).comp measurable_stdGauss1D)
  have hfn : (fun b => f (gaussMap n θ b i)) = fun b =>
    g (fun k => b (Nat.pair (encodeNat ι i) k)) := rfl
  rw [hfn]
  exact lintegral_pullBits hinj hmeas

lemma seqMeasure_coord_Ioc {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n) (θ : ι → ℝ) (i : ι)
    {a c : ℝ} (hac : a ≤ c) :
    seqMeasure n θ {y | y i ∈ Ioc a c} =
      ENNReal.ofReal (gaussCDF (Real.sqrt n * (c - θ i)) - gaussCDF (Real.sqrt n * (a - θ i))) := by
  classical
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h1 : seqMeasure n θ {y | y i ∈ Ioc a c} =
      lintegral (seqMeasure n θ) (fun y => if y i ∈ Ioc a c then (1 : ℝ≥0∞) else 0) := by
    have hi := lintegral_indicator (seqMeasure n θ) {y : ι → ℝ | y i ∈ Ioc a c} 1
    rw [one_mul] at hi
    exact hi.symm
  have hmeas_ind : Measurable (fun x : ℝ => if x ∈ Ioc a c then (1 : ℝ≥0∞) else 0) := by
    rw [measurable_iff_Ioi_ennreal]; intro d
    by_cases hd : d < 1
    · have : {x : ℝ | d < if x ∈ Ioc a c then (1 : ℝ≥0∞) else 0} = Ioc a c := by
        ext x; simp only [Set.mem_ofPred_eq]
        by_cases h : x ∈ Ioc a c
        · rw [ite_eq_left h]; exact iff_of_true hd h
        · rw [ite_eq_right h]; exact iff_of_false (not_lt.mpr (zero_le)) h
      rw [this]; exact measurableSet_Ioc_real a c
    · have : {x : ℝ | d < if x ∈ Ioc a c then (1 : ℝ≥0∞) else 0} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        by_cases h : x ∈ Ioc a c
        · rw [ite_eq_left h]; exact hd
        · rw [ite_eq_right h]; exact not_lt.mpr (zero_le)
      rw [this]; exact MeasurableSet.empty
  rw [h1, lintegral_seqMeasure_coord n θ i hmeas_ind]
  have heq : (fun b => if θ i + stdGauss1D b / Real.sqrt n ∈ Ioc a c then (1 : ℝ≥0∞) else 0) =
      fun b => if stdGauss1D b ∈ Ioc (Real.sqrt n * (a - θ i)) (Real.sqrt n *
        (c - θ i)) then (1 : ℝ≥0∞) else 0 := by
    ext b
    have hiff : θ i + stdGauss1D b / Real.sqrt n ∈ Ioc a c ↔
        stdGauss1D b ∈ Ioc (Real.sqrt n * (a - θ i)) (Real.sqrt n * (c - θ i)) := by
      simp only [Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [mul_comm, ← lt_div_iff₀ hsn]; linarith,
               by rw [mul_comm, ← div_le_iff₀ hsn]; linarith⟩
      · rintro ⟨h1, h2⟩
        rw [mul_comm, ← lt_div_iff₀ hsn] at h1
        rw [mul_comm, ← div_le_iff₀ hsn] at h2
        exact ⟨by linarith, by linarith⟩
    by_cases hb : stdGauss1D b ∈ Ioc (Real.sqrt n * (a - θ i)) (Real.sqrt n * (c - θ i))
    · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb (hiff.mp h)), ite_eq_right hb]
  rw [heq]
  have hi2 :=
    lintegral_indicator coinProb {b : ℕ →
    Bool | stdGauss1D b ∈ Ioc (Real.sqrt n * (a - θ i)) (Real.sqrt n * (c - θ i))} 1
  rw [one_mul,
    coinProb_stdGauss1D_Ioc (mul_le_mul_of_nonneg_left (sub_le_sub_right hac _) hsn.le)] at hi2
  exact hi2

/-- Product `lintegral` across any finite set of independent coordinates in `seqMeasure`. -/
theorem lintegral_seqMeasure_prod {ι : Type*} [Countable ι] (n : ℝ) (θ : ι → ℝ)
    (B : Finset ι) (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i ∈ B, Measurable (f i)) :
    lintegral (seqMeasure n θ) (fun y => ∏ i ∈ B, f i (y i)) =
      ∏ i ∈ B, lintegral (seqMeasure n θ) (fun y => f i (y i)) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [lintegral_const]
  | insert a B ha ih =>
    have hprod : (fun y : ι → ℝ => ∏ i ∈ insert a B, f i (y i)) =
        fun y => f a (y a) * ∏ i ∈ B, f i (y i) := by
      ext y; exact Finset.prod_insert ha
    rw [hprod, Finset.prod_insert ha]
    let I : Set ℕ := {m | (Nat.unpair m).1 = encodeNat ι a}
    let J : Set ℕ := {m | (Nat.unpair m).1 ≠ encodeNat ι a}
    have hdisj : Disjoint I J := Set.disjoint_left.mpr fun m h1 h2 => h2 h1
    have hfa : @Measurable (ℕ → Bool) ℝ≥0∞ (coordSigma I) _ (fun b => f a (gaussMap n θ b a)) := by
      have hcoord : @Measurable (ℕ → Bool) ℝ (coordSigma I) _ (fun b => gaussMap n θ b a) :=
        (continuous_measurable_real
          (continuous_const.add (continuous_id.div_const (Real.sqrt n)))).comp
          (measurable_stdGauss1D.comp (measurable_splitBits_coordSigma a))
      exact (hf a (Finset.mem_insert_self _ _)).comp hcoord
    have hfB :
      @Measurable (ℕ → Bool) ℝ≥0∞ (coordSigma J) _ (fun b => ∏ i ∈ B, f i (gaussMap n θ b i)) := by
      have hfB' : ∀ i ∈ B,
        @Measurable (ℕ → Bool) ℝ≥0∞ (coordSigma J) _ (fun b => f i (gaussMap n θ b i)) := by
        intro i hi
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        have hcoord : @Measurable (ℕ → Bool) ℝ (coordSigma J) _ (fun b => gaussMap n θ b i) :=
          (continuous_measurable_real
            (continuous_const.add (continuous_id.div_const (Real.sqrt n)))).comp
            (measurable_stdGauss1D.comp (measurable_splitBits_coordSigma_compl hne))
        exact (hf i (Finset.mem_insert_of_mem hi)).comp hcoord
      clear ih hprod ha hfa hf
      induction B using Finset.induction_on with
      | empty => simp [measurable_const]
      | insert c t hc iht =>
        have hrew : (fun b => ∏ i ∈ insert c t, f i (gaussMap n θ b i)) =
            fun b => f c (gaussMap n θ b c) * ∏ i ∈ t, f i (gaussMap n θ b i) := by
          ext b; exact Finset.prod_insert hc
        rw [hrew]
        -- Product of two `coordSigma J`-measurable `ℝ≥0∞`-valued functions is `coordSigma
        -- J`-measurable via `stepApprox`
        have hm1 := hfB' c (Finset.mem_insert_self _ _)
        have hm2 := iht fun i hi => hfB' i (Finset.mem_insert_of_mem hi)
        -- Use `iSup_stepApprox`: `g₁ * g₂ = ⨆ k, stepApprox g₁ k * stepApprox g₂ k`
        let g₁ := fun b => f c (gaussMap n θ b c)
        let g₂ := fun b => ∏ i ∈ t, f i (gaussMap n θ b i)
        have hsup : (fun b => g₁ b * g₂ b) = fun b =>
          ⨆ k : ℕ, stepApprox g₁ k b * stepApprox g₂ k b := by
          ext b
          rw [← iSup_stepApprox g₁ b, ← iSup_stepApprox g₂ b]
          refine le_antisymm ?_ (iSup_le fun k => mul_le_mul'
            (le_iSup (fun n => stepApprox g₁ n b) k) (le_iSup (fun n => stepApprox g₂ n b) k))
          rw [ENNReal.iSup_mul, iSup_le_iff]; intro k₁
          rw [ENNReal.mul_iSup, iSup_le_iff]; intro k₂
          exact le_iSup_of_le (max k₁ k₂)
            (mul_le_mul' (stepApprox_mono g₁ (le_max_left _ _) b)
              (stepApprox_mono g₂ (le_max_right _ _) b))
        change @Measurable (ℕ → Bool) ℝ≥0∞ (coordSigma J) _ (fun b => g₁ b * g₂ b)
        rw [hsup, @measurable_iff_Ioi_ennreal (ℕ → Bool) (coordSigma J)]
        intro d
        have heq : {b | d < ⨆ k : ℕ, stepApprox g₁ k b * stepApprox g₂ k b} =
            ⋃ k : ℕ, {b | d < stepApprox g₁ k b * stepApprox g₂ k b} := by
          ext b; simp [lt_iSup_iff]
        rw [heq]
        refine @MeasurableSet.iUnion _ _ (coordSigma J) _ _ fun k => ?_
        let M := k * 2 ^ k
        let R := Finset.range (M + 1)
        have hk_eq : {b | d < stepApprox g₁ k b * stepApprox g₂ k b} =
            ⋃ p ∈ (R ×ˢ R).filter (fun p : ℕ × ℕ =>
              d < ((p.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * ((p.2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)),
              ({b | stepLevel g₁ k b = p.1} ∩ {b | stepLevel g₂ k b = p.2}) := by
          ext b
          simp only [stepApprox, R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
            Finset.mem_product, Finset.mem_range, Set.mem_inter_iff]
          exact ⟨fun h => ⟨(stepLevel g₁ k b, stepLevel g₂ k b),
              ⟨⟨Nat.lt_succ_of_le (stepLevel_le g₁ k b), Nat.lt_succ_of_le (stepLevel_le g₂ k b)⟩,
                h⟩, rfl, rfl⟩,
            fun ⟨⟨a₁, a₂⟩, ⟨_, h⟩, h1, h2⟩ => by rwa [h1, h2]⟩
        rw [hk_eq]
        refine @Finset.measurableSet_biUnion _ _ (coordSigma J) _ _ fun ⟨a₁, a₂⟩ hp => ?_
        have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact (@stepLevel_measurableSet_eq _ (coordSigma J) g₁ hm1 k a₁
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))).inter
          (@stepLevel_measurableSet_eq _ (coordSigma J) g₂ hm2 k a₂
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2)))
    change lintegral coinProb (fun b => f a (gaussMap n θ b a) * ∏ i ∈ B, f i (gaussMap n θ b i)) =
      _
    rw [lintegral_mul_indep hdisj hfa hfB]
    exact congr_arg (lintegral (seqMeasure n θ) (fun y => f a (y a)) * ·)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-support likelihood ratio `L_θ(y) = ∏_{i ∈ J} exp(n θ_i y_i - (n/2) θ_i²)`. -/
noncomputable def likelihoodRatio {ι : Type*} (n : ℝ) (J : Finset ι) (θ y : ι → ℝ) : ℝ :=
  ∏ i ∈ J, rexp (n * θ i * y i - n * (θ i) ^ 2 / 2)

lemma likelihoodRatio_pos {ι : Type*} (n : ℝ) (J : Finset ι) (θ y : ι → ℝ) :
    0 < likelihoodRatio n J θ y :=
  Finset.prod_pos fun _ _ => rexp_pos _

lemma likelihoodRatio_nonneg {ι : Type*} (n : ℝ) (J : Finset ι) (θ y : ι → ℝ) :
    0 ≤ likelihoodRatio n J θ y := (likelihoodRatio_pos n J θ y).le

lemma measurable_likelihoodRatio {ι : Type*} (n : ℝ) (J : Finset ι) (θ : ι → ℝ) :
    Measurable (likelihoodRatio n J θ) :=
  measurable_finset_prod_real J _ fun i _ =>
    (continuous_measurable_real continuous_rexp).comp
      (measurable_sub_real (measurable_const_mul_real (n *
        θ i) (measurable_pi_apply i)) measurable_const)

/-- Exact product expectation of likelihood ratios `𝔼_0[L_θ L_{θ'}] = exp(n ⟨θ, θ'⟩)`. -/
lemma lintegral_likelihood_mul {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n) (J : Finset ι)
    (θ θ' : ι → ℝ) :
    lintegral (seqMeasure n 0) (fun y =>
      ENNReal.ofReal (likelihoodRatio n J θ y * likelihoodRatio n J θ' y)) =
      ENNReal.ofReal (rexp (n * ∑ i ∈ J, θ i * θ' i)) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsn_sq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
  have hprod_fn :
    (fun y : ι → ℝ => ENNReal.ofReal (likelihoodRatio n J θ y * likelihoodRatio n J θ' y)) =
      fun y => ∏ i ∈ J,
        ENNReal.ofReal (rexp (n * (θ i + θ' i) * y i - n * ((θ i) ^ 2 + (θ' i) ^ 2) / 2)) := by
    ext y
    unfold likelihoodRatio
    rw [← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (rexp_nonneg _) (rexp_nonneg _))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← rexp_add]; congr 2; ring
  have hmeas_i : ∀ i ∈ J,
    Measurable (fun x : ℝ =>
    ENNReal.ofReal (rexp (n * (θ i + θ' i) * x - n * ((θ i) ^ 2 + (θ' i) ^ 2) / 2))) :=
    fun i _ => measurable_ofReal_comp ((continuous_measurable_real continuous_rexp).comp
      (measurable_sub_real (measurable_const_mul_real _ measurable_id) measurable_const))
  rw [hprod_fn, lintegral_seqMeasure_prod n 0 J _ hmeas_i]
  have heval_i : ∀ i ∈ J,
      lintegral (seqMeasure n 0) (fun y =>
        ENNReal.ofReal (rexp (n * (θ i + θ' i) * y i - n * ((θ i) ^ 2 + (θ' i) ^ 2) / 2))) =
        ENNReal.ofReal (rexp (n * (θ i * θ' i))) := by
    intro i hi
    rw [lintegral_seqMeasure_coord n 0 i (hmeas_i i hi)]
    simp only [Pi.zero_apply]
    have hsplit :
      (fun b : ℕ → Bool =>
      ENNReal.ofReal (rexp (n * (θ i + θ' i) * (0 + stdGauss1D b / Real.sqrt n) -
      n * ((θ i) ^ 2 + (θ' i) ^ 2) / 2))) =
        fun b => ENNReal.ofReal (rexp (-(n * ((θ i) ^ 2 + (θ' i) ^ 2) / 2))) *
          ENNReal.ofReal (rexp ((Real.sqrt n * (θ i + θ' i)) * stdGauss1D b)) := by
      ext b
      rw [← ENNReal.ofReal_mul (rexp_nonneg _), ← rexp_add]
      congr 2
      have hne : Real.sqrt n ≠ 0 := hsn.ne'
      have hdiv : n / Real.sqrt n = Real.sqrt n := by rw [div_eq_iff hne, ← sq, hsn_sq]
      simp only [zero_add]
      calc n * (θ i + θ' i) * (stdGauss1D b / Real.sqrt n) - n * (θ i ^ 2 + θ' i ^ 2) / 2
          = -(n * (θ i ^ 2 + θ' i ^ 2) / 2) + (n / Real.sqrt n) * (θ i + θ' i) * stdGauss1D b := by
            ring
        _ = -(n * (θ i ^ 2 + θ' i ^ 2) / 2) + Real.sqrt n * (θ i + θ' i) * stdGauss1D b := by
          rw [hdiv]
    have hme :
      Measurable (fun b : ℕ → Bool =>
      ENNReal.ofReal (rexp (Real.sqrt n * (θ i + θ' i) * stdGauss1D b))) :=
      measurable_ofReal_comp ((continuous_measurable_real continuous_rexp).comp
        (measurable_const_mul_real _ measurable_stdGauss1D))
    rw [hsplit, lintegral_const_mul coinProb _ hme,
      lintegral_stdGauss1D_exp_mul, ← ENNReal.ofReal_mul (rexp_nonneg _), ← rexp_add]
    congr 2
    rw [mul_pow, hsn_sq]; ring
  rw [Finset.prod_congr rfl heval_i, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => rexp_nonneg _)]
  congr 1
  -- `∏ i ∈ J, rexp (n * (θ i * θ' i)) = rexp (n * ∑ i ∈ J, θ i * θ' i)`
  rw [Finset.mul_sum]
  clear hprod_fn hmeas_i heval_i
  classical
  induction J using Finset.induction_on with
  | empty => simp [rexp_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, rexp_add, ih]

lemma lintegral_likelihood_eq_one {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 <
  n) (J : Finset ι) (θ : ι → ℝ) :
    lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (likelihoodRatio n J θ y)) = 1 := by
  have h := lintegral_likelihood_mul hn J θ 0
  have h0 : ∀ y, likelihoodRatio n J 0 y = 1 := fun y => by
    unfold likelihoodRatio; simp [rexp_zero]
  simp_rw [h0, mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_zero, rexp_zero,
    ENNReal.ofReal_one] at h
  exact h

/-- Outer-regular weighted `ProbMeasure` with density `L` (`∫ L dμ = 1`), matching `∫_A L dμ` on
measurable sets. -/
noncomputable def withDensityProb {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {L : Ω → ℝ≥0∞} (hLm : Measurable L) (hL1 : lintegral μ L = 1) : ProbMeasure Ω := by
  classical
  let pre : Set Ω → ℝ≥0∞ := fun B => lintegral μ (fun ω => if ω ∈ B then L ω else 0)
  have hpre_meas_ind : ∀ B : Set Ω, MeasurableSet B →
    Measurable (fun ω => if ω ∈ B then L ω else 0) := by
    intro B hB
    rw [measurable_iff_Ioi_ennreal]; intro c
    have heq : {ω | c < if ω ∈ B then L ω else 0} = B ∩ {ω | c < L ω} := by
      ext ω; by_cases h : ω ∈ B <;> simp [h]
    rw [heq]; exact hB.inter (measurable_iff_Ioi_ennreal.mp hLm c)
  have hpre_disjoint : ∀ s : ℕ → Set Ω, (∀ n, MeasurableSet (s n)) →
    Pairwise (Function.onFun Disjoint s) →
      pre (⋃ n, s n) = ∑' n, pre (s n) := by
    intro s hm hd
    let f : ℕ → Ω → ℝ≥0∞ := fun N ω => if ω ∈ ⋃ n ∈ Finset.range N, s n then L ω else 0
    have hfm : ∀ N, Measurable (f N) := fun N =>
      hpre_meas_ind _ (Finset.measurableSet_biUnion _ fun n _ => hm n)
    have hfmono : Monotone f := fun N₁ N₂ hN ω => by
      dsimp only [f]; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rcases Set.mem_iUnion₂.mp h1 with ⟨n, hn, hx⟩
        exact Set.mem_iUnion₂.mpr ⟨n,
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) hN), hx⟩
      · exact zero_le
      · exact le_rfl
    have hsup : (fun ω => if ω ∈ ⋃ n, s n then L ω else 0) = fun ω => ⨆ N, f N ω := by
      ext ω
      by_cases h : ω ∈ ⋃ n, s n
      · rw [ite_eq_left h]
        rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
        refine le_antisymm ?_ (iSup_le fun N => by dsimp only [f]; split_ifs <;> simp)
        have hmem : ω ∈ ⋃ k ∈ Finset.range (n + 1), s k :=
          Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
        have hfeq : f (n + 1) ω = L ω := ite_eq_left hmem
        exact hfeq ▸ le_iSup (fun N => f N ω) (n + 1)
      · rw [ite_eq_right h]; symm
        refine le_antisymm (iSup_le fun N => ?_) (zero_le)
        have hnot : ω ∉ ⋃ k ∈ Finset.range N, s k := fun hm' => by
          rcases Set.mem_iUnion₂.mp hm' with ⟨n, _, hn⟩; exact h (Set.mem_iUnion.mpr ⟨n, hn⟩)
        dsimp only [f]; rw [ite_eq_right hnot]
    have hfin : ∀ N, lintegral μ (f N) = ∑ n ∈ Finset.range N, pre (s n) := by
      intro N
      have hdecomp : f N = fun ω => ∑ n ∈ Finset.range N, if ω ∈ s n then L ω else 0 := by
        ext ω; dsimp only [f]
        by_cases h : ω ∈ ⋃ n ∈ Finset.range N, s n
        · rw [ite_eq_left h]
          rcases Set.mem_iUnion₂.mp h with ⟨n₀, hn₀, hx₀⟩
          rw [Finset.sum_eq_single n₀]
          · rw [ite_eq_left hx₀]
          · intro n _ hne; rw [ite_eq_right]; intro hx; exact Set.disjoint_left.mp (hd hne) hx hx₀
          · intro hnot; exact absurd hn₀ hnot
        · rw [ite_eq_right h]; symm
          refine Finset.sum_eq_zero fun n hn => ?_
          rw [ite_eq_right]; intro hx; exact h (Set.mem_iUnion₂.mpr ⟨n, hn, hx⟩)
      rw [hdecomp, lintegral_finset_sum μ _ _ (fun n _ => hpre_meas_ind _ (hm n))]
    change lintegral μ (fun ω => if ω ∈ ⋃ n, s n then L ω else 0) = _
    rw [hsup, lintegral_iSup μ hfm hfmono, ENNReal.tsum_eq_iSup_nat]
    exact iSup_congr hfin
  have hpre_iUnion_le : ∀ s : ℕ → Set Ω, (∀ n, MeasurableSet (s n)) →
    pre (⋃ n, s n) ≤ ∑' n, pre (s n) := by
    intro s hm
    let d : ℕ → Set Ω := fun n => s n \ ⋃ k < n, s k
    have hdm : ∀ n, MeasurableSet (d n) := fun n =>
      (hm n).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm k)
    have hdd : Pairwise (Function.onFun Disjoint d) := by
      intro i j hij; dsimp only [Function.onFun]
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Set.disjoint_left]; intro x h1 h2; exact h2.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, h1.1⟩)
    have heq : (⋃ n, s n) = ⋃ n, d n := by
      ext x; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        have hex : ∃ m, x ∈ s m := ⟨n, hn⟩
        exact ⟨Nat.find hex, Nat.find_spec hex, fun h => by
          rcases Set.mem_iUnion₂.mp h with ⟨j, hjk, hxj⟩; exact Nat.find_min hex hjk hxj⟩
      · rintro ⟨n, hn, _⟩; exact ⟨n, hn⟩
    rw [heq, hpre_disjoint d hdm hdd]
    refine tsum_le_tsum fun n => lintegral_mono μ fun ω => ?_
    by_cases h1 : ω ∈ d n
    · rw [ite_eq_left h1, ite_eq_left h1.1]
    · rw [ite_eq_right h1]; exact zero_le
  let outer : Set Ω → ℝ≥0∞ := fun A => ⨅ (B : Set Ω) (_ : MeasurableSet B) (_ : A ⊆ B), pre B
  have houter_meas : ∀ A : Set Ω, MeasurableSet A → outer A = pre A := by
    intro A hA
    refine le_antisymm (iInf₂_le_of_le A hA (iInf_le_of_le Set.Subset.rfl le_rfl)) ?_
    refine le_iInf₂ fun B _ => le_iInf fun hAB => lintegral_mono μ fun ω => ?_
    by_cases h : ω ∈ A
    · rw [ite_eq_left h, ite_eq_left (hAB h)]
    · rw [ite_eq_right h]; exact zero_le
  refine
    { toFun := outer
      empty' := by rw [houter_meas ∅ MeasurableSet.empty]; simp [pre, lintegral_zero]
      univ' := by rw [houter_meas Set.univ MeasurableSet.univ]; simpa [pre] using hL1
      mono' := fun A B hAB => iInf₂_mono' fun C hC =>
        ⟨C, hC, iInf_mono' fun hBC => ⟨hAB.trans hBC, le_rfl⟩⟩
      iUnion_le' := fun s => by
        by_cases htop : (∑' n, outer (s n)) = ⊤
        · rw [htop]; exact le_top
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hfin : ∀ n, outer (s n) ≠ ⊤ :=
          fun n => ne_top_of_le_ne_top htop (le_tsum (fun k => outer (s k)) n)
        have hex : ∀ n, ∃ B : Set Ω, MeasurableSet B ∧ s n ⊆ B ∧
          pre B ≤ outer (s n) + (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) := by
          intro n
          have hlt : outer (s n) < outer (s n) + (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) :=
            ENNReal.lt_add_right (hfin n)
              (ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hε.ne', ENNReal.pow_ne_top (by norm_num)⟩)
          dsimp only [outer] at hlt
          rw [iInf_lt_iff] at hlt; obtain ⟨B, hlt1⟩ := hlt
          rw [iInf_lt_iff] at hlt1; obtain ⟨hBm, hlt2⟩ := hlt1
          rw [iInf_lt_iff] at hlt2; obtain ⟨hsub, hle⟩ := hlt2
          exact ⟨B, hBm, hsub, hle.le⟩
        choose B hBm hBsub hBle using hex
        have hgeom : (∑' n : ℕ, (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) = (ε : ℝ≥0∞) := by
          have h1 : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) = 1 := by
            have heq :=
              ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hasSum_half_pow_succ.summable
            rw [hasSum_half_pow_succ.tsum_eq, ENNReal.ofReal_one] at heq
            rw [heq]; refine tsum_congr fun n => ?_
            rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
          have hrew : (fun n : ℕ => (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) = fun n =>
            (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
            ext n; rw [div_eq_mul_inv, ENNReal.inv_pow]
          rw [hrew, ENNReal.tsum_mul_left, h1, mul_one]
        calc outer (⋃ n, s n)
            ≤ pre (⋃ n, B n) :=
              iInf₂_le_of_le (⋃ n, B n) (MeasurableSet.iUnion hBm)
                (iInf_le_of_le (Set.iUnion_mono hBsub) le_rfl)
          _ ≤ ∑' n, pre (B n) := hpre_iUnion_le B hBm
          _ ≤ ∑' n, (outer (s n) + (ε : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) := tsum_le_tsum hBle
          _ = (∑' n, outer (s n)) + (ε : ℝ≥0∞) := by rw [tsum_add, hgeom]
      iUnion_disjoint' := fun s hm hd => by
        rw [houter_meas _ (MeasurableSet.iUnion hm), hpre_disjoint s hm hd]
        exact tsum_congr fun n => (houter_meas (s n) (hm n)).symm }


end GaussianSequenceModel
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
