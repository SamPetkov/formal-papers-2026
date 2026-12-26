module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness
Obstructions under the Linear Subspace Model",
Hexagon 2612.01056v1 (30 November 2026), https://hexagonmath.org/2612.01056v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subspace-detection-fwer-lean/tree/bdd162c927c4953f0bd04006cdcbb2a1427ad6a1
-/

public import Papers.subspace_detection_fwer.Part08

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 9)

Part 9 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal
attribute [local irreducible] leb1 leb1Int leb2Int
attribute [local irreducible] stdNormalProb gaussZ

/-- Lemma 3(2a): 1D Gaussian upper tail `P(Z ≥ a) ≤ (1/2) exp(-a²/2)` for `a ≥ 0`. -/
lemma stdNormalProb_Ici_le {a : ℝ} (ha : 0 ≤ a) :
    stdNormalProb (Set.Ici a) ≤ ENNReal.ofReal ((1 / 2) * expReal (-(a ^ 2) / 2)) := by
  rw [stdNormalProb_apply]
  have hm_a : IsNNMeas (fun x : ℝ => if x ∈ Set.Ici a then ENNReal.ofReal (gaussKernel x) else 0) :=
    IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_Ici_real a))
  have hm_0 :
    IsNNMeas (fun x : ℝ => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0) :=
    IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_Ici_real 0))
  have hshift := (leb1Int_add_right a hm_a).symm
  have hrew : ∀ x : ℝ, (if x + a ∈ Set.Ici a then ENNReal.ofReal (gaussKernel (x + a)) else 0) =
      if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0 := fun x => by
    by_cases hx : 0 ≤ x
    · have hxa : a ≤ x + a := by linarith
      simp only [Set.mem_Ici, ite_eq_left hxa, ite_eq_left hx]
    · have hxa : ¬(a ≤ x + a) := by linarith
      simp only [Set.mem_Ici, ite_eq_right hxa, ite_eq_right hx]
  have hm_shift :
    IsNNMeas (fun x : ℝ =>
    if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) := by
    have hcomp :=
      hm_a.comp (measurable_of_continuous_borel (continuous_id.add (continuous_const (y := a))))
    have hfun :
      (fun x : ℝ => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) =
        fun x : ℝ => if x + a ∈ Set.Ici a then ENNReal.ofReal (gaussKernel (x + a)) else 0 :=
      funext fun x => (hrew x).symm
    rw [hfun]; exact hcomp
  have hle_pt : ∀ x : ℝ,
      (if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) ≤
      ENNReal.ofReal (expReal (-(a ^ 2) / 2)) *
        (if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0) := by
    intro x
    by_cases hx : x ∈ Set.Ici (0 : ℝ)
    · rw [ite_eq_left hx, ite_eq_left hx, ← ENNReal.ofReal_mul (expReal_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      simp only [gaussKernel, ← expReal_add]
      apply expReal_mono
      have hx0 : 0 ≤ x := hx
      nlinarith [mul_nonneg hx0 ha]
    · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
  calc gaussZ⁻¹ * leb1Int (fun x => if x ∈ Set.Ici a then ENNReal.ofReal (gaussKernel x) else 0)
      = gaussZ⁻¹ *
        leb1Int (fun x =>
        if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) := by
        rw [hshift, leb1Int_congr hrew]
    _ ≤ gaussZ⁻¹ * leb1Int (fun x => ENNReal.ofReal (expReal (-(a ^ 2) / 2)) *
          (if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0)) := by
        gcongr
        exact leb1Int_mono hm_shift
          (hm_0.const_mul _ (ne_of_gt (ENNReal.ofReal_pos.mpr (expReal_pos _)))
            ENNReal.ofReal_ne_top) hle_pt
    _ = ENNReal.ofReal (expReal (-(a ^ 2) / 2)) * stdNormalProb (Set.Ici (0 : ℝ)) := by
        rw [leb1Int_const_mul _ ENNReal.ofReal_ne_top hm_0, mul_left_comm, ← stdNormalProb_apply]
    _ = ENNReal.ofReal ((1 / 2) * expReal (-(a ^ 2) / 2)) := by
        rw [stdNormalProb_Ici_zero, ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
          mul_comm]

lemma stdNormalCDF_neg_le_half_exp {a : ℝ} (ha : 0 ≤ a) :
    stdNormalCDF (-a) ≤ (1 / 2) * expReal (-(a ^ 2) / 2) := by
  unfold stdNormalCDF
  rw [← stdNormalProb_Ici_eq_Iic_neg a]
  calc (stdNormalProb (Set.Ici a)).toReal
      ≤ (ENNReal.ofReal ((1 / 2) * expReal (-(a ^ 2) / 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (stdNormalProb_Ici_le ha)
    _ = (1 / 2) * expReal (-(a ^ 2) / 2) :=
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (expReal_pos _).le)

lemma stdNormalCDF_neg_le_exp (a : ℝ) :
    stdNormalCDF (-a) ≤ expReal (-((max a 0) ^ 2 / 2)) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    have h1 := stdNormalCDF_neg_le_half_exp ha
    have hpos := expReal_pos (-(a ^ 2) / 2)
    have heq : -(a ^ 2 / 2) = -(a ^ 2) / 2 := by ring
    rw [heq]; linarith
  · push Not at ha
    rw [max_eq_right ha.le]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      expReal_zero]
    exact stdNormalCDF_le_one (-a)

lemma normalProb_abs_ge_le {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 ≤ c) :
    normalProb σ {x | c ≤ |x|} ≤ ENNReal.ofReal (expReal (-(c ^ 2) / (2 * σ ^ 2))) := by
  have hu : {x : ℝ | c ≤ |x|} = Set.Ici c ∪ Set.Iic (-c) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hm1 : MeasurableSet (Set.Ici c) := measurableSet_Ici_real c
  have hm2 : MeasurableSet (Set.Iic (-c)) := measurableSet_Iic_real (-c)
  have hle_u : normalProb σ (Set.Ici c ∪ Set.Iic (-c)) ≤
    normalProb σ (Set.Ici c) + normalProb σ (Set.Iic (-c)) := by
    have h2 : Set.Ici c ∪ Set.Iic (-c) = Set.Ici c ∪ (Set.Iic (-c) \ Set.Ici c) := by
      ext x; by_cases hx : x ∈ Set.Ici c <;> simp [hx]
    rw [h2, (normalProb σ).union_disjoint hm1 (hm2.diff hm1) disjoint_sdiff_self_right]
    gcongr
    exact (normalProb σ).mono (hm2.diff hm1) hm2 Set.sdiff_subset
  rw [hu]
  have h1 : normalProb σ (Set.Ici c) = stdNormalProb (Set.Ici (c / σ)) := by
    rw [normalProb_Ici hσ c, show -c / σ = -(c / σ) by ring, ← stdNormalProb_Ici_eq_Iic_neg]
  have h2 : normalProb σ (Set.Iic (-c)) = stdNormalProb (Set.Ici (c / σ)) := by
    rw [normalProb_Iic hσ (-c), show -c / σ = -(c / σ) by ring, ← stdNormalProb_Ici_eq_Iic_neg]
  have htail := stdNormalProb_Ici_le (div_nonneg hc hσ.le)
  have hexp_eq : -((c / σ) ^ 2) / 2 = -(c ^ 2) / (2 * σ ^ 2) := by
    field_simp [ne_of_gt hσ]
  rw [hexp_eq] at htail
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * expReal (-(c ^ 2) / (2 * σ ^ 2)) :=
    mul_nonneg (by norm_num) (expReal_pos _).le
  calc normalProb σ (Set.Ici c ∪ Set.Iic (-c))
      ≤ normalProb σ (Set.Ici c) + normalProb σ (Set.Iic (-c)) := hle_u
    _ = stdNormalProb (Set.Ici (c / σ)) + stdNormalProb (Set.Ici (c / σ)) := by rw [h1, h2]
    _ ≤ ENNReal.ofReal ((1 / 2) * expReal (-(c ^ 2) / (2 * σ ^ 2))) +
        ENNReal.ofReal ((1 / 2) * expReal (-(c ^ 2) / (2 * σ ^ 2))) := add_le_add htail htail
    _ = ENNReal.ofReal (expReal (-(c ^ 2) / (2 * σ ^ 2))) := by
        rw [← ENNReal.ofReal_add hhalf_nn hhalf_nn]
        congr 1; ring

/-- Zero-calculus elementary Laurent–Massart log inequality:
`-logReal (1 - u) - u ≤ u² / (2 (1 - u))` for `0 ≤ u < 1`. -/
lemma neg_logReal_one_sub_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -logReal (1 - u) - u ≤ u ^ 2 / (2 * (1 - u)) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  let t : ℝ := u + u ^ 2 / (2 * (1 - u))
  have ht0 : 0 ≤ t := add_nonneg hu0 (div_nonneg (sq_nonneg u) (by positivity))
  have hpoly : 1 ≤ (1 - u) * (1 + t + t ^ 2 / 2) := by
    have hident : (1 - u) * (1 + t + t ^ 2 / 2) - 1 = u ^ 4 / (8 * (1 - u)) := by
      dsimp only [t]
      field_simp [ne_of_gt h1u]
      ring
    have hnn : 0 ≤ u ^ 4 / (8 * (1 - u)) := div_nonneg (by positivity) (by positivity)
    linarith
  have hexp_ge : 1 ≤ (1 - u) * expReal t :=
    hpoly.trans (mul_le_mul_of_nonneg_left (expReal_ge_one_add_sq ht0) h1u.le)
  have hinv_le : expReal (-t) ≤ 1 - u := by
    rw [expReal_neg]
    exact (inv_le_iff_one_le_mul₀' (expReal_pos t)).mpr (by linarith)
  have hlog : -t ≤ logReal (1 - u) := by
    have h := logReal_mono (expReal_pos (-t)) hinv_le
    rwa [logReal_expReal] at h
  dsimp only [t] at hlog
  linarith

/-- Exact `χ₁²` MGF: `E[exp(λ Z²)] = (1 - 2λ)^{-1/2}` for `Z ~ N(0, 1)` and `0 < λ < 1/2`. -/
lemma nnIntegral_stdNormalProb_exp_sq {lam : ℝ} (_hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    nnIntegral stdNormalProb (fun x => ENNReal.ofReal (expReal (lam * x ^ 2))) =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * lam))⁻¹) := by
  have h12 : 0 < 1 - 2 * lam := by linarith
  set c : ℝ := Real.sqrt (1 - 2 * lam)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h12
  have hc_sq : c ^ 2 = 1 - 2 * lam := Real.sq_sqrt h12.le
  have hm_exp : Measurable (fun x : ℝ => expReal (lam * x ^ 2)) :=
    measurable_of_continuous_borel
      (expReal_continuous.comp (continuous_const.mul (continuous_pow 2)))
  rw [nnIntegral_stdNormalProb (IsNNMeas.of_ofReal hm_exp)]
  have hrew : ∀ x : ℝ, ENNReal.ofReal (expReal (lam * x ^ 2)) * ENNReal.ofReal (gaussKernel x) =
      ENNReal.ofReal (gaussKernel (c * x)) := by
    intro x
    rw [← ENNReal.ofReal_mul (expReal_pos _).le]
    congr 1
    simp only [gaussKernel, ← expReal_add]
    congr 1
    have hcx : (c * x) ^ 2 = (1 - 2 * lam) * x ^ 2 := by rw [mul_pow, hc_sq]
    rw [hcx]; ring
  rw [leb1Int_congr hrew,
    leb1Int_mul_left (ne_of_gt hc_pos) (IsNNMeas.of_ofReal gaussKernel_measurable),
    abs_of_pos hc_pos, ← gaussZ_def, mul_left_comm,
    ENNReal.inv_mul_cancel gaussZ_ne_zero gaussZ_ne_top, mul_one]

lemma ennreal_iSup_mul_iSup_of_monotone {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n, a n * b n) = (⨆ n, a n) * (⨆ n, b n) := by
  apply le_antisymm
  · exact iSup_le fun n => mul_le_mul (le_iSup a n) (le_iSup b n) (zero_le) (zero_le)
  · rw [ENNReal.iSup_mul]
    refine iSup_le fun m => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    exact (mul_le_mul (ha (le_max_left m n)) (hb (le_max_right m n)) (zero_le) (zero_le)).trans
      (le_iSup (fun k => a k * b k) (max m n))

lemma measurable_min_const_real {α : Type*} [MeasurableSpace α] (M : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => min M (f x)) :=
  (measurable_of_continuous_borel ((continuous_const (y := M)).min continuous_id)).comp hf

/-- Unbounded product-measure integral factorization for nonnegative measurable real functions. -/
lemma nnIntegral_prod_mul_ofReal_unbounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β)
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) :
    nnIntegral (prodProb μ ν) (fun p => ENNReal.ofReal (f p.1 * g p.2)) =
      nnIntegral μ (fun x => ENNReal.ofReal (f x)) *
      nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
  let fK : ℕ → α → ℝ := fun K x => min ((2 ^ K : ℕ) : ℝ) (f x)
  let gK : ℕ → β → ℝ := fun K y => min ((2 ^ K : ℕ) : ℝ) (g y)
  have hfm : ∀ K, Measurable (fK K) := fun K => measurable_min_const_real _ hf
  have hgm : ∀ K, Measurable (gK K) := fun K => measurable_min_const_real _ hg
  have hfK_nn : ∀ K x, 0 ≤ fK K x := fun K x => le_min (by positivity) (hf_nn x)
  have hgK_nn : ∀ K y, 0 ≤ gK K y := fun K y => le_min (by positivity) (hg_nn y)
  have hfK_mono : ∀ K x, ENNReal.ofReal (fK K x) ≤ ENNReal.ofReal (fK (K + 1) x) := fun K x =>
    ENNReal.ofReal_le_ofReal (min_le_min_right (f x) (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
  have hgK_mono : ∀ K y, ENNReal.ofReal (gK K y) ≤ ENNReal.ofReal (gK (K + 1) y) := fun K y =>
    ENNReal.ofReal_le_ofReal (min_le_min_right (g y) (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
  have hsup_min : ∀ r : ℝ, 0 ≤ r →
    (⨆ K : ℕ, ENNReal.ofReal (min ((2 ^ K : ℕ) : ℝ) r)) = ENNReal.ofReal r := by
    intro r _
    apply le_antisymm
    · exact iSup_le fun K => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · obtain ⟨K, hK⟩ := exists_nat_ge r
      have hr : r ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
      calc ENNReal.ofReal r = ENNReal.ofReal (min ((2 ^ K : ℕ) : ℝ) r) := by rw [min_eq_right hr]
        _ ≤ ⨆ K' : ℕ, ENNReal.ofReal (min ((2 ^ K' : ℕ) : ℝ) r) :=
          le_iSup (fun K' : ℕ => ENNReal.ofReal (min ((2 ^ K' : ℕ) : ℝ) r)) K
  have hpt_fg : (fun p : α × β => ENNReal.ofReal (f p.1 * g p.2)) =
      fun p => ⨆ K : ℕ, ENNReal.ofReal (fK K p.1 * gK K p.2) := by
    ext p
    simp_rw [ENNReal.ofReal_mul (hfK_nn _ p.1)]
    rw [ennreal_iSup_mul_iSup_of_monotone (monotone_nat_of_le_succ fun K => hfK_mono K p.1)
      (monotone_nat_of_le_succ fun K => hgK_mono K p.2),
      hsup_min (f p.1) (hf_nn p.1), hsup_min (g p.2) (hg_nn p.2), ENNReal.ofReal_mul (hf_nn p.1)]
  have hpt_f : (fun x : α => ENNReal.ofReal (f x)) = fun x => ⨆ K : ℕ, ENNReal.ofReal (fK K x) :=
    funext fun x => (hsup_min (f x) (hf_nn x)).symm
  have hpt_g : (fun y : β => ENNReal.ofReal (g y)) = fun y => ⨆ K : ℕ, ENNReal.ofReal (gK K y) :=
    funext fun y => (hsup_min (g y) (hg_nn y)).symm
  have hmeas_fg : ∀ K : ℕ, IsNNMeas (fun p : α × β => ENNReal.ofReal (fK K p.1 * gK K p.2)) :=
    fun K => IsNNMeas.of_ofReal
      (measurable_mul_real ((hfm K).comp measurable_fst) ((hgm K).comp measurable_snd))
  rw [hpt_fg, nnIntegral_iSup_of_monotone (prodProb μ ν) hmeas_fg
    (fun K p => ENNReal.ofReal_le_ofReal (mul_le_mul
      (min_le_min_right (f p.1) (by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
      (min_le_min_right (g p.2) (by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
      (hgK_nn K p.2) (hfK_nn (K + 1) p.1)))]
  have hstep : ∀ K : ℕ, nnIntegral (prodProb μ ν) (fun p => ENNReal.ofReal (fK K p.1 * gK K p.2)) =
      nnIntegral μ (fun x => ENNReal.ofReal (fK K x)) *
        nnIntegral ν (fun y => ENNReal.ofReal (gK K y)) := fun K =>
    nnIntegral_prod_mul μ ν (hfm K) (hgm K) (by positivity : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ))
      (by positivity : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ)) (hfK_nn K) (hgK_nn K)
      (fun x => min_le_left _ _) (fun y => min_le_left _ _)
  simp_rw [hstep]
  rw [ennreal_iSup_mul_iSup_of_monotone
    (monotone_nat_of_le_succ fun K =>
      nnIntegral_mono μ (IsNNMeas.of_ofReal (hfm K)).1 (IsNNMeas.of_ofReal (hfm K)).2
      (IsNNMeas.of_ofReal (hfm (K + 1))).1 (IsNNMeas.of_ofReal (hfm (K + 1))).2 (hfK_mono K))
    (monotone_nat_of_le_succ fun K =>
      nnIntegral_mono ν (IsNNMeas.of_ofReal (hgm K)).1 (IsNNMeas.of_ofReal (hgm K)).2
      (IsNNMeas.of_ofReal (hgm (K + 1))).1 (IsNNMeas.of_ofReal (hgm (K + 1))).2 (hgK_mono K)),
    ← nnIntegral_iSup_of_monotone μ (fun K => IsNNMeas.of_ofReal (hfm K)) hfK_mono,
    ← nnIntegral_iSup_of_monotone ν (fun K => IsNNMeas.of_ofReal (hgm K)) hgK_mono,
    ← hpt_f, ← hpt_g]

lemma measurable_finset_prod_real {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ I, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact measurable_mul_real (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma finPiProb_succ_real {r : ℕ} (μs : Fin (r + 1) → ProbMeas ℝ) :
    finPiProb μs = (prodProb (μs 0) (finPiProb fun i : Fin r => μs i.succ)).map
      (fun p : ℝ × (Fin r → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
      (measurable_pi_iff.mpr fun i =>
        Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i) := rfl

/-- Factorization of `nnIntegral` of a product of coordinate functions under `finPiProb`. -/
lemma nnIntegral_finPiProb_prod_ofReal : ∀ {r : ℕ} (μs : Fin r → ProbMeas ℝ)
    (f : Fin r → ℝ → ℝ),
    (∀ i, Measurable (f i)) →
    (∀ i t, 0 ≤ f i t) →
    nnIntegral (finPiProb μs) (fun x => ENNReal.ofReal (∏ i : Fin r, f i (x i))) =
      ∏ i : Fin r, nnIntegral (μs i) (fun t => ENNReal.ofReal (f i t)) := by
  intro r
  induction r with
  | zero =>
    intro μs f _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [nnIntegral_const_ofReal _ zero_le_one, ENNReal.ofReal_one]
  | succ r ih =>
    intro μs f hf hnn
    rw [Fin.prod_univ_succ, finPiProb_succ_real, nnIntegral_map]
    have hrew :
      (fun p : ℝ × (Fin r → ℝ) =>
      ENNReal.ofReal (∏ i : Fin (r + 1), f i (Fin.cons (α := fun _ => ℝ) p.1 p.2 i))) =
        fun p : ℝ × (Fin r → ℝ) => ENNReal.ofReal (f 0 p.1 * ∏ i : Fin r, f i.succ (p.2 i)) := by
      ext ⟨x₀, xs⟩; congr 1; rw [Fin.prod_univ_succ]; simp
    rw [hrew, nnIntegral_prod_mul_ofReal_unbounded (μs 0) (finPiProb fun i => μs i.succ) (hf 0)
      (measurable_finset_prod_real Finset.univ (fun i (xs : Fin r → ℝ) => f i.succ (xs i))
        (fun i _ => (hf i.succ).comp (measurable_pi_apply i)))
      (hnn 0) (fun xs => Finset.prod_nonneg fun i _ => hnn i.succ (xs i)),
      ih (fun i => μs i.succ) (fun i => f i.succ) (fun i => hf i.succ) (fun i => hnn i.succ)]

/-- Markov's inequality for `nnIntegral` of a nonnegative measurable real function. -/
lemma mul_prob_le_nnIntegral_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal c * μ {x | c ≤ f x} ≤ nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
  have hs : MeasurableSet {x | c ≤ f x} := hf (measurableSet_Ici_real c)
  have h1m : Measurable (fun x => if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0) :=
    measurable_ite_real hs measurable_const
  have hcm : Measurable (fun x => c * (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) :=
    measurable_const_mul_real c h1m
  have hind : nnIntegral μ (fun x => ENNReal.ofReal (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) =
      μ {x | c ≤ f x} := by
    have heq : (fun x => ENNReal.ofReal (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) =
        fun x => if x ∈ {x | c ≤ f x} then (1 : ℝ≥0∞) else 0 := by
      ext x; by_cases hx : c ≤ f x <;> simp [hx]
    rw [heq, nnIntegral_indicator_one μ hs]
  calc ENNReal.ofReal c * μ {x | c ≤ f x}
      = ENNReal.ofReal c *
        nnIntegral μ (fun x => ENNReal.ofReal (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) := by
        rw [hind]
    _ = nnIntegral μ (fun x => ENNReal.ofReal (c * (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0))) :=
        (nnIntegral_const_mul_ofReal μ hc h1m zero_le_one
          (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)).symm
    _ ≤ nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
        refine nnIntegral_mono μ (IsNNMeas.of_ofReal hcm).1 (IsNNMeas.of_ofReal hcm).2
          (IsNNMeas.of_ofReal hf).1 (IsNNMeas.of_ofReal hf).2 fun x => ?_
        apply ENNReal.ofReal_le_ofReal
        by_cases hx : c ≤ f x
        · simp only [Set.mem_ofPred_eq, ite_eq_left hx, mul_one]; exact hx
        · simp only [Set.mem_ofPred_eq, ite_eq_right hx, mul_zero]; exact hf_nn x

/-- Lemma 3(3): Laurent–Massart `χ_r²` norm tail via elementary MGF. -/
lemma noiseProb_l2Norm_ge_le {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    noiseProb r σ {w : Fin r → ℝ | c ≤ l2Norm w} ≤
      ENNReal.ofReal (expReal (-((max (c / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
  have hm_l2 : Measurable (fun w : Fin r → ℝ => l2Norm w) :=
    measurable_of_continuous_fin_real
      (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).pow 2))
  have hm_set : MeasurableSet {w : Fin r → ℝ | c ≤ l2Norm w} := hm_l2 (measurableSet_Ici_real c)
  by_cases hle : c / σ - Real.sqrt r ≤ 0
  · rw [max_eq_right hle]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      expReal_zero, ENNReal.ofReal_one]
    exact (noiseProb r σ).le_one hm_set
  · push Not at hle
    set t : ℝ := c / σ - Real.sqrt r
    have ht_pos : 0 < t := hle
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hc_pos : 0 < c := by
      have hcs : Real.sqrt r < c / σ := by linarith
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have : 0 < c / σ := lt_trans hsr hcs
      exact (div_pos_iff_of_pos_right hσ).mp this
    set x : ℝ := t ^ 2 / 2
    have hx_pos : 0 < x := by positivity
    set s : ℝ := Real.sqrt (x / (r : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hx_pos hr_pos)
    have hs_sq : s ^ 2 = x / (r : ℝ) := Real.sq_sqrt (div_nonneg hx_pos.le hr_pos.le)
    set lam : ℝ := s / (1 + 2 * s)
    have hlam0 : 0 < lam := div_pos hs_pos (by linarith)
    have hlam1 : lam < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 + 2 * s)]; linarith
    have h12 : 1 - 2 * lam = (1 + 2 * s)⁻¹ := by
      dsimp only [lam]; field_simp [show (1 + 2 * s) ≠ 0 by linarith]; ring
    rw [max_eq_left ht_pos.le]
    -- Reduce to `stdNormalPi r` by scaling
    rw [noiseProb_eq_map_scale r σ hm_set]
    change stdNormalPi r ((fun z i => σ * z i) ⁻¹' {w | c ≤ l2Norm w}) ≤ _
    have hpre_sub : (fun z : Fin r → ℝ => fun i => σ * z i) ⁻¹' {w | c ≤ l2Norm w} ⊆
        {z : Fin r → ℝ | expReal (lam * (c / σ) ^ 2) ≤ ∏ i : Fin r, expReal (lam * (z i) ^ 2)} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      have hnorm : l2Norm (fun i => σ * z i) = σ * l2Norm z := by
        have h := l2Norm_smul σ z
        rw [abs_of_pos hσ] at h
        exact h
      rw [hnorm] at hz
      have hcs_le : c / σ ≤ l2Norm z := (div_le_iff₀ hσ).mpr (by linarith)
      have hsq_le : (c / σ) ^ 2 ≤ l2NormSq z := by
        rw [← l2Norm_sq z]
        exact pow_le_pow_left₀ (div_nonneg hc_pos.le hσ.le) hcs_le 2
      have hprod : (∏ i : Fin r, expReal (lam * (z i) ^ 2)) = expReal (lam * l2NormSq z) := by
        unfold l2NormSq
        rw [Finset.mul_sum]
        have hpe : ∀ (I : Finset (Fin r)) (g : Fin r → ℝ), ∏ i ∈ I,
          expReal (g i) = expReal (∑ i ∈ I, g i) := by
          intro I g
          classical
          induction I using Finset.induction_on with
          | empty => simp [expReal_zero]
          | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, expReal_add]
        exact hpe Finset.univ (fun i => lam * (z i) ^ 2)
      rw [hprod]
      exact expReal_mono (mul_le_mul_of_nonneg_left hsq_le hlam0.le)
    have hf_meas : ∀ i : Fin r, Measurable (fun u : ℝ => expReal (lam * u ^ 2)) := fun _ =>
      measurable_of_continuous_borel
        (expReal_continuous.comp (continuous_const.mul (continuous_pow 2)))
    have hprod_meas : Measurable (fun z : Fin r → ℝ => ∏ i : Fin r, expReal (lam * (z i) ^ 2)) :=
      measurable_of_continuous_fin_real (continuous_finsetProd Finset.univ fun i _ =>
        expReal_continuous.comp (continuous_const.mul ((continuous_apply i).pow 2)))
    have hmono := (stdNormalPi r).mono
      ((measurable_pi_iff.mpr fun i => measurable_const_mul_real σ (measurable_pi_apply i)) hm_set)
      (hprod_meas (measurableSet_Ici_real _)) hpre_sub
    have hmarkov := mul_prob_le_nnIntegral_ofReal (stdNormalPi r) hprod_meas
      (fun z => Finset.prod_nonneg fun i _ => (expReal_pos _).le)
      (c := expReal (lam * (c / σ) ^ 2)) (expReal_pos _).le
    have hmgf :
      nnIntegral (stdNormalPi r) (fun z =>
      ENNReal.ofReal (∏ i : Fin r, expReal (lam * (z i) ^ 2))) =
        ENNReal.ofReal (((Real.sqrt (1 - 2 * lam))⁻¹) ^ r) := by
      rw [stdNormalPi, nnIntegral_finPiProb_prod_ofReal _ _ hf_meas (fun _ _ => (expReal_pos _).le)]
      simp_rw [nnIntegral_stdNormalProb_exp_sq hlam0 hlam1]
      rw [Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow (by positivity)]
    rw [hmgf] at hmarkov
    have hprob_le :
      stdNormalPi r {z : Fin r →
      ℝ | expReal (lam * (c / σ) ^ 2) ≤ ∏ i : Fin r, expReal (lam * (z i) ^ 2)} ≤
        ENNReal.ofReal (expReal (-(lam * (c / σ) ^ 2)) * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ r) := by
      have hnz : ENNReal.ofReal (expReal (lam * (c / σ) ^ 2)) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (expReal_pos _))
      have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal (expReal (-(lam * (c / σ) ^ 2))))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (expReal_pos _).le, ← expReal_add, neg_add_cancel,
        expReal_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (expReal_pos _).le] at hmul
      exact hmul
    refine (hmono.trans hprob_le).trans (ENNReal.ofReal_le_ofReal ?_)
    -- Show `expReal (-(lam * (c/σ)^2)) * ((√(1 - 2λ))⁻¹)^r ≤ expReal (-x)`
    have hpow_exp : ((Real.sqrt (1 - 2 * lam))⁻¹) ^ r =
      expReal (-(r : ℝ) / 2 * logReal (1 - 2 * lam)) := by
      have h12_pos : 0 < 1 - 2 * lam := by linarith
      have hsq1 : (Real.sqrt (1 - 2 * lam))⁻¹ = expReal (-(1 / 2) * logReal (1 - 2 * lam)) := by
        have hpos : 0 < expReal (-(1 / 2) * logReal (1 - 2 * lam)) := expReal_pos _
        have hsq_eq : (expReal (-(1 / 2) * logReal (1 - 2 * lam))) ^ 2 = (1 - 2 * lam)⁻¹ := by
          rw [sq, ← expReal_add,
            show -(1 / 2) * logReal (1 - 2 * lam) + -(1 / 2) * logReal (1 - 2 * lam) =
            -logReal (1 - 2 * lam) by ring, expReal_neg, expReal_logReal h12_pos]
        have hsr_sq : ((Real.sqrt (1 - 2 * lam))⁻¹) ^ 2 = (1 - 2 * lam)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt h12_pos.le]
        nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr h12_pos), hpos]
      rw [hsq1]
      have hnp : ∀ (n : ℕ) (a : ℝ), (expReal a) ^ n = expReal ((n : ℝ) * a) := by
        intro n a
        induction n with
        | zero => simp [expReal_zero]
        | succ n ihn => rw [pow_succ, ihn, ← expReal_add]; congr 1; push_cast; ring
      rw [hnp]; congr 1; ring
    rw [hpow_exp, ← expReal_add]
    apply expReal_mono
    have hlog := neg_logReal_one_sub_sub_le (by linarith : 0 ≤ 2 * lam) (by linarith : 2 * lam < 1)
    have hmgf_exp : -(r : ℝ) / 2 * logReal (1 - 2 * lam) ≤
      (r : ℝ) * lam + (r : ℝ) * lam ^ 2 / (1 - 2 * lam) := by
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)
      have h1 : (r : ℝ) / 2 * (-logReal (1 - 2 * lam) - 2 * lam) =
        -(r : ℝ) / 2 * logReal (1 - 2 * lam) - (r : ℝ) * lam := by ring
      have h2 : (r : ℝ) / 2 * ((2 * lam) ^ 2 / (2 * (1 - 2 * lam))) =
        (r : ℝ) * lam ^ 2 / (1 - 2 * lam) := by
        field_simp [show (1 - 2 * lam) ≠ 0 by linarith]
      linarith
    have hcs_sq : (r : ℝ) + 2 * (r : ℝ) * s * (1 + s) ≤ (c / σ) ^ 2 := by
      have hc_eq : c / σ = Real.sqrt r + t := by dsimp only [t]; ring
      rw [hc_eq]
      have hrt : (Real.sqrt r + t) ^ 2 = (r : ℝ) + 2 * Real.sqrt r * t + t ^ 2 := by
        rw [add_sq, Real.sq_sqrt hr_pos.le]
      have hts : t ^ 2 = 2 * (r : ℝ) * s ^ 2 := by
        rw [hs_sq]; dsimp only [x]; field_simp [ne_of_gt hr_pos]
      have hsr_t : Real.sqrt r * t = Real.sqrt 2 * ((r : ℝ) * s) := by
        have hpos1 : 0 ≤ Real.sqrt r * t := mul_nonneg (Real.sqrt_nonneg _) ht_pos.le
        have hpos2 : 0 ≤ Real.sqrt 2 * ((r : ℝ) * s) :=
          mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr_pos.le hs_pos.le)
        have hsq_eq : (Real.sqrt r * t) ^ 2 = (Real.sqrt 2 * ((r : ℝ) * s)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr_pos.le, hts, mul_pow, Real.sq_sqrt (by
            norm_num : (0 : ℝ) ≤ 2), mul_pow]
          ring
        nlinarith
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        rw [this]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [mul_nonneg hr_pos.le hs_pos.le]
    have halg : -(lam * ((r : ℝ) + 2 * (r : ℝ) * s * (1 + s))) +
      ((r : ℝ) * lam + (r : ℝ) * lam ^ 2 / (1 - 2 * lam)) = -x := by
      rw [h12]
      dsimp only [lam]
      have h12s : (1 + 2 * s) ≠ 0 := by linarith
      have hstep : -(s / (1 + 2 * s) * ((r : ℝ) + 2 * (r : ℝ) * s * (1 + s))) +
          ((r : ℝ) * (s / (1 + 2 * s)) + (r : ℝ) * (s / (1 + 2 * s)) ^ 2 / (1 + 2 * s)⁻¹) =
            -((r : ℝ) * s ^ 2) := by
        field_simp [h12s]; ring
      rw [hstep, hs_sq]
      field_simp [ne_of_gt hr_pos]
    have hlam_cs : -(lam * (c / σ) ^ 2) ≤ -(lam * ((r : ℝ) + 2 * (r : ℝ) * s * (1 + s))) := by
      linarith [mul_le_mul_of_nonneg_left hcs_sq hlam0.le]
    have hxeq : -(t ^ 2 / 2) = -x := rfl
    rw [hxeq]
    linarith

lemma dotProduct_windowInsert_right {n d : ℕ} (hdn : d ≤ n) (t : Fin (n - d + 1))
    (u : Fin d → ℝ) (y : Fin n → ℝ) :
    dotProduct (windowInsert hdn t u) y = dotProduct u (windowExtract hdn t y) := by
  simp only [dotProduct, windowInsert, windowExtract]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => t.val ≤ i.val ∧ i.val < t.val + d
  have hfilter : ∑ i : Fin n,
    (if h : t.val ≤ i.val ∧ i.val < t.val + d then u ⟨i.val - t.val, by omega⟩ else 0) * y i =
      ∑ i ∈ S,
        (if h : t.val ≤ i.val ∧ i.val < t.val + d then u ⟨i.val - t.val, by omega⟩ else 0) * y i :=
        by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [dite_eq_right hi, zero_mul]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun (k : Fin d) _ => (⟨t.val + k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val - t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro k _
    have hk : t.val ≤ t.val + k.val ∧ t.val + k.val < t.val + d := by omega
    rw [dite_eq_left hk]
    congr 2; ext; simp

lemma dotProduct_windowInsert {n d : ℕ} (hdn : d ≤ n) (t : Fin (n - d + 1))
    (u v : Fin d → ℝ) :
    dotProduct (windowInsert hdn t u) (windowInsert hdn t v) = dotProduct u v := by
  rw [dotProduct_windowInsert_right, windowExtract_windowInsert]; simp

/-- Specialization of Lemma 3(1): `projectedVec U hdn t ε ~ noiseProb r σ`. -/
lemma noiseProb_projectedVec_law {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hdn : d ≤ n) (σ : ℝ) (t : Fin (n - d + 1))
    {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    noiseProb n σ ((fun ε => projectedVec U hdn t ε) ⁻¹' E) = noiseProb r σ E := by
  let Q : Matrix (Fin n) (Fin r) ℝ := fun i l => windowInsert hdn t (fun k => U k l) i
  have hQ_orth : Q.transpose * Q = 1 := by
    ext l₁ l₂
    simp only [Q]
    have hdot := dotProduct_windowInsert hdn t (fun k => U k l₁) (fun k => U k l₂)
    change dotProduct (windowInsert hdn t (fun k => U k l₁)) (windowInsert hdn t (fun k =>
      U k l₂)) =
      (1 : Matrix (Fin r) (Fin r) ℝ) l₁ l₂
    rw [hdot]
    have hUij := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M l₁ l₂) hU
    simpa [Matrix.mul_apply, dotProduct] using hUij
  have hQ_eq : ∀ ε : Fin n → ℝ, Q.transpose.mulVec ε = projectedVec U hdn t ε := by
    intro ε; funext l
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply]
    dsimp only [Q, projectedVec]
    have hadj := dotProduct_windowInsert_right hdn t (fun k => U k l) ε
    simpa [dotProduct, Matrix.mulVec, Matrix.transpose_apply] using hadj
  have hpre : (fun ε => projectedVec U hdn t ε) ⁻¹' E = (fun ε => Q.transpose.mulVec ε) ⁻¹' E := by
    ext ε; simp [hQ_eq]
  rw [hpre]
  exact noiseProb_orthonormal_proj σ Q hQ_orth hE

/-- Specialization of Lemma 3(1): `-⟨a_hat_j, z_ε(τ_j)⟩ ~ normalProb σ`. -/
lemma noiseProb_neg_center_dot_law {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K)
    {A : Set ℝ} (hA : MeasurableSet A) :
    noiseProb n M.σ ((fun ε =>
      -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' A) =
      normalProb M.σ A := by
  let v : Fin d → ℝ := M.U.mulVec (unitDir M j)
  let Q : Matrix (Fin n) (Fin 1) ℝ := fun i _ => -windowInsert M.hdn (M.τ j) v i
  have hQ_orth : Q.transpose * Q = 1 := by
    ext a b
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha hb
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    simp only [Matrix.one_apply, ↓reduceIte, Q, neg_mul_neg]
    change dotProduct (windowInsert M.hdn (M.τ j) v) (windowInsert M.hdn (M.τ j) v) = 1
    rw [dotProduct_windowInsert, ← l2NormSq_eq_dotProduct]
    have hUv : l2NormSq v = l2NormSq (unitDir M j) := by
      rw [l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct]
      dsimp only [v]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
        M.hU, Matrix.transpose_one, Matrix.one_mulVec]
    rw [hUv, ← l2Norm_sq, l2Norm_unitDir, one_pow]
  have hQ_eq : ∀ ε : Fin n → ℝ, (Q.transpose.mulVec ε) 0 =
      -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) := by
    intro ε
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply]
    simp only [Q, neg_mul, Finset.sum_neg_distrib]
    congr 1
    have hadj := dotProduct_windowInsert_right M.hdn (M.τ j) v ε
    change dotProduct (windowInsert M.hdn (M.τ j) v) ε =
      dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)
    rw [hadj]
    dsimp only [v, projectedVec]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  let E : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ => x 0) ⁻¹' A
  have hE : MeasurableSet E := (measurable_pi_apply (0 : Fin 1)) hA
  have hpre : (fun ε => -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' A =
      (fun ε => Q.transpose.mulVec ε) ⁻¹' E := by
    ext ε; simp [E, hQ_eq]
  rw [hpre, noiseProb_orthonormal_proj M.σ Q hQ_orth hE]
  have hE_pi : E = Set.univ.pi (fun _ : Fin 1 => A) := by
    ext x; simp only [E, Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun hx i => by rw [Fin.eq_zero i]; exact hx, fun h => h 0⟩
  rw [hE_pi, noiseProb, finPiProb_univ_pi _ (fun _ => A) (fun _ => hA)]
  simp

/-- Dimensionless localization margin `Δ_loc = ((1 - γ) μMin - σ √r) / (2 σ)`. -/
noncomputable def DeltaLoc {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℝ :=
  ((1 - shiftIncoherence M.U M.sMin) * M.μMin - M.σ * Real.sqrt r) / (2 * M.σ)

/-- Worst-case sidelobe count `N̄_side = min(m - K, 2 (d - 1) K)`. -/
def barNSide {n d r K : ℕ} (_M : LinearSubspaceModel n d r K) : ℕ :=
  min (n - d + 1 - K) (2 * (d - 1) * K)

/-- Worst-case pure-null count `N̄_null = (m - K) - N̄_side`. -/
def barNNull {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℕ :=
  (n - d + 1 - K) - barNSide M

/-- Explicit finite-sample localization failure bound `δ̄_loc` (Lemma 3(4)). -/
noncomputable def barDeltaLoc {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℝ :=
  if 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1 then
    min 1 (
      (K : ℝ) * stdNormalCDF (-DeltaLoc M) +
      (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
      (barNNull M : ℝ) *
        expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 / 2)))
  else 0

lemma barDeltaLoc_nonneg {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    0 ≤ barDeltaLoc M := by
  unfold barDeltaLoc
  split_ifs
  · exact le_min zero_le_one
      (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (stdNormalCDF_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le))
        (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le))
  · exact le_rfl

lemma barDeltaLoc_le_one {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    barDeltaLoc M ≤ 1 := by
  unfold barDeltaLoc
  split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

/-- Balanced localization failure event `E₁ᶜ` (empty in the exact degenerate cases `K = 0 ∨ d = 1
∨ K = m`). -/
noncomputable def locFailureEvent {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    Set (Fin n → ℝ) :=
  if 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1 then
    let c₁ := ((1 - shiftIncoherence M.U M.sMin) * M.μMin - M.σ * Real.sqrt r) / 2
    let c₂ := ((1 - shiftIncoherence M.U M.sMin) * M.μMin + M.σ * Real.sqrt r) / 2
    let c₃ := ((1 + shiftIncoherence M.U M.sMin) * M.μMin + M.σ * Real.sqrt r) / 2
    (⋃ j : Fin K, {ε | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)}) ∪
    (⋃ t ∈ sidelobeSet M, {ε | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)}) ∪
    (⋃ t ∈ pureNullSet M, {ε | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)})
  else ∅

lemma measurable_projectedVec {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) : Measurable (fun ε : Fin n → ℝ => projectedVec U hdn t ε) := by
  refine measurable_pi_iff.mpr fun l => ?_
  change Measurable (fun ε : Fin n → ℝ => ∑ k : Fin d, U k l * ε ⟨t.val + k.val, by omega⟩)
  exact measurable_finset_sum_real Finset.univ _ fun k _ =>
    measurable_const_mul_real (U k l) (measurable_pi_apply (⟨t.val + k.val, by omega⟩ : Fin n))

lemma measurable_l2Norm_projectedVec {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) : Measurable (fun ε : Fin n → ℝ => l2Norm (projectedVec U hdn t ε)) :=
  (measurable_of_continuous_fin_real
    (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).pow 2))).comp (measurable_projectedVec U hdn t)

lemma measurable_scoreMap {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) : Measurable (fun y : Fin n → ℝ => scoreMap U hdn y t) :=
  (measurable_of_continuous_fin_real (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).pow 2)).comp (measurable_projectedVec U hdn t)

lemma locFailureEvent_measurable {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    MeasurableSet (locFailureEvent M) := by
  unfold locFailureEvent
  split_ifs
  · refine ((MeasurableSet.iUnion fun j => ?_).union (MeasurableSet.iUnion fun t =>
      MeasurableSet.iUnion fun _ => ?_)).union
      (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_)
    · have hm :
        Measurable (fun ε : Fin n → ℝ =>
        -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) :=
        measurable_neg_real (measurable_finset_sum_real Finset.univ _ fun l _ =>
          measurable_const_mul_real (unitDir M j l)
            ((measurable_pi_apply l).comp (measurable_projectedVec M.U M.hdn (M.τ j))))
      exact hm (measurableSet_Ici_real _)
    · exact (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real _)
    · exact (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real _)
  · exact MeasurableSet.empty

/-- Unified localization implication covering both non-degenerate Lemma 1(4) and degenerate Lemma
1(5). -/
lemma locEvent_implies_greedy {n d r K : ℕ} (M : LinearSubspaceModel n d r K) {ε : Fin n → ℝ}
    (hloc : ε ∉ locFailureEvent M) :
    let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))
    trueSet M ⊆ L.toFinset ∧
    (∀ t ∈ L, t ∉ trueSet M →
      scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t) ∧
    (1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1 → K ≤ L.length ∧ (L.take K).toFinset = trueSet M) := by
  by_cases hnd : 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1
  · unfold locFailureEvent at hloc
    rw [ite_eq_left hnd] at hloc
    let c₁ := ((1 - shiftIncoherence M.U M.sMin) * M.μMin - M.σ * Real.sqrt r) / 2
    let c₂ := ((1 - shiftIncoherence M.U M.sMin) * M.μMin + M.σ * Real.sqrt r) / 2
    let c₃ := ((1 + shiftIncoherence M.U M.sMin) * M.μMin + M.σ * Real.sqrt r) / 2
    have hc12 : c₁ + c₂ ≤ (1 - shiftIncoherence M.U M.sMin) * M.μMin := by
      dsimp only [c₁, c₂]; linarith
    have hc13 : c₁ + c₃ ≤ M.μMin := by dsimp only [c₁, c₃]; linarith
    have hgood : (∀ j : Fin K, -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) < c₁) ∧
        (∀ t ∈ sidelobeSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₂) ∧
        (∀ t ∈ pureNullSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₃) := by
      refine ⟨fun j => ?_, fun t ht => ?_, fun t ht => ?_⟩
      · by_contra hge; push Not at hge
        exact hloc (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, hge⟩)))
      · by_contra hge; push Not at hge
        exact hloc (Or.inl (Or.inr (Set.mem_biUnion ht hge)))
      · by_contra hge; push Not at hge
        exact hloc (Or.inr (Set.mem_biUnion ht hge))
    have hL := greedyPeaks_localization M hc12 hc13 hgood
    refine ⟨?_, fun t ht hnot => (hL.2.2 t ht hnot).2, fun _ => ⟨hL.1, hL.2.1⟩⟩
    intro t ht
    rw [← hL.2.1, List.mem_toFinset] at ht
    exact List.mem_toFinset.mpr (List.mem_of_mem_take ht)
  · have hdeg : K = 0 ∨ K = n - d + 1 ∨ d = 1 := by
      have hKle : K ≤ n - d + 1 := by
        have hcard : K = (trueSet M).card := (trueSet_card M).symm
        have hsub : (trueSet M).card ≤ Fintype.card (Fin (n - d + 1)) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hsub
        omega
      have hd1 := M.hd
      omega
    have hD := greedyPeaks_degenerate_exact M hdeg ε
    exact ⟨hD.1, hD.2, fun h => absurd h hnd⟩

/-- Lemma 3(4): Explicit finite-sample localization failure probability bound `P(E₁ᶜ) ≤ δ̄_loc`. -/
lemma noiseProb_locFailureEvent_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    noiseProb n M.σ (locFailureEvent M) ≤ ENNReal.ofReal (barDeltaLoc M) := by
  by_cases hnd : 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1
  · unfold locFailureEvent barDeltaLoc
    rw [ite_eq_left hnd, ite_eq_left hnd]
    let c₁ := ((1 - shiftIncoherence M.U M.sMin) * M.μMin - M.σ * Real.sqrt r) / 2
    let c₂ := ((1 - shiftIncoherence M.U M.sMin) * M.μMin + M.σ * Real.sqrt r) / 2
    let c₃ := ((1 + shiftIncoherence M.U M.sMin) * M.μMin + M.σ * Real.sqrt r) / 2
    set E_cen : Set (Fin n → ℝ) :=
      ⋃ j : Fin K, {ε | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)}
    set E_side : Set (Fin n → ℝ) :=
      ⋃ t ∈ sidelobeSet M, {ε | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)}
    set E_null : Set (Fin n → ℝ) :=
      ⋃ t ∈ pureNullSet M, {ε | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)}
    have hm_cen_j : ∀ j : Fin K,
      MeasurableSet {ε : Fin n →
      ℝ | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)} :=
      fun j => (measurable_neg_real (measurable_finset_sum_real Finset.univ _ fun l _ =>
        measurable_const_mul_real (unitDir M j l)
          ((measurable_pi_apply l).comp (measurable_projectedVec M.U M.hdn (M.τ j)))))
        (measurableSet_Ici_real c₁)
    have hm_side_t : ∀ t : Fin (n - d + 1),
      MeasurableSet {ε : Fin n → ℝ | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
      fun t => (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real c₂)
    have hm_null_t : ∀ t : Fin (n - d + 1),
      MeasurableSet {ε : Fin n → ℝ | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
      fun t => (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real c₃)
    have hm_cen : MeasurableSet E_cen := MeasurableSet.iUnion hm_cen_j
    have hm_side : MeasurableSet E_side :=
      MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hm_side_t t
    have hm_null : MeasurableSet E_null :=
      MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hm_null_t t
    have hle1 : noiseProb n M.σ (E_cen ∪ E_side ∪ E_null) ≤ 1 :=
      (noiseProb n M.σ).le_one ((hm_cen.union hm_side).union hm_null)
    change noiseProb n M.σ (E_cen ∪ E_side ∪ E_null) ≤ _
    have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
      rcases le_total 1 x with h | h
      · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      · rw [min_eq_right h, min_eq_right (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    rw [hofmin]
    refine le_min hle1 ?_
    have hunion2 : ∀ A B : Set (Fin n → ℝ), MeasurableSet A → MeasurableSet B →
        noiseProb n M.σ (A ∪ B) ≤ noiseProb n M.σ A + noiseProb n M.σ B := by
      intro A B hA hB
      have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
      rw [hsp, (noiseProb n M.σ).union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
      gcongr; exact (noiseProb n M.σ).mono (hB.diff hA) hB Set.sdiff_subset
    have hcen_ub : noiseProb n M.σ E_cen ≤ ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M)) :=
      by
      have hbi : E_cen = ⋃ j ∈ (Finset.univ : Finset (Fin K)),
          {ε | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)} := by
            ext ε; simp [E_cen]
      rw [hbi]
      calc noiseProb n M.σ (⋃ j ∈ (Finset.univ : Finset (Fin K)), _)
          ≤ ∑ j : Fin K,
            noiseProb n M.σ {ε | c₁ ≤
            -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)} :=
            (noiseProb n M.σ).biUnion_finset_le Finset.univ _ fun j _ => hm_cen_j j
        _ = ∑ _j : Fin K, ENNReal.ofReal (stdNormalCDF (-DeltaLoc M)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hlaw := noiseProb_neg_center_dot_law M j (measurableSet_Ici_real c₁)
            change noiseProb n M.σ ((fun ε =>
              -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ici c₁) = _
            rw [hlaw, normalProb_Ici M.hσ c₁]
            have hc1_eq : -c₁ / M.σ = -DeltaLoc M := by
              dsimp only [c₁, DeltaLoc]; field_simp [ne_of_gt M.hσ]
            rw [hc1_eq, stdNormalCDF, ENNReal.ofReal_toReal
              (ne_top_of_le_ne_top ENNReal.one_ne_top
                (stdNormalProb.le_one (measurableSet_Iic_real _)))]
        _ = ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg K),
              ENNReal.ofReal_natCast]
    have hside_ub : noiseProb n M.σ E_side ≤
        ENNReal.ofReal (((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) :=
          by
      calc noiseProb n M.σ E_side
          ≤ ∑ t ∈ sidelobeSet M, noiseProb n M.σ {ε | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
            (noiseProb n M.σ).biUnion_finset_le (sidelobeSet M) _ fun t _ => hm_side_t t
        _ ≤ ∑ _t ∈ sidelobeSet M, ENNReal.ofReal (expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hm_l2 : MeasurableSet {w : Fin r → ℝ | c₂ ≤ l2Norm w} :=
              (measurable_of_continuous_fin_real
                (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
                (continuous_apply i).pow 2))) (measurableSet_Ici_real c₂)
            have hlaw := noiseProb_projectedVec_law M.U M.hU M.hdn M.σ t hm_l2
            change noiseProb n M.σ ((fun ε =>
              projectedVec M.U M.hdn t ε) ⁻¹' {w | c₂ ≤ l2Norm w}) ≤ _
            rw [hlaw]
            have hc2_eq : c₂ / M.σ - Real.sqrt r = DeltaLoc M := by
              dsimp only [c₂, DeltaLoc]; field_simp [ne_of_gt M.hσ]; ring
            simpa only [hc2_eq] using noiseProb_l2Norm_ge_le M.hr M.hσ c₂
        _ = ENNReal.ofReal (((sidelobeSet M).card : ℝ) *
          expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
    have hnull_ub : noiseProb n M.σ E_null ≤
        ENNReal.ofReal (((pureNullSet M).card : ℝ) *
          expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 /
            2))) := by
      calc noiseProb n M.σ E_null
          ≤ ∑ t ∈ pureNullSet M, noiseProb n M.σ {ε | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
            (noiseProb n M.σ).biUnion_finset_le (pureNullSet M) _ fun t _ => hm_null_t t
        _ ≤ ∑ _t ∈ pureNullSet M,
          ENNReal.ofReal (expReal (-((max (DeltaLoc M +
          shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 / 2))) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hm_l2 : MeasurableSet {w : Fin r → ℝ | c₃ ≤ l2Norm w} :=
              (measurable_of_continuous_fin_real
                (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
                (continuous_apply i).pow 2))) (measurableSet_Ici_real c₃)
            have hlaw := noiseProb_projectedVec_law M.U M.hU M.hdn M.σ t hm_l2
            change noiseProb n M.σ ((fun ε =>
              projectedVec M.U M.hdn t ε) ⁻¹' {w | c₃ ≤ l2Norm w}) ≤ _
            rw [hlaw]
            have hc3_eq : c₃ / M.σ - Real.sqrt r =
              DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ := by
              dsimp only [c₃, DeltaLoc]; field_simp [ne_of_gt M.hσ]; ring
            simpa only [hc3_eq] using noiseProb_l2Norm_ge_le M.hr M.hσ c₃
        _ = ENNReal.ofReal (((pureNullSet M).card : ℝ) *
              expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 /
                2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
    -- Replace `(|S_side|, |S_null|)` by `(barNSide M, barNNull M)` using `e_null ≤ e_side`
    have hcard_sum : (sidelobeSet M).card + (pureNullSet M).card = n - d + 1 - K :=
      sidelobe_pureNull_card_sum M
    have hside_le : (sidelobeSet M).card ≤ barNSide M := sidelobeSet_card_le M
    have hbar_sum : barNSide M + barNNull M = n - d + 1 - K := by
      unfold barNNull barNSide; omega
    have hγ_nn : 0 ≤ shiftIncoherence M.U M.sMin := shiftIncoherence_nonneg M.U M.sMin
    have hexp_le :
      expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 / 2)) ≤
        expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) := by
      apply expReal_mono
      have hge : max (DeltaLoc M) 0 ≤
        max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0 :=
        max_le_max_right 0 (by linarith [div_nonneg (mul_nonneg hγ_nn M.hμ_min.le) M.hσ.le])
      have hsq : (max (DeltaLoc M) 0) ^ 2 ≤
        (max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) hge 2
      linarith
    have hswap_real : ((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
        ((pureNullSet M).card : ℝ) *
          expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 / 2)) ≤
        (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
        (barNNull M : ℝ) *
          expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 /
          2)) := by
      have hdiff_nat : ((barNSide M : ℝ) - ((sidelobeSet M).card : ℝ)) =
          ((pureNullSet M).card : ℝ) - (barNNull M : ℝ) := by
        have h1 : ((sidelobeSet M).card : ℝ) + ((pureNullSet M).card : ℝ) =
          ((n - d + 1 - K : ℕ) : ℝ) := by
          exact_mod_cast hcard_sum
        have h2 : (barNSide M : ℝ) + (barNNull M : ℝ) = ((n - d + 1 - K : ℕ) : ℝ) := by
          exact_mod_cast hbar_sum
        linarith
      have hdiff_nn : 0 ≤ (barNSide M : ℝ) - ((sidelobeSet M).card : ℝ) := by
        have : ((sidelobeSet M).card : ℝ) ≤ (barNSide M : ℝ) := by exact_mod_cast hside_le
        linarith
      have hmul := mul_le_mul_of_nonneg_left hexp_le hdiff_nn
      have hmul2 : ((pureNullSet M).card : ℝ) *
        expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 / 2)) -
          (barNNull M : ℝ) *
            expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 /
            2)) ≤
          (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) -
          ((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) := by
        rw [← sub_mul, ← sub_mul, ← hdiff_nat]; exact hmul
      linarith
    calc noiseProb n M.σ (E_cen ∪ E_side ∪ E_null)
        ≤ noiseProb n M.σ (E_cen ∪ E_side) + noiseProb n M.σ E_null :=
          hunion2 _ _ (hm_cen.union hm_side) hm_null
      _ ≤ noiseProb n M.σ E_cen + noiseProb n M.σ E_side + noiseProb n M.σ E_null :=
          add_le_add_left (hunion2 _ _ hm_cen hm_side) _
      _ ≤ ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M)) +
          ENNReal.ofReal (((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) +
          ENNReal.ofReal (((pureNullSet M).card : ℝ) *
            expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 /
              2))) :=
          add_le_add (add_le_add hcen_ub hside_ub) hnull_ub
      _ = ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M) +
            (((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
             ((pureNullSet M).card : ℝ) *
               expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 /
                 2)))) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le)
            (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le),
            ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (stdNormalCDF_nonneg _))
              (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le)
                (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le))]
      _ ≤ ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M) +
            (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
            (barNNull M : ℝ) *
              expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.sMin * M.μMin / M.σ) 0) ^ 2 /
                2))) := by
          apply ENNReal.ofReal_le_ofReal; linarith
  · unfold locFailureEvent barDeltaLoc
    rw [ite_eq_right hnd, ite_eq_right hnd, (noiseProb n M.σ).empty, ENNReal.ofReal_zero]

/-! ## Section 7C: Lemma 4 — Null Block-Max Calibration, Continuity, Bijection, Block-Tail
Domination & Threshold Bounds -/

/-- Length-`d` subwindow at shift `t : Fin d` inside a canonical length-`(2d - 1)` null block. -/
def blockWindow (d : ℕ) (hd : 1 ≤ d) (t : Fin d) (z : Fin (2 * d - 1) → ℝ) : Fin d → ℝ :=
  fun k => z ⟨t.val + k.val, by omega⟩

/-- Projected `r`-vector at shift `t : Fin d` inside a canonical length-`(2d - 1)` null block. -/
def blockProj {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (t : Fin d)
    (z : Fin (2 * d - 1) → ℝ) : Fin r → ℝ :=
  U.transpose.mulVec (blockWindow d hd t z)

/-- Mode A canonical block-max score `Z_A(z) = max_{t ∈ Fin d} ‖Uᵀ z_{t:t+d-1}‖₂²`. -/
noncomputable def blockScoreA {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun t : Fin d => l2NormSq (blockProj U hd t z))

/-- Mode B canonical block-max coordinate surrogate `Z_B(z) = max_{t ∈ Fin d} r max_{ℓ ∈ Fin r}
(Uᵀ z_{t:t+d-1})_ℓ²`. -/
noncomputable def blockScoreB {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun t : Fin d =>
    (r : ℝ) *
      Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r => (blockProj U hd t z l) ^ 2))

/-- Unified block-max calibration statistic `Z(z)` for Mode A or Mode B. -/
noncomputable def blockMaxScore (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (z : Fin (2 * d - 1) → ℝ) : ℝ :=
  match mode with
  | .scoreMax => blockScoreA U hd z
  | .coordMax => blockScoreB U hr hd z

/-- Exact calibrated null block-max p-value `p(u) = P(Z > u)` on `N(0, σ² I_{2d - 1})`. -/
noncomputable def nullPValue (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ : ℝ) (u : ℝ) : ℝ :=
  (noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z}).toReal

lemma blockScoreA_nonneg {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : 0 ≤ blockScoreA U hd z :=
  (l2NormSq_nonneg _).trans (Finset.le_sup' (fun t : Fin d =>
    l2NormSq (blockProj U hd t z)) (Finset.mem_univ ⟨0, hd⟩))

lemma blockScoreA_le_blockScoreB {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : blockScoreA U hd z ≤ blockScoreB U hr hd z := by
  unfold blockScoreA blockScoreB
  refine Finset.sup'_le _ _ fun t _ => ?_
  have ht : l2NormSq (blockProj U hd t z) ≤
      (r : ℝ) *
        Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r =>
        (blockProj U hd t z l) ^ 2) := by
    unfold l2NormSq
    calc ∑ l : Fin r, (blockProj U hd t z l) ^ 2
        ≤ ∑ _l : Fin r,
          Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l' : Fin r =>
          (blockProj U hd t z l') ^ 2) :=
          Finset.sum_le_sum fun l _ =>
            Finset.le_sup' (fun l' : Fin r => (blockProj U hd t z l') ^ 2) (Finset.mem_univ l)
      _ = (r : ℝ) *
        Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l' : Fin r =>
        (blockProj U hd t z l') ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact ht.trans (Finset.le_sup' (fun t' : Fin d =>
    (r : ℝ) *
      Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r =>
      (blockProj U hd t' z l) ^ 2)) (Finset.mem_univ t))

lemma blockMaxScore_nonneg (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (z : Fin (2 * d - 1) → ℝ) : 0 ≤ blockMaxScore mode U hr hd z := by
  cases mode
  · exact blockScoreA_nonneg U hd z
  · exact (blockScoreA_nonneg U hd z).trans (blockScoreA_le_blockScoreB U hr hd z)

lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → α → ℝ) (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous (fun x => I.sup' hI (fun i => f i x)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact absurd hI Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have heq : (fun x => (insert a s).sup' hI (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hs (fun i => f i x)) := by
        ext x; exact Finset.sup'_insert hs _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max (ih hs fun i hi =>
        hf i (Finset.mem_insert_of_mem hi))
    · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs'
      have heq : (fun x => (insert a ∅ : Finset ι).sup' hI (fun i => f i x)) = f a := by
        ext x; simp
      rw [heq]; exact hf a (Finset.mem_insert_self a ∅)

lemma blockProj_continuous {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤
  d) (t : Fin d) (l : Fin r) :
    Continuous (fun z : Fin (2 * d - 1) → ℝ => blockProj U hd t z l) := by
  change Continuous (fun z : Fin (2 * d - 1) → ℝ =>
    ∑ k : Fin d, U k l * z ⟨t.val + k.val, by omega⟩)
  exact continuous_finsetSum Finset.univ fun k _ =>
    continuous_const.mul (continuous_apply (⟨t.val + k.val, by omega⟩ : Fin (2 * d - 1)))

lemma blockMaxScore_continuous (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) : Continuous (blockMaxScore mode U hr hd) := by
  cases mode
  · exact continuous_finset_sup' Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ _ fun t _ =>
      continuous_finsetSum Finset.univ fun l _ => (blockProj_continuous U hd t l).pow 2
  · exact continuous_finset_sup' Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ _ fun t _ =>
      continuous_const.mul (continuous_finset_sup' Finset.univ ⟨⟨0, hr⟩,
        Finset.mem_univ _⟩ _ fun l _ =>
        (blockProj_continuous U hd t l).pow 2)

lemma blockMaxScore_measurable (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) : Measurable (blockMaxScore mode U hr hd) :=
  measurable_of_continuous_fin_real (blockMaxScore_continuous mode U hr hd)

lemma finset_sup'_const_mul {ι : Type*} (I : Finset ι) (hI : I.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → ℝ) : I.sup' hI (fun i => c * g i) = c * I.sup' hI g := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi => mul_le_mul_of_nonneg_left (Finset.le_sup' g hi) hc
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hI g
    rw [heq]; exact Finset.le_sup' (fun i => c * g i) hi₀

lemma blockMaxScore_smul (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (c : ℝ) (z : Fin (2 * d - 1) → ℝ) :
    blockMaxScore mode U hr hd (fun i => c * z i) = c ^ 2 * blockMaxScore mode U hr hd z := by
  have hproj : ∀ t l, blockProj U hd t (fun i => c * z i) l = c * blockProj U hd t z l := by
    intro t l
    simp only [blockProj, blockWindow, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  cases mode
  · dsimp only [blockMaxScore, blockScoreA]
    have hrew : (fun t : Fin d => l2NormSq (blockProj U hd t (fun i => c * z i))) =
        fun t : Fin d => c ^ 2 * l2NormSq (blockProj U hd t z) := by
      funext t; unfold l2NormSq; simp_rw [hproj, mul_pow, ← Finset.mul_sum]
    rw [hrew]
    exact finset_sup'_const_mul _ _ (sq_nonneg c) (fun t => l2NormSq (blockProj U hd t z))
  · dsimp only [blockMaxScore, blockScoreB]
    have hrew : (fun t : Fin d => (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          (fun l : Fin r => (blockProj U hd t (fun i => c * z i) l) ^ 2)) =
        fun t : Fin d => c ^ 2 * ((r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          (fun l : Fin r => (blockProj U hd t z l) ^ 2)) := by
      funext t
      have h1 : (fun l : Fin r => (blockProj U hd t (fun i => c * z i) l) ^ 2) =
          fun l : Fin r => c ^ 2 * (blockProj U hd t z l) ^ 2 := by
        funext l; rw [hproj, mul_pow]
      rw [h1]
      have h2 := finset_sup'_const_mul Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (sq_nonneg c) (fun l : Fin r => (blockProj U hd t z l) ^ 2)
      exact (congrArg ((r : ℝ) * ·) h2).trans (by ring)
    rw [hrew]
    exact finset_sup'_const_mul _ _ (sq_nonneg c)
      (fun t => (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun l : Fin r => (blockProj U hd t z l) ^ 2))

lemma normalProb_sq_eq_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    normalProb σ {x : ℝ | x ^ 2 = y} = 0 := by
  by_cases hy : y < 0
  · have hemp : {x : ℝ | x ^ 2 = y} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg x]
    rw [hemp, (normalProb σ).empty]
  · push Not at hy
    have hsub : {x : ℝ | x ^ 2 = y} ⊆ ({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      have hsq : x ^ 2 = (Real.sqrt y) ^ 2 := by rw [hx, Real.sq_sqrt hy]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hm1 : MeasurableSet {x : ℝ | x ^ 2 = y} :=
      (measurable_of_continuous_borel (continuous_pow 2)) (measurableSet_singleton_real y)
    have hm2 : MeasurableSet (({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y}) :=
      (measurableSet_singleton_real _).union (measurableSet_singleton_real _)
    apply le_antisymm _ (zero_le)
    have hu : normalProb σ (({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y}) ≤
        normalProb σ {Real.sqrt y} + normalProb σ {-Real.sqrt y} := by
      have hsp : ({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y} =
          {Real.sqrt y} ∪ ({-Real.sqrt y} \ {Real.sqrt y}) := by
        ext x; by_cases hx : x ∈ ({Real.sqrt y} : Set ℝ) <;> simp [hx]
      rw [hsp, (normalProb σ).union_disjoint (measurableSet_singleton_real _)
        ((measurableSet_singleton_real _).diff (measurableSet_singleton_real _))
          disjoint_sdiff_self_right]
      gcongr;
        exact (normalProb σ).mono
        ((measurableSet_singleton_real _).diff (measurableSet_singleton_real _))
        (measurableSet_singleton_real _) Set.sdiff_subset
    calc normalProb σ {x : ℝ | x ^ 2 = y}
        ≤ normalProb σ (({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y}) :=
          (normalProb σ).mono hm1 hm2 hsub
      _ ≤ normalProb σ {Real.sqrt y} + normalProb σ {-Real.sqrt y} := hu
      _ = 0 := by rw [normalProb_singleton hσ, normalProb_singleton hσ, add_zero]

lemma noiseProb_l2NormSq_eq_zero {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    noiseProb r σ {w : Fin r → ℝ | l2NormSq w = u} = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change (prodProb (normalProb σ) (noiseProb r' σ))
    ((fun p : ℝ × (Fin r' → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) ⁻¹' {w | l2NormSq w = u}) = 0
  let A : Set (ℝ × (Fin r' → ℝ)) :=
    (fun p => Fin.cons (α := fun _ => ℝ) p.1 p.2) ⁻¹' {w | l2NormSq w = u}
  have hAm : MeasurableSet A := by
    have hcons_m : Measurable (fun p : ℝ × (Fin r' → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) :=
      measurable_pi_iff.mpr fun i =>
        Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i
    exact hcons_m ((measurable_of_continuous_fin_real (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).pow 2)) (measurableSet_singleton_real u))
  have hswap : prodProb (normalProb σ) (noiseProb r' σ) A =
      probExpect (noiseProb r' σ) (fun rest => normalProb σ {x : ℝ | (x, rest) ∈ A}) :=
    prodProb_symm (normalProb σ) (noiseProb r' σ) hAm
  rw [hswap]
  have hzero : (fun rest : Fin r' → ℝ => normalProb σ {x : ℝ | (x, rest) ∈ A}) = fun _ => 0 := by
    funext rest
    have hset : {x : ℝ | (x, rest) ∈ A} = {x : ℝ | x ^ 2 = u - l2NormSq rest} := by
      ext x
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, l2NormSq, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      constructor <;> intro h <;> linarith
    rw [hset, normalProb_sq_eq_zero hσ]
  rw [hzero, probExpect_const _ 0 (zero_le)]

lemma noiseProb_blockProj_law {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (hd : 1 ≤ d) (σ : ℝ) (t : Fin d) {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    noiseProb (2 * d - 1) σ ((fun z => blockProj U hd t z) ⁻¹' E) = noiseProb r σ E := by
  have hd2 : d ≤ 2 * d - 1 := by omega
  let t' : Fin ((2 * d - 1) - d + 1) := ⟨t.val, by omega⟩
  have heq : ∀ z : Fin (2 * d - 1) → ℝ, blockProj U hd t z = projectedVec U hd2 t' z := by
    intro z; funext l
    simp only [blockProj, blockWindow, projectedVec, windowExtract, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, t']
  have hpre : (fun z => blockProj U hd t z) ⁻¹' E = (fun z => projectedVec U hd2 t' z) ⁻¹' E := by
    ext z; simp [heq]
  rw [hpre]
  exact noiseProb_projectedVec_law U hU hd2 σ t' hE

lemma noiseProb_blockProj_coord_law {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose *
  U = 1)
    (hd : 1 ≤ d) (σ : ℝ) (t : Fin d) (l : Fin r) {A : Set ℝ} (hA : MeasurableSet A) :
    noiseProb (2 * d - 1) σ ((fun z => blockProj U hd t z l) ⁻¹' A) = normalProb σ A := by
  let E : Set (Fin r → ℝ) := (fun w : Fin r → ℝ => w l) ⁻¹' A
  have hE : MeasurableSet E := (measurable_pi_apply l) hA
  have hpre : (fun z => blockProj U hd t z l) ⁻¹' A = (fun z => blockProj U hd t z) ⁻¹' E := rfl
  rw [hpre, noiseProb_blockProj_law U hU hd σ t hE]
  have hE_pi : E = Set.univ.pi (fun j : Fin r => if j = l then A else Set.univ) := by
    ext w; simp only [E, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hw j; split_ifs with hj
      · rwa [hj]
      · trivial
    · intro h; simpa using h l
  rw [hE_pi, noiseProb,
    finPiProb_univ_pi _ _ (fun j => by
      split_ifs
      · exact hA
      · exact MeasurableSet.univ)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), ite_eq_left rfl]
  have hrest : ∏ j ∈ Finset.univ.erase l, normalProb σ (if j = l then A else Set.univ) = 1 :=
    Finset.prod_eq_one fun j hj =>
      by rw [ite_eq_right (Finset.ne_of_mem_erase hj), (normalProb σ).univ]
  rw [hrest, mul_one]


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
