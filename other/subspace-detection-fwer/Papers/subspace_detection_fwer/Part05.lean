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

public import Papers.subspace_detection_fwer.Part04

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 5)

Part 5 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

lemma isUnitMeasurable_min_one_div_two_pow {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} (K : ℕ)
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))) := by
  have hnz := ennreal_two_pow_ne_zero K
  have hnt := ennreal_two_pow_ne_top K
  refine ⟨fun _ => min_le_left _ _, fun c => ?_, fun c => ?_⟩
  · by_cases hc1 : c ≤ 1
    · have : {x | c ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) ≤ f x} :=
        by
        ext x; simp only [Set.mem_ofPred_eq, le_min_iff, hc1, true_and]
        exact ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)
      rw [this]; exact hm1 _
    · have : {x | c ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (min_le_left _ _) (not_le.mp hc1)
      rw [this]; exact MeasurableSet.empty
  · by_cases hc1 : c < 1
    · have : {x | c < min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) < f x} :=
        by
        ext x; simp only [Set.mem_ofPred_eq, lt_min_iff, hc1, true_and]
        exact ENNReal.lt_div_iff_mul_lt (Or.inl hnz) (Or.inl hnt)
      rw [this]; exact hm2 _
    · have : {x | c < min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (min_le_left _ _) (not_lt.mp hc1)
      rw [this]; exact MeasurableSet.empty

lemma ofReal_measurable_level_sets {α : Type*} [MeasurableSpace α] {h : α → ℝ} (hh : Measurable h) :
    (∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ ENNReal.ofReal (h x)}) ∧
    (∀ c : ℝ≥0∞, MeasurableSet {x | c < ENNReal.ofReal (h x)}) := by
  constructor
  · intro c
    by_cases hc0 : c = 0
    · subst hc0; simp
    · by_cases hct : c = ⊤
      · subst hct
        have : {x | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (h x)} = ∅ := by
          ext x; simp [top_le_iff, ENNReal.ofReal_ne_top]
        rw [this]; exact MeasurableSet.empty
      · have heq : {x | c ≤ ENNReal.ofReal (h x)} = h ⁻¹' Set.Ici c.toReal := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
          constructor
          · intro hle
            by_contra hlt; push Not at hlt
            have := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hc0 hct)).mpr hlt
            rw [ENNReal.ofReal_toReal hct] at this
            exact not_lt_of_ge hle this
          · intro hge
            rw [← ENNReal.ofReal_toReal hct]
            exact ENNReal.ofReal_le_ofReal hge
        rw [heq]; exact hh (measurableSet_Ici_real c.toReal)
  · intro c
    by_cases hct : c = ⊤
    · subst hct; simp
    · have heq : {x | c < ENNReal.ofReal (h x)} = h ⁻¹' Set.Ioi c.toReal := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        constructor
        · intro hlt
          by_contra hle; push Not at hle
          have := ENNReal.ofReal_le_ofReal hle
          rw [ENNReal.ofReal_toReal hct] at this
          exact not_le_of_gt hlt this
        · intro hgt
          have hpos : 0 < h x := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
          rw [← ENNReal.ofReal_toReal hct]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgt
      rw [heq]; exact hh (measurableSet_Ioi_real c.toReal)

/-- For a function bounded by `2^K₀`, `nnIntegral` collapses to a single `probExpect`. -/
lemma nnIntegral_eq_of_le_pow {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} {K₀ : ℕ}
    (hle : ∀ x, f x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    nnIntegral μ f = ((2 ^ K₀ : ℕ) : ℝ≥0∞) * probExpect μ (fun x => f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :=
      by
  have hg0 : IsUnitMeasurable (fun x => f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow hle hm1 hm2
  have hmin0 : (fun x => min 1 (f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞))) = fun x =>
    f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by
    ext x; exact min_eq_right (hg0.1 x)
  unfold nnIntegral
  apply le_antisymm
  · refine iSup_le fun K => ?_
    by_cases hK : K ≤ K₀
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
      have hmK := isUnitMeasurable_min_one_div_two_pow K hm1 hm2
      have hpoint : ∀ x, min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) ≤
          f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞) := by
        intro x
        calc min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)
            ≤ (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) :=
              ENNReal.div_le_div_right (min_le_right _ _) _
          _ = f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞) := by
              rw [ennreal_div_div_nat (f x) (pow_ne_zero K (by norm_num)) (pow_ne_zero d (by
                norm_num)),
                ← pow_add]
      have hdiv_m :
        IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)) :=
        isUnitMeasurable_div_two_pow (fun x => (hmK.1 x).trans (by
          exact_mod_cast Nat.one_le_two_pow))
          (fun c => hmK.2.1 c) (fun c => hmK.2.2 c)
      calc ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))
          = ((2 ^ K : ℕ) : ℝ≥0∞) * (((2 ^ d : ℕ) : ℝ≥0∞) *
              probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞))) :=
                by
            rw [probExpect_div_two_pow μ d hmK]
        _ = ((2 ^ (K + d) : ℕ) : ℝ≥0∞) *
              probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)) :=
                by
            rw [← mul_assoc, ← Nat.cast_mul, ← pow_add]
        _ ≤ ((2 ^ (K + d) : ℕ) : ℝ≥0∞) *
          probExpect μ (fun x => f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞)) := by
            gcongr; exact probExpect_mono μ hdiv_m hg0 hpoint
    · push Not at hK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK.le
      have hminK : (fun x => min 1 (f x / ((2 ^ (K₀ + d) : ℕ) : ℝ≥0∞))) =
          fun x => (f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) := by
        ext x
        have hle1 : f x / ((2 ^ (K₀ + d) : ℕ) : ℝ≥0∞) ≤ 1 := by
          refine ENNReal.div_le_of_le_mul ?_
          rw [one_mul]
          exact (hle x).trans (by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right K₀ d))
        rw [min_eq_right hle1, pow_add,
          ennreal_div_div_nat (f x) (pow_ne_zero K₀ (by norm_num)) (pow_ne_zero d (by norm_num))]
      rw [hminK, pow_add, Nat.cast_mul, mul_assoc, probExpect_div_two_pow μ d hg0]
  · rw [← hmin0]
    exact le_iSup (fun K : ℕ =>
      ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))) K₀

/-- Almost-everywhere agreement implies equal `probExpect`. -/
lemma probExpect_congr_ae {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    {S : Set α} (hS : MeasurableSet S) (hSc : μ Sᶜ = 0) (heq : ∀ x ∈ S, f x = g x) :
    probExpect μ f = probExpect μ g := by
  have hL : ∀ n, dyadicL n μ f = dyadicL n μ g := by
    intro n
    unfold dyadicL
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    let A := {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}
    let B := {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x}
    have hAm : MeasurableSet A := hf.2.1 _
    have hBm : MeasurableSet B := hg.2.1 _
    have hAB : A ∩ S = B ∩ S := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A, B]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [← heq x h2], h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [heq x h2], h2⟩
    have hsplitA : μ A = μ (A ∩ S) := by
      have hsp : A = (A ∩ S) ∪ (A ∩ Sᶜ) := by ext x; by_cases hx : x ∈ S <;> simp
      conv_lhs => rw [hsp]
      rw [μ.union_disjoint (hAm.inter hS) (hAm.inter hS.compl)
        (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
      have h0 : μ (A ∩ Sᶜ) = 0 :=
        le_antisymm ((μ.mono (hAm.inter hS.compl) hS.compl Set.inter_subset_right).trans_eq hSc)
          (zero_le)
      rw [h0, add_zero]
    have hsplitB : μ B = μ (B ∩ S) := by
      have hsp : B = (B ∩ S) ∪ (B ∩ Sᶜ) := by ext x; by_cases hx : x ∈ S <;> simp
      conv_lhs => rw [hsp]
      rw [μ.union_disjoint (hBm.inter hS) (hBm.inter hS.compl)
        (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
      have h0 : μ (B ∩ Sᶜ) = 0 :=
        le_antisymm ((μ.mono (hBm.inter hS.compl) hS.compl Set.inter_subset_right).trans_eq hSc)
          (zero_le)
      rw [h0, add_zero]
    rw [hsplitA, hsplitB, hAB]
  unfold probExpect; exact iSup_congr hL

lemma nnIntegral_congr_ae {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞}
    (hf1 : ∀ c, MeasurableSet {x | c ≤ f x}) (hf2 : ∀ c, MeasurableSet {x | c < f x})
    (hg1 : ∀ c, MeasurableSet {x | c ≤ g x}) (hg2 : ∀ c, MeasurableSet {x | c < g x})
    {S : Set α} (hS : MeasurableSet S) (hSc : μ Sᶜ = 0) (heq : ∀ x ∈ S, f x = g x) :
    nnIntegral μ f = nnIntegral μ g := by
  unfold nnIntegral
  refine iSup_congr fun K => ?_
  congr 1
  exact probExpect_congr_ae μ (isUnitMeasurable_min_one_div_two_pow K hf1 hf2)
    (isUnitMeasurable_min_one_div_two_pow K hg1 hg2) hS hSc fun x hx => by rw [heq x hx]

lemma nnIntegral_mono {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞}
    (hf1 : ∀ c, MeasurableSet {x | c ≤ f x}) (hf2 : ∀ c, MeasurableSet {x | c < f x})
    (hg1 : ∀ c, MeasurableSet {x | c ≤ g x}) (hg2 : ∀ c, MeasurableSet {x | c < g x})
    (hle : ∀ x, f x ≤ g x) :
    nnIntegral μ f ≤ nnIntegral μ g := by
  unfold nnIntegral
  refine iSup_le fun K => le_trans ?_ (le_iSup _ K)
  gcongr
  exact probExpect_mono μ (isUnitMeasurable_min_one_div_two_pow K hf1 hf2)
    (isUnitMeasurable_min_one_div_two_pow K hg1 hg2) fun x =>
      min_le_min_left 1 (ENNReal.div_le_div_right (hle x) _)

lemma nnIntegral_zero {α : Type*} [MeasurableSpace α] (μ : ProbMeas α) :
    nnIntegral μ (fun _ => 0) = 0 := by
  rw [nnIntegral_eq_of_le_pow (K₀ :=
    0) μ (fun _ => zero_le) (fun c => by by_cases h : c = 0 <;> simp [h])
    (fun c => by simp)]
  simp [probExpect_const μ 0 (zero_le)]

lemma nnIntegral_const_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {c : ℝ} (_hc : 0 ≤ c) :
    nnIntegral μ (fun _ => ENNReal.ofReal c) = ENNReal.ofReal c := by
  obtain ⟨K, hK⟩ := exists_nat_ge c
  have hle : c ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hle_e : ENNReal.ofReal c ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hle
  have hm := ofReal_measurable_level_sets (h := fun _ : α => c) measurable_const
  rw [nnIntegral_eq_of_le_pow (K₀ := K) μ (fun _ => hle_e) hm.1 hm.2]
  have hd_le : ENNReal.ofReal c / ((2 ^ K : ℕ) : ℝ≥0∞) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hle_e)
  rw [probExpect_const μ _ hd_le, mul_comm,
    ENNReal.div_mul_cancel (ennreal_two_pow_ne_zero K) (ennreal_two_pow_ne_top K)]

lemma nnIntegral_add_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (_hM : 0 ≤ M) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_le : ∀ x, f x ≤ M) (hg_le : ∀ x, g x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (f x + g x)) =
      nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
      nnIntegral μ (fun x => ENNReal.ofReal (g x)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * M)
  have h2K : 2 * M ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hmf := ofReal_measurable_level_sets hf
  have hmg := ofReal_measurable_level_sets hg
  have hmfg := ofReal_measurable_level_sets (measurable_add_real hf hg)
  have hfK : ∀ x, ENNReal.ofReal (f x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hf_le x])
  have hgK : ∀ x, ENNReal.ofReal (g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hg_le x])
  have hfgK : ∀ x, ENNReal.ofReal (f x + g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hf_le x, hg_le x])
  rw [nnIntegral_eq_of_le_pow (K₀ := K) μ hfgK hmfg.1 hmfg.2,
      nnIntegral_eq_of_le_pow (K₀ := K) μ hfK hmf.1 hmf.2,
      nnIntegral_eq_of_le_pow (K₀ := K) μ hgK hmg.1 hmg.2, ← mul_add]
  congr 1
  have hfun : (fun x => ENNReal.ofReal (f x + g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) =
      fun x => ENNReal.ofReal (f x) / ((2 ^ K : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_add (hf_nn x) (hg_nn x), ENNReal.add_div]
  rw [hfun]
  refine probExpect_add_of_le_one μ (isUnitMeasurable_div_two_pow hfK hmf.1 hmf.2)
    (isUnitMeasurable_div_two_pow hgK hmg.1 hmg.2) fun x => ?_
  rw [← ENNReal.add_div, ← ENNReal.ofReal_add (hf_nn x) (hg_nn x)]
  exact ENNReal.div_le_of_le_mul (by simpa using hfgK x)

lemma nnIntegral_finset_sum_ofReal {α ι : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (I : Finset ι) (f : ι → α → ℝ)
    (hm : ∀ i ∈ I, Measurable (f i))
    (hnn : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hbdd : ∀ i ∈ I, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f i x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (∑ i ∈ I, f i x)) =
      ∑ i ∈ I, nnIntegral μ (fun x => ENNReal.ofReal (f i x)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using nnIntegral_zero μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hms : Measurable (fun x => ∑ i ∈ s, f i x) :=
      measurable_finset_sum_real s f fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hnns : ∀ x, 0 ≤ ∑ i ∈ s, f i x := fun x =>
      Finset.sum_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi) x
    obtain ⟨Ma, hMa, hfa⟩ := hbdd a (Finset.mem_insert_self a s)
    have hMs : ∃ Ms : ℝ, 0 ≤ Ms ∧ ∀ x, ∑ i ∈ s, f i x ≤ Ms := by
      refine ⟨∑ i ∈ s, if h : i ∈ s then (hbdd i (Finset.mem_insert_of_mem h)).choose else 0,
        Finset.sum_nonneg fun i hi =>
          by rw [dite_eq_left hi]; exact (hbdd i (Finset.mem_insert_of_mem hi)).choose_spec.1,
        fun x => Finset.sum_le_sum fun i hi => by
          rw [dite_eq_left hi]; exact (hbdd i (Finset.mem_insert_of_mem hi)).choose_spec.2 x⟩
    obtain ⟨Ms, hMs0, hfs⟩ := hMs
    rw [nnIntegral_add_ofReal μ (hm a (Finset.mem_insert_self a s)) hms (M := max Ma Ms)
      (le_max_of_le_left hMa) (hnn a (Finset.mem_insert_self a s)) hnns
      (fun x => (hfa x).trans (le_max_left _ _)) (fun x => (hfs x).trans (le_max_right _ _)),
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
         (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
         (fun i hi => hbdd i (Finset.mem_insert_of_mem hi))]

lemma nnIntegral_const_mul_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {c : ℝ} (hc : 0 ≤ c) {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) =
      ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
  -- First prove for dyadic rationals `m / 2^k`
  have hnat : ∀ m : ℕ, nnIntegral μ (fun x => ENNReal.ofReal ((m : ℝ) * f x)) =
      (m : ℝ≥0∞) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
    intro m
    induction m with
    | zero => simpa using nnIntegral_zero μ
    | succ m ih =>
      have heq : (fun x => ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * f x)) =
          fun x => ENNReal.ofReal ((m : ℝ) * f x + f x) := by
        ext x; congr 1; push_cast; ring
      rw [heq,
        nnIntegral_add_ofReal μ (measurable_const_mul_real (m : ℝ) hf) hf (M :=
        ((m + 1 : ℕ) : ℝ) * M)
        (by positivity) (fun x => mul_nonneg (Nat.cast_nonneg m) (hf_nn x)) hf_nn
        (fun x => by
          have : (m : ℝ) * f x ≤ ((m + 1 : ℕ) : ℝ) * M := by
            exact mul_le_mul (by exact_mod_cast Nat.le_succ m) (hf_le x) (hf_nn x) (by positivity)
          exact this)
        (fun x => by
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith [hf_le x]),
        ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hdiv2 : ∀ (k : ℕ) (g : α → ℝ) (_ : Measurable g) (Mg : ℝ) (_ : 0 ≤ Mg)
      (_ : ∀ x, 0 ≤ g x) (_ : ∀ x, g x ≤ Mg),
      nnIntegral μ (fun x => ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ))) =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * nnIntegral μ (fun x => ENNReal.ofReal (g x)) := by
    intro k g hg Mg hMg hgnn hgle
    obtain ⟨K, hK⟩ := exists_nat_ge Mg
    have h2K : Mg ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have hmg := ofReal_measurable_level_sets hg
    have hmgk := ofReal_measurable_level_sets (measurable_div_const_real ((2 ^ k : ℕ) : ℝ) hg)
    have hgK : ∀ x, ENNReal.ofReal (g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ((hgle x).trans h2K)
    have hgkK : ∀ x, ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ)) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact (div_le_self (hgnn x) hge1).trans ((hgle x).trans h2K)
    rw [nnIntegral_eq_of_le_pow (K₀ := K) μ hgkK hmgk.1 hmgk.2,
        nnIntegral_eq_of_le_pow (K₀ := K) μ hgK hmg.1 hmg.2]
    have hfun : (fun x => ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) =
        fun x => (ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ k : ℕ) : ℝ≥0∞) := by
      ext x
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)),
        ENNReal.ofReal_natCast,
        ennreal_div_div_nat _ (pow_ne_zero k (by norm_num)) (pow_ne_zero K (by norm_num)),
        ennreal_div_div_nat _ (pow_ne_zero K (by norm_num)) (pow_ne_zero k (by norm_num)),
        Nat.mul_comm]
    rw [hfun]
    have hmul := probExpect_div_two_pow μ k (isUnitMeasurable_div_two_pow hgK hmg.1 hmg.2)
    have hnz := ennreal_two_pow_ne_zero k
    have hnt := ennreal_two_pow_ne_top k
    have hinv :
      probExpect μ (fun x => (ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ k : ℕ) : ℝ≥0∞)) =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
          probExpect μ (fun x => ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
      rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel hnz hnt, one_mul]
    rw [hinv]; ring
  have hdyad : ∀ m k : ℕ,
      nnIntegral μ (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) =
      ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) *
        nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
    intro m k
    have hfun : (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) =
        fun x => ENNReal.ofReal (((m : ℝ) * f x) / ((2 ^ k : ℕ) : ℝ)) := by
      ext x; congr 1; ring
    rw [hfun,
      hdiv2 k (fun x => (m : ℝ) * f x) (measurable_const_mul_real (m : ℝ) hf) ((m : ℝ) * M) (by
      positivity)
      (fun x => mul_nonneg (Nat.cast_nonneg m) (hf_nn x))
      (fun x => mul_le_mul_of_nonneg_left (hf_le x) (Nat.cast_nonneg m)),
      hnat m, ← mul_assoc, ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm ((m : ℝ≥0∞))]
  -- Sandwich `c` between dyadic rationals `m / 2^k ≤ c ≤ (m + 1) / 2^k`
  have hf_int_le : nnIntegral μ (fun x => ENNReal.ofReal (f x)) ≤ ENNReal.ofReal M := by
    have hm1 := ofReal_measurable_level_sets hf
    have hm2 := ofReal_measurable_level_sets (h := fun _ : α => M) measurable_const
    exact (nnIntegral_mono μ hm1.1 hm1.2 hm2.1 hm2.2 fun x =>
      ENNReal.ofReal_le_ofReal (hf_le x)).trans_eq
      (nnIntegral_const_ofReal μ hM)
  have happrox : ∀ ε : ℝ, 0 < ε →
      nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) ≤
        ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal ε ∧
      ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) ≤
        nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) + ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ((M + 1) / ε)
    have h2k_gt : (M + 1) / ε < ((2 ^ k : ℕ) : ℝ) := lt_of_lt_of_le hk (by
      exact_mod_cast Nat.lt_two_pow_self.le)
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hstep_lt : M / ((2 ^ k : ℕ) : ℝ) < ε := by
      have h1 : M + 1 < ((2 ^ k : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h2k_gt
      rw [div_lt_iff₀ h2k_pos]; linarith
    let m : ℕ := Nat.floor (c * ((2 ^ k : ℕ) : ℝ))
    have hlo : (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ c := by
      rw [div_le_iff₀ h2k_pos]; exact Nat.floor_le (mul_nonneg hc h2k_pos.le)
    have hhi : c ≤ ((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2k_pos, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (c * ((2 ^ k : ℕ) : ℝ))).le
    have hcf_m := ofReal_measurable_level_sets (measurable_const_mul_real c hf)
    have hlo_m :=
      ofReal_measurable_level_sets (measurable_const_mul_real ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) hf)
    have hhi_m :=
      ofReal_measurable_level_sets (measurable_const_mul_real (((m + 1 : ℕ) : ℝ) /
      ((2 ^ k : ℕ) : ℝ)) hf)
    have hdiff_r : (((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
      (m : ℝ) / ((2 ^ k : ℕ) : ℝ) + 1 / ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
    constructor
    · calc nnIntegral μ (fun x => ENNReal.ofReal (c * f x))
          ≤ nnIntegral μ (fun x =>
            ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) :=
            nnIntegral_mono μ hcf_m.1 hcf_m.2 hhi_m.1 hhi_m.2 fun x =>
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hhi (hf_nn x))
        _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) *
          nnIntegral μ (fun x => ENNReal.ofReal (f x)) :=
            hdyad (m + 1) k
        _ ≤ ENNReal.ofReal (c + 1 / ((2 ^ k : ℕ) : ℝ)) *
          nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            gcongr; linarith
        _ = ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
                nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [ENNReal.ofReal_add hc (by positivity), add_mul]
        _ ≤ ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal ε := by
            refine add_le_add_right ?_ _
            calc ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
              nnIntegral μ (fun x => ENNReal.ofReal (f x))
                ≤ ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * ENNReal.ofReal M :=
                  mul_le_mul_right hf_int_le _
              _ = ENNReal.ofReal (M / ((2 ^ k : ℕ) : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hstep_lt.le
    · calc ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x))
          ≤ ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ) + 1 / ((2 ^ k : ℕ) : ℝ)) *
              nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            gcongr; linarith
        _ = ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) *
          nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
                nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
        _ = nnIntegral μ (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
                nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [hdyad m k]
        _ ≤ nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) + ENNReal.ofReal ε := by
            refine add_le_add
              (nnIntegral_mono μ hlo_m.1 hlo_m.2 hcf_m.1 hcf_m.2 fun x =>
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlo (hf_nn x))) ?_
            calc ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
              nnIntegral μ (fun x => ENNReal.ofReal (f x))
                ≤ ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * ENNReal.ofReal M :=
                  mul_le_mul_right hf_int_le _
              _ = ENNReal.ofReal (M / ((2 ^ k : ℕ) : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hstep_lt.le
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    simpa [ENNReal.ofReal_coe_nnreal] using (happrox (ε : ℝ) (NNReal.coe_pos.mpr hε)).1
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    simpa [ENNReal.ofReal_coe_nnreal] using (happrox (ε : ℝ) (NNReal.coe_pos.mpr hε)).2

lemma nnIntegral_iSup_of_monotone_bounded {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} {K₀ : ℕ}
    (hle : ∀ n x, f n x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    (hm1 : ∀ n c, MeasurableSet {x | c ≤ f n x})
    (hm2 : ∀ n c, MeasurableSet {x | c < f n x})
    (hmono : ∀ n x, f n x ≤ f (n + 1) x) :
    nnIntegral μ (fun x => ⨆ n, f n x) = ⨆ n, nnIntegral μ (f n) := by
  have hsup_le : ∀ x, (⨆ n, f n x) ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := fun x => iSup_le fun n => hle n x
  have hsup_m1 : ∀ c, MeasurableSet {x | c ≤ ⨆ n, f n x} := fun c => by
    have hdiv :=
      (IsUnitMeasurable.iSup (fun n => isUnitMeasurable_div_two_pow (hle n) (hm1 n) (hm2 n))).2.1
      (c / ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    have hnz := ennreal_two_pow_ne_zero K₀
    have hnt := ennreal_two_pow_ne_top K₀
    have heq : {x | c / ((2 ^ K₀ : ℕ) : ℝ≥0∞) ≤ ⨆ n, f n x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)} =
        {x | c ≤ ⨆ n, f n x} := by
      ext x; simp only [Set.mem_ofPred_eq]
      rw [← ENNReal.iSup_div]
      constructor
      · intro h
        have := mul_le_mul_left h ((2 ^ K₀ : ℕ) : ℝ≥0∞)
        rwa [ENNReal.div_mul_cancel hnz hnt, ENNReal.div_mul_cancel hnz hnt] at this
      · intro h; exact ENNReal.div_le_div_right h _
    rwa [← heq]
  have hsup_m2 : ∀ c, MeasurableSet {x | c < ⨆ n, f n x} := fun c => by
    have heq : {x | c < ⨆ n, f n x} = ⋃ n, {x | c < f n x} := by ext x; simp [lt_iSup_iff]
    rw [heq]; exact MeasurableSet.iUnion fun n => hm2 n c
  rw [nnIntegral_eq_of_le_pow (K₀ := K₀) μ hsup_le hsup_m1 hsup_m2]
  have hdiv_sup : (fun x => (⨆ n, f n x) / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) =
      fun x => ⨆ n, f n x / ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by
    ext x; exact ENNReal.iSup_div _ _
  rw [hdiv_sup,
    probExpect_iSup_of_monotone μ (fun n => isUnitMeasurable_div_two_pow (hle n) (hm1 n) (hm2 n))
      (fun n x => ENNReal.div_le_div_right (hmono n x) _),
    ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  exact (nnIntegral_eq_of_le_pow (K₀ := K₀) μ (hle n) (hm1 n) (hm2 n)).symm

lemma nnIntegral_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β)
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_le : ∀ x, f x ≤ Mf) (hg_le : ∀ y, g y ≤ Mg) :
    nnIntegral (prodProb μ ν) (fun p => ENNReal.ofReal (f p.1 * g p.2)) =
      nnIntegral μ (fun x => ENNReal.ofReal (f x)) *
      nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
  obtain ⟨Kf, hKf⟩ := exists_nat_ge Mf
  obtain ⟨Kg, hKg⟩ := exists_nat_ge Mg
  have h2Kf : Mf ≤ ((2 ^ Kf : ℕ) : ℝ) := hKf.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have h2Kg : Mg ≤ ((2 ^ Kg : ℕ) : ℝ) := hKg.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hmf := ofReal_measurable_level_sets hf
  have hmg := ofReal_measurable_level_sets hg
  have hmfg :=
    ofReal_measurable_level_sets
    (measurable_mul_real (hf.comp measurable_fst) (hg.comp measurable_snd))
  have hfgK : ∀ p : α × β, ENNReal.ofReal (f p.1 * g p.2) ≤ ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞) := by
    intro p
    rw [← ENNReal.ofReal_natCast, pow_add, Nat.cast_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul ((hf_le p.1).trans h2Kf) ((hg_le p.2).trans h2Kg)
      (hg_nn p.2) (by positivity))
  rw [nnIntegral_eq_of_le_pow (K₀ := Kf + Kg) (prodProb μ ν) hfgK hmfg.1 hmfg.2]
  have hprod_m :
    IsUnitMeasurable (fun p : α × β =>
    ENNReal.ofReal (f p.1 * g p.2) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow hfgK hmfg.1 hmfg.2
  rw [probExpect_prodProb μ ν hprod_m]
  have hinner : ∀ x : α,
      ((2 ^ Kg : ℕ) : ℝ≥0∞) *
        probExpect ν (fun y => ENNReal.ofReal (f x * g y) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) =
      (ENNReal.ofReal (f x) / ((2 ^ Kf : ℕ) : ℝ≥0∞)) *
        nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
    intro x
    have hfun : (fun y => ENNReal.ofReal (f x * g y) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) =
        fun y => ENNReal.ofReal ((f x / ((2 ^ Kf : ℕ) : ℝ)) * g y) / ((2 ^ Kg : ℕ) : ℝ≥0∞) := by
      ext y
      rw [pow_add,
        ← ennreal_div_div_nat _ (pow_ne_zero Kf (by norm_num)) (pow_ne_zero Kg (by norm_num)),
        show (f x / ((2 ^ Kf : ℕ) : ℝ)) * g y = (f x * g y) / ((2 ^ Kf : ℕ) : ℝ) by ring,
        ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kf : ℕ) : ℝ)),
        ENNReal.ofReal_natCast]
    have hle_y : ∀ y, ENNReal.ofReal ((f x / ((2 ^ Kf : ℕ) : ℝ)) * g y) ≤ ((2 ^ Kg : ℕ) : ℝ≥0∞) :=
      by
      intro y
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfx1 : f x / ((2 ^ Kf : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact (hf_le x).trans h2Kf
      calc (f x / ((2 ^ Kf : ℕ) : ℝ)) * g y ≤ 1 * Mg :=
            mul_le_mul hfx1 (hg_le y) (hg_nn y) zero_le_one
        _ ≤ ((2 ^ Kg : ℕ) : ℝ) := by linarith
    have hmy :=
      ofReal_measurable_level_sets (measurable_const_mul_real (f x / ((2 ^ Kf : ℕ) : ℝ)) hg)
    rw [hfun, ← nnIntegral_eq_of_le_pow (K₀ := Kg) ν hle_y hmy.1 hmy.2,
      nnIntegral_const_mul_ofReal ν (div_nonneg (hf_nn x) (by positivity)) hg hMg hg_nn hg_le,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kf : ℕ) : ℝ)),
      ENNReal.ofReal_natCast]
  have houter_f : ∀ x : α,
      probExpect ν (fun y => ENNReal.ofReal (f x * g y) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (((nnIntegral ν (fun y => ENNReal.ofReal (g y))).toReal /
        ((2 ^ Kg : ℕ) : ℝ)) * f x) /
        ((2 ^ Kf : ℕ) : ℝ≥0∞) := by
    intro x
    have hg_le_M : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≤ ENNReal.ofReal Mg := by
      have hmC := ofReal_measurable_level_sets (h := fun _ : β => Mg) measurable_const
      exact (nnIntegral_mono ν hmg.1 hmg.2 hmC.1 hmC.2 fun y =>
        ENNReal.ofReal_le_ofReal (hg_le y)).trans_eq
        (nnIntegral_const_ofReal ν hMg)
    have hg_ne_top : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_le_M
    have hnz := ennreal_two_pow_ne_zero Kg
    have hnt := ennreal_two_pow_ne_top Kg
    have h1 := congrArg (fun z => ((2 ^ Kg : ℕ) : ℝ≥0∞)⁻¹ * z) (hinner x)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hnz hnt, one_mul] at h1
    rw [h1]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kg : ℕ) : ℝ)),
      ENNReal.ofReal_toReal hg_ne_top, ENNReal.ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  simp_rw [houter_f]
  have hg_le_M : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≤ ENNReal.ofReal Mg := by
    have hmC := ofReal_measurable_level_sets (h := fun _ : β => Mg) measurable_const
    exact (nnIntegral_mono ν hmg.1 hmg.2 hmC.1 hmC.2 fun y =>
      ENNReal.ofReal_le_ofReal (hg_le y)).trans_eq
      (nnIntegral_const_ofReal ν hMg)
  have hg_ne_top : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_le_M
  let c : ℝ := (nnIntegral ν (fun y => ENNReal.ofReal (g y))).toReal / ((2 ^ Kg : ℕ) : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  have hc_le1 : c ≤ 1 := by
    have hto : (nnIntegral ν (fun y => ENNReal.ofReal (g y))).toReal ≤ Mg := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_le_M
      rwa [ENNReal.toReal_ofReal hMg] at this
    rw [div_le_one (by positivity)]; exact hto.trans h2Kg
  have hcf_le : ∀ x, ENNReal.ofReal (c * f x) ≤ ((2 ^ Kf : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by
      calc c * f x ≤ 1 * Mf := mul_le_mul hc_le1 (hf_le x) (hf_nn x) zero_le_one
        _ ≤ ((2 ^ Kf : ℕ) : ℝ) := by linarith)
  have hmc := ofReal_measurable_level_sets (measurable_const_mul_real c hf)
  calc ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞) *
        probExpect μ (fun x => ENNReal.ofReal (c * f x) / ((2 ^ Kf : ℕ) : ℝ≥0∞))
      = ((2 ^ Kg : ℕ) : ℝ≥0∞) * (((2 ^ Kf : ℕ) : ℝ≥0∞) *
          probExpect μ (fun x => ENNReal.ofReal (c * f x) / ((2 ^ Kf : ℕ) : ℝ≥0∞))) := by
        rw [pow_add, Nat.cast_mul]; ring
    _ = ((2 ^ Kg : ℕ) : ℝ≥0∞) * nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) := by
        rw [← nnIntegral_eq_of_le_pow (K₀ := Kf) μ hcf_le hmc.1 hmc.2]
    _ = ((2 ^ Kg : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x))) := by
        rw [nnIntegral_const_mul_ofReal μ hc_nn hf hMf hf_nn hf_le]
    _ = nnIntegral μ (fun x => ENNReal.ofReal (f x)) *
      nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
        rw [show ENNReal.ofReal c =
          nnIntegral ν (fun y => ENNReal.ofReal (g y)) / ((2 ^ Kg : ℕ) : ℝ≥0∞) by
          rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kg : ℕ) : ℝ)),
            ENNReal.ofReal_toReal hg_ne_top, ENNReal.ofReal_natCast]]
        rw [← mul_assoc, mul_comm ((2 ^ Kg : ℕ) : ℝ≥0∞),
          ENNReal.div_mul_cancel (ennreal_two_pow_ne_zero Kg) (ennreal_two_pow_ne_top Kg), mul_comm]

lemma nnIntegral_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (e : α → β) (he : Measurable e) (f : β → ℝ≥0∞) :
    nnIntegral (μ.map e he) f = nnIntegral μ (fun x => f (e x)) := rfl

lemma unif01_Ico01_compl : unif01 (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ :=
    Set.compl_subset_compl.mpr Set.Ioo_subset_Ico_self
  have h01 : unif01 (Set.Ioo (0 : ℝ) 1) = 1 := by simpa using unif01_Ioo 0 1
  have hcompl : unif01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unif01.compl_eq (measurableSet_Ioo_real 0 1), h01, tsub_self]
  exact le_antisymm ((unif01.mono (measurableSet_Ico_real 0 1).compl
    (measurableSet_Ioo_real 0 1).compl hsub).trans_eq hcompl) (zero_le)

lemma unif01_Icc01_compl : unif01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Icc (0 : ℝ) 1)ᶜ ⊆ (Set.Ico (0 : ℝ) 1)ᶜ :=
    Set.compl_subset_compl.mpr Set.Ico_subset_Icc_self
  exact le_antisymm ((unif01.mono (measurableSet_Icc_real 0 1).compl
    (measurableSet_Ico_real 0 1).compl hsub).trans_eq unif01_Ico01_compl) (zero_le)

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal



/-! ## Section 1: Elementary Euclidean Vector and Matrix Norms -/

/-- Squared Euclidean ℓ₂ norm on `Fin k → ℝ`. -/
def l2NormSq {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (v i) ^ 2

/-- Euclidean ℓ₂ norm on `Fin k → ℝ`. -/
noncomputable def l2Norm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

lemma l2NormSq_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {k : ℕ} (v : Fin k → ℝ) : (l2Norm v) ^ 2 = l2NormSq v :=
  Real.sq_sqrt (l2NormSq_nonneg v)

lemma l2NormSq_zero {k : ℕ} : l2NormSq (0 : Fin k → ℝ) = 0 := by
  simp [l2NormSq]

lemma l2Norm_zero {k : ℕ} : l2Norm (0 : Fin k → ℝ) = 0 := by
  simp [l2Norm, l2NormSq_zero]

lemma l2NormSq_eq_zero {k : ℕ} {v : Fin k → ℝ} : l2NormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hle : (v i) ^ 2 ≤ l2NormSq v :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hsq : (v i) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    exact l2NormSq_zero

lemma l2Norm_eq_zero {k : ℕ} {v : Fin k → ℝ} : l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2NormSq_nonneg v), l2NormSq_eq_zero]

lemma l2NormSq_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l2NormSq (c • v) = c ^ 2 * l2NormSq v := by
  simp [l2NormSq, mul_pow, Finset.mul_sum]

lemma l2Norm_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l2Norm (c • v) = |c| * l2Norm v := by
  rw [l2Norm, l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm]

lemma l2NormSq_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) :
    l2NormSq v = dotProduct v v := by
  simp [l2NormSq, dotProduct, sq]

lemma l2NormSq_add {k : ℕ} (u v : Fin k → ℝ) :
    l2NormSq (u + v) = l2NormSq u + 2 * dotProduct u v + l2NormSq v := by
  simp only [l2NormSq, dotProduct, Pi.add_apply]
  have h : ∀ i : Fin k, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 :=
    fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma dotProduct_le_l2Norm_mul {k : ℕ} (u v : Fin k → ℝ) :
    dotProduct u v ≤ l2Norm u * l2Norm v := by
  have hcs : (dotProduct u v) ^ 2 ≤ l2NormSq u * l2NormSq v := by
    simpa [dotProduct, l2NormSq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) u v)
  have hnonneg : 0 ≤ l2Norm u * l2Norm v := mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  have hsq : (dotProduct u v) ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
    rw [mul_pow, l2Norm_sq, l2Norm_sq]
    exact hcs
  exact le_of_sq_le_sq hsq hnonneg

lemma abs_dotProduct_le_l2Norm_mul {k : ℕ} (u v : Fin k → ℝ) :
    |dotProduct u v| ≤ l2Norm u * l2Norm v := by
  rw [abs_le]
  constructor
  · have h := dotProduct_le_l2Norm_mul (-u) v
    have hn : l2Norm (-u) = l2Norm u := by
      simpa [neg_one_smul] using l2Norm_smul (-1) u
    rw [hn, neg_dotProduct] at h
    linarith
  · exact dotProduct_le_l2Norm_mul u v

lemma l2Norm_add_le {k : ℕ} (u v : Fin k → ℝ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have hnonneg : 0 ≤ l2Norm u + l2Norm v := add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  rw [l2NormSq_add, add_sq, l2Norm_sq, l2Norm_sq]
  linarith [dotProduct_le_l2Norm_mul u v]

lemma l2Norm_mulVec_orthonormal {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (a : Fin r → ℝ) :
    l2NormSq (U.mulVec a) = l2NormSq a := by
  rw [l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma l2Norm_mulVec_orthonormal' {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (a : Fin r → ℝ) :
    l2Norm (U.mulVec a) = l2Norm a := by
  rw [l2Norm, l2Norm, l2Norm_mulVec_orthonormal hU a]

lemma l2NormSq_transpose_mulVec_le {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (w : Fin d → ℝ) :
    l2NormSq (U.transpose.mulVec w) ≤ l2NormSq w := by
  set p := U.mulVec (U.transpose.mulVec w)
  set q := w - p
  have hw : w = p + q := by simp [q]
  have hpq : dotProduct p q = 0 := by
    have hUq : U.transpose.mulVec q = 0 := by
      simp only [q, p, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
    simp only [p]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUq, zero_dotProduct]
  have hp : l2NormSq p = l2NormSq (U.transpose.mulVec w) :=
    l2Norm_mulVec_orthonormal hU _
  have hsum : l2NormSq w = l2NormSq p + l2NormSq q := by
    conv_lhs => rw [hw]
    rw [l2NormSq_add, hpq]
    ring
  linarith [l2NormSq_nonneg q]

/-- Euclidean ℓ₂ → ℓ₂ operator norm of a square real matrix. -/
noncomputable def opNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  sSup { y : ℝ | ∃ v : Fin r → ℝ, l2Norm v ≤ 1 ∧ y = l2Norm (A.mulVec v) }

lemma opNorm_bddAbove {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    BddAbove { y : ℝ | ∃ v : Fin r → ℝ, l2Norm v ≤ 1 ∧ y = l2Norm (A.mulVec v) } := by
  refine ⟨Real.sqrt (∑ i : Fin r, l2NormSq (fun j => A i j)), ?_⟩
  rintro y ⟨v, hv, rfl⟩
  apply Real.sqrt_le_sqrt
  calc l2NormSq (A.mulVec v)
      = ∑ i : Fin r, (dotProduct (fun j => A i j) v) ^ 2 := by
        simp [l2NormSq, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin r, (l2Norm (fun j => A i j) * l2Norm v) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := abs_dotProduct_le_l2Norm_mul (fun j => A i j) v
        have hsq : |dotProduct (fun j => A i j) v| ^ 2 ≤ (l2Norm (fun j => A i j) * l2Norm v) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa [sq_abs] using hsq
    _ ≤ ∑ i : Fin r, l2NormSq (fun j => A i j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_pow, l2Norm_sq]
        have hv2 : (l2Norm v) ^ 2 ≤ 1 := by
          nlinarith [l2Norm_nonneg v]
        nlinarith [l2NormSq_nonneg (fun j => A i j)]

lemma opNorm_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ opNorm A := by
  refine le_csSup (opNorm_bddAbove A) ⟨0, ?_, ?_⟩
  · simp [l2Norm_zero]
  · simp [l2Norm_zero]

lemma l2Norm_mulVec_le_opNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    l2Norm (A.mulVec v) ≤ opNorm A * l2Norm v := by
  by_cases hv : l2Norm v = 0
  · have hv0 : v = 0 := l2Norm_eq_zero.mp hv
    simp [hv0, l2Norm_zero]
  · have hvpos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hv)
    set w := (l2Norm v)⁻¹ • v
    have hw : l2Norm w ≤ 1 := by
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hv]
    have hmem : l2Norm (A.mulVec w) ≤ opNorm A :=
      le_csSup (opNorm_bddAbove A) ⟨w, hw, rfl⟩
    have hscale : l2Norm (A.mulVec w) = (l2Norm v)⁻¹ * l2Norm (A.mulVec v) := by
      rw [Matrix.mulVec_smul, l2Norm_smul, abs_of_pos (inv_pos.mpr hvpos)]
    rw [hscale] at hmem
    calc l2Norm (A.mulVec v)
        = l2Norm v * ((l2Norm v)⁻¹ * l2Norm (A.mulVec v)) := by field_simp [hv]
      _ ≤ l2Norm v * opNorm A := mul_le_mul_of_nonneg_left hmem (le_of_lt hvpos)
      _ = opNorm A * l2Norm v := mul_comm _ _

lemma opNorm_le_of_forall {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ v, l2Norm v ≤ 1 → l2Norm (A.mulVec v) ≤ C) : opNorm A ≤ C := by
  apply csSup_le
  · exact ⟨0, 0, by simp [l2Norm_zero], by simp [l2Norm_zero]⟩
  · rintro y ⟨v, hv, rfl⟩
    exact h v hv

lemma opNorm_transpose_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    opNorm A.transpose ≤ opNorm A := by
  apply opNorm_le_of_forall (opNorm_nonneg A)
  intro v hv
  set w := A.transpose.mulVec v
  by_cases hw : l2Norm w = 0
  · rw [hw]; exact opNorm_nonneg A
  · have hwpos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw)
    have h1 : (l2Norm w) ^ 2 = dotProduct w (A.transpose.mulVec v) := by
      rw [l2Norm_sq, l2NormSq_eq_dotProduct]
    have h2 : dotProduct w (A.transpose.mulVec v) = dotProduct (A.mulVec w) v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h3 : dotProduct (A.mulVec w) v ≤ l2Norm (A.mulVec w) * l2Norm v :=
      dotProduct_le_l2Norm_mul _ _
    have h4 : l2Norm (A.mulVec w) ≤ opNorm A * l2Norm w :=
      l2Norm_mulVec_le_opNorm A w
    have h5 : (l2Norm w) ^ 2 ≤ opNorm A * l2Norm w := by
      calc (l2Norm w) ^ 2
          = dotProduct (A.mulVec w) v := by rw [h1, h2]
        _ ≤ l2Norm (A.mulVec w) * l2Norm v := h3
        _ ≤ (opNorm A * l2Norm w) * 1 :=
            mul_le_mul h4 hv (l2Norm_nonneg v) (mul_nonneg (opNorm_nonneg A) (l2Norm_nonneg w))
        _ = opNorm A * l2Norm w := mul_one _
    nlinarith

lemma opNorm_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    opNorm A.transpose = opNorm A :=
  le_antisymm (opNorm_transpose_le A) (by simpa using opNorm_transpose_le A.transpose)

/-! ## Section 2: Window Embeddings, Shift Matrices, Incoherence, and Model Structure -/

/-- Window insertion operator `P_t : ℝ^d → ℝ^n` inserting a length-`d` vector at start `t`. -/
def windowInsert {n d : ℕ} (_hdn : d ≤ n) (t : Fin (n - d + 1)) (v : Fin d → ℝ) : Fin n → ℝ :=
  fun i => if h : t.val ≤ i.val ∧ i.val < t.val + d then v ⟨i.val - t.val, by omega⟩ else 0

/-- Window extraction operator `P_tᵀ : ℝ^n → ℝ^d` extracting coordinates `t, ..., t + d - 1`. -/
def windowExtract {n d : ℕ} (hdn : d ≤ n) (t : Fin (n - d + 1)) (y : Fin n → ℝ) : Fin d → ℝ :=
  fun l => y ⟨t.val + l.val, by have := t.isLt; have := l.isLt; omega⟩

/-- Lag-`s` upper shift matrix `(T_s)_{i, l} = 1_{l = i + s}` on `ℝ^d`. -/
def shiftMatrix (d s : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i l => if l.val = i.val + s then 1 else 0

lemma shiftMatrix_mulVec {d s : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (shiftMatrix d s).mulVec v i = if h : i.val + s < d then v ⟨i.val + s, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, shiftMatrix]
  by_cases h : i.val + s < d
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val + s, h⟩]
    · simp
    · intro l _ hne
      have hne' : l.val ≠ i.val + s := fun heq => hne (Fin.ext heq)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro l _
    have hne : l.val ≠ i.val + s := by omega
    simp [hne]

lemma shiftMatrix_transpose_mulVec {d s : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (shiftMatrix d s).transpose.mulVec v i =
      if h : s ≤ i.val then v ⟨i.val - s, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shiftMatrix]
  by_cases h : s ≤ i.val
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val - s, by omega⟩]
    · have heq : i.val = i.val - s + s := by omega
      rw [ite_eq_left heq, one_mul]
    · intro l _ hne
      have hne' : i.val ≠ l.val + s := by
        intro heq
        apply hne
        have := l.isLt; have := i.isLt
        exact Fin.ext (by dsimp only; omega)
      rw [ite_eq_right hne', zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro l _
    have hne : i.val ≠ l.val + s := by omega
    rw [ite_eq_right hne, zero_mul]

lemma l2NormSq_shiftMatrix_mulVec_le {d s : ℕ} (v : Fin d → ℝ) :
    l2NormSq ((shiftMatrix d s).mulVec v) ≤ l2NormSq v := by
  simp only [l2NormSq, shiftMatrix_mulVec]
  let f : Fin d → Fin d := fun i => if h : i.val + s < d then ⟨i.val + s, h⟩ else i
  calc ∑ i : Fin d, (if h : i.val + s < d then v ⟨i.val + s, h⟩ else 0) ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val + s < d), (v (f i)) ^ 2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i.val + s < d
        · dsimp only [f]; rw [dite_eq_left h, ite_eq_left h, dite_eq_left h]
        · rw [dite_eq_right h, ite_eq_right h]; norm_num
    _ = ∑ j ∈ (Finset.univ.filter (fun i : Fin d => i.val + s < d)).image f, (v j) ^ 2 := by
        symm
        apply Finset.sum_image
        intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        simp only [f, dite_eq_left hi₁, dite_eq_left hi₂, Fin.mk.injEq] at heq
        exact Fin.ext (by omega)
    _ ≤ ∑ j : Fin d, (v j) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

lemma opNorm_shift_le_one {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (s : ℕ) :
    opNorm (U.transpose * shiftMatrix d s * U) ≤ 1 := by
  apply opNorm_le_of_forall zero_le_one
  intro v hv
  calc l2Norm ((U.transpose * shiftMatrix d s * U).mulVec v)
      = l2Norm (U.transpose.mulVec ((shiftMatrix d s).mulVec (U.mulVec v))) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ ≤ l2Norm ((shiftMatrix d s).mulVec (U.mulVec v)) :=
        Real.sqrt_le_sqrt (l2NormSq_transpose_mulVec_le hU _)
    _ ≤ l2Norm (U.mulVec v) :=
        Real.sqrt_le_sqrt (l2NormSq_shiftMatrix_mulVec_le _)
    _ = l2Norm v := l2Norm_mulVec_orthonormal' hU v
    _ ≤ 1 := hv

/-- Single-object shift-incoherence parameter `γ₁(U) = max_{1 ≤ s ≤ d-1} ‖Uᵀ T_s U‖_op`. -/
noncomputable def singleShiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  if h : (Finset.Ico 1 d).Nonempty then
    (Finset.Ico 1 d).sup' h (fun s => opNorm (U.transpose * shiftMatrix d s * U))
  else 0

/-- Pairs of positive lags `(s₁, s₂) ∈ {1, ..., d-1}²` with `s₁ + s₂ ≥ sMin`. -/
def twoShiftSet (d sMin : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 d) ×ˢ (Finset.Ico 1 d)).filter (fun p => sMin ≤ p.1 + p.2)

/-- Two-object shift-incoherence parameter `γ(U, sMin)`. -/
noncomputable def shiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (sMin : ℕ) : ℝ :=
  max (singleShiftIncoherence U)
    (if h : (twoShiftSet d sMin).Nonempty then
      (twoShiftSet d sMin).sup' h (fun p =>
        opNorm (U.transpose * shiftMatrix d p.1 * U) +
        opNorm (U.transpose * shiftMatrix d p.2 * U))
    else 0)

lemma singleShiftIncoherence_nonneg {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    0 ≤ singleShiftIncoherence U := by
  unfold singleShiftIncoherence
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (opNorm_nonneg _).trans (Finset.le_sup' (fun s =>
      opNorm (U.transpose * shiftMatrix d s * U)) hs)
  · exact le_rfl

lemma shiftIncoherence_nonneg {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (sMin : ℕ) :
    0 ≤ shiftIncoherence U sMin :=
  le_trans (singleShiftIncoherence_nonneg U) (le_max_left _ _)

lemma opNorm_le_singleShiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (hsd : s < d) :
    opNorm (U.transpose * shiftMatrix d s * U) ≤ singleShiftIncoherence U := by
  have hmem : s ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨hs1, hsd⟩
  have hne : (Finset.Ico 1 d).Nonempty := ⟨s, hmem⟩
  unfold singleShiftIncoherence
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun s => opNorm (U.transpose * shiftMatrix d s * U)) hmem

lemma singleShiftIncoherence_le_shiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (sMin :
  ℕ) :
    singleShiftIncoherence U ≤ shiftIncoherence U sMin :=
  le_max_left _ _

lemma add_opNorm_le_shiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) {sMin s₁ s₂ : ℕ}
    (hs1 : 1 ≤ s₁) (hs1d : s₁ < d) (hs2 : 1 ≤ s₂) (hs2d : s₂ < d) (hsum : sMin ≤ s₁ + s₂) :
    opNorm (U.transpose * shiftMatrix d s₁ * U) + opNorm (U.transpose * shiftMatrix d s₂ * U) ≤
      shiftIncoherence U sMin := by
  have hmem : (s₁, s₂) ∈ twoShiftSet d sMin := by
    simp only [twoShiftSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨⟨hs1, hs1d⟩, ⟨hs2, hs2d⟩⟩, hsum⟩
  have hne : (twoShiftSet d sMin).Nonempty := ⟨(s₁, s₂), hmem⟩
  unfold shiftIncoherence
  refine le_trans ?_ (le_max_right _ _)
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun p : ℕ × ℕ =>
    opNorm (U.transpose * shiftMatrix d p.1 * U) +
      opNorm (U.transpose * shiftMatrix d p.2 * U)) hmem

/-- Calibration mode: exact score block-max (Mode A, Eq. 11) or coordinate-max surrogate (Mode B,
Eq. 5). -/
inductive CalibrationMode
  | scoreMax
  | coordMax
  deriving DecidableEq

/-- Complete discrete 1D linear-subspace object detection model parameters. -/
structure LinearSubspaceModel (n d r K : ℕ) where
  hr : 1 ≤ r
  hrd : r ≤ d
  hdn : d ≤ n
  /-- Noise standard deviation `σ > 0`. -/
  σ : ℝ
  hσ : 0 < σ
  /-- Target significance level `α ∈ (0, 1)`. -/
  α : ℝ
  hα0 : 0 < α
  hα1 : α < 1
  /-- Orthonormal `d × r` subspace basis matrix `U`. -/
  U : Matrix (Fin d) (Fin r) ℝ
  hU : U.transpose * U = 1
  /-- Minimum pairwise separation `s_min ≥ d` between true locations. -/
  sMin : ℕ
  hs_min : d ≤ sMin
  /-- True signal support locations `τ_1, ..., τ_K`. -/
  τ : Fin K → Fin (n - d + 1)
  hsep : ∀ j l, j ≠ l → sMin ≤ Int.natAbs ((τ j : ℤ) - (τ l : ℤ))
  /-- True signal coefficient vectors `a_1, ..., a_K ∈ ℝ^r`. -/
  a : Fin K → (Fin r → ℝ)
  /-- Minimum signal amplitude `μ_min > 0`. -/
  μMin : ℝ
  hμ_min : 0 < μMin
  ha : ∀ j, μMin ≤ l2Norm (a j)
  hγ : shiftIncoherence U sMin < 1

lemma LinearSubspaceModel.hd {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : 1 ≤ d :=
  le_trans M.hr M.hrd

lemma LinearSubspaceModel.τ_injective {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    Function.Injective M.τ := by
  intro j l hjl
  by_contra hne
  have hsep := M.hsep j l hne
  rw [hjl] at hsep
  simp only [sub_self, Int.natAbs_zero] at hsep
  have hd := M.hd
  have hs := M.hs_min
  omega

/-- Clean noiseless signal `x = ∑_j P_{τ_j} (U a_j)`. -/
def cleanSignal {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Fin n → ℝ :=
  fun i => ∑ j : Fin K, windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j)) i

/-- Observed noisy signal `Y = x + ε`. -/
def observedSignal {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : Fin n → ℝ) : Fin n → ℝ :=
  cleanSignal M + ε

/-- Projected subspace vector `z_y(t) = Uᵀ P_tᵀ y ∈ ℝ^r`. -/
def projectedVec {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) (y : Fin n → ℝ) : Fin r → ℝ :=
  U.transpose.mulVec (windowExtract hdn t y)

/-- Subspace score map `S^y(t) = ‖Uᵀ P_tᵀ y‖₂²`. -/
def scoreMap {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (y : Fin n → ℝ) (t : Fin (n - d + 1)) : ℝ :=
  l2NormSq (projectedVec U hdn t y)

/-- True support set `T* = {τ_1, ..., τ_K}`. -/
def trueSet {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Finset (Fin (n - d + 1)) :=
  Finset.univ.image M.τ

lemma trueSet_card {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    (trueSet M).card = K := by
  unfold trueSet
  rw [Finset.card_image_of_injective _ M.τ_injective, Finset.card_fin]

/-! ## Section 3: Lemma 0 (Block Arithmetic & Partition) -/

/-- Exact block count `M_n = ⌈(n - d + 1)/d⌉ = ⌊n/d⌋`. -/
def blockCount (n d : ℕ) : ℕ := n / d

lemma blockCount_pos {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : 1 ≤ blockCount n d :=
  Nat.div_pos hdn hd

lemma blockCount_eq_div_ceil {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    blockCount n d = ((n - d + 1) + d - 1) / d := by
  unfold blockCount
  have : (n - d + 1) + d - 1 = n := by omega
  rw [this]

lemma blockCount_mul_le {n d : ℕ} : d * blockCount n d ≤ n := by
  unfold blockCount
  exact Nat.mul_div_le n d

lemma le_blockCount_mul {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    n - d + 1 ≤ d * blockCount n d := by
  unfold blockCount
  have hmod := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  omega

lemma le_blockCount_pad {n d : ℕ} (hd : 1 ≤ d) :
    n ≤ blockCount n d * d + d - 1 := by
  unfold blockCount
  have hmod := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  have hmul : d * (n / d) = (n / d) * d := Nat.mul_comm d (n / d)
  omega

/-- Contiguous block `B_j = {t ∈ {0, ..., m-1} | ⌊t/d⌋ = j}` of length at most `d`. -/
def blockSet (n d : ℕ) (j : Fin (blockCount n d)) : Finset (Fin (n - d + 1)) :=
  Finset.univ.filter (fun t => t.val / d = j.val)

lemma mem_blockSet_iff {n d : ℕ} {j : Fin (blockCount n d)} {t : Fin (n - d + 1)} :
    t ∈ blockSet n d j ↔ t.val / d = j.val := by
  simp [blockSet]

lemma blockSet_div_lt {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (t : Fin (n - d + 1)) :
    t.val / d < blockCount n d := by
  unfold blockCount
  have ht : t.val ≤ n - d := by have := t.isLt; omega
  have hlt : t.val < d * (n / d) := lt_of_le_of_lt ht (by
    have hmod := Nat.div_add_mod n d
    have hmlt := Nat.mod_lt n hd
    omega)
  exact Nat.div_lt_of_lt_mul hlt

lemma blockSet_nonempty {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (j : Fin (blockCount n d)) :
    (blockSet n d j).Nonempty := by
  have hj : j.val < n / d := j.isLt
  have hle : j.val * d ≤ n - d := by
    have hmul : (j.val + 1) * d ≤ (n / d) * d := Nat.mul_le_mul_right d hj
    have hdiv : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    have : (j.val + 1) * d = j.val * d + d := by ring
    omega
  refine ⟨⟨j.val * d, by omega⟩, ?_⟩
  rw [mem_blockSet_iff]
  exact Nat.mul_div_cancel j.val hd

lemma blockSet_disjoint {n d : ℕ} {j₁ j₂ : Fin (blockCount n d)} (hne : j₁ ≠ j₂) :
    Disjoint (blockSet n d j₁) (blockSet n d j₂) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  rw [mem_blockSet_iff] at h1 h2
  exact hne (Fin.ext (h1.symm.trans h2))

lemma blockSet_dist_lt {n d : ℕ} (hd : 1 ≤ d) {j : Fin (blockCount n d)}
    {t₁ t₂ : Fin (n - d + 1)} (h1 : t₁ ∈ blockSet n d j) (h2 : t₂ ∈ blockSet n d j) :
    Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) < d := by
  rw [mem_blockSet_iff] at h1 h2
  have hm1 := Nat.div_add_mod t₁.val d
  have hm2 := Nat.div_add_mod t₂.val d
  have hr1 := Nat.mod_lt t₁.val hd
  have hr2 := Nat.mod_lt t₂.val hd
  rw [h1] at hm1
  rw [h2] at hm2
  omega

/-- Lemma 0(4): Any `d`-separated subset hits each block at most once, hence has cardinality `≤
M_n`. -/
lemma separated_inter_blockSet_card_le_one {n d : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin (n - d + 1))}
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → d ≤ Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)))
    (j : Fin (blockCount n d)) :
    (S ∩ blockSet n d j).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t₁ h1 t₂ h2
  by_contra hne
  simp only [Finset.mem_inter] at h1 h2
  have hge := hsep t₁ h1.1 t₂ h2.1 hne
  have hlt := blockSet_dist_lt hd h1.2 h2.2
  omega


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
