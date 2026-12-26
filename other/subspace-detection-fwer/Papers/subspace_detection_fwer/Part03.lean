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

public import Papers.subspace_detection_fwer.Part02

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 3)

Part 3 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

lemma probExpect_finset_sum_of_le_one {α ι : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (I : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ I, IsUnitMeasurable (f i))
    (hle : ∀ x, ∑ i ∈ I, f i x ≤ 1) :
    probExpect μ (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, probExpect μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact probExpect_const μ 0 (zero_le)
  | insert a s ha ih =>
    have hfa : IsUnitMeasurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IsUnitMeasurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hle_s : ∀ x, ∑ i ∈ s, f i x ≤ 1 := fun x => by
      have hx := hle x
      rw [Finset.sum_insert ha] at hx
      exact (le_add_self (a := ∑ i ∈ s, f i x) (b := f a x)).trans hx
    have hsum_m : IsUnitMeasurable (fun x => ∑ i ∈ s, f i x) := by
      clear ih hfa hle ha hf
      induction s using Finset.induction_on with
      | empty => simpa using IsUnitMeasurable.of_const 0 (zero_le)
      | insert b t hb iht =>
        have hfb := hfs b (Finset.mem_insert_self b t)
        have hft : ∀ i ∈ t, IsUnitMeasurable (f i) :=
          fun i hi => hfs i (Finset.mem_insert_of_mem hi)
        have hlet : ∀ x, ∑ i ∈ t, f i x ≤ 1 := fun x => by
          have hx := hle_s x
          rw [Finset.sum_insert hb] at hx
          exact (le_add_self (a := ∑ i ∈ t, f i x) (b := f b x)).trans hx
        simpa [Finset.sum_insert hb] using hfb.add_of_le_one (iht hft hlet)
          (fun x => by simpa [Finset.sum_insert hb] using hle_s x)
    simp_rw [Finset.sum_insert ha]
    rw [probExpect_add_of_le_one μ hfa hsum_m (fun x =>
      by simpa [Finset.sum_insert ha] using hle x),
      ih hfs hle_s]

lemma probExpect_tsum_of_le_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n))
    (hle : ∀ x, ∑' n, f n x ≤ 1) :
    probExpect μ (fun x => ∑' n, f n x) = ∑' n, probExpect μ (f n) := by
  have hpart_le : ∀ N x, ∑ k ∈ Finset.range N, f k x ≤ 1 := fun N x =>
    (sum_le_tsum (Finset.range N)).trans (hle x)
  have hpart_m : ∀ N, IsUnitMeasurable (fun x => ∑ k ∈ Finset.range N, f k x) := by
    intro N
    induction N with
    | zero => simpa using IsUnitMeasurable.of_const 0 (zero_le)
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add_of_le_one (hf N) fun x =>
        by simpa [Finset.sum_range_succ] using hpart_le (N + 1) x
  have htsum_sup : (fun x => ∑' n, f n x) = fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, f k x := by
    ext x; exact ENNReal.tsum_eq_iSup_nat
  rw [htsum_sup, probExpect_iSup_of_monotone μ hpart_m (fun N x => by
    rw [Finset.sum_range_succ]; exact le_self_add)]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  exact probExpect_finset_sum_of_le_one μ (Finset.range N) f (fun k _ => hf k) (hpart_le N)

/-! #### Product Probability Measures and Tonelli's Theorem -/

lemma isPiSystem_prod_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    IsPiSystem (Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}) :=
      by
  rintro _ ⟨s1, hs1, t1, ht1, rfl⟩ _ ⟨s2, hs2, t2, ht2, rfl⟩ _
  rw [Set.prod_inter_prod]
  exact ⟨s1 ∩ s2, hs1.inter hs2, t1 ∩ t2, ht1.inter ht2, rfl⟩

open Classical in
lemma isUnitMeasurable_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : ProbMeas β) {E : Set (α × β)} (hE : MeasurableSet E) :
    IsUnitMeasurable (fun x => ν {y | (x, y) ∈ E}) := by
  refine MeasurableSpace.induction_on_inter
    (s := Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t})
    generateFrom_prod.symm isPiSystem_prod_measurable ?_ ?_ ?_ ?_ E hE
  · simpa [ν.empty] using IsUnitMeasurable.of_const 0 (zero_le)
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have heq : (fun x => ν {y | (x, y) ∈ s ×ˢ t}) = fun x => if x ∈ s then ν t else 0 := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, ν.empty]
    rw [heq]
    exact IsUnitMeasurable.of_indicator hs (ν t) (ν.le_one ht)
  · intro t htm ih
    have heq : (fun x => ν {y | (x, y) ∈ tᶜ}) = fun x => 1 - ν {y | (x, y) ∈ t} := by
      ext x
      have hms : MeasurableSet {y | (x, y) ∈ t} := htm.preimage (measurable_prodMk_left)
      exact ν.compl_eq hms
    rw [heq]; exact ih.one_sub
  · intro f hfd hfm ih
    have heq : (fun x => ν {y | (x, y) ∈ ⋃ n, f n}) = fun x => ∑' n, ν {y | (x, y) ∈ f n} := by
      ext x
      have hu : {y | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y | (x, y) ∈ f n} := by ext y; simp
      rw [hu]
      refine ν.m_iUnion _ (fun n => (hfm n).preimage measurable_prodMk_left) ?_
      intro i j hij
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro y hyi hyj
      exact Set.disjoint_left.mp (hfd hij) hyi hyj
    have hle : ∀ x, ∑' n, ν {y | (x, y) ∈ f n} ≤ 1 := by
      intro x
      rw [← congr_fun heq x]
      exact ν.le_one ((MeasurableSet.iUnion hfm).preimage measurable_prodMk_left)
    have hpart_m : ∀ N, IsUnitMeasurable (fun x => ∑ k ∈ Finset.range N, ν {y | (x, y) ∈ f k}) := by
      intro N
      induction N with
      | zero => simpa using IsUnitMeasurable.of_const 0 (zero_le)
      | succ N ihN =>
        simp_rw [Finset.sum_range_succ]
        exact ihN.add_of_le_one (ih N) fun x =>
          (sum_le_tsum (Finset.range (N + 1))).trans (hle x) |>.trans_eq rfl |>
            fun h => by simpa [Finset.sum_range_succ] using h
    rw [heq]
    have hsup : (fun x => ∑' n, ν {y | (x, y) ∈ f n}) =
        fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ν {y | (x, y) ∈ f k} := by
      ext x; exact ENNReal.tsum_eq_iSup_nat
    rw [hsup]; exact IsUnitMeasurable.iSup hpart_m

/-- Product probability measure `μ ⊗ ν` on `α × β`. -/
noncomputable def prodProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) : ProbMeas (α × β) where
  toFun E := probExpect μ (fun x => ν {y | (x, y) ∈ E})
  empty := by simpa [ν.empty] using probExpect_const μ 0 (zero_le)
  univ := by simpa [ν.univ] using probExpect_const μ 1 le_rfl
  m_iUnion f hf hd := by
    have hslice : ∀ x, ν {y | (x, y) ∈ ⋃ n, f n} = ∑' n, ν {y | (x, y) ∈ f n} := by
      intro x
      have hu : {y | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y | (x, y) ∈ f n} := by ext y; simp
      rw [hu]
      refine ν.m_iUnion _ (fun n => (hf n).preimage measurable_prodMk_left) ?_
      intro i j hij
      change Disjoint _ _
      rw [Set.disjoint_left]; intro y hyi hyj
      exact Set.disjoint_left.mp (hd hij) hyi hyj
    simp_rw [hslice]
    refine probExpect_tsum_of_le_one μ (fun n => isUnitMeasurable_slice ν (hf n)) fun x => ?_
    rw [← hslice x]
    exact ν.le_one ((MeasurableSet.iUnion hf).preimage measurable_prodMk_left)

open Classical in
lemma prodProb_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    prodProb μ ν (s ×ˢ t) = μ s * ν t := by
  change probExpect μ (fun x => ν {y | (x, y) ∈ s ×ˢ t}) = μ s * ν t
  have heq : (fun x => ν {y | (x, y) ∈ s ×ˢ t}) = fun x => if x ∈ s then ν t else 0 := by
    ext x; by_cases hx : x ∈ s <;> simp [hx, ν.empty]
  rw [heq, probExpect_indicator μ hs (ν t) (ν.le_one ht), mul_comm]

lemma prodProb_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {E : Set (α × β)} (hE : MeasurableSet E) :
    prodProb μ ν E = probExpect ν (fun y => μ {x | (x, y) ∈ E}) := by
  have hswap : (prodProb ν μ).map Prod.swap measurable_swap E =
      probExpect ν (fun y => μ {x | (x, y) ∈ E}) := rfl
  rw [← hswap]
  refine ProbMeas.ext_of_piSystem generateFrom_prod.symm
    isPiSystem_prod_measurable ?_ E hE
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [prodProb_prod μ ν hs ht]
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext ⟨y, x⟩; simp [and_comm]
  change μ s * ν t = prodProb ν μ (Prod.swap ⁻¹' (s ×ˢ t))
  rw [hpre, prodProb_prod ν μ ht hs, mul_comm]

lemma isUnitMeasurable_probExpect_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : ProbMeas β) {F : α × β → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    IsUnitMeasurable (fun x => probExpect ν (fun y => F (x, y))) := by
  unfold probExpect
  refine IsUnitMeasurable.iSup fun n => ?_
  unfold dyadicL
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      IsUnitMeasurable (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
    intro k _
    have hslice := isUnitMeasurable_slice ν (hF.2.1 (((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)))
    set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
    have hc1 : c ≤ 1 := by
      rw [ENNReal.inv_le_one]
      exact_mod_cast Nat.one_le_two_pow
    have hcnz : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
    have hcnt : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
    refine ⟨fun x => (mul_le_mul_right (hslice.1 x) c).trans (by
      simpa using hc1), fun a => ?_, fun a => ?_⟩
    · have : {x | a ≤ c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
          {x | a / c ≤ ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
        ext x; simp only [Set.mem_ofPred_eq, ENNReal.div_le_iff_le_mul (Or.inl hcnz) (Or.inl hcnt),
          mul_comm]
      rw [this]; exact hslice.2.1 _
    · have : {x | a < c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
          {x | a / c < ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm]; exact h
        · intro h
          rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm] at h; exact h
      rw [this]; exact hslice.2.2 _
  have hsum_eq : (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ k ∈ Finset.range (2 ^ n), ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) =
      fun x => ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} := by
    ext x; rw [Finset.mul_sum]
  rw [hsum_eq]
  have hle_sum : ∀ (I : Finset ℕ), I ⊆ Finset.range (2 ^ n) →
      IsUnitMeasurable (fun x => ∑ k ∈ I, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
    intro I hI
    classical
    induction I using Finset.induction_on with
    | empty => simpa using IsUnitMeasurable.of_const 0 (zero_le)
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine (hterm a (hI (Finset.mem_insert_self a s))).add_of_le_one
        (ih ((Finset.subset_insert a s).trans hI)) fun x => ?_
      have hfold : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} +
          ∑ k ∈ s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} =
          ∑ k ∈ insert a s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} :=
        (Finset.sum_insert (f := fun k => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) ha).symm
      rw [hfold, ← Finset.mul_sum]
      calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ insert a s,
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
          ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ insert a s, (1 : ℝ≥0∞) := by
            gcongr with k _
            exact ν.le_one ((hF.2.1 _).preimage measurable_prodMk_left)
        _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((insert a s).card : ℝ≥0∞) := by simp
        _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞) := by
            gcongr
            exact_mod_cast (Finset.card_le_card hI).trans_eq (Finset.card_range _)
        _ = 1 := ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)
  exact hle_sum (Finset.range (2 ^ n)) Subset.rfl

/-- Tonelli's theorem for `[0, 1]`-valued measurable functions on `α × β`. -/
lemma probExpect_prodProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {F : α × β → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    probExpect (prodProb μ ν) F = probExpect μ (fun x => probExpect ν (fun y => F (x, y))) := by
  have h_dyadic : ∀ n, dyadicL n (prodProb μ ν) F =
      probExpect μ (fun x => dyadicL n ν (fun y => F (x, y))) := by
    intro n
    unfold dyadicL
    have h_inner : ∀ x, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n), ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} =
        ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} :=
      fun x => Finset.mul_sum _ _ _
    simp_rw [h_inner]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        IsUnitMeasurable (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
      intro k _
      have hslice := isUnitMeasurable_slice ν (hF.2.1 (((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)))
      set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
      have hc1 : c ≤ 1 := by rw [ENNReal.inv_le_one]; exact_mod_cast Nat.one_le_two_pow
      have hcnz : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
      have hcnt : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
      refine ⟨fun x => (mul_le_mul_right (hslice.1 x) c).trans (by
        simpa using hc1), fun a => ?_, fun a => ?_⟩
      · have : {x | a ≤ c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c ≤ ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_ofPred_eq,
            ENNReal.div_le_iff_le_mul (Or.inl hcnz) (Or.inl hcnt), mul_comm]
        rw [this]; exact hslice.2.1 _
      · have : {x | a < c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c < ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_ofPred_eq]
          constructor <;> intro h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm]; exact h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm] at h; exact h
        rw [this]; exact hslice.2.2 _
    have hle : ∀ x, ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} ≤ 1 := by
      intro x
      rw [← Finset.mul_sum]
      calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
          ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ Finset.range (2 ^ n), (1 : ℝ≥0∞) := by
            gcongr with k _
            exact ν.le_one ((hF.2.1 _).preimage measurable_prodMk_left)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            exact ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)
    rw [probExpect_finset_sum_of_le_one μ (Finset.range (2 ^ n)) _ hterm hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ with hc_def
    set g : α → ℝ≥0∞ := fun x => ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
    have hg : IsUnitMeasurable g := isUnitMeasurable_slice ν (hF.2.1 _)
    change c * probExpect μ g = probExpect μ (fun x => c * g x)
    have hscale : ∀ m, dyadicL (m + n) μ (fun x => c * g x) = c * dyadicL m μ g := by
      intro m
      unfold dyadicL
      have hpow : 2 ^ (m + n) = 2 ^ m * 2 ^ n := pow_add 2 m n
      have hsplit : ∑ j ∈ Finset.range (2 ^ (m + n)),
          μ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) ≤ c * g x} =
          ∑ j ∈ Finset.range (2 ^ m),
          μ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ m : ℕ) : ℝ≥0∞) ≤ g x} := by
        have hsub : Finset.range (2 ^ m) ⊆ Finset.range (2 ^ (m + n)) :=
          Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right m n))
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; ext x; simp only [Set.mem_ofPred_eq, hc_def]
          have hcnz : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
            ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
          have hcnt : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
            ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
          have hrewrite : ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) =
              ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ m : ℕ) : ℝ≥0∞)) := by
            rw [hpow, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (ennreal_two_pow_ne_zero m))
                (Or.inl (ennreal_two_pow_ne_top m)),
              mul_comm (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
          rw [hrewrite]
          exact ENNReal.mul_le_mul_iff_right hcnz hcnt
        · intro j _ hjnot
          rw [Finset.mem_range] at hjnot
          have hge : 2 ^ m ≤ j := not_lt.mp hjnot
          have hempty : {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) ≤ c * g x} = ∅ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
            calc c * g x ≤ c * 1 := mul_le_mul_right (hg.1 x) c
              _ = ((2 ^ m : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) := by
                  rw [mul_one, hc_def, hpow, Nat.cast_mul, ENNReal.div_eq_inv_mul,
                    ENNReal.mul_inv (Or.inl (ennreal_two_pow_ne_zero m))
                      (Or.inl (ennreal_two_pow_ne_top m)),
                    mul_comm (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹), mul_assoc,
                    ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero m) (ennreal_two_pow_ne_top m),
                      mul_one]
              _ < ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) :=
                  ennreal_div_lt_div_of_lt (Nat.lt_succ_of_le hge) (m + n)
          rw [hempty, μ.empty]
      rw [hsplit, hpow, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (ennreal_two_pow_ne_zero m)) (Or.inl (ennreal_two_pow_ne_top m)),
        mul_comm (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
    have hcg : IsUnitMeasurable (fun x => c * g x) := hterm k hk
    unfold probExpect
    rw [ENNReal.mul_iSup]
    apply le_antisymm
    · exact iSup_le fun m =>
        by rw [← hscale m]; exact le_iSup (fun j => dyadicL j μ (fun x => c * g x)) (m + n)
    · refine iSup_le fun m => ?_
      calc dyadicL m μ (fun x => c * g x)
          ≤ dyadicL (m + n) μ (fun x => c * g x) := dyadicL_mono μ hcg (Nat.le_add_right m n)
        _ = c * dyadicL m μ g := hscale m
        _ ≤ ⨆ j, c * dyadicL j μ g := le_iSup (fun j => c * dyadicL j μ g) m
  have hdyadic_m : ∀ n, IsUnitMeasurable (fun x => dyadicL n ν (fun y => F (x, y))) := by
    intro n
    have hinner : (fun x => dyadicL n ν (fun y => F (x, y))) =
        fun x => ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} := by
      ext x; exact Finset.mul_sum _ _ _
    rw [hinner]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        IsUnitMeasurable (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
      intro k _
      have hslice := isUnitMeasurable_slice ν (hF.2.1 (((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)))
      set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
      have hc1 : c ≤ 1 := by rw [ENNReal.inv_le_one]; exact_mod_cast Nat.one_le_two_pow
      have hcnz : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
      have hcnt : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
      refine ⟨fun x => (mul_le_mul_right (hslice.1 x) c).trans (by
        simpa using hc1), fun a => ?_, fun a => ?_⟩
      · have : {x | a ≤ c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c ≤ ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_ofPred_eq,
            ENNReal.div_le_iff_le_mul (Or.inl hcnz) (Or.inl hcnt), mul_comm]
        rw [this]; exact hslice.2.1 _
      · have : {x | a < c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c < ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_ofPred_eq]
          constructor <;> intro h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm]; exact h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm] at h; exact h
        rw [this]; exact hslice.2.2 _
    have hle_sum : ∀ (I : Finset ℕ), I ⊆ Finset.range (2 ^ n) →
        IsUnitMeasurable (fun x => ∑ k ∈ I, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
      intro I hI
      classical
      induction I using Finset.induction_on with
      | empty => simpa using IsUnitMeasurable.of_const 0 (zero_le)
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine (hterm a (hI (Finset.mem_insert_self a s))).add_of_le_one
          (ih ((Finset.subset_insert a s).trans hI)) fun x => ?_
        have hfold : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
              ν {y | ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} +
            ∑ k ∈ s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
              ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} =
            ∑ k ∈ insert a s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
              ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} :=
          (Finset.sum_insert (f := fun k => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) ha).symm
        rw [hfold, ← Finset.mul_sum]
        calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ insert a s,
              ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
            ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ insert a s, (1 : ℝ≥0∞) := by
              gcongr with k _
              exact ν.le_one ((hF.2.1 _).preimage measurable_prodMk_left)
          _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((insert a s).card : ℝ≥0∞) := by simp
          _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞) := by
              gcongr; exact_mod_cast (Finset.card_le_card hI).trans_eq (Finset.card_range _)
          _ = 1 := ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)
    exact hle_sum (Finset.range (2 ^ n)) Subset.rfl
  calc probExpect (prodProb μ ν) F
      = ⨆ n, dyadicL n (prodProb μ ν) F := rfl
    _ = ⨆ n, probExpect μ (fun x => dyadicL n ν (fun y => F (x, y))) := by
        simp_rw [h_dyadic]
    _ = probExpect μ (fun x => ⨆ n, dyadicL n ν (fun y => F (x, y))) :=
        (probExpect_iSup_of_monotone μ hdyadic_m fun n x =>
          dyadicL_mono_step n ν (hF.comp measurable_prodMk_left)).symm
    _ = probExpect μ (fun x => probExpect ν (fun y => F (x, y))) := rfl

lemma probExpect_prodProb_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {F : α × β → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    probExpect (prodProb μ ν) F = probExpect ν (fun y => probExpect μ (fun x => F (x, y))) := by
  have hswap : probExpect (prodProb μ ν) F =
    probExpect ((prodProb ν μ).map Prod.swap measurable_swap) F := by
    unfold probExpect dyadicL
    refine iSup_congr fun n => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact prodProb_symm μ ν (hF.2.1 _)
  rw [hswap, probExpect_map, probExpect_prodProb ν μ (hF.comp measurable_swap)]
  rfl

/-- Finite product probability measure on `∀ i : Fin n, X i`. -/
noncomputable def finPiProb : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)],
    (∀ i, ProbMeas (X i)) → ProbMeas (∀ i, X i)
  | 0, _, _, _ => ProbMeas.dirac (fun i => Fin.elim0 i)
  | n + 1, _X, _, μ =>
      (prodProb (μ 0) (finPiProb (fun i : Fin n => μ i.succ))).map
        (fun p => Fin.cons p.1 p.2)
        (measurable_pi_iff.mpr fun i =>
          Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i)

lemma finPiProb_univ_pi : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbMeas (X i)) (S : ∀ i, Set (X i)) (_hS : ∀ i, MeasurableSet (S i)),
    finPiProb μ (Set.univ.pi S) = ∏ i : Fin n, μ i (S i)
  | 0, _, _, _, _, _ => by
      simp [finPiProb, ProbMeas.dirac]
  | n + 1, X, _, μ, S, hS => by
      change prodProb (μ 0) (finPiProb (fun i : Fin n => μ i.succ))
        ((fun p : X 0 × (∀ i : Fin n, X i.succ) => Fin.cons p.1 p.2) ⁻¹' Set.univ.pi S) = _
      have hpre : (fun p : X 0 × (∀ i : Fin n, X i.succ) => Fin.cons p.1 p.2) ⁻¹' Set.univ.pi S =
          S 0 ×ˢ Set.univ.pi (fun i : Fin n => S i.succ) := by
        ext ⟨x0, xs⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h; exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
        · rintro ⟨h0, hs⟩ i; exact Fin.cases (by simpa using h0) (fun j => by simpa using hs j) i
      rw [hpre, prodProb_prod (μ 0) _ (hS 0) (MeasurableSet.univ_pi fun i => hS i.succ),
        finPiProb_univ_pi (fun i : Fin n => μ i.succ) (fun i => S i.succ) (fun i => hS i.succ),
        Fin.prod_univ_succ]

lemma isPiSystem_univ_pi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] :
    IsPiSystem (Set.range fun S : (i : ι) → {s : Set (X i) // MeasurableSet s} =>
      Set.univ.pi fun i => (S i).val) := by
  rintro _ ⟨S1, rfl⟩ _ ⟨S2, rfl⟩ _
  refine ⟨fun i => ⟨(S1 i).val ∩ (S2 i).val, (S1 i).property.inter (S2 i).property⟩, ?_⟩
  ext x; simp [forall_and]

open Classical in
lemma generateFrom_univ_pi {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) =
      MeasurableSpace.generateFrom
        (Set.range fun S : (i : ι) → {s : Set (X i) // MeasurableSet s} =>
          Set.univ.pi fun i => (S i).val) := by
  apply le_antisymm
  · refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr fun s hs => ?_
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨fun j => if h : j = i then ⟨h ▸ s, h ▸ hs⟩ else ⟨Set.univ, MeasurableSet.univ⟩, ?_⟩
    ext x
    simp only [Set.mem_univ_pi, Set.mem_preimage]
    constructor
    · intro h; simpa using h i
    · intro hx j
      by_cases h : j = i
      · subst h; simpa using hx
      · simp [h]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨S, rfl⟩
    exact MeasurableSet.univ_pi fun i => (S i).property

/-- Splitting `finPiProb` on `Fin (n + 1)` at an arbitrary coordinate `j : Fin (n + 1)` via
`MeasurableEquiv.piFinSuccAbove`. -/
lemma finPiProb_piFinSuccAbove {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbMeas (X i)) (j : Fin (n + 1)) {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    finPiProb μ E =
      (prodProb (μ j) (finPiProb (fun k : Fin n => μ (j.succAbove k)))).map
        (MeasurableEquiv.piFinSuccAbove X j).symm
        (MeasurableEquiv.piFinSuccAbove X j).symm.measurable E := by
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  rw [finPiProb_univ_pi μ (fun i => (S i).val) (fun i => (S i).property)]
  change ∏ i : Fin (n + 1), μ i (S i).val =
    prodProb (μ j) (finPiProb fun k => μ (j.succAbove k))
      ((MeasurableEquiv.piFinSuccAbove X j).symm ⁻¹' Set.univ.pi fun i => (S i).val)
  have hpre : (MeasurableEquiv.piFinSuccAbove X j).symm ⁻¹' (Set.univ.pi fun i => (S i).val) =
      (S j).val ×ˢ Set.univ.pi (fun k : Fin n => (S (j.succAbove k)).val) := by
    ext ⟨xj, xs⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun k => by simpa using h (j.succAbove k)⟩
    · rintro ⟨hj, hs⟩ i
      by_cases hij : i = j
      · subst hij; simpa using hj
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        simpa using hs k
  rw [hpre,
    prodProb_prod (μ j) _ (S j).property (MeasurableSet.univ_pi fun k =>
    (S (j.succAbove k)).property),
    finPiProb_univ_pi (fun k => μ (j.succAbove k)) (fun k => (S (j.succAbove k)).val)
      (fun k => (S (j.succAbove k)).property),
    Fin.prod_univ_succAbove _ j]

/-! ### Section 2: Carathéodory Extension and Compact Cantor Product Probability Measures -/

section CantorProduct

/-- Self-contained Carathéodory measurability predicate for an `OuterMeasure`. -/
def IsCarath {α : Type*} (m : MeasureTheory.OuterMeasure α) (s : Set α) : Prop :=
  ∀ t : Set α, m (t ∩ s) + m (t \ s) ≤ m t

lemma isCarath_iff_eq {α : Type*} {m : MeasureTheory.OuterMeasure α} {s : Set α} :
    IsCarath m s ↔ ∀ t : Set α, m (t ∩ s) + m (t \ s) = m t := by
  constructor
  · intro h t
    exact le_antisymm (h t) (MeasureTheory.measure_le_inter_add_sdiff m t s)
  · intro h t; exact (h t).le

lemma isCarath_empty {α : Type*} (m : MeasureTheory.OuterMeasure α) : IsCarath m ∅ := by
  intro t; simp

lemma isCarath_compl {α : Type*} {m : MeasureTheory.OuterMeasure α} {s : Set α}
    (hs : IsCarath m s) : IsCarath m sᶜ := by
  intro t
  have h1 : t ∩ sᶜ = t \ s := rfl
  have h2 : t \ sᶜ = t ∩ s := by ext x; simp
  rw [h1, h2, add_comm]
  exact hs t

lemma isCarath_union {α : Type*} {m : MeasureTheory.OuterMeasure α} {s₁ s₂ : Set α}
    (h1 : IsCarath m s₁) (h2 : IsCarath m s₂) : IsCarath m (s₁ ∪ s₂) := by
  intro t
  have hsplit : m (t ∩ (s₁ ∪ s₂)) ≤ m (t ∩ s₁) + m ((t \ s₁) ∩ s₂) := by
    have hsub : t ∩ (s₁ ∪ s₂) ⊆ (t ∩ s₁) ∪ ((t \ s₁) ∩ s₂) := by
      intro x ⟨hx, hx12⟩
      by_cases h : x ∈ s₁
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨⟨hx, h⟩, hx12.resolve_left h⟩
    exact (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
  have hdiff : t \ (s₁ ∪ s₂) = (t \ s₁) \ s₂ := by ext x; simp [not_or, and_assoc]
  calc m (t ∩ (s₁ ∪ s₂)) + m (t \ (s₁ ∪ s₂))
      ≤ m (t ∩ s₁) + m ((t \ s₁) ∩ s₂) + m ((t \ s₁) \ s₂) := by
        rw [hdiff]; exact add_le_add_left hsplit _
    _ = m (t ∩ s₁) + (m ((t \ s₁) ∩ s₂) + m ((t \ s₁) \ s₂)) := add_assoc _ _ _
    _ ≤ m (t ∩ s₁) + m (t \ s₁) := add_le_add_right (h2 (t \ s₁)) _
    _ ≤ m t := h1 t

lemma isCarath_biUnion_finset {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (N : ℕ) :
    IsCarath m (⋃ k ∈ Finset.range N, f k) := by
  induction N with
  | zero => simpa using isCarath_empty m
  | succ N ih =>
    have heq : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
    rw [heq]; exact isCarath_union ih (hf N)

lemma isCarath_disjoint_sum {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (hd : Pairwise (Disjoint on f))
    (t : Set α) (N : ℕ) :
    m (t ∩ ⋃ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, m (t ∩ f k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have heq : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
    have h1 := (isCarath_iff_eq.mp (hf N)) (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N))
    have ha : (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N)) ∩ f N = t ∩ f N := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨⟨ht, _⟩, hfn⟩ => ⟨ht, hfn⟩, fun ⟨ht, hfn⟩ => ⟨⟨ht, Or.inr hfn⟩, hfn⟩⟩
    have hb : (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N)) \ f N = t ∩ ⋃ k ∈ Finset.range N, f k := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨ht, ⟨k, hk, hxk⟩ | hxn⟩, hnot⟩
        · exact ⟨ht, k, hk, hxk⟩
        · exact (hnot hxn).elim
      · rintro ⟨ht, k, hk, hxk⟩
        refine ⟨⟨ht, Or.inl ⟨k, hk, hxk⟩⟩, fun hxn => ?_⟩
        exact Set.disjoint_left.mp (hd (Nat.ne_of_lt hk)) hxk hxn
    rw [heq, ← h1, ha, hb, ih, Finset.sum_range_succ, add_comm]

lemma isCarath_iUnion_disjoint {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (hd : Pairwise (Disjoint on f)) :
    IsCarath m (⋃ n, f n) ∧ ∀ t : Set α, m (t ∩ ⋃ n, f n) = ∑' n, m (t ∩ f n) := by
  have hsum_le : ∀ t : Set α, (∑' n, m (t ∩ f n)) + m (t \ ⋃ n, f n) ≤ m t := by
    intro t
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
    refine iSup_le fun N => ?_
    rw [← isCarath_disjoint_sum f hf hd t N]
    have hsub : t \ (⋃ n, f n) ⊆ t \ (⋃ k ∈ Finset.range N, f k) := by
      intro x ⟨ht, hnot⟩
      refine ⟨ht, fun hx => hnot ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
      exact ⟨hx.choose, hx.choose_spec.2⟩
    exact (add_le_add_right (m.mono hsub) _).trans (isCarath_biUnion_finset f hf N t)
  have hle_sum : ∀ t : Set α, m (t ∩ ⋃ n, f n) ≤ ∑' n, m (t ∩ f n) := by
    intro t
    rw [Set.inter_iUnion]
    exact MeasureTheory.measure_iUnion_le (fun n => t ∩ f n)
  refine ⟨fun t => (add_le_add_left (hle_sum t) _).trans (hsum_le t), fun t => ?_⟩
  apply le_antisymm (hle_sum t)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← isCarath_disjoint_sum f hf hd t N]
  refine m.mono fun x ⟨ht, hx⟩ => ⟨ht, ?_⟩
  simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
  exact ⟨hx.choose, hx.choose_spec.2⟩

open Classical in
lemma isCarath_iUnion {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) : IsCarath m (⋃ n, f n) := by
  let g : ℕ → Set α := fun n => f n \ ⋃ k ∈ Finset.range n, f k
  have hgm : ∀ n, IsCarath m (g n) := fun n => by
    have hdiff : g n = ((f n)ᶜ ∪ ⋃ k ∈ Finset.range n, f k)ᶜ := by
      ext x; simp [g]
    rw [hdiff]
    exact isCarath_compl (isCarath_union (isCarath_compl (hf n)) (isCarath_biUnion_finset f hf n))
  have hgd : Pairwise (Disjoint on g) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    change Disjoint (g i) (g j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxi.1)
  have hunion : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hxn⟩; exact ⟨n, hxn.1⟩
    · intro hx
      refine ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro k hk hxk
      exact Nat.find_min hx hk hxk
  rw [← hunion]
  exact (isCarath_iUnion_disjoint g hgm hgd).1

/-- Build a `ProbMeas` from an `OuterMeasure` whose Carathéodory sets contain all measurable sets.
-/
def probMeasOfOuter {α : Type*} [MeasurableSpace α]
    (m : MeasureTheory.OuterMeasure α) (huniv : m Set.univ = 1)
    (hcar : ∀ s, MeasurableSet s → IsCarath m s) : ProbMeas α where
  toFun s := m s
  empty := m.empty
  univ := huniv
  m_iUnion f hf hd := by
    have h := (isCarath_iUnion_disjoint f (fun n => hcar (f n) (hf n)) hd).2 Set.univ
    simpa [Set.univ_inter] using h

/-- Cylinder representation `(F, S)` on `∀ i : ι, X i`. -/
abbrev Cyl {ι : Type*} (X : ι → Type*) :=
  Σ F : Finset ι, Set (∀ i : F, X i.val)

/-- Cylinder subset of `∀ i, X i` determined by a finite-dimensional cylinder `(F, S)`. -/
def cylSet {ι : Type*} {X : ι → Type*} (C : Cyl X) : Set (∀ i, X i) :=
  {x | (fun i : C.1 => x i.val) ∈ C.2}

open Classical in
/-- Product probability weight of a finite-dimensional cylinder `C`. -/
noncomputable def cylProb {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C : Cyl X) : ℝ≥0∞ :=
  ∑ y : (∀ i : C.1, X i.val), if y ∈ C.2 then ∏ i : C.1, w i.val {y i} else 0

open Classical in
lemma cylProb_sum_univ {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (F : Finset ι) :
    ∑ y : (∀ i : F, X i.val), ∏ i : F, w i.val {y i} = 1 := by
  rw [← Fintype.prod_sum (fun (i : F) (v : X i.val) => w i.val {v})]
  refine Finset.prod_eq_one fun i _ => ?_
  have hpart : (⋃ v ∈ (Finset.univ : Finset (X i.val)), ({v} : Set (X i.val))) = Set.univ := by
    ext v; simp
  have hsum := (w i.val).biUnion_finset_disjoint Finset.univ (fun v => ({v} : Set (X i.val)))
    (fun _ _ => MeasurableSet.of_discrete)
    (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])
  rw [hpart, (w i.val).univ] at hsum
  exact hsum.symm

open Classical in
lemma cylProb_refine {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂)
    (S : Set (∀ i : F₁, X i.val)) :
    cylProb w ⟨F₂, {y | (fun i : F₁ => y ⟨i.val, hsub i.property⟩) ∈ S}⟩ = cylProb w ⟨F₁, S⟩ := by
  unfold cylProb
  let e : (∀ i : F₂, X i.val) ≃ (∀ i : F₁, X i.val) × (∀ i : {j : F₂ // j.val ∉ F₁}, X i.val.val) :=
    { toFun := fun y => (fun i => y ⟨i.val, hsub i.property⟩, fun j => y j.val)
      invFun := fun p i => if hi : i.val ∈ F₁ then p.1 ⟨i.val, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun y => by ext i; dsimp; split_ifs <;> rfl
      right_inv := fun p => by
        ext i
        · dsimp; exact dite_eq_left i.property
        · dsimp; exact dite_eq_right i.property }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  have hcond : ∀ y2 : (∀ i : {j : F₂ // j.val ∉ F₁}, X i.val.val),
      ((fun i : F₁ => e.symm (y1, y2) ⟨i.val, hsub i.property⟩) ∈ S) ↔ y1 ∈ S := by
    intro y2
    have heq : (fun i : F₁ => e.symm (y1, y2) ⟨i.val, hsub i.property⟩) = y1 := by
      ext i
      change (if hi : i.val ∈ F₁ then y1 ⟨i.val, hi⟩ else y2 ⟨⟨i.val, hsub i.property⟩, hi⟩) = y1 i
      exact dite_eq_left i.property
    rw [heq]
  simp only [Set.mem_ofPred_eq]
  by_cases hy1 : y1 ∈ S
  · simp_rw [ite_eq_left ((hcond _).mpr hy1), ite_eq_left hy1]
    have hprod : ∀ y2 : (∀ i : {j : F₂ // j.val ∉ F₁}, X i.val.val),
        ∏ i : F₂, w i.val {e.symm (y1, y2) i} =
        (∏ i : F₁, w i.val {y1 i}) * ∏ j : {j : F₂ // j.val ∉ F₁}, w j.val.val {y2 j} := by
      intro y2
      have hsplit := Fintype.prod_subtype_mul_prod_subtype (p := fun i : F₂ => i.val ∈ F₁)
        (f := fun i : F₂ => w i.val {e.symm (y1, y2) i})
      rw [← hsplit]
      congr 1
      · refine Fintype.prod_equiv
          { toFun := fun i : {i : F₂ // i.val ∈ F₁} => ⟨i.val.val, i.property⟩
            invFun := fun i : F₁ => ⟨⟨i.val, hsub i.property⟩, i.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun i => ?_
        have hval : e.symm (y1, y2) i.val = y1 ⟨i.val.val, i.property⟩ := by
          change (if hi : i.val.val ∈ F₁ then y1 ⟨i.val.val, hi⟩ else y2 ⟨i.val, hi⟩) =
            y1 ⟨i.val.val, i.property⟩
          exact dite_eq_left i.property
        rw [hval]; rfl
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hval : e.symm (y1, y2) j.val = y2 j := by
          change (if hi : j.val.val ∈ F₁ then y1 ⟨j.val.val, hi⟩ else y2 ⟨j.val, hi⟩) = y2 j
          exact dite_eq_right j.property
        rw [hval]
    simp_rw [hprod, ← Finset.mul_sum]
    have hsum1 : ∑ y2 : (∀ j : {j : F₂ // j.val ∉ F₁}, X j.val.val),
        ∏ j : {j : F₂ // j.val ∉ F₁}, w j.val.val {y2 j} = 1 := by
      rw [← Fintype.prod_sum (fun (j : {j : F₂ // j.val ∉ F₁}) (v : X j.val.val) =>
        w j.val.val {v})]
      refine Finset.prod_eq_one fun j _ => ?_
      have hpart : (⋃ v ∈ (Finset.univ : Finset (X j.val.val)), ({v} : Set (X j.val.val))) =
        Set.univ := by
        ext v; simp
      have hsum :=
        (w j.val.val).biUnion_finset_disjoint Finset.univ (fun v => ({v} : Set (X j.val.val)))
        (fun _ _ => MeasurableSet.of_discrete)
        (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])
      rw [hpart, (w j.val.val).univ] at hsum
      exact hsum.symm
    rw [hsum1, mul_one]
  · simp_rw [ite_eq_right (fun h => hy1 ((hcond _).mp h)), ite_eq_right hy1, Finset.sum_const_zero]

open Classical in
lemma cylProb_mono_of_subset {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) {C : Cyl X} {J : Finset ℕ} (D : ℕ → Cyl X)
    (hcov : cylSet C ⊆ ⋃ j ∈ J, cylSet (D j)) :
    cylProb w C ≤ ∑ j ∈ J, cylProb w (D j) := by
  let F : Finset ι := C.1 ∪ J.biUnion (fun j => (D j).1)
  have hCF : C.1 ⊆ F := Finset.subset_union_left
  have hDF : ∀ j ∈ J, (D j).1 ⊆ F := fun j hj =>
    (Finset.subset_biUnion_of_mem (fun j => (D j).1) hj).trans Finset.subset_union_right
  rw [← cylProb_refine w hCF C.2, ← Finset.sum_attach J (fun j => cylProb w (D j))]
  have hDref : ∑ j ∈ J.attach, cylProb w (D j.val) =
      ∑ j ∈ J.attach,
        cylProb w ⟨F,
          {y | (fun i : (D j.val).1 =>
          y ⟨i.val, hDF j.val j.property i.property⟩) ∈ (D j.val).2}⟩ :=
    Finset.sum_congr rfl fun j _ => (cylProb_refine w (hDF j.val j.property) (D j.val).2).symm
  rw [hDref]
  unfold cylProb
  dsimp only
  rw [Finset.sum_comm (s := J.attach) (t := (Finset.univ : Finset (∀ i : F, X i.val)))]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Set.mem_ofPred_eq]
  by_cases hy : (fun i : C.1 => y ⟨i.val, hCF i.property⟩) ∈ C.2
  · rw [ite_eq_left hy]
    let x : ∀ i, X i := fun i => if hi : i ∈ F then y ⟨i, hi⟩ else Classical.arbitrary (X i)
    have hxC : x ∈ cylSet C := by
      change (fun i : C.1 => x i.val) ∈ C.2
      convert hy using 1
      ext i; simp [x, hCF i.property]
    have hxU := hcov hxC
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨j, hj, hxDj⟩ := hxU
    have hyj : (fun i : (D j).1 => y ⟨i.val, hDF j hj i.property⟩) ∈ (D j).2 := by
      change (fun i : (D j).1 => x i.val) ∈ (D j).2 at hxDj
      convert hxDj using 1
      ext i; simp [x, hDF j hj i.property]
    calc ∏ i : F, w i.val {y i}
        = (if (fun i : (D j).1 => y ⟨i.val, hDF j hj i.property⟩) ∈ (D j).2 then ∏ i : F,
          w i.val {y i} else 0) :=
          (ite_eq_left hyj).symm
      _ ≤ ∑ j' ∈ J.attach,
        if (fun i : (D j'.val).1 => y ⟨i.val, hDF j'.val j'.property i.property⟩) ∈ (D j'.val).2
            then ∏ i : F, w i.val {y i} else 0 :=
          Finset.single_le_sum (f := fun j' : {j // j ∈ J} =>
            if (fun i : (D j'.val).1 => y ⟨i.val, hDF j'.val j'.property i.property⟩) ∈ (D j'.val).2
            then ∏ i : F, w i.val {y i} else 0) (fun _ _ => zero_le) (Finset.mem_attach J ⟨j, hj⟩)
  · rw [ite_eq_right hy]; exact zero_le

open Classical in
lemma cylProb_inter_add_diff {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C D : Cyl X) :
    ∃ (C₁ C₂ : Cyl X),
      cylSet C₁ = cylSet C ∩ cylSet D ∧
      cylSet C₂ = cylSet C \ cylSet D ∧
      cylProb w C₁ + cylProb w C₂ = cylProb w C := by
  let F : Finset ι := C.1 ∪ D.1
  have hCF : C.1 ⊆ F := Finset.subset_union_left
  have hDF : D.1 ⊆ F := Finset.subset_union_right
  let SC : Set (∀ i : F, X i.val) := {y | (fun i : C.1 => y ⟨i.val, hCF i.property⟩) ∈ C.2}
  let SD : Set (∀ i : F, X i.val) := {y | (fun i : D.1 => y ⟨i.val, hDF i.property⟩) ∈ D.2}
  refine ⟨⟨F, SC ∩ SD⟩, ⟨F, SC \ SD⟩, ?_, ?_, ?_⟩
  · ext x; simp only [cylSet, SC, SD, Set.mem_ofPred_eq, Set.mem_inter_iff]
  · ext x; simp only [cylSet, SC, SD, Set.mem_ofPred_eq, Set.mem_sdiff]
  · rw [← cylProb_refine w hCF C.2]
    unfold cylProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hC : y ∈ SC <;> by_cases hD : y ∈ SD <;> simp [hC, hD, SC]

/-- Outer measure generated by finite-dimensional cylinder probabilities on `∀ i : ι, X i`. -/
noncomputable def cantorOuter {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) : MeasureTheory.OuterMeasure (∀ i, X i) where
  measureOf A := ⨅ (C : ℕ → Cyl X) (_ : A ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)
  empty := by
    apply le_antisymm
    · refine (iInf₂_le (f := fun (C : ℕ → Cyl X) (_ : (∅ : Set (∀ i, X i)) ⊆ ⋃ j, cylSet (C j)) =>
        ∑' j, cylProb w (C j)) (fun _ => ⟨∅, ∅⟩) (Set.empty_subset _)).trans ?_
      simp [cylProb]
    · exact zero_le
  mono {A B} hAB := le_iInf₂ fun C hBC => iInf₂_le C (hAB.trans hBC)
  iUnion_nat A _ := by
    by_cases htop : ∑' n,
      (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hne : ∀ n,
        (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) ≠ ⊤ :=
        fun n => ne_top_of_le_ne_top htop
          (le_tsum (fun n => ⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)),
            ∑' j, cylProb w (C j)) n)
      have hex : ∀ n, ∃ C : ℕ → Cyl X, (A n ⊆ ⋃ j, cylSet (C j)) ∧
          ∑' j, cylProb w (C j) ≤
            (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
            (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
        intro n
        have hlt : (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) <
            (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
            (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
          refine ENNReal.lt_add_right (hne n) ?_
          exact (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hε.ne')
            (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top (n + 1)))).ne'
        obtain ⟨C, hC⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hcov, hlt'⟩ := iInf_lt_iff.mp hC
        exact ⟨C, hcov, hlt'.le⟩
      choose C hCcov hCsum using hex
      let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
      let D : ℕ → Cyl X := fun k => C (e k).1 (e k).2
      have hDcov : (⋃ n, A n) ⊆ ⋃ k, cylSet (D k) := by
        intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨n, hxn⟩ := hx
        have hx2 := hCcov n hxn
        simp only [Set.mem_iUnion] at hx2
        obtain ⟨j, hxj⟩ := hx2
        refine ⟨e.symm (n, j), ?_⟩
        simpa [D] using hxj
      refine (iInf₂_le D hDcov).trans ?_
      have htsum_eq : ∑' k, cylProb w (D k) = ∑' n, ∑' j, cylProb w (C n j) := by
        rw [Equiv.tsum_eq e (fun p : ℕ × ℕ => cylProb w (C p.1 p.2)), tsum_prod']
      rw [htsum_eq]
      calc ∑' n, ∑' j, cylProb w (C n j)
          ≤ ∑' n, ((⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
              (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹) := tsum_le_tsum hCsum
        _ = (∑' n, ⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
              (ε : ℝ≥0∞) * ∑' n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [tsum_add, ENNReal.tsum_mul_left]
        _ ≤ (∑' n, ⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) + ε := by
              gcongr
              have hgeom : ∑' n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
                have hterm : ∀ n : ℕ,
                  ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := by
                  intro n
                  rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                    ENNReal.inv_pow]
                simp_rw [hterm]
                rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
                have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
                  have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
                    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
                  exact (ENNReal.eq_sub_of_add_eq (by simp) h1).symm
                rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
              rw [hgeom, mul_one]

lemma cantorOuter_cylSet {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C : Cyl X) :
    cantorOuter w (cylSet C) = cylProb w C := by
  apply le_antisymm
  · let D : ℕ → Cyl X := fun j => if j = 0 then C else ⟨∅, ∅⟩
    have hcov : cylSet C ⊆ ⋃ j, cylSet (D j) :=
      fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa [D] using hx⟩
    refine (iInf₂_le D hcov).trans ?_
    rw [tsum_eq_single 0]
    · simp [D]
    · intro j hj
      have hDj : D j = ⟨∅, ∅⟩ := ite_eq_right hj
      rw [hDj]; simp [cylProb]
  · refine le_iInf₂ fun D hcov => ?_
    let : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
    have : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
    have hclopen : ∀ E : Cyl X, IsOpen (cylSet E) ∧ IsClosed (cylSet E) := by
      intro E
      have hcont : Continuous (fun x : (∀ i, X i) => fun i : E.1 => x i.val) :=
        continuous_pi fun i => continuous_apply i.val
      exact ⟨isOpen_discrete E.2 |>.preimage hcont, isClosed_discrete E.2 |>.preimage hcont⟩
    have hcomp : IsCompact (cylSet C) := (hclopen C).2.isCompact
    obtain ⟨J, hJcov⟩ := hcomp.elim_finite_subcover (fun j => cylSet (D j))
      (fun j => (hclopen (D j)).1) hcov
    exact (cylProb_mono_of_subset w D hJcov).trans (sum_le_tsum J)

lemma cantorOuter_isCarath_cyl {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (D : Cyl X) :
    IsCarath (cantorOuter w) (cylSet D) := by
  intro A
  refine le_iInf₂ fun C hAcov => ?_
  choose C1 C2 hC1 hC2 hCsum using fun j => cylProb_inter_add_diff w (C j) D
  have hcov1 : A ∩ cylSet D ⊆ ⋃ j, cylSet (C1 j) := by
    intro x ⟨hxA, hxD⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hAcov hxA)
    exact Set.mem_iUnion.mpr ⟨j, by rw [hC1 j]; exact ⟨hxj, hxD⟩⟩
  have hcov2 : A \ cylSet D ⊆ ⋃ j, cylSet (C2 j) := by
    intro x ⟨hxA, hxD⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hAcov hxA)
    exact Set.mem_iUnion.mpr ⟨j, by rw [hC2 j]; exact ⟨hxj, hxD⟩⟩
  calc cantorOuter w (A ∩ cylSet D) + cantorOuter w (A \ cylSet D)
      ≤ (∑' j, cylProb w (C1 j)) + (∑' j, cylProb w (C2 j)) :=
        add_le_add (iInf₂_le C1 hcov1) (iInf₂_le C2 hcov2)
    _ = ∑' j, (cylProb w (C1 j) + cylProb w (C2 j)) := tsum_add.symm
    _ = ∑' j, cylProb w (C j) := tsum_congr hCsum

open Classical in
/-- The σ-algebra on `∀ i, X i` is generated by finite-box cylinders `Set.pi F t`. -/
lemma isPiSystem_finset_pi {ι : Type*} {X : ι → Type*} :
    IsPiSystem (Set.range fun p : Finset ι × (∀ i, Set (X i)) => (p.1 : Set ι).pi p.2) := by
  rintro _ ⟨⟨F1, t1⟩, rfl⟩ _ ⟨⟨F2, t2⟩, rfl⟩ _
  refine ⟨⟨F1 ∪ F2, fun i =>
    (if i ∈ F1 then t1 i else Set.univ) ∩ (if i ∈ F2 then t2 i else Set.univ)⟩, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
  constructor
  · intro h
    refine ⟨fun i hi1 => ?_, fun i hi2 => ?_⟩
    · have := (h i (Or.inl hi1)).1; simpa [hi1] using this
    · have := (h i (Or.inr hi2)).2; simpa [hi2] using this
  · rintro ⟨h1, h2⟩ i (hi1 | hi2)
    · refine ⟨by simp [hi1, h1 i hi1], ?_⟩
      by_cases h : i ∈ F2 <;> simp [h, h2]
    · refine ⟨?_, by simp [hi2, h2 i hi2]⟩
      by_cases h : i ∈ F1 <;> simp [h, h1]

open Classical in
lemma generateFrom_finset_pi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) =
      MeasurableSpace.generateFrom
        (Set.range fun p : Finset ι × (∀ i, Set (X i)) => (p.1 : Set ι).pi p.2) := by
  apply le_antisymm
  · refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr fun s _ => ?_
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨⟨{i}, fun j => if h : j = i then h ▸ s else Set.univ⟩, ?_⟩
    ext x; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨F, t⟩, rfl⟩
    exact MeasurableSet.pi F.countable_toSet fun i _ => MeasurableSet.of_discrete

/-- Compact Cantor infinite-product probability measure on `∀ i : ι, X i` for any index type `ι`
and finite discrete coordinate spaces `X i`. -/
noncomputable def cantorProb {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) : ProbMeas (∀ i, X i) :=
  probMeasOfOuter (cantorOuter w)
    (by
      have huniv : (Set.univ : Set (∀ i, X i)) = cylSet ⟨∅, Set.univ⟩ := by ext x; simp [cylSet]
      rw [huniv, cantorOuter_cylSet w ⟨∅, Set.univ⟩]
      simp [cylProb])
    (by
      have hcar_alg : MeasurableSpace.pi ≤
          { MeasurableSet' := IsCarath (cantorOuter w)
            measurableSet_empty := isCarath_empty (cantorOuter w)
            measurableSet_compl := fun _ hs => isCarath_compl hs
            measurableSet_iUnion := fun f hf => isCarath_iUnion f hf } := by
        rw [generateFrom_finset_pi]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨⟨F, t⟩, rfl⟩
        have hcyl : (F : Set ι).pi t = cylSet ⟨F, Set.univ.pi fun i : F => t i.val⟩ := by
          ext x; simp [cylSet]
        change IsCarath (cantorOuter w) ((F : Set ι).pi t)
        rw [hcyl]
        exact cantorOuter_isCarath_cyl w _
      exact fun s hs => hcar_alg s hs)

open Classical in
lemma cantorProb_pi {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (F : Finset ι) (t : ∀ i, Set (X i)) :
    cantorProb w ((F : Set ι).pi t) = ∏ i ∈ F, w i (t i) := by
  have hcyl : (F : Set ι).pi t = cylSet ⟨F, Set.univ.pi fun i : F => t i.val⟩ := by
    ext x; simp [cylSet]
  change cantorOuter w ((F : Set ι).pi t) = ∏ i ∈ F, w i (t i)
  rw [hcyl, cantorOuter_cylSet w]
  unfold cylProb
  have hprod : ∑ y : (∀ i : F, X i.val),
      (if y ∈ Set.univ.pi (fun i : F => t i.val) then ∏ i : F, w i.val {y i} else 0) =
      ∏ i : F, ∑ v : X i.val, (if v ∈ t i.val then w i.val {v} else 0) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : ∀ i : F, y i ∈ t i.val
    · have hy' : y ∈ Set.univ.pi fun i : F => t i.val := fun i _ => hy i
      rw [ite_eq_left hy']
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hy i)).symm
    · have hy' : y ∉ Set.univ.pi fun i : F => t i.val := fun h => hy fun i => h i (Set.mem_univ i)
      rw [ite_eq_right hy']
      push Not at hy
      obtain ⟨i0, hi0⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)).symm
  rw [hprod, ← Finset.prod_attach F (fun i => w i (t i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have heq : t i.val = ⋃ v ∈ (Finset.univ : Finset (X i.val)).filter (· ∈ t i.val),
    ({v} : Set (X i.val)) := by
    ext v; simp
  conv_rhs => rw [heq]
  rw [(w i.val).biUnion_finset_disjoint _ (fun v => ({v} : Set (X i.val)))
    (fun _ _ => MeasurableSet.of_discrete)
    (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])]
  rw [Finset.sum_filter]

/-- Splitting `cantorProb` along any deterministic predicate `p : ι → Prop`. -/
lemma cantorProb_split_pred {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (p : ι →
      Prop) [DecidablePred p] {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    cantorProb w E =
      (prodProb (cantorProb (fun i : {i // p i} => w i.val))
        (cantorProb (fun i : {i // ¬ p i} => w i.val))).map
        (MeasurableEquiv.piEquivPiSubtypeProd X p).symm
        (MeasurableEquiv.piEquivPiSubtypeProd X p).symm.measurable E := by
  refine ProbMeas.ext_of_piSystem generateFrom_finset_pi isPiSystem_finset_pi ?_ E hE
  rintro _ ⟨⟨F, t⟩, rfl⟩
  rw [cantorProb_pi w F t]
  let F1 : Finset {i // p i} := F.subtype p
  let F2 : Finset {i // ¬ p i} := F.subtype (fun i => ¬ p i)
  have hpre : (MeasurableEquiv.piEquivPiSubtypeProd X p).symm ⁻¹' ((F : Set ι).pi t) =
      ((F1 : Set {i // p i}).pi (fun i => t i.val)) ×ˢ
      ((F2 : Set {i // ¬ p i}).pi (fun i => t i.val)) := by
    ext ⟨x1, x2⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, F1, F2,
      Finset.mem_subtype, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [Equiv.piEquivPiSubtypeProd, i.property] using h i.val hi,
             fun i hi => by simpa [Equiv.piEquivPiSubtypeProd, i.property] using h i.val hi⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hp : p i
      · simpa [Equiv.piEquivPiSubtypeProd, hp] using h1 ⟨i, hp⟩ hi
      · simpa [Equiv.piEquivPiSubtypeProd, hp] using h2 ⟨i, hp⟩ hi
  change ∏ i ∈ F, w i (t i) = prodProb _ _ ((MeasurableEquiv.piEquivPiSubtypeProd X p).symm ⁻¹' _)
  rw [hpre, prodProb_prod _ _
    (MeasurableSet.pi F1.countable_toSet fun _ _ => MeasurableSet.of_discrete)
    (MeasurableSet.pi F2.countable_toSet fun _ _ => MeasurableSet.of_discrete),
    cantorProb_pi, cantorProb_pi]
  have hsplit := Finset.prod_filter_mul_prod_filter_not F p (fun i => w i (t i))
  rw [← hsplit]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.property⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.property⟩, rfl⟩)
      (fun _ _ => rfl)

/-- Reindexing `cantorProb` along an equivalence `e : α ≃ ι`. -/
lemma cantorProb_reindexing {α ι : Type*} {X : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (w : ι → ProbMeas X) (e : α ≃ ι) {E : Set (ι → X)} (hE : MeasurableSet E) :
    cantorProb w E =
      (cantorProb (fun a : α => w (e a))).map (fun f i => f (e.symm i))
        (measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)) E := by
  refine ProbMeas.ext_of_piSystem generateFrom_finset_pi isPiSystem_finset_pi ?_ E hE
  rintro _ ⟨⟨F, t⟩, rfl⟩
  rw [cantorProb_pi w F t]
  change ∏ i ∈ F,
    w i (t i) = cantorProb (fun a => w (e a)) ((fun f i => f (e.symm i)) ⁻¹' (F : Set ι).pi t)
  have hpre : (fun f : α → X => fun i : ι => f (e.symm i)) ⁻¹' ((F : Set ι).pi t) =
      ((F.map e.symm.toEmbedding : Finset α) : Set α).pi (fun a => t (e a)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro h a ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (e.symm i) ⟨i, hi, rfl⟩
  rw [hpre, cantorProb_pi]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => by simp


end CantorProduct
end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
