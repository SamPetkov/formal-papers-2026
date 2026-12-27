module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence
Intervals from Replicate Means Without Integrand Bounds",
Hexagon 2612.01053v1 (30 November 2026), https://hexagonmath.org/2612.01053v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/qmc-ci-bounds-lean/tree/035607762c6c9f3eec9af3a4f07bebdf4cd79d29
-/

public import Papers.qmc_ci_bounds.Part01

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Part 2)

Part 2 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

/-- Monotone Convergence Theorem for `[0, 1]`-valued measurable functions. -/
lemma probExpect_iSup_of_monotone {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ m, IsUnitMeasurable (f m))
    (hmono : ∀ m x, f m x ≤ f (m + 1) x) :
    probExpect μ (fun x => ⨆ m, f m x) = ⨆ m, probExpect μ (f m) := by
  have hsup : IsUnitMeasurable (fun x => ⨆ m, f m x) := IsUnitMeasurable.iSup hf
  apply le_antisymm
  · refine le_of_forall_add_inv_two_pow fun n => ?_
    refine le_trans (probExpect_le_dyadicU n μ hsup) ?_
    unfold dyadicU
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < ⨆ m, f m x} =
        ⨆ m, μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f m x} := by
      intro k _
      have heq : {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < ⨆ m, f m x} =
          ⋃ m, {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f m x} := by
        ext x; simp [lt_iSup_iff]
      rw [heq]
      refine μ.iUnion_eq_iSup_of_monotone _ (fun m => (hf m).2.2 _) ?_
      exact monotone_nat_of_le_succ fun m x hx => lt_of_lt_of_le hx (hmono m x)
    rw [Finset.sum_congr rfl hterm]
    -- Finite sum of monotone iSups equals iSup of finite sums
    have hsum_sup : ∀ (I : Finset ℕ) (g : ℕ → ℕ → ℝ≥0∞),
        (∀ k, Monotone (g k)) →
        ∑ k ∈ I, ⨆ m, g k m = ⨆ m, ∑ k ∈ I, g k m := by
      intro I g hg
      classical
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        apply le_antisymm
        · rw [ENNReal.iSup_add]
          simp_rw [ENNReal.add_iSup]
          refine iSup_le fun m1 => iSup_le fun m2 => ?_
          calc g a m1 + ∑ k ∈ s, g k m2
              ≤ g a (max m1 m2) + ∑ k ∈ s, g k (max m1 m2) := by
                gcongr
                · exact hg a (le_max_left m1 m2)
                · exact hg _ (le_max_right m1 m2)
            _ = ∑ k ∈ insert a s, g k (max m1 m2) :=
                (Finset.sum_insert (f := fun k => g k (max m1 m2)) ha).symm
            _ ≤ ⨆ m, ∑ k ∈ insert a s, g k m :=
              le_iSup (fun m => ∑ k ∈ insert a s, g k m) (max m1 m2)
        · refine iSup_le fun m => ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (le_iSup (g a) m) (le_iSup (fun m => ∑ k ∈ s, g k m) m)
    have hsum_apply := hsum_sup (Finset.range (2 ^ n))
      (fun k m => μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f m x})
      (fun k => monotone_nat_of_le_succ fun m =>
        μ.mono ((hf m).2.2 _) ((hf (m + 1)).2.2 _) fun x hx => lt_of_lt_of_le hx (hmono m x))
    rw [hsum_apply]
    rw [ENNReal.mul_iSup]
    refine iSup_le fun m => ?_
    calc dyadicU n μ (f m) ≤ probExpect μ (f m) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
          dyadicU_le_probExpect_add n μ (hf m)
      _ ≤ (⨆ j, probExpect μ (f j)) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
          add_le_add_left (le_iSup (fun j => probExpect μ (f j)) m) _
  · exact iSup_le fun m => probExpect_mono μ (hf m) hsup fun x => le_iSup (fun j => f j x) m

/-- Reverse Fatou's Lemma for `[0, 1]`-valued measurable functions. -/
lemma limsup_probExpect_le {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ m, IsUnitMeasurable (f m)) :
    Filter.limsup (fun m => probExpect μ (f m)) Filter.atTop ≤
      probExpect μ (fun x => Filter.limsup (fun m => f m x) Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  have hrhs : (fun x => Filter.limsup (fun m => f m x) Filter.atTop) =
      fun x => ⨅ M : ℕ, ⨆ m ≥ M, f m x := by
    ext x; exact Filter.limsup_eq_iInf_iSup_of_nat
  rw [hrhs]
  let h : ℕ → α → ℝ≥0∞ := fun M x => ⨆ k : ℕ, f (M + k) x
  have hh_eq : ∀ M x, (⨆ m ≥ M, f m x) = h M x := by
    intro M x
    apply le_antisymm
    · refine iSup₂_le fun m hm => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact le_iSup (fun k => f (M + k) x) k
    · exact iSup_le fun k => le_iSup₂_of_le (M + k) (Nat.le_add_right M k) le_rfl
  simp_rw [hh_eq]
  have hh_meas : ∀ M, IsUnitMeasurable (h M) := fun M => IsUnitMeasurable.iSup fun k => hf (M + k)
  have hh_anti : ∀ M x, h (M + 1) x ≤ h M x := fun M x =>
    iSup_le fun k => by
      have : M + 1 + k = M + (k + 1) := by omega
      rw [this]; exact le_iSup (fun j => f (M + j) x) (k + 1)
  have hg_meas : IsUnitMeasurable (fun x => ⨅ M, h M x) := IsUnitMeasurable.iInf hh_meas
  refine le_of_forall_add_inv_two_pow fun n => ?_
  have h1 : (⨅ M : ℕ, ⨆ m ≥ M, probExpect μ (f m)) ≤ ⨅ M : ℕ, probExpect μ (h M) := by
    refine le_iInf fun M => iInf_le_of_le M ?_
    refine iSup₂_le fun m hm => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact probExpect_mono μ (hf (M + k)) (hh_meas M) fun x => le_iSup (fun j => f (M + j) x) k
  refine le_trans h1 ?_
  have h2 : (⨅ M : ℕ, probExpect μ (h M)) ≤
      (⨅ M : ℕ, dyadicL n μ (h M)) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    have hstep : ∀ M, probExpect μ (h M) ≤ dyadicL n μ (h M) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := fun M =>
      (probExpect_le_dyadicU n μ (hh_meas M)).trans (dyadicU_le_dyadicL_add n μ (hh_meas M))
    calc (⨅ M, probExpect μ (h M))
        ≤ ⨅ M, (dyadicL n μ (h M) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) :=
          le_iInf fun M => (iInf_le _ M).trans (hstep M)
      _ = (⨅ M, dyadicL n μ (h M)) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.iInf_add.symm
  refine le_trans h2 ?_
  gcongr
  -- Show `⨅ M, dyadicL n μ (h M) = dyadicL n μ (fun x => ⨅ M, h M x)`
  have hinf_eq : (⨅ M, dyadicL n μ (h M)) ≤ dyadicL n μ (fun x => ⨅ M, h M x) := by
    unfold dyadicL
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        ⨅ M, μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ h M x} =
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ⨅ M, h M x} := by
      intro k _
      have heq : {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ⨅ M, h M x} =
          ⋂ M, {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ h M x} := by
        ext x; simp [le_iInf_iff]
      rw [heq]
      exact (μ.iInter_eq_iInf_of_antitone _ (fun M => (hh_meas M).2.1 _)
        (antitone_nat_of_succ_le fun M x hx => le_trans hx (hh_anti M x))).symm
    have hsum_inf : ∀ (I : Finset ℕ) (g : ℕ → ℕ → ℝ≥0∞),
        (∀ k, Antitone (g k)) →
        ⨅ M, ∑ k ∈ I, g k M = ∑ k ∈ I, ⨅ M, g k M := by
      intro I g hg
      classical
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ← ih]
        apply le_antisymm
        · rw [ENNReal.iInf_add]
          simp_rw [ENNReal.add_iInf]
          refine le_iInf fun m1 => le_iInf fun m2 => ?_
          refine iInf_le_of_le (max m1 m2) ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (hg a (le_max_left m1 m2))
            (Finset.sum_le_sum fun k _ => hg k (le_max_right m1 m2))
        · refine le_iInf fun m => ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (iInf_le _ m) (iInf_le _ m)
    rw [← ENNReal.mul_iInf (by simp)]
    have hsum_apply := hsum_inf (Finset.range (2 ^ n))
      (fun k M => μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ h M x})
      (fun k => antitone_nat_of_succ_le fun M =>
        μ.mono ((hh_meas (M + 1)).2.1 _) ((hh_meas M).2.1 _) fun x hx => le_trans hx (hh_anti M x))
    rw [hsum_apply]
    rw [Finset.sum_congr rfl hterm]
  exact hinf_eq.trans (dyadicL_le_probExpect n μ _)

/-- Discrete floor `stepNat n f x = #{k < 2^n | (k+1)/2^n ≤ f x}` satisfies
`2^n * dyadicL n μ f = ∑_{a=0}^{2^n} a * μ{stepNat = a}`. -/
noncomputable def stepNat {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) : ℕ :=
  ((Finset.range (2 ^ n)).filter fun k =>
    ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x).card

lemma stepNat_le {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) :
    stepNat n f x ≤ 2 ^ n :=
  (Finset.card_filter_le _ _).trans (by simp)

lemma stepNat_ge_iff {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) {k : ℕ}
    (hk : k < 2 ^ n) :
    k + 1 ≤ stepNat n f x ↔ ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x := by
  classical
  unfold stepNat
  set S := (Finset.range (2 ^ n)).filter fun j =>
    ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x
  constructor
  · intro hcard
    by_contra hnot
    have hsub : S ⊆ Finset.range k := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      apply hnot
      refine le_trans ?_ hj.2
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.succ_le_succ hge) _
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
    omega
  · intro hle
    have hsub : Finset.range (k + 1) ⊆ S := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      refine le_trans ?_ hle
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.succ_le_of_lt hj) _
    simpa using Finset.card_le_card hsub

lemma stepNat_div_le {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) :
    ((stepNat n f x : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x := by
  rcases h : stepNat n f x with _ | k
  · simp
  · have hlt : k < 2 ^ n := by have := stepNat_le n f x; omega
    exact (stepNat_ge_iff n f x hlt).mp (by omega)

lemma lt_stepNat_succ_div {α : Type*} (n : ℕ) {f : α → ℝ≥0∞} {x : α} (hf1 : f x ≤ 1) :
    f x < ((stepNat n f x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
  by_cases hfull : stepNat n f x = 2 ^ n
  · rw [hfull]
    refine lt_of_le_of_lt hf1 ?_
    have h1 : (1 : ℝ≥0∞) = ((2 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
      (ENNReal.div_self (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)).symm
    rw [h1]
    exact ennreal_div_lt_div_of_lt (Nat.lt_succ_self (2 ^ n)) n
  · have hlt : stepNat n f x < 2 ^ n := lt_of_le_of_ne (stepNat_le n f x) hfull
    by_contra hge
    push Not at hge
    have := (stepNat_ge_iff n f x hlt).mpr hge
    omega

lemma measurableSet_stepNat_eq {α : Type*} [MeasurableSpace α] (n : ℕ)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (a : ℕ) :
    MeasurableSet {x | stepNat n f x = a} := by
  by_cases ha : a ≤ 2 ^ n
  · by_cases ha0 : a = 0
    · subst ha0
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      have : {x | stepNat n f x = 0} = {x | ((1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        rw [← stepNat_ge_iff n f x hpos]
        omega
      rw [this]; exact (hf.2.1 _).compl
    · by_cases hafull : a = 2 ^ n
      · subst hafull
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        have : {x | stepNat n f x = 2 ^ n} =
          {x | ((2 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          have hlt : m < 2 ^ n := by omega
          have h1 := stepNat_ge_iff n f x hlt
          have hm' : m + 1 = 2 ^ n := hm.symm
          rw [hm'] at h1
          have hle := stepNat_le n f x
          constructor <;> intro h
          · exact h1.mp (by omega)
          · have := h1.mpr h; omega
        rw [this]; exact hf.2.1 _
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        have hlt1 : m < 2 ^ n := by omega
        have hlt2 : a < 2 ^ n := lt_of_le_of_ne ha hafull
        have : {x | stepNat n f x = a} =
            {x | ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} \
            {x | ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
          have h1 := stepNat_ge_iff n f x hlt1
          have hm' : m + 1 = a := hm.symm
          rw [hm'] at h1
          have h2 := stepNat_ge_iff n f x hlt2
          rw [← h1, ← h2]
          omega
        rw [this]; exact (hf.2.1 _).diff (hf.2.1 _)
  · have : {x | stepNat n f x = a} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := stepNat_le n f x; omega
    rw [this]; exact MeasurableSet.empty

lemma sum_stepNat_eq_dyadicL {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    ∑ a ∈ Finset.range (2 ^ n + 1), (a : ℝ≥0∞) * μ {x | stepNat n f x = a} =
      ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
  have hpart : ∀ k ∈ Finset.range (2 ^ n),
      μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} =
      ∑ a ∈ (Finset.range (2 ^ n + 1)).filter (fun a => k + 1 ≤ a),
        μ {x | stepNat n f x = a} := by
    intro k hk
    have hlt := Finset.mem_range.mp hk
    have heq : {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} =
        ⋃ a ∈ (Finset.range (2 ^ n + 1)).filter (fun a => k + 1 ≤ a),
          {x | stepNat n f x = a} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      rw [← stepNat_ge_iff n f x hlt]
      constructor
      · intro h; exact ⟨stepNat n f x, ⟨Nat.lt_succ_of_le (stepNat_le n f x), h⟩, rfl⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
    rw [heq]
    refine μ.biUnion_finset_disjoint _ _ (fun a _ => measurableSet_stepNat_eq n hf a) ?_
    intro a1 _ a2 _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x h1 h2
    exact hne (h1.symm.trans h2)
  rw [Finset.sum_congr rfl hpart]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.range (2 ^ n)).filter (fun k => k + 1 ≤ a) = Finset.range a := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]

/-- Per-level subadditivity of `dyadicL` for `min 1 (f + g)`. -/
lemma dyadicL_min_one_add_le {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) :
    dyadicL n μ (fun x => min 1 (f x + g x)) ≤
      dyadicL n μ f + dyadicL n μ g + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  have hfg := hf.min_one_add hg
  let A : ℕ → Set α := fun a => {x | stepNat n f x = a}
  let B : ℕ → Set α := fun b => {x | stepNat n g x = b}
  let C : ℕ → Set α := fun c => {x | stepNat n (fun x => min 1 (f x + g x)) x = c}
  have hAm : ∀ a, MeasurableSet (A a) := measurableSet_stepNat_eq n hf
  have hBm : ∀ b, MeasurableSet (B b) := measurableSet_stepNat_eq n hg
  have hCm : ∀ c, MeasurableSet (C c) := measurableSet_stepNat_eq n hfg
  set R := Finset.range (2 ^ n + 1)
  have hpartA : ∀ a ∈ R, μ (A a) = ∑ b ∈ R, μ (A a ∩ B b) := by
    intro a _
    have heq : A a = ⋃ b ∈ R, (A a ∩ B b) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
      exact ⟨fun hx => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hx, rfl⟩,
        fun ⟨_, _, hx, _⟩ => hx⟩
    conv_lhs => rw [heq]
    refine μ.biUnion_finset_disjoint R (fun b => A a ∩ B b) (fun b _ => (hAm a).inter (hBm b)) ?_
    intro b1 _ b2 _ hne
    change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩;
      exact hne (h1.symm.trans h2)
  have hpartB : ∀ b ∈ R, μ (B b) = ∑ a ∈ R, μ (A a ∩ B b) := by
    intro b _
    have heq : B b = ⋃ a ∈ R, (A a ∩ B b) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
      exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), rfl, hx⟩,
        fun ⟨_, _, _, hx⟩ => hx⟩
    conv_lhs => rw [heq]
    refine μ.biUnion_finset_disjoint R (fun a => A a ∩ B b) (fun a _ => (hAm a).inter (hBm b)) ?_
    intro a1 _ a2 _ hne
    change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩;
      exact hne (h1.symm.trans h2)
  have hpartC : ∀ c ∈ R, μ (C c) = ∑ a ∈ R, ∑ b ∈ R, μ (C c ∩ (A a ∩ B b)) := by
    intro c _
    have h1 : C c = ⋃ a ∈ R, (C c ∩ A a) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
      exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), hx, rfl⟩,
        fun ⟨_, _, hx, _⟩ => hx⟩
    conv_lhs => rw [h1]
    rw [μ.biUnion_finset_disjoint R (fun a => C c ∩ A a) (fun a _ => (hCm c).inter (hAm a)) (by
      intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩;
        exact hne (h1.symm.trans h2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : C c ∩ A a = ⋃ b ∈ R, (C c ∩ (A a ∩ B b)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
      exact ⟨fun ⟨hc, ha⟩ => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hc, ha, rfl⟩,
        fun ⟨_, _, hc, ha, _⟩ => ⟨hc, ha⟩⟩
    conv_lhs => rw [h2]
    refine μ.biUnion_finset_disjoint R (fun b => C c ∩ (A a ∩ B b)) (fun b _ =>
      (hCm c).inter ((hAm a).inter (hBm b))) ?_
    intro b1 _ b2 _ hne; change Disjoint _ _; rw [Set.disjoint_left];
      rintro x ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hne (h1.symm.trans h2)
  have hpartAB : ∀ a ∈ R, ∀ b ∈ R, μ (A a ∩ B b) = ∑ c ∈ R, μ (C c ∩ (A a ∩ B b)) := by
    intro a _ b _
    have heq : A a ∩ B b = ⋃ c ∈ R, (C c ∩ (A a ∩ B b)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, C]
      exact ⟨fun h => ⟨stepNat n (fun x => min 1 (f x + g x)) x,
        Nat.lt_succ_of_le (stepNat_le n _ x), rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    conv_lhs => rw [heq]
    refine μ.biUnion_finset_disjoint R (fun c => C c ∩ (A a ∩ B b)) (fun c _ =>
      (hCm c).inter ((hAm a).inter (hBm b))) ?_
    intro c1 _ c2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩;
      exact hne (h1.symm.trans h2)
  have hbound_c : ∀ a b c, (C c ∩ (A a ∩ B b)).Nonempty → c ≤ a + b + 1 := by
    rintro a b c ⟨x, hcx, hax, hbx⟩
    have hc_le : ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x + g x :=
      (hcx ▸ stepNat_div_le n (fun x => min 1 (f x + g x)) x).trans (min_le_right _ _)
    have hfa : f x < ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
      hax ▸ lt_stepNat_succ_div n (hf.1 x)
    have hgb : g x < ((b + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
      hbx ▸ lt_stepNat_succ_div n (hg.1 x)
    have hsum_lt : ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) <
        ((a + b + 2 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      calc ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x + g x := hc_le
        _ < ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) +
            ((b + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := ENNReal.add_lt_add hfa hgb
        _ = ((a + b + 2 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.add_div]; congr 1; push_cast; ring
    have hlt_nat : c < a + b + 2 := by
      by_contra hge; push Not at hge
      have : ((a + b + 2 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
          ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by gcongr
      exact not_le_of_gt hsum_lt this
    omega
  have hcore : ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) ≤
      (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) + 1 := by
    have h1 : ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) =
        ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
      calc ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c)
          = ∑ c ∈ R, ∑ a ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [hpartC c hc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ a ∈ R, ∑ c ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := Finset.sum_comm
        _ = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h2 : ∀ a ∈ R, ∀ b ∈ R,
        ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) ≤
        ((a : ℝ≥0∞) + (b : ℝ≥0∞) + 1) * μ (A a ∩ B b) := by
      intro a ha b hb
      rw [hpartAB a ha b hb, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hne : (C c ∩ (A a ∩ B b)).Nonempty
      · have hle := hbound_c a b c hne
        gcongr; exact_mod_cast hle
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, μ.empty, mul_zero, mul_zero]
    have h3 : ∑ a ∈ R, ∑ b ∈ R, ((a : ℝ≥0∞) + (b : ℝ≥0∞) + 1) * μ (A a ∩ B b) =
        (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) + 1 := by
      have hsum_ab : ∑ a ∈ R, ∑ b ∈ R, μ (A a ∩ B b) = 1 := by
        have : ∑ a ∈ R, ∑ b ∈ R, μ (A a ∩ B b) = ∑ a ∈ R, μ (A a) :=
          Finset.sum_congr rfl fun a ha => (hpartA a ha).symm
        rw [this, ← μ.biUnion_finset_disjoint R A (fun a _ => hAm a) (by
          intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro x h1 h2;
            exact hne (h1.symm.trans h2))]
        have huniv : (⋃ a ∈ R, A a) = Set.univ := by
          ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true, R, A]
          exact ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), rfl⟩
        rw [huniv, μ.univ]
      have hsumA : ∑ a ∈ R, ∑ b ∈ R, (a : ℝ≥0∞) * μ (A a ∩ B b) = ∑ a ∈ R, (a : ℝ≥0∞) * μ (A a) :=
        by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.mul_sum, ← hpartA a ha]
      have hsumB : ∑ a ∈ R, ∑ b ∈ R, (b : ℝ≥0∞) * μ (A a ∩ B b) = ∑ b ∈ R, (b : ℝ≥0∞) * μ (B b) :=
        by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.mul_sum, ← hpartB b hb]
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      rw [hsumA, hsumB, hsum_ab]
    rw [h1, ← h3]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => h2 a ha b hb
  unfold dyadicL
  rw [← sum_stepNat_eq_dyadicL n μ hfg, ← sum_stepNat_eq_dyadicL n μ hf,
    ← sum_stepNat_eq_dyadicL n μ hg]
  calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c)
      ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ((∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) + 1) := by gcongr
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) +
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) +
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [mul_add, mul_add, mul_one]

/-- Subadditivity of `probExpect` for `min 1 (f + g)`. -/
lemma probExpect_min_one_add_le {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) :
    probExpect μ (fun x => min 1 (f x + g x)) ≤ probExpect μ f + probExpect μ g := by
  have hfg := hf.min_one_add hg
  refine iSup_le fun n => le_of_forall_add_inv_two_pow fun m => ?_
  calc dyadicL n μ (fun x => min 1 (f x + g x))
      ≤ dyadicL (max n m) μ (fun x => min 1 (f x + g x)) := dyadicL_mono μ hfg (le_max_left n m)
    _ ≤ dyadicL (max n m) μ f + dyadicL (max n m) μ g + ((2 ^ (max n m) : ℕ) : ℝ≥0∞)⁻¹ :=
        dyadicL_min_one_add_le (max n m) μ hf hg
    _ ≤ probExpect μ f + probExpect μ g + ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
        refine add_le_add (add_le_add (dyadicL_le_probExpect _ μ f) (dyadicL_le_probExpect _ μ g))
          ?_
        exact ENNReal.inv_le_inv.mpr (by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_max_right n m))

/-- Additivity of `probExpect` when `f + g ≤ 1`. -/
lemma probExpect_add_of_le_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    (hle : ∀ x, f x + g x ≤ 1) :
    probExpect μ (fun x => f x + g x) = probExpect μ f + probExpect μ g := by
  have hfg := hf.add_of_le_one hg hle
  apply le_antisymm
  · have hmin : (fun x => f x + g x) = fun x => min 1 (f x + g x) := by
      ext x; exact (min_eq_right (hle x)).symm
    rw [hmin]; exact probExpect_min_one_add_le μ hf hg
  · -- Lower bound: `dyadicL n f + dyadicL n g ≤ dyadicL n (f + g)` for every `n`
    have hlow : ∀ n, dyadicL n μ f + dyadicL n μ g ≤ dyadicL n μ (fun x => f x + g x) := by
      intro n
      let A : ℕ → Set α := fun a => {x | stepNat n f x = a}
      let B : ℕ → Set α := fun b => {x | stepNat n g x = b}
      let C : ℕ → Set α := fun c => {x | stepNat n (fun x => f x + g x) x = c}
      have hAm : ∀ a, MeasurableSet (A a) := measurableSet_stepNat_eq n hf
      have hBm : ∀ b, MeasurableSet (B b) := measurableSet_stepNat_eq n hg
      have hCm : ∀ c, MeasurableSet (C c) := measurableSet_stepNat_eq n hfg
      set R := Finset.range (2 ^ n + 1)
      have hpartA : ∀ a ∈ R, μ (A a) = ∑ b ∈ R, μ (A a ∩ B b) := by
        intro a _
        have heq : A a = ⋃ b ∈ R, (A a ∩ B b) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
          exact ⟨fun hx => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hx, rfl⟩,
            fun ⟨_, _, hx, _⟩ => hx⟩
        conv_lhs => rw [heq]
        refine μ.biUnion_finset_disjoint R (fun b => A a ∩ B b) (fun b _ =>
          (hAm a).inter (hBm b)) ?_
        intro b1 _ b2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩;
          exact hne (h1.symm.trans h2)
      have hpartB : ∀ b ∈ R, μ (B b) = ∑ a ∈ R, μ (A a ∩ B b) := by
        intro b _
        have heq : B b = ⋃ a ∈ R, (A a ∩ B b) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
          exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), rfl, hx⟩,
            fun ⟨_, _, _, hx⟩ => hx⟩
        conv_lhs => rw [heq]
        refine μ.biUnion_finset_disjoint R (fun a => A a ∩ B b) (fun a _ =>
          (hAm a).inter (hBm b)) ?_
        intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩;
          exact hne (h1.symm.trans h2)
      have hpartC : ∀ c ∈ R, μ (C c) = ∑ a ∈ R, ∑ b ∈ R, μ (C c ∩ (A a ∩ B b)) := by
        intro c _
        have h1 : C c = ⋃ a ∈ R, (C c ∩ A a) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
          exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), hx, rfl⟩,
            fun ⟨_, _, hx, _⟩ => hx⟩
        conv_lhs => rw [h1]
        rw [μ.biUnion_finset_disjoint R (fun a => C c ∩ A a) (fun a _ => (hCm c).inter (hAm a)) (by
          intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left];
            rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2))]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h2 : C c ∩ A a = ⋃ b ∈ R, (C c ∩ (A a ∩ B b)) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
          exact ⟨fun ⟨hc, ha⟩ => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hc, ha, rfl⟩,
            fun ⟨_, _, hc, ha, _⟩ => ⟨hc, ha⟩⟩
        conv_lhs => rw [h2]
        refine μ.biUnion_finset_disjoint R (fun b => C c ∩ (A a ∩ B b)) (fun b _ =>
          (hCm c).inter ((hAm a).inter (hBm b))) ?_
        intro b1 _ b2 _ hne; change Disjoint _ _; rw [Set.disjoint_left];
          rintro x ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hne (h1.symm.trans h2)
      have hpartAB : ∀ a ∈ R, ∀ b ∈ R, μ (A a ∩ B b) = ∑ c ∈ R, μ (C c ∩ (A a ∩ B b)) := by
        intro a _ b _
        have heq : A a ∩ B b = ⋃ c ∈ R, (C c ∩ (A a ∩ B b)) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, C]
          exact ⟨fun h => ⟨stepNat n (fun x => f x + g x) x,
            Nat.lt_succ_of_le (stepNat_le n _ x), rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
        conv_lhs => rw [heq]
        refine μ.biUnion_finset_disjoint R (fun c => C c ∩ (A a ∩ B b)) (fun c _ =>
          (hCm c).inter ((hAm a).inter (hBm b))) ?_
        intro c1 _ c2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩;
          exact hne (h1.symm.trans h2)
      have hbound_ab : ∀ a b c, (C c ∩ (A a ∩ B b)).Nonempty → a + b ≤ c := by
        rintro a b c ⟨x, hcx, hax, hbx⟩
        have hfa : ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x := hax ▸ stepNat_div_le n f x
        have hgb : ((b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x := hbx ▸ stepNat_div_le n g x
        have hlt : f x + g x < ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
          hcx ▸ lt_stepNat_succ_div n (hle x)
        have hsum_lt : ((a + b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) <
            ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
          calc ((a + b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)
              = ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) +
                ((b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add, ENNReal.add_div]
            _ ≤ f x + g x := add_le_add hfa hgb
            _ < ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := hlt
        have hlt_nat : a + b < c + 1 := by
          by_contra hge; push Not at hge
          have : ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              ((a + b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by gcongr
          exact not_le_of_gt hsum_lt this
        omega
      have hcore : (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) ≤
          ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) := by
        have h1 : ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) =
            ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
          calc ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c)
              = ∑ c ∈ R, ∑ a ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [hpartC c hc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
            _ = ∑ a ∈ R, ∑ c ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := Finset.sum_comm
            _ = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have h3 : ∑ a ∈ R, ∑ b ∈ R, ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * μ (A a ∩ B b) =
            (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) := by
          have hsumA : ∑ a ∈ R, ∑ b ∈ R, (a : ℝ≥0∞) * μ (A a ∩ B b) = ∑ a ∈ R,
            (a : ℝ≥0∞) * μ (A a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.mul_sum, ← hpartA a ha]
          have hsumB : ∑ a ∈ R, ∑ b ∈ R, (b : ℝ≥0∞) * μ (A a ∩ B b) = ∑ b ∈ R,
            (b : ℝ≥0∞) * μ (B b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [← Finset.mul_sum, ← hpartB b hb]
          simp_rw [add_mul, Finset.sum_add_distrib]
          rw [hsumA, hsumB]
        rw [h1, ← h3]
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hpartAB a ha b hb, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hne : (C c ∩ (A a ∩ B b)).Nonempty
        · have hle' := hbound_ab a b c hne
          gcongr; exact_mod_cast hle'
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, μ.empty, mul_zero, mul_zero]
      unfold dyadicL
      rw [← sum_stepNat_eq_dyadicL n μ hfg, ← sum_stepNat_eq_dyadicL n μ hf,
        ← sum_stepNat_eq_dyadicL n μ hg, ← mul_add]
      gcongr
    unfold probExpect
    rw [ENNReal.iSup_add]
    simp_rw [ENNReal.add_iSup]
    refine iSup_le fun n1 => iSup_le fun n2 => ?_
    calc dyadicL n1 μ f + dyadicL n2 μ g
        ≤ dyadicL (max n1 n2) μ f + dyadicL (max n1 n2) μ g :=
          add_le_add (dyadicL_mono μ hf (le_max_left n1 n2))
            (dyadicL_mono μ hg (le_max_right n1 n2))
      _ ≤ dyadicL (max n1 n2) μ (fun x => f x + g x) := hlow (max n1 n2)
      _ ≤ ⨆ n, dyadicL n μ (fun x => f x + g x) :=
        le_iSup (fun n => dyadicL n μ (fun x => f x + g x)) (max n1 n2)

lemma probExpect_le_add_of_le_add {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g h : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    (hh : IsUnitMeasurable h) (hle : ∀ x, f x ≤ g x + h x) :
    probExpect μ f ≤ probExpect μ g + probExpect μ h := by
  calc probExpect μ f ≤ probExpect μ (fun x => min 1 (g x + h x)) :=
        probExpect_mono μ hf (hg.min_one_add hh) fun x => le_min (hf.1 x) (hle x)
    _ ≤ probExpect μ g + probExpect μ h := probExpect_min_one_add_le μ hg hh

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


end CantorProduct
end SolveAll.QMCConfidenceIntervalsNoEnvelope

end

end Papers.qmc_ci_bounds
