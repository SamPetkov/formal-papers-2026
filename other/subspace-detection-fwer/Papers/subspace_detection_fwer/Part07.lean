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

public import Papers.subspace_detection_fwer.Part06

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 7)

Part 7 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal

/-- Every unit vector `v : Fin (n + 1) → ℝ` can be rotated to `e_0` by a Givens-generated matrix. -/
lemma exists_givensGen_to_e0 {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : ∑ i : Fin (n + 1), (v i) ^ 2 = 1) :
    ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsGivensGen G ∧ G.mulVec v 0 = 1 ∧ ∀ i : Fin n, G.mulVec v i.succ = 0 := by
  -- Step 1: By induction on `m ≤ n`, zero out coordinates `1, ..., m`
  have hzero : ∀ m : ℕ, m ≤ n →
      ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        IsGivensGen G ∧ ∀ i : Fin n, i.val < m → G.mulVec v i.succ = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨1, IsGivensGen.one, fun i hi => by omega⟩
    | succ m ih =>
      intro hmn
      obtain ⟨G, hG, hGz⟩ := ih (by omega)
      set w := G.mulVec v
      set j : Fin (n + 1) := (⟨m, by omega⟩ : Fin n).succ
      have hj0 : (0 : Fin (n + 1)) ≠ j := Fin.succ_ne_zero _ |>.symm
      set a := w 0
      set b := w j
      set r := Real.sqrt (a ^ 2 + b ^ 2)
      by_cases hr : r = 0
      · -- Already `b = 0`!
        have hab : a ^ 2 + b ^ 2 = 0 := by
          have := Real.sqrt_eq_zero (add_nonneg (sq_nonneg a) (sq_nonneg b)) |>.mp hr
          exact this
        have hb0 : b = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))
        refine ⟨G, hG, fun i hi => ?_⟩
        by_cases him : i.val < m
        · exact hGz i him
        · have hieq : i.succ = j := Fin.ext (by dsimp [j]; omega)
          rw [hieq]; exact hb0
      · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
        have hrsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
        set c := a / r
        set s := -b / r
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          simp only [c, s]
          have hnz : r ≠ 0 := ne_of_gt hrpos
          field_simp [hnz]
          linarith
        refine ⟨givensMat (n + 1) 0 j c s * G,
          IsGivensGen.mul (IsGivensGen.givens 0 j hj0 c s hcs) hG, ?_⟩
        intro i hi
        rw [← Matrix.mulVec_mulVec, givensMat_mulVec hj0 c s w]
        have his0 : i.succ ≠ 0 := Fin.succ_ne_zero i
        rw [ite_eq_right his0]
        by_cases hij : i.succ = j
        · rw [ite_eq_left hij]
          simp only [c, s, a, b]
          ring
        · rw [ite_eq_right hij]
          have him : i.val < m := by
            have hne : i.val ≠ m := fun heq => hij (Fin.ext (by simp [j, heq]))
            omega
          exact hGz i him
  obtain ⟨G, hG, hGz⟩ := hzero n le_rfl
  set w := G.mulVec v
  have hwnorm : ∑ i : Fin (n + 1), (w i) ^ 2 = 1 := by
    have h1 : ∑ i : Fin (n + 1), (w i) ^ 2 = dotProduct w w := by simp [dotProduct, sq]
    rw [h1]
    simp only [w]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hG.orth,
      Matrix.one_mulVec]
    simpa [dotProduct, sq] using hv
  have hwsucc : ∀ i : Fin n, w i.succ = 0 := fun i => hGz i i.isLt
  have hw0sq : (w 0) ^ 2 = 1 := by
    rw [Fin.sum_univ_succ] at hwnorm
    have hrest : ∑ i : Fin n, (w i.succ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hwsucc i]; norm_num
    linarith
  rcases sq_eq_one_iff.mp hw0sq with h1 | hm1
  · exact ⟨G, hG, h1, hwsucc⟩
  · refine ⟨coordFlipMat (n + 1) 0 * G, IsGivensGen.mul (IsGivensGen.flip 0) hG, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, coordFlipMat_mulVec, ite_eq_left rfl]
      change -w 0 = 1; linarith
    · intro i
      rw [← Matrix.mulVec_mulVec, coordFlipMat_mulVec, ite_eq_right (Fin.succ_ne_zero i)]
      exact hwsucc i

/-! ## Section 7A: 1D/2D Lebesgue Measure, Exact Gaussian Law, and Orthogonal Projection (Lemma
3(1)) -/

/-- Nonnegative `ℝ≥0∞`-valued measurability predicate via upper level sets. -/
def IsNNMeas {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) : Prop :=
  (∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x}) ∧
  (∀ c : ℝ≥0∞, MeasurableSet {x | c < f x})

lemma IsNNMeas.of_unit {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    IsNNMeas f := ⟨hf.2.1, hf.2.2⟩

lemma IsNNMeas.of_ofReal {α : Type*} [MeasurableSpace α] {h : α → ℝ} (hh : Measurable h) :
    IsNNMeas (fun x => ENNReal.ofReal (h x)) := ofReal_measurable_level_sets hh

lemma IsNNMeas.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℝ≥0∞} {e : α → β} (hf : IsNNMeas f) (he : Measurable e) :
    IsNNMeas (fun x => f (e x)) :=
  ⟨fun c => he (hf.1 c), fun c => he (hf.2 c)⟩

lemma IsNNMeas.const_mul {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞}
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hf : IsNNMeas f) :
    IsNNMeas (fun x => c * f x) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have : {x | a ≤ c * f x} = {x | a / c ≤ f x} := by
      ext x; simp only [Set.mem_ofPred_eq, ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct),
        mul_comm]
    rw [this]; exact hf.1 _
  · have : {x | a < c * f x} = {x | a / c < f x} := by
      ext x; simp only [Set.mem_ofPred_eq]
      constructor <;> intro h
      · rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct), mul_comm]; exact h
      · rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct), mul_comm] at h; exact h
    rw [this]; exact hf.2 _

lemma IsNNMeas.indicator {α : Type*} [MeasurableSpace α] {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    {f : α → ℝ≥0∞} (hf : IsNNMeas f) :
    IsNNMeas (fun x => if x ∈ s then f x else 0) := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · have : {x | c ≤ if x ∈ s then f x else 0} = s ∩ {x | c ≤ f x} := by
        ext x; by_cases hx : x ∈ s <;> simp [hx, hc0]
      rw [this]; exact hs.inter (hf.1 c)
  · have : {x | c < if x ∈ s then f x else 0} = s ∩ {x | c < f x} := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [this]; exact hs.inter (hf.2 c)

lemma IsUnitMeasurable.mul_indicator {α : Type*} [MeasurableSpace α] {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    IsUnitMeasurable (fun x => if x ∈ s then f x else 0) :=
  ⟨fun x => by by_cases hx : x ∈ s <;> simp [hx, hf.1 x],
   (IsNNMeas.indicator hs (IsNNMeas.of_unit hf)).1,
   (IsNNMeas.indicator hs (IsNNMeas.of_unit hf)).2⟩

lemma ennreal_min_iSup_right (a : ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    min a (⨆ n, g n) = ⨆ n, min a (g n) := by
  apply le_antisymm
  · refine le_of_forall_lt fun b hb => ?_
    rw [lt_min_iff] at hb
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hb.2
    exact lt_of_lt_of_le (lt_min hb.1 hn) (le_iSup (fun k => min a (g k)) n)
  · exact iSup_le fun n => min_le_min_left a (le_iSup g n)

lemma ennreal_tsum_iSup_of_monotone {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hmono : ∀ i, Monotone (fun n => f n i)) :
    (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  apply le_antisymm
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hfin : ∑ i ∈ s, (⨆ n, f n i) ≤ ⨆ n, ∑ i ∈ s, f n i := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        calc (⨆ n, f n a) + ∑ i ∈ s, (⨆ n, f n i)
            ≤ (⨆ n, f n a) + (⨆ m, ∑ i ∈ s, f m i) := add_le_add_right ih _
          _ = ⨆ n, (f n a + ⨆ m, ∑ i ∈ s, f m i) := by rw [ENNReal.iSup_add]
          _ = ⨆ n, ⨆ m, (f n a + ∑ i ∈ s, f m i) := by simp_rw [ENNReal.add_iSup]
          _ ≤ ⨆ k, ∑ i ∈ insert a s, f k i := by
              refine iSup_le fun n => iSup_le fun m => ?_
              simp_rw [Finset.sum_insert ha]
              exact le_trans (add_le_add (hmono a (le_max_left n m))
                (Finset.sum_le_sum fun i _ => hmono i (le_max_right n m)))
                (le_iSup (fun k => f k a + ∑ i ∈ s, f k i) (max n m))
    exact hfin.trans (iSup_mono fun n => sum_le_tsum s)
  · exact iSup_le fun n => tsum_le_tsum fun i => le_iSup (fun m => f m i) n

/-- Unbounded Monotone Convergence Theorem for `nnIntegral`. -/
lemma nnIntegral_iSup_of_monotone {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsNNMeas (f n)) (hmono : ∀ n x, f n x ≤ f (n + 1) x) :
    nnIntegral μ (fun x => ⨆ n, f n x) = ⨆ n, nnIntegral μ (f n) := by
  unfold nnIntegral
  have hswap : ∀ K : ℕ,
      probExpect μ (fun x => min 1 ((⨆ n, f n x) / ((2 ^ K : ℕ) : ℝ≥0∞))) =
      ⨆ n, probExpect μ (fun x => min 1 (f n x / ((2 ^ K : ℕ) : ℝ≥0∞))) := by
    intro K
    have heq : (fun x => min 1 ((⨆ n, f n x) / ((2 ^ K : ℕ) : ℝ≥0∞))) =
        fun x => ⨆ n, min 1 (f n x / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
      ext x; rw [ENNReal.iSup_div, ennreal_min_iSup_right]
    rw [heq]
    exact probExpect_iSup_of_monotone μ
      (fun n => isUnitMeasurable_min_one_div_two_pow K (hf n).1 (hf n).2)
      (fun n x => min_le_min_left 1 (ENNReal.div_le_div_right (hmono n x) _))
  simp_rw [hswap, ENNReal.mul_iSup]
  exact iSup_comm

lemma nnIntegral_eq_probExpect {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    nnIntegral μ f = probExpect μ f := by
  have h := nnIntegral_eq_of_le_pow (K₀ := 0) μ (fun x => by simpa using hf.1 x) hf.2.1 hf.2.2
  simpa using h

open Classical in
lemma nnIntegral_indicator_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {s : Set α} (hs : MeasurableSet s) :
    nnIntegral μ (fun x => if x ∈ s then (1 : ℝ≥0∞) else 0) = μ s := by
  rw [nnIntegral_eq_probExpect μ (IsUnitMeasurable.of_indicator hs 1 le_rfl),
    probExpect_indicator μ hs 1 le_rfl, one_mul]

lemma nnIntegral_eq_iSup_dyadic {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : α → ℝ≥0∞) :
    nnIntegral μ f =
      ⨆ K : ℕ, ((2 ^ K : ℕ) : ℝ≥0∞) *
        ⨆ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            μ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := rfl

lemma nnIntegral_mono_step_K {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsNNMeas f) (K : ℕ) :
    ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))) ≤
    ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) *
      probExpect μ (fun x => min 1 (f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞))) := by
  have hmK := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
  have hmK1 := isUnitMeasurable_min_one_div_two_pow (K + 1) hf.1 hf.2
  have hdiv2 : IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2) := by
    have h :=
      isUnitMeasurable_div_two_pow (K := 1) (fun x => (hmK.1 x).trans (by norm_num)) hmK.2.1 hmK.2.2
    simpa using h
  have hle : ∀ x,
    min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2 ≤ min 1 (f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞)) := by
    intro x
    rw [le_min_iff]
    constructor
    · exact ENNReal.div_le_of_le_mul ((min_le_left _ _).trans (by norm_num))
    · calc min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2
          ≤ (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2 := ENNReal.div_le_div_right (min_le_right _ _) 2
        _ = f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) := by
            rw [pow_succ, show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) from rfl,
              ennreal_div_div_nat (f x) (pow_ne_zero K (by norm_num)) (by norm_num)]
  calc ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))
      = ((2 ^ K : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2)) := by
        rw [probExpect_div_two μ hmK]
    _ = ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) *
      probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2) := by
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    _ ≤ ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) *
      probExpect μ (fun x => min 1 (f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞))) := by
        gcongr; exact probExpect_mono μ hdiv2 hmK1 hle

lemma IsNNMeas.add_bounded {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ≥0∞} {K₀ : ℕ}
    (hf : IsNNMeas f) (hg : IsNNMeas g)
    (hfle : ∀ x, f x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) (hgle : ∀ x, g x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :
    IsNNMeas (fun x => f x + g x) := by
  have hf' : IsUnitMeasurable (fun x => f x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow (fun x => (hfle x).trans (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))) hf.1 hf.2
  have hg' : IsUnitMeasurable (fun x => g x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow (fun x => (hgle x).trans (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))) hg.1 hg.2
  have hsum_le1 : ∀ x, f x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) + g x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) ≤ 1 :=
    by
    intro x
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, pow_succ, mul_two, Nat.cast_add]
    exact add_le_add (hfle x) (hgle x)
  have hadd := hf'.add_of_le_one hg' hsum_le1
  have hnz := ennreal_two_pow_ne_zero (K₀ + 1)
  have hnt := ennreal_two_pow_ne_top (K₀ + 1)
  have hmul := IsNNMeas.const_mul ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) hnz hnt (IsNNMeas.of_unit hadd)
  have heq : (fun x => ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) *
      (f x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) + g x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞))) =
      fun x => f x + g x := by
    ext x; rw [← ENNReal.add_div, mul_comm, ENNReal.div_mul_cancel hnz hnt]
  rwa [heq] at hmul

lemma nnIntegral_add_bounded {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} {K₀ : ℕ}
    (hf : IsNNMeas f) (hg : IsNNMeas g)
    (hfle : ∀ x, f x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) (hgle : ∀ x, g x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :
    nnIntegral μ (fun x => f x + g x) = nnIntegral μ f + nnIntegral μ g := by
  have hfg := IsNNMeas.add_bounded hf hg hfle hgle
  have hf1 : ∀ x, f x ≤ ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) := fun x =>
    (hfle x).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))
  have hg1 : ∀ x, g x ≤ ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) := fun x =>
    (hgle x).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))
  have hfg1 : ∀ x, f x + g x ≤ ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) := fun x => by
    rw [pow_succ, mul_two, Nat.cast_add]; exact add_le_add (hfle x) (hgle x)
  rw [nnIntegral_eq_of_le_pow (K₀ := K₀ + 1) μ hfg1 hfg.1 hfg.2,
      nnIntegral_eq_of_le_pow (K₀ := K₀ + 1) μ hf1 hf.1 hf.2,
      nnIntegral_eq_of_le_pow (K₀ := K₀ + 1) μ hg1 hg.1 hg.2, ← mul_add]
  congr 1
  simp_rw [ENNReal.add_div]
  refine probExpect_add_of_le_one μ
    (isUnitMeasurable_div_two_pow hf1 hf.1 hf.2)
    (isUnitMeasurable_div_two_pow hg1 hg.1 hg.2) fun x => ?_
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_of_le_mul (by simpa using hfg1 x)

lemma IsNNMeas.iSup {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, IsNNMeas (f n)) : IsNNMeas (fun x => ⨆ n, f n x) := by
  have hlt : ∀ c : ℝ≥0∞, MeasurableSet {x | c < ⨆ n, f n x} := fun c => by
    have : {x | c < ⨆ n, f n x} = ⋃ n, {x | c < f n x} := by ext x; simp [lt_iSup_iff]
    rw [this]; exact MeasurableSet.iUnion fun n => (hf n).2 c
  refine ⟨fun c => ?_, hlt⟩
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hct : c = ⊤
    · subst hct
      have heq : {x | (⊤ : ℝ≥0∞) ≤ ⨆ n, f n x} = ⋂ k : ℕ, {x | (k : ℝ≥0∞) < ⨆ n, f n x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, top_le_iff]
        constructor
        · intro h k; rw [h]; exact ENNReal.natCast_lt_top k
        · intro h
          by_contra hne
          obtain ⟨k, hk⟩ := exists_nat_gt (⨆ n, f n x).toReal
          have hlt' : (⨆ n, f n x) < (k : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hk)).mpr hk
          exact not_lt_of_gt (h k) hlt'
      rw [heq]; exact MeasurableSet.iInter fun k => hlt (k : ℝ≥0∞)
    · have heq : {x | c ≤ ⨆ n, f n x} =
          ⋂ k : ℕ, {x | ENNReal.ofReal (c.toReal - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < ⨆ n, f n x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hle k
          refine lt_of_lt_of_le ?_ hle
          have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
          have hlt_r : c.toReal - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < c.toReal := by
            have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
            linarith
          calc ENNReal.ofReal (c.toReal - (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
              < ENNReal.ofReal c.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt_r
            _ = c := ENNReal.ofReal_toReal hct
        · intro hall
          by_contra hlt'
          push Not at hlt'
          have hnt' : (⨆ n, f n x) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt' le_top)
          have hgap : 0 < c.toReal - (⨆ n, f n x).toReal :=
            sub_pos.mpr ((ENNReal.toReal_lt_toReal hnt' hct).mpr hlt')
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
          have hspec := hall k
          have hle1 : (⨆ n, f n x) ≤ ENNReal.ofReal (c.toReal - 1 / ((k + 1 : ℕ) : ℝ)) := by
            rw [← ENNReal.ofReal_toReal hnt']
            exact ENNReal.ofReal_le_ofReal (by
              have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              rw [hcast]; linarith)
          exact not_lt_of_ge hle1 hspec
      rw [heq]; exact MeasurableSet.iInter fun k => hlt _

lemma nnIntegral_finset_sum_unit {α ι : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (I : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ I, IsUnitMeasurable (f i)) :
    IsNNMeas (fun x => ∑ i ∈ I, f i x) ∧
    nnIntegral μ (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, probExpect μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun c => by by_cases h : c = 0 <;> simp [h], fun c => by simp⟩, ?_⟩
    simpa using nnIntegral_zero μ
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, s.card + 1 ≤ 2 ^ K₀ :=
      ⟨s.card + 1, Nat.lt_two_pow_self.le⟩
    have hfa_le : ∀ x, f a x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := fun x =>
      (hfa.1 x).trans (by exact_mod_cast Nat.one_le_two_pow)
    have hs_le : ∀ x, ∑ i ∈ s, f i x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := fun x => by
      calc ∑ i ∈ s, f i x ≤ ∑ _i ∈ s, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1 x
        _ = (s.card : ℝ≥0∞) := by simp
        _ ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by exact_mod_cast (Nat.le_succ s.card).trans hK₀
    simp_rw [Finset.sum_insert ha]
    refine ⟨IsNNMeas.add_bounded (IsNNMeas.of_unit hfa) hih.1 hfa_le hs_le, ?_⟩
    rw [nnIntegral_add_bounded μ (IsNNMeas.of_unit hfa) hih.1 hfa_le hs_le,
      nnIntegral_eq_probExpect μ hfa, hih.2]

lemma nnIntegral_tsum_unit_nat {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n)) :
    IsNNMeas (fun x => ∑' n : ℕ, f n x) ∧
    nnIntegral μ (fun x => ∑' n : ℕ, f n x) = ∑' n : ℕ, probExpect μ (f n) := by
  have hpart : ∀ N : ℕ, IsNNMeas (fun x => ∑ n ∈ Finset.range N, f n x) ∧
      nnIntegral μ (fun x => ∑ n ∈ Finset.range N, f n x) = ∑ n ∈ Finset.range N,
        probExpect μ (f n) :=
    fun N => nnIntegral_finset_sum_unit μ (Finset.range N) f (fun n _ => hf n)
  have heq : (fun x => ∑' n : ℕ, f n x) = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x := by
    ext x; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  refine ⟨IsNNMeas.iSup (fun N => (hpart N).1), ?_⟩
  rw [nnIntegral_iSup_of_monotone μ (fun N => (hpart N).1) (fun N x => by
    rw [Finset.sum_range_succ]; exact le_self_add)]
  simp_rw [(hpart _).2]
  exact ENNReal.tsum_eq_iSup_nat.symm

lemma nnIntegral_tsum_unit_int {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℤ → α → ℝ≥0∞} (hf : ∀ k, IsUnitMeasurable (f k)) :
    IsNNMeas (fun x => ∑' k : ℤ, f k x) ∧
    nnIntegral μ (fun x => ∑' k : ℤ, f k x) = ∑' k : ℤ, probExpect μ (f k) := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have hrew : (fun x => ∑' k : ℤ, f k x) = fun x => ∑' n : ℕ, f (e n) x := by
    ext x; exact (e.tsum_eq (fun k => f k x)).symm
  rw [hrew]
  have hnat := nnIntegral_tsum_unit_nat μ (fun n => hf (e n))
  refine ⟨hnat.1, hnat.2.trans (e.tsum_eq (fun k => probExpect μ (f k)))⟩

/-- 1D Lebesgue measure on `ℝ` defined as `∑' k : ℤ, unif01 ((· + k) ⁻¹' E)`. -/
noncomputable def leb1 (E : Set ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' E)

lemma leb1_empty : leb1 ∅ = 0 := by simp [leb1, unif01.empty]

lemma leb1_iUnion (f : ℕ → Set ℝ) (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) :
    leb1 (⋃ n, f n) = ∑' n, leb1 (f n) := by
  unfold leb1
  have hterm : ∀ k : ℤ,
      unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' ⋃ n, f n) =
      ∑' n : ℕ, unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' f n) := by
    intro k
    rw [Set.preimage_iUnion]
    refine unif01.m_iUnion _ (fun n =>
      (measurable_of_continuous_borel (continuous_id.add continuous_const)) (hf n)) ?_
    intro i j hij
    exact (hd hij).preimage _
  simp_rw [hterm]
  exact tsum_comm

lemma leb1_union_disjoint {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) : leb1 (s ∪ t) = leb1 s + leb1 t := by
  unfold leb1
  have hterm : ∀ k : ℤ,
      unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' (s ∪ t)) =
      unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' s) + unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' t) := by
    intro k
    rw [Set.preimage_union]
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    exact unif01.union_disjoint (hm hs) (hm ht) (hd.preimage _)
  simp_rw [hterm]
  exact tsum_add

lemma leb1_mono {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    leb1 s ≤ leb1 t := by
  unfold leb1
  refine tsum_le_tsum fun k => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  exact unif01.mono (hm hs) (hm ht) (Set.preimage_mono h)

lemma leb1_singleton (a : ℝ) : leb1 {a} = 0 := by
  unfold leb1
  apply tsum_eq_zero_iff.mpr
  intro k
  have hpre : (fun u : ℝ => u + (k : ℝ)) ⁻¹' {a} = {a - (k : ℝ)} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]; constructor <;> intro h <;> linarith
  rw [hpre, unif01_singleton]

/-- Exact length formula for open intervals under 1D Lebesgue measure `leb1`. -/
lemma leb1_Ioo (a b : ℝ) : leb1 (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  by_cases hab : a < b
  · let k₀ : ℤ := Int.floor a
    let k₁ : ℤ := Int.floor b
    have hk01 : k₀ ≤ k₁ := Int.floor_mono hab.le
    have hpre : ∀ k : ℤ, (fun u : ℝ => u + (k : ℝ)) ⁻¹' Set.Ioo a b = Set.Ioo (a - k) (b - k) := by
      intro k; ext u; simp only [Set.mem_preimage, Set.mem_Ioo];
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    unfold leb1
    simp_rw [hpre, unif01_Ioo]
    rw [tsum_eq_sum (s := Finset.Icc k₀ k₁)]
    · -- Evaluate finite sum `∑_{k=k₀}^{k₁} ofReal (min 1 (b - k) - max 0 (a - k))`
      have hnn : ∀ k ∈ Finset.Icc k₀ k₁, 0 ≤ min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hka : (k : ℝ) ≤ b := le_trans (by exact_mod_cast hk.2) (Int.floor_le b)
        have hk0k : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hkb : a < (k : ℝ) + 1 := lt_of_lt_of_le (Int.lt_floor_add_one a) (by linarith)
        rcases le_total (1 : ℝ) (b - k) with h1 | h1 <;> rcases le_total (0 : ℝ) (a -
          k) with h2 | h2
        · rw [min_eq_left h1, max_eq_right h2]; linarith
        · rw [min_eq_left h1, max_eq_left h2]; linarith
        · rw [min_eq_right h1, max_eq_right h2]; linarith
        · rw [min_eq_right h1, max_eq_left h2]; linarith
      rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      congr 1
      have htele : ∀ (m : ℕ) (k₀ : ℤ) (a b : ℝ),
          (k₀ : ℝ) ≤ a → a < (k₀ : ℝ) + 1 →
          (k₀ + m : ℝ) ≤ b → b < (k₀ + m : ℝ) + 1 → a ≤ b →
          ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)),
            (min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ))) = b - a := by
        intro m
        induction m with
        | zero =>
          intro k₀ a b ha1 ha2 hb1 hb2 _
          simp only [Nat.cast_zero, add_zero] at hb1 hb2 ⊢
          simp only [Finset.Icc_self, Finset.sum_singleton]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        | succ m ih =>
          intro k₀ a b ha1 ha2 hb1 hb2 hab'
          have hle : k₀ ≤ k₀ + (m : ℤ) + 1 := by omega
          have hsplit : Finset.Icc k₀ (k₀ + ((m + 1 : ℕ) : ℤ)) =
              insert (k₀ + (m : ℤ) + 1) (Finset.Icc k₀ (k₀ + (m : ℤ))) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k₀ + (m : ℤ) + 1 ∉ Finset.Icc k₀ (k₀ + (m : ℤ)) := by
            simp only [Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnot]
          have hlast : min 1 (b - ((k₀ + (m : ℤ) + 1 : ℤ) : ℝ)) -
            max 0 (a - ((k₀ + (m : ℤ) + 1 : ℤ) : ℝ)) =
              b - ((k₀ : ℝ) + (m : ℝ) + 1) := by
            push_cast at hb1 hb2 ⊢
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            ring
          have hprev : ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)),
            (min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ))) =
              ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)),
                (min 1 (((k₀ : ℝ) + (m : ℝ) + 1) - (k : ℝ)) - max 0 (a - (k : ℝ))) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            have hk_le : (k : ℝ) ≤ (k₀ : ℝ) + (m : ℝ) := by exact_mod_cast hk.2
            push_cast at hb1
            rw [min_eq_left (by linarith), min_eq_left (by linarith)]
          -- Better: directly split off the last element `k₀ + m` vs `k₀ + m + 1`!
          have hprev2 : ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)),
              (min 1 (((k₀ : ℝ) + (m : ℝ) + 1) - (k : ℝ)) - max 0 (a - (k : ℝ))) =
              ((k₀ : ℝ) + (m : ℝ) + 1) - a := by
            cases m with
            | zero =>
              simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
              rw [min_eq_left (by linarith), max_eq_right (by linarith)]
              ring
            | succ m' =>
              -- Use IH on `(k₀, a, k₀ + m' + 1)`? Careful: `k₀ + m' + 1` is at upper endpoint!
              -- Even simpler: direct sum! For `k = k₀`: `1 - (a - k₀) = k₀ + 1 - a`; for `k₀ < k
              -- ≤ k₀ + m`: `1 - 0 = 1`!
              have hk0_mem : k₀ ∈ Finset.Icc k₀ (k₀ + ((m' + 1 : ℕ) : ℤ)) := by
                rw [Finset.mem_Icc]; omega
              rw [← Finset.add_sum_erase _ _ hk0_mem]
              have ht0 : min 1 (((k₀ : ℝ) + ((m' + 1 : ℕ) : ℝ) + 1) - (k₀ : ℝ)) -
                max 0 (a - (k₀ : ℝ)) =
                  (k₀ : ℝ) + 1 - a := by
                push_cast; rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
              have hrest : ∀ k ∈ (Finset.Icc k₀ (k₀ + ((m' + 1 : ℕ) : ℤ))).erase k₀,
                  min 1 (((k₀ : ℝ) + ((m' + 1 : ℕ) : ℝ) + 1) - (k : ℝ)) - max 0 (a - (k : ℝ)) =
                    1 := by
                intro k hk
                rw [Finset.mem_erase, Finset.mem_Icc] at hk
                have hk_ge : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ + 1 ≤ k)
                have hk_le : (k : ℝ) ≤ (k₀ : ℝ) + ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast hk.2.2
                rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
              rw [ht0, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcard : ((Finset.Icc k₀ (k₀ + ((m' + 1 : ℕ) : ℤ))).erase k₀).card = m' + 1 := by
                rw [Finset.card_erase_of_mem hk0_mem, Int.card_Icc]
                omega
              rw [hcard]; push_cast; ring
          rw [hlast, hprev, hprev2]; ring
      have hm_eq : k₁ = k₀ + (((k₁ - k₀).toNat : ℕ) : ℤ) := by omega
      have hcast : ((k₀ : ℝ) + (((k₁ - k₀).toNat : ℕ) : ℝ)) = (k₁ : ℝ) := by
        exact_mod_cast hm_eq.symm
      rw [hm_eq]
      exact htele (k₁ - k₀).toNat k₀ a b (Int.floor_le a) (Int.lt_floor_add_one a)
        (by rw [hcast]; exact Int.floor_le b)
        (by rw [hcast]; exact Int.lt_floor_add_one b) hab.le
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hnonpos : min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ)) ≤ 0 := by
        rcases lt_or_ge k k₀ with hlt | hge
        · have hle : (k : ℝ) + 1 ≤ a := le_trans (by
            exact_mod_cast (by omega : k + 1 ≤ k₀)) (Int.floor_le a)
          have h1 : 1 ≤ max 0 (a - (k : ℝ)) := le_trans (by linarith) (le_max_right _ _)
          linarith [min_le_left (1 : ℝ) (b - (k : ℝ))]
        · have hgt : k₁ < k := by omega
          have hge' : b < (k : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one b)
            (by exact_mod_cast (by omega : k₁ + 1 ≤ k))
          have h1 : min 1 (b - (k : ℝ)) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
          linarith [le_max_left (0 : ℝ) (a - (k : ℝ))]
      exact ENNReal.ofReal_of_nonpos hnonpos
  · push Not at hab
    rw [Set.Ioo_eq_empty (not_lt.mpr hab), leb1_empty,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hab)]

open Classical in
/-- Uniqueness of σ-finite Borel measures on `ℝ` proportional to `leb1` on all open intervals
`Ioo`. -/
lemma leb1_ext_of_Ioo (ν : Set ℝ → ℝ≥0∞)
    (hν_empty : ν ∅ = 0)
    (hν_iUnion : ∀ f : ℕ → Set ℝ, (∀ n, MeasurableSet (f n)) →
      Pairwise (Disjoint on f) → ν (⋃ n, f n) = ∑' n, ν (f n))
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hIoo : ∀ a b : ℝ, ν (Set.Ioo a b) = c * ENNReal.ofReal (b - a)) :
    ∀ E : Set ℝ, MeasurableSet E → ν E = c * leb1 E := by
  intro E hE
  -- Restrict to `s_M = Ioo (-M) M` for `M ≥ 1` and normalize to `ProbMeas ℝ`
  have hbox : ∀ M : ℕ, 1 ≤ M → ν (E ∩ Set.Ioo (-(M : ℝ)) (M : ℝ)) =
      c * leb1 (E ∩ Set.Ioo (-(M : ℝ)) (M : ℝ)) := by
    intro M hM
    set sM : Set ℝ := Set.Ioo (-(M : ℝ)) (M : ℝ)
    have hsM : MeasurableSet sM := measurableSet_Ioo_real _ _
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have hlen : (M : ℝ) - (-(M : ℝ)) = 2 * (M : ℝ) := by ring
    have h2M_nz : ENNReal.ofReal (2 * (M : ℝ)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr h2M_pos)
    have h2M_nt : ENNReal.ofReal (2 * (M : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc2M_nz : c * ENNReal.ofReal (2 * (M : ℝ)) ≠ 0 := mul_ne_zero hc0 h2M_nz
    have hc2M_nt : c * ENNReal.ofReal (2 * (M : ℝ)) ≠ ⊤ := ENNReal.mul_ne_top hct h2M_nt
    let P₁ : ProbMeas ℝ :=
      { toFun := fun A => (c * ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * ν (A ∩ sM)
        empty := by simp [hν_empty]
        univ := by
          rw [Set.univ_inter, hIoo, hlen, ENNReal.inv_mul_cancel hc2M_nz hc2M_nt]
        m_iUnion := fun f hf hd => by
          rw [Set.iUnion_inter, hν_iUnion (fun n => f n ∩ sM) (fun n => (hf n).inter hsM)
            (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left),
            ENNReal.tsum_mul_left] }
    let P₂ : ProbMeas ℝ :=
      { toFun := fun A => (ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * leb1 (A ∩ sM)
        empty := by simp [leb1_empty]
        univ := by
          rw [Set.univ_inter, leb1_Ioo, hlen, ENNReal.inv_mul_cancel h2M_nz h2M_nt]
        m_iUnion := fun f hf hd => by
          rw [Set.iUnion_inter, leb1_iUnion (fun n => f n ∩ sM) (fun n => (hf n).inter hsM)
            (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left),
            ENNReal.tsum_mul_left] }
    have hPeq : P₁ E = P₂ E := by
      refine ProbMeas.ext_of_piSystem generateFrom_Ioo_real isPiSystem_Ioo_real ?_ E hE
      rintro _ ⟨⟨a, b⟩, rfl⟩
      have hinter : Set.Ioo a b ∩ sM = Set.Ioo (max a (-(M : ℝ))) (min b (M : ℝ)) := by
        ext x; simp [sM]; tauto
      change (c * ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * ν (Set.Ioo a b ∩ sM) =
        (ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * leb1 (Set.Ioo a b ∩ sM)
      rw [hinter, hIoo, leb1_Ioo, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct),
        mul_comm c⁻¹, mul_assoc, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    have hmul := congrArg (fun z => (c * ENNReal.ofReal (2 * (M : ℝ))) * z) hPeq
    dsimp only [P₁, P₂] at hmul
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc2M_nz hc2M_nt, one_mul] at hmul
    rw [hmul, mul_assoc, ← mul_assoc (ENNReal.ofReal (2 * (M : ℝ))),
      ENNReal.mul_inv_cancel h2M_nz h2M_nt, one_mul]
  -- Monotone exhaustion `⋃ M : ℕ, E ∩ Ioo (-(M+1)) (M+1) = E`
  let g : ℕ → Set ℝ := fun M => E ∩ Set.Ioo (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ)
  have hg_m : ∀ M, MeasurableSet (g M) := fun M => hE.inter (measurableSet_Ioo_real _ _)
  have hg_mono : Monotone g := by
    intro M₁ M₂ hle x ⟨hxE, h1, h2⟩
    have hcast : ((M₁ + 1 : ℕ) : ℝ) ≤ ((M₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hle 1
    exact ⟨hxE, by linarith, by linarith⟩
  have hg_union : (⋃ M : ℕ, g M) = E := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioo, g]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      obtain ⟨M, hM⟩ := exists_nat_gt |x|
      refine ⟨M, hx, ?_, ?_⟩
      · have := (abs_lt.mp hM).1; push_cast; linarith
      · have := (abs_lt.mp hM).2; push_cast; linarith
  have hν_sup : ∀ (μ' : Set ℝ → ℝ≥0∞),
      μ' ∅ = 0 →
      (∀ f : ℕ → Set ℝ, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) →
        μ' (⋃ n, f n) = ∑' n, μ' (f n)) →
      μ' E = ⨆ M : ℕ, μ' (g M) := by
    intro μ' hμ'_empty hμ'_u
    let d : ℕ → Set ℝ := fun n => match n with | 0 => g 0 | k + 1 => g (k + 1) \ g k
    have hdm : ∀ n, MeasurableSet (d n) := by
      rintro (_ | k)
      · exact hg_m 0
      · exact (hg_m (k + 1)).diff (hg_m k)
    have hdd : Pairwise (Disjoint on d) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rcases j with _ | j
      · omega
      change Disjoint (d i) (d (j + 1))
      rw [Set.disjoint_left]; intro x hxi hxj
      have hsub : d i ⊆ g j := by
        rcases i with _ | i
        · exact hg_mono (Nat.zero_le j)
        · exact Set.sdiff_subset.trans (hg_mono (Nat.lt_succ_iff.mp hlt))
      exact hxj.2 (hsub hxi)
    have hdu : (⋃ n, d n) = E := by
      rw [← hg_union]; ext x; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨_ | n, hx⟩
        · exact ⟨0, hx⟩
        · exact ⟨n + 1, hx.1⟩
      · intro hx
        have hsp := Nat.find_spec hx
        rcases hn : Nat.find hx with _ | k
        · rw [hn] at hsp; exact ⟨0, hsp⟩
        · rw [hn] at hsp; exact ⟨k + 1, hsp, Nat.find_min hx (by omega)⟩
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), μ' (d n) = μ' (g N) := by
      intro N
      have hduN : (⋃ n ∈ Finset.range (N + 1), d n) = g N := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨n, hn, hxn⟩
          rcases n with _ | k
          · exact hg_mono (Nat.zero_le N) hxn
          · exact hg_mono (by omega) hxn.1
        · intro hx
          have hex : ∃ n, x ∈ g n := ⟨N, hx⟩
          have hsp := Nat.find_spec hex
          have hnle : Nat.find hex ≤ N := Nat.find_min' hex hx
          rcases hn0 : Nat.find hex with _ | k
          · rw [hn0] at hsp; exact ⟨0, by omega, hsp⟩
          · rw [hn0] at hsp; exact ⟨k + 1, by omega, hsp, Nat.find_min hex (by omega)⟩
      let eN : ℕ → Set ℝ := fun n => if n < N + 1 then d n else ∅
      have heNm : ∀ n, MeasurableSet (eN n) := fun n => by
        dsimp only [eN]; split_ifs
        · exact hdm n
        · exact MeasurableSet.empty
      have heNd : Pairwise (Disjoint on eN) := by
        intro i j hij
        change Disjoint (if i < N + 1 then d i else ∅) (if j < N + 1 then d j else ∅)
        split_ifs with h1 h2
        · exact hdd hij
        · exact disjoint_empty _
        · exact empty_disjoint _
        · exact disjoint_empty _
      have heNu : (⋃ n, eN n) = g N := by
        rw [← hduN]; ext x; simp only [Set.mem_iUnion, Finset.mem_range, eN]
        constructor
        · rintro ⟨n, hxn⟩
          by_cases h : n < N + 1
          · rw [ite_eq_left h] at hxn; exact ⟨n, h, hxn⟩
          · rw [ite_eq_right h] at hxn; exact hxn.elim
        · rintro ⟨n, hn, hxn⟩; exact ⟨n, by rwa [ite_eq_left hn]⟩
      rw [← heNu, hμ'_u eN heNm heNd]
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only [eN]; rw [ite_eq_left (Finset.mem_range.mp hn)]
      · intro n hn
        dsimp only [eN]; rw [ite_eq_right (by simpa using hn)]; exact hμ'_empty
    rw [← hdu, hμ'_u d hdm hdd, ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · refine iSup_le fun N => ?_
      rcases N with _ | N
      · simp
      · rw [hpart N]; exact le_iSup (fun M => μ' (g M)) N
    · refine iSup_le fun N => ?_
      rw [← hpart N]; exact le_iSup (fun K => ∑ n ∈ Finset.range K, μ' (d n)) (N + 1)
  rw [hν_sup ν hν_empty hν_iUnion, hν_sup leb1 leb1_empty leb1_iUnion, ENNReal.mul_iSup]
  refine iSup_congr fun M => ?_
  exact hbox (M + 1) (Nat.succ_pos M)

lemma leb1_add_right (t : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    leb1 ((fun x : ℝ => x + t) ⁻¹' E) = leb1 E := by
  have hm : Measurable (fun x : ℝ => x + t) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  have h := leb1_ext_of_Ioo (fun A => leb1 ((fun x : ℝ => x + t) ⁻¹' A))
    (by simp [leb1_empty])
    (fun f hf hd => by
      rw [Set.preimage_iUnion]
      exact leb1_iUnion _ (fun n => hm (hf n)) (fun i j hij => (hd hij).preimage _))
    1 one_ne_zero ENNReal.one_ne_top
    (fun a b => by
      have hpre : (fun x : ℝ => x + t) ⁻¹' Set.Ioo a b = Set.Ioo (a - t) (b - t) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioo];
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hpre, leb1_Ioo, one_mul]; congr 1; ring)
    E hE
  simpa using h

lemma leb1_mul_left {c : ℝ} (hc : c ≠ 0) {E : Set ℝ} (hE : MeasurableSet E) :
    leb1 ((fun x : ℝ => c * x) ⁻¹' E) = ENNReal.ofReal |c|⁻¹ * leb1 E := by
  have hm : Measurable (fun x : ℝ => c * x) :=
    measurable_of_continuous_borel (continuous_const.mul continuous_id)
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hcinv_pos : 0 < |c|⁻¹ := inv_pos.mpr habs_pos
  have hcnz : ENNReal.ofReal |c|⁻¹ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hcinv_pos)
  refine leb1_ext_of_Ioo (fun A => leb1 ((fun x : ℝ => c * x) ⁻¹' A))
    (by simp [leb1_empty])
    (fun f hf hd => by
      rw [Set.preimage_iUnion]
      exact leb1_iUnion _ (fun n => hm (hf n)) (fun i j hij => (hd hij).preimage _))
    (ENNReal.ofReal |c|⁻¹) hcnz ENNReal.ofReal_ne_top
    (fun a b => ?_) E hE
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hpre : (fun x : ℝ => c * x) ⁻¹' Set.Ioo a b = Set.Ioo (b / c) (a / c) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨(div_lt_iff_of_neg hneg).mpr (by linarith), (lt_div_iff_of_neg hneg).mpr (by
          linarith)⟩
      · intro ⟨h1, h2⟩
        exact ⟨by have := (lt_div_iff_of_neg hneg).mp h2; linarith,
               by have := (div_lt_iff_of_neg hneg).mp h1; linarith⟩
    rw [hpre, leb1_Ioo, ← ENNReal.ofReal_mul hcinv_pos.le]
    congr 1
    rw [abs_of_neg hneg]
    field_simp [hc]; ring
  · have hpre : (fun x : ℝ => c * x) ⁻¹' Set.Ioo a b = Set.Ioo (a / c) (b / c) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ hpos).mpr (by linarith), (lt_div_iff₀ hpos).mpr (by linarith)⟩
      · intro ⟨h1, h2⟩
        exact ⟨by have := (div_lt_iff₀ hpos).mp h1; linarith,
               by have := (lt_div_iff₀ hpos).mp h2; linarith⟩
    rw [hpre, leb1_Ioo, ← ENNReal.ofReal_mul hcinv_pos.le]
    congr 1
    rw [abs_of_pos hpos]
    field_simp [hc]

lemma leb1_neg {E : Set ℝ} (hE : MeasurableSet E) :
    leb1 ((fun x : ℝ => -x) ⁻¹' E) = leb1 E := by
  have heq : (fun x : ℝ => -x) = fun x : ℝ => (-1 : ℝ) * x := by ext x; ring
  rw [heq, leb1_mul_left (by norm_num) hE]
  simp

/-- 1D nonnegative Lebesgue integral `∫_ℝ f(x) dx` via `∑' k : ℤ, nnIntegral unif01 (f(· + k))`. -/
noncomputable def leb1Int (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℤ, nnIntegral unif01 (fun u => f (u + (k : ℝ)))

lemma leb1Int_mono {f g : ℝ → ℝ≥0∞} (hf : IsNNMeas f) (hg : IsNNMeas g) (hle : ∀ x, f x ≤ g x) :
    leb1Int f ≤ leb1Int g := by
  unfold leb1Int
  refine tsum_le_tsum fun k => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  exact nnIntegral_mono unif01 (hf.comp hm).1 (hf.comp hm).2 (hg.comp hm).1 (hg.comp hm).2 fun u =>
    hle _

open Classical in
lemma leb1Int_indicator_one {E : Set ℝ} (hE : MeasurableSet E) :
    leb1Int (fun x => if x ∈ E then (1 : ℝ≥0∞) else 0) = leb1 E := by
  unfold leb1Int leb1
  refine tsum_congr fun k => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  simpa [Set.mem_preimage] using nnIntegral_indicator_one unif01 (hm hE)

lemma leb1Int_congr {f g : ℝ → ℝ≥0∞} (h : ∀ x, f x = g x) : leb1Int f = leb1Int g := by
  have hfun : f = g := funext h
  rw [hfun]

lemma leb1Int_eq_iSup_dyadic {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int f =
      ⨆ K : ℕ, ((2 ^ K : ℕ) : ℝ≥0∞) *
        ⨆ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            leb1 {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := by
  unfold leb1Int
  have hKmono : ∀ k : ℤ, Monotone (fun K : ℕ =>
      ((2 ^ K : ℕ) : ℝ≥0∞) *
        probExpect unif01 (fun u => min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)))) := by
    intro k
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    exact monotone_nat_of_le_succ fun K => nnIntegral_mono_step_K unif01 (hf.comp hm) K
  simp_rw [nnIntegral]
  rw [ennreal_tsum_iSup_of_monotone hKmono]
  refine iSup_congr fun K => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hnmono : ∀ k : ℤ, Monotone (fun n : ℕ =>
      dyadicL n unif01 (fun u => min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)))) := by
    intro k
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    have hunit := isUnitMeasurable_min_one_div_two_pow K (hf.comp hm).1 (hf.comp hm).2
    exact monotone_nat_of_le_succ fun n => dyadicL_mono_step n unif01 hunit
  simp_rw [probExpect]
  rw [ennreal_tsum_iSup_of_monotone hnmono]
  refine iSup_congr fun n => ?_
  unfold dyadicL
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (s := Finset.range (2 ^ n)) fun _ _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

lemma leb1Int_add_right (t : ℝ) {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => f (x + t)) = leb1Int f := by
  have hm : Measurable (fun x : ℝ => x + t) :=
    measurable_of_continuous_borel (continuous_id.add (continuous_const (y := t)))
  rw [leb1Int_eq_iSup_dyadic (hf.comp hm), leb1Int_eq_iSup_dyadic hf]
  refine iSup_congr fun K => congrArg (((2 ^ K : ℕ) : ℝ≥0∞) * ·) ?_
  refine iSup_congr fun n => congrArg (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hunit := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
  have hset :
    {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
    min 1 (f (x + t) / ((2 ^ K : ℕ) : ℝ≥0∞))} =
      (fun x : ℝ =>
        x + t) ⁻¹' {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
        min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := rfl
  rw [hset]
  exact leb1_add_right t (hunit.2.1 _)

lemma leb1Int_mul_left {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => f (c * x)) = ENNReal.ofReal |c|⁻¹ * leb1Int f := by
  have hm : Measurable (fun x : ℝ => c * x) :=
    measurable_of_continuous_borel ((continuous_const (y := c)).mul continuous_id)
  rw [leb1Int_eq_iSup_dyadic (hf.comp hm), leb1Int_eq_iSup_dyadic hf, ENNReal.mul_iSup]
  refine iSup_congr fun K => ?_
  conv_rhs => rw [mul_left_comm, ENNReal.mul_iSup]
  refine congrArg (((2 ^ K : ℕ) : ℝ≥0∞) * ·) (iSup_congr fun n => ?_)
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  refine congrArg (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  have hunit := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
  have hset :
    {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
    min 1 (f (c * x) / ((2 ^ K : ℕ) : ℝ≥0∞))} =
      (fun x : ℝ =>
        c * x) ⁻¹' {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
        min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := rfl
  rw [hset]
  exact leb1_mul_left hc (hunit.2.1 _)

lemma leb1Int_neg {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => f (-x)) = leb1Int f := by
  have heq : (fun x : ℝ => f (-x)) = fun x : ℝ => f ((-1 : ℝ) * x) := by ext x; ring_nf
  rw [heq, leb1Int_mul_left (by
    norm_num) hf, abs_neg, abs_one, inv_one, ENNReal.ofReal_one, one_mul]

lemma leb1Int_iSup_of_monotone {f : ℕ → ℝ → ℝ≥0∞} (hf : ∀ n, IsNNMeas (f n))
    (hmono : ∀ n x, f n x ≤ f (n + 1) x) :
    leb1Int (fun x => ⨆ n, f n x) = ⨆ n, leb1Int (f n) := by
  unfold leb1Int
  have hinner : ∀ k : ℤ, nnIntegral unif01 (fun u => ⨆ n, f n (u + (k : ℝ))) =
      ⨆ n, nnIntegral unif01 (fun u => f n (u + (k : ℝ))) := by
    intro k
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    exact nnIntegral_iSup_of_monotone unif01 (fun n => (hf n).comp hm) fun n u => hmono n _
  simp_rw [hinner]
  refine ennreal_tsum_iSup_of_monotone fun k => monotone_nat_of_le_succ fun n => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  exact nnIntegral_mono unif01 ((hf n).comp hm).1 ((hf n).comp hm).2
    ((hf (n + 1)).comp hm).1 ((hf (n + 1)).comp hm).2 fun u => hmono n _

lemma leb1Int_const_mul (c : ℝ≥0∞) (hct : c ≠ ⊤) {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => c * f x) = c * leb1Int f := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : leb1Int (fun _ : ℝ => (0 : ℝ≥0∞)) = 0 := by
      unfold leb1Int; simp [nnIntegral_zero]
    simpa using h0
  · -- Prove via `nnIntegral_const_mul_ofReal` on truncations `min (2^M) f` and MCT
    have htrunc : ∀ M : ℕ, leb1Int (fun x => c * min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) =
        c * leb1Int (fun x => min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) := by
      intro M
      unfold leb1Int
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
        measurable_of_continuous_borel (continuous_id.add continuous_const)
      have hfk : IsNNMeas (fun u : ℝ => f (u + (k : ℝ))) := hf.comp hm
      let g : ℝ → ℝ := fun u => (min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))).toReal
      have hg_eq : ∀ u, ENNReal.ofReal (g u) = min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) :=
        fun u =>
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ennreal_two_pow_ne_top M) (min_le_left _ _))
      have hg_meas : Measurable g := by
        change @Measurable ℝ ℝ instMeasurableSpaceReal (borelMS ℝ) g
        rw [generateFrom_Ioo_real]
        refine measurable_generateFrom ?_
        rintro _ ⟨⟨a, b⟩, rfl⟩
        have hgt : MeasurableSet (g ⁻¹' Set.Ioi a) := by
          by_cases ha : a < 0
          · have : g ⁻¹' Set.Ioi a = Set.univ := by
              ext u; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
              exact lt_of_lt_of_le ha ENNReal.toReal_nonneg
            rw [this]; exact MeasurableSet.univ
          · push Not at ha
            have heq : g ⁻¹' Set.Ioi a =
              {u | ENNReal.ofReal a < min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))} := by
              ext u; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, g]
              have hnt : min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) ≠ ⊤ :=
                ne_top_of_le_ne_top (ennreal_two_pow_ne_top M) (min_le_left _ _)
              rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hnt, ENNReal.toReal_ofReal ha]
            rw [heq]
            have hlt : {u | ENNReal.ofReal a < min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))} =
                {u | ENNReal.ofReal a < ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {u | ENNReal.ofReal a <
                  f (u + (k : ℝ))} := by
              ext u; simp
            rw [hlt]
            exact (MeasurableSet.const _).inter (hfk.2 _)
        have hlt_b : MeasurableSet (g ⁻¹' Set.Iio b) := by
          by_cases hb : b ≤ 0
          · have : g ⁻¹' Set.Iio b = ∅ := by
              ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false,
                not_lt]
              exact le_trans hb ENNReal.toReal_nonneg
            rw [this]; exact MeasurableSet.empty
          · push Not at hb
            have heq : g ⁻¹' Set.Iio b =
              {u | ENNReal.ofReal b ≤ min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))}ᶜ := by
              ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_compl_iff,
                Set.mem_ofPred_eq, not_le, g]
              have hnt : min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) ≠ ⊤ :=
                ne_top_of_le_ne_top (ennreal_two_pow_ne_top M) (min_le_left _ _)
              rw [← ENNReal.toReal_lt_toReal hnt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb.le]
            rw [heq]
            have hle : {u | ENNReal.ofReal b ≤ min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))} =
                {u | ENNReal.ofReal b ≤ ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {u | ENNReal.ofReal b ≤
                  f (u + (k : ℝ))} := by
              ext u; simp
            rw [hle]
            exact ((MeasurableSet.const _).inter (hfk.1 _)).compl
        have heq : g ⁻¹' Set.Ioo a b = (g ⁻¹' Set.Ioi a) ∩ (g ⁻¹' Set.Iio b) := by
          ext u; simp [Set.mem_Ioo]
        rw [heq]; exact hgt.inter hlt_b
      have hg_nn : ∀ u, 0 ≤ g u := fun _ => ENNReal.toReal_nonneg
      have hg_le : ∀ u, g u ≤ ((2 ^ M : ℕ) : ℝ) := fun u => by
        have h :=
          ENNReal.toReal_mono (ennreal_two_pow_ne_top M) (min_le_left ((2 ^ M : ℕ) :
          ℝ≥0∞) (f (u + (k : ℝ))))
        simpa [g] using h
      have hcg : ∀ u,
        c * min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) = ENNReal.ofReal (c.toReal * g u) :=
        fun u => by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct, hg_eq]
      simp_rw [hcg, ← hg_eq]
      rw [nnIntegral_const_mul_ofReal unif01 ENNReal.toReal_nonneg hg_meas (by
        positivity) hg_nn hg_le,
        ENNReal.ofReal_toReal hct]
    have hmin_meas : ∀ M : ℕ, IsNNMeas (fun x => min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) := fun M => by
      refine ⟨fun a => ?_, fun a => ?_⟩
      · have : {x | a ≤ min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)} =
            {x | a ≤ ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {x | a ≤ f x} := by ext x; simp
        rw [this]
        exact (MeasurableSet.const _).inter (hf.1 a)
      · have : {x | a < min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)} =
            {x | a < ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {x | a < f x} := by ext x; simp
        rw [this]
        exact (MeasurableSet.const _).inter (hf.2 a)
    have hsup_eq : ∀ x, (⨆ M : ℕ, min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) = f x := by
      intro x
      apply le_antisymm (iSup_le fun _ => min_le_right _ _)
      refine le_of_forall_lt fun b hb => ?_
      have hbt : b ≠ ⊤ := ne_top_of_lt hb
      obtain ⟨M, hM⟩ := exists_nat_gt b.toReal
      have hbM : b < ((2 ^ M : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hbt, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (hM.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le))
      exact lt_of_lt_of_le (lt_min hbM hb) (le_iSup (fun M : ℕ => min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) M)
    have hcm_eq : (fun x => c * f x) = fun x => ⨆ M : ℕ, c * min ((2 ^ M : ℕ) : ℝ≥0∞) (f x) := by
      ext x; rw [← ENNReal.mul_iSup, hsup_eq]
    have hf_eq : f = fun x => ⨆ M : ℕ, min ((2 ^ M : ℕ) : ℝ≥0∞) (f x) := by
      ext x; exact (hsup_eq x).symm
    conv_lhs => rw [hcm_eq]
    rw [leb1Int_iSup_of_monotone (fun M => (hmin_meas M).const_mul c hc0 hct)
      (fun M x =>
        mul_le_mul_right (min_le_min_right (f x) (by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))) c)]
    simp_rw [htrunc]
    rw [← ENNReal.mul_iSup, ← leb1Int_iSup_of_monotone hmin_meas
      (fun M x => min_le_min_right (f x) (by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))),
      ← hf_eq]

lemma leb1Int_def (f : ℝ → ℝ≥0∞) :
    leb1Int f = ∑' k : ℤ, nnIntegral unif01 (fun u => f (u + (k : ℝ))) := rfl

lemma leb1Int_zero : leb1Int (fun _ : ℝ => (0 : ℝ≥0∞)) = 0 := by
  rw [leb1Int_def]; simp [nnIntegral_zero]

attribute [local irreducible] leb1 leb1Int

/-- 2D iterated Lebesgue integral `∫_ℝ (∫_ℝ F(x, y) dy) dx`. -/
noncomputable def leb2Int (F : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  leb1Int (fun x => leb1Int (fun y => F (x, y)))

lemma leb2Int_def (F : ℝ × ℝ → ℝ≥0∞) :
    leb2Int F = leb1Int (fun x => leb1Int (fun y => F (x, y))) := rfl

lemma leb1Int_slice_isNNMeas {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    IsNNMeas (fun x => leb1Int (fun y => F (x, y))) := by
  have heq : (fun x => leb1Int (fun y => F (x, y))) =
      fun x => ∑' m : ℤ, probExpect unif01 (fun v => F (x, v + (m : ℝ))) := by
    ext x
    rw [leb1Int_def]
    refine tsum_congr fun m => ?_
    have hm : Measurable (fun v : ℝ => (x, v + (m : ℝ))) :=
      (measurable_const (a :=
        x)).prodMk (measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
        (m : ℝ)))))
    exact nnIntegral_eq_probExpect unif01 (hF.comp hm)
  rw [heq]
  have hm_shift : ∀ m : ℤ,
    IsUnitMeasurable (fun x : ℝ => probExpect unif01 (fun v => F (x, v + (m : ℝ)))) := by
    intro m
    have hshift : Measurable (fun p : ℝ × ℝ => (p.1, p.2 + (m : ℝ))) :=
      measurable_fst.prodMk
        ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
        (m : ℝ))))).comp measurable_snd)
    have hFm : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.1, p.2 + (m : ℝ))) := hF.comp hshift
    exact isUnitMeasurable_probExpect_right unif01 hFm
  exact (nnIntegral_tsum_unit_int unif01 hm_shift).1

/-- 2D Tonelli theorem for `[0, 1]`-valued measurable functions on `ℝ × ℝ`. -/
lemma leb2Int_swap {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int F = leb2Int (fun p => F (p.2, p.1)) := by
  have h1 : ∀ G : ℝ × ℝ → ℝ≥0∞, IsUnitMeasurable G →
      leb2Int G = ∑' k : ℤ, ∑' m : ℤ,
        probExpect (prodProb unif01 unif01) (fun p => G (p.1 + (k : ℝ), p.2 + (m : ℝ))) := by
    intro G hG
    rw [leb2Int_def, leb1Int_def]
    refine tsum_congr fun k => ?_
    have hinner : (fun u : ℝ => leb1Int (fun y => G (u + (k : ℝ), y))) =
        fun u : ℝ => ∑' m : ℤ, probExpect unif01 (fun v => G (u + (k : ℝ), v + (m : ℝ))) := by
      ext u; rw [leb1Int_def]; refine tsum_congr fun m => ?_
      have hm : Measurable (fun v : ℝ => (u + (k : ℝ), v + (m : ℝ))) :=
        (measurable_const (a :=
          u + (k :
          ℝ))).prodMk (measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
          (m : ℝ)))))
      exact nnIntegral_eq_probExpect unif01 (hG.comp hm)
    rw [hinner]
    have hkm : ∀ m : ℤ,
      IsUnitMeasurable (fun u : ℝ => probExpect unif01 (fun v => G (u + (k : ℝ), v + (m : ℝ)))) :=
      by
      intro m
      have hmap : Measurable (fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (m : ℝ))) :=
        ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
          (k : ℝ))))).comp measurable_fst).prodMk
        ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
          (m : ℝ))))).comp measurable_snd)
      have hGm : IsUnitMeasurable (fun p : ℝ × ℝ => G (p.1 + (k : ℝ), p.2 + (m : ℝ))) :=
        hG.comp hmap
      exact isUnitMeasurable_probExpect_right unif01 hGm
    rw [(nnIntegral_tsum_unit_int unif01 hkm).2]
    refine tsum_congr fun m => ?_
    have hmap : Measurable (fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (m : ℝ))) :=
      ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
        (k : ℝ))))).comp measurable_fst).prodMk
      ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
        (m : ℝ))))).comp measurable_snd)
    have hGm : IsUnitMeasurable (fun p : ℝ × ℝ => G (p.1 + (k : ℝ), p.2 + (m : ℝ))) := hG.comp hmap
    exact (probExpect_prodProb unif01 unif01 hGm).symm
  rw [h1 F hF, h1 (fun p => F (p.2, p.1)) (hF.comp measurable_swap)]
  rw [tsum_comm]
  refine tsum_congr fun m => tsum_congr fun k => ?_
  have hmap1 : Measurable (fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (m : ℝ))) :=
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
      (k : ℝ))))).comp measurable_fst).prodMk
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
      (m : ℝ))))).comp measurable_snd)
  have hmap2 : Measurable (fun p : ℝ × ℝ => (p.1 + (m : ℝ), p.2 + (k : ℝ))) :=
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
      (m : ℝ))))).comp measurable_fst).prodMk
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
      (k : ℝ))))).comp measurable_snd)
  have hF1 : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.1 + (k : ℝ), p.2 + (m : ℝ))) := hF.comp hmap1
  have hF2 : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.2 + (k : ℝ), p.1 + (m : ℝ))) :=
    (hF.comp measurable_swap).comp hmap2
  rw [probExpect_prodProb_symm unif01 unif01 hF1, probExpect_prodProb unif01 unif01 hF2]

attribute [local irreducible] leb2Int

lemma leb2Int_shear_vert (β : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (p.1, p.2 + β * p.1)) = leb2Int F := by
  rw [leb2Int_def, leb2Int_def]
  refine leb1Int_congr fun x => ?_
  have hm : Measurable (fun y : ℝ => (x, y)) := (measurable_const (a := x)).prodMk measurable_id
  exact leb1Int_add_right (β * x) ((IsNNMeas.of_unit hF).comp hm)

lemma leb2Int_shear_horiz (α : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (p.1 + α * p.2, p.2)) = leb2Int F := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 + α * p.2, p.2)) :=
    (measurable_add_real measurable_fst (measurable_const_mul_real α measurable_snd)).prodMk
      measurable_snd
  rw [leb2Int_swap (hF.comp hm), leb2Int_swap hF]
  have hFs : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.2, p.1)) := hF.comp measurable_swap
  exact leb2Int_shear_vert α hFs


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
