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

public import Papers.subspace_detection_fwer.Part01

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 2)

Part 2 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower
namespace IsUnitMeasurable
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma min_one_add {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) :
    IsUnitMeasurable (fun x => min 1 (f x + g x)) := by
  have hlt : ∀ c : ℝ≥0∞, MeasurableSet {x | c < min 1 (f x + g x)} := by
    intro c
    by_cases hc : c < 1
    · have heq : {x | c < min 1 (f x + g x)} =
          ⋃ (q : ℚ × ℚ) (_ : (0 : ℝ) ≤ q.1 ∧ (0 : ℝ) ≤ q.2 ∧
            c < ENNReal.ofReal (q.1 : ℝ) + ENNReal.ofReal (q.2 : ℝ)),
          ({x | ENNReal.ofReal (q.1 : ℝ) < f x} ∩ {x | ENNReal.ofReal (q.2 : ℝ) < g x}) ∪
          ({x | (0 : ℝ) = q.1 ∧ c < g x}) ∪ ({x | (0 : ℝ) = q.2 ∧ c < f x}) := by
        ext x
        simp only [lt_min_iff, hc, true_and, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union,
          Set.mem_inter_iff]
        constructor
        · intro hfg
          by_cases hf0 : f x = 0
          · refine ⟨(0, 1), ⟨by norm_num, by norm_num, ?_⟩,
              Or.inl (Or.inr ⟨by norm_num, by simpa [hf0] using hfg⟩)⟩
            simpa using hc
          · by_cases hg0 : g x = 0
            · refine ⟨(1, 0), ⟨by norm_num, by norm_num, ?_⟩,
                Or.inr ⟨by norm_num, by simpa [hg0] using hfg⟩⟩
              simpa using hc
            · have hf_ne : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf.1 x)
              have hg_ne : g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg.1 x)
              have hc_ne : c ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hc le_top)
              have hsum_real : c.toReal < (f x).toReal + (g x).toReal := by
                rw [← ENNReal.toReal_add hf_ne hg_ne]
                exact (ENNReal.toReal_lt_toReal hc_ne (ENNReal.add_ne_top.mpr ⟨hf_ne,
                  hg_ne⟩)).mpr hfg
              set ε := ((f x).toReal + (g x).toReal - c.toReal) / 2 with hε_def
              have hε : 0 < ε := by rw [hε_def]; linarith
              have hfpos : 0 < (f x).toReal := ENNReal.toReal_pos hf0 hf_ne
              have hgpos : 0 < (g x).toReal := ENNReal.toReal_pos hg0 hg_ne
              obtain ⟨q1, hq1a, hq1b⟩ :=
                exists_rat_btwn (max_lt hfpos (sub_lt_self (f x).toReal hε))
              obtain ⟨q2, hq2a, hq2b⟩ :=
                exists_rat_btwn (max_lt hgpos (sub_lt_self (g x).toReal hε))
              have hq1_0 : (0 : ℝ) ≤ q1 := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1a)
              have hq2_0 : (0 : ℝ) ≤ q2 := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq2a)
              have hq1_e : (f x).toReal - ε < q1 := lt_of_le_of_lt (le_max_right _ _) hq1a
              have hq2_e : (g x).toReal - ε < q2 := lt_of_le_of_lt (le_max_right _ _) hq2a
              have hq_sum_gt : c.toReal < (q1 : ℝ) + (q2 : ℝ) := by
                rw [hε_def] at hq1_e hq2_e; linarith
              have hq_sum_pos : 0 < (q1 : ℝ) + (q2 : ℝ) :=
                lt_of_le_of_lt ENNReal.toReal_nonneg hq_sum_gt
              refine ⟨(q1, q2), ⟨hq1_0, hq2_0, ?_⟩, Or.inl (Or.inl ⟨?_, ?_⟩)⟩
              · rw [← ENNReal.ofReal_add hq1_0 hq2_0, ← ENNReal.ofReal_toReal hc_ne]
                exact (ENNReal.ofReal_lt_ofReal_iff hq_sum_pos).mpr hq_sum_gt
              · rw [← ENNReal.ofReal_toReal hf_ne]
                exact (ENNReal.ofReal_lt_ofReal_iff hfpos).mpr hq1b
              · rw [← ENNReal.ofReal_toReal hg_ne]
                exact (ENNReal.ofReal_lt_ofReal_iff hgpos).mpr hq2b
        · rintro ⟨q, ⟨_, _, hqc⟩, (⟨hfq, hgq⟩ | ⟨_, hcg⟩) | ⟨_, hcf⟩⟩
          · exact lt_of_lt_of_le hqc (add_le_add hfq.le hgq.le)
          · exact lt_of_lt_of_le hcg le_add_self
          · exact lt_of_lt_of_le hcf le_self_add
      rw [heq]
      refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
      refine ((hf.2.2 _).inter (hg.2.2 _)).union ?_ |>.union ?_
      · by_cases h0 : (0 : ℝ) = q.1 <;> simp [h0, hg.2.2]
      · by_cases h0 : (0 : ℝ) = q.2 <;> simp [h0, hf.2.2]
    · have : {x | c < min 1 (f x + g x)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (min_le_left _ _) (not_lt.mp hc)
      rw [this]; exact MeasurableSet.empty
  -- Deduce `c ≤ min 1 (f + g)` from `<` via countable intersection
  refine ⟨fun _ => min_le_left _ _, fun c => ?_, hlt⟩
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hctop : c = ⊤
    · subst hctop
      have : {x | (⊤ : ℝ≥0∞) ≤ min 1 (f x + g x)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top
      rw [this]; exact MeasurableSet.empty
    · have : {x | c ≤ min 1 (f x + g x)} =
          ⋂ k : ℕ, {x | c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < min 1 (f x + g x)} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h k
          exact lt_of_lt_of_le
            (ENNReal.sub_lt_self hctop hc0 (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))) h
        · intro h
          by_contra hlt'
          push Not at hlt'
          have hpos : 0 < c - min 1 (f x + g x) := tsub_pos_of_lt hlt'
          have hne : c - min 1 (f x + g x) ≠ ⊤ := ne_top_of_le_ne_top hctop tsub_le_self
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
          have hk' : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < c - min 1 (f x + g x) := by
            have hcast : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 1; norm_cast
            rw [hcast, ← ENNReal.ofReal_toReal hne]
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne)).mpr hk
          have hsub : min 1 (f x + g x) ≤ c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            have h1 : min 1 (f x + g x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ c :=
              calc min 1 (f x + g x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
                  ≤ min 1 (f x + g x) + (c - min 1 (f x + g x)) := add_le_add_right hk'.le _
                _ = c := add_tsub_cancel_of_le hlt'.le
            exact ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.mpr (by simp)) h1
          exact not_lt_of_ge hsub (h k)
      rw [this]; exact MeasurableSet.iInter fun k => hlt _

lemma add_of_le_one {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    (hle : ∀ x, f x + g x ≤ 1) : IsUnitMeasurable (fun x => f x + g x) := by
  have heq : (fun x => f x + g x) = fun x => min 1 (f x + g x) := by
    ext x; exact (min_eq_right (hle x)).symm
  rw [heq]; exact hf.min_one_add hg

lemma ofReal_min_one {h : α → ℝ} (hh : Measurable h) :
    IsUnitMeasurable (fun x => min 1 (ENNReal.ofReal (h x))) := by
  refine ⟨fun _ => min_le_left _ _, fun c => ?_, fun c => ?_⟩
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · by_cases hc1 : c ≤ 1
      · have hc_ne : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
        have heq' : {x | c ≤ min 1 (ENNReal.ofReal (h x))} = h ⁻¹' Set.Ici c.toReal := by
          ext x
          simp only [le_min_iff, hc1, true_and, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
          constructor
          · intro hle
            have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_ne
            by_contra hlt
            push Not at hlt
            have : ENNReal.ofReal (h x) < ENNReal.ofReal c.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
            rw [ENNReal.ofReal_toReal hc_ne] at this
            exact not_lt_of_ge hle this
          · intro hge
            rw [← ENNReal.ofReal_toReal hc_ne]
            exact ENNReal.ofReal_le_ofReal hge
        rw [heq']; exact hh (measurableSet_Ici_real c.toReal)
      · have : {x | c ≤ min 1 (ENNReal.ofReal (h x))} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (min_le_left _ _) (not_le.mp hc1)
        rw [this]; exact MeasurableSet.empty
  · by_cases hc1 : c < 1
    · have hc_ne : c ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hc1 le_top)
      have heq : {x | c < min 1 (ENNReal.ofReal (h x))} = h ⁻¹' Set.Ioi c.toReal := by
        ext x
        simp only [lt_min_iff, hc1, true_and, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        constructor
        · intro hlt
          by_contra hle
          push Not at hle
          have : ENNReal.ofReal (h x) ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal hle
          rw [ENNReal.ofReal_toReal hc_ne] at this
          exact not_le_of_gt hlt this
        · intro hgt
          have hpos : 0 < h x := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
          rw [← ENNReal.ofReal_toReal hc_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgt
      rw [heq]; exact hh (measurableSet_Ioi_real c.toReal)
    · have : {x | c < min 1 (ENNReal.ofReal (h x))} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (min_le_left _ _) (not_lt.mp hc1)
      rw [this]; exact MeasurableSet.empty

end IsUnitMeasurable

/-- Lower dyadic layer-cake sum `2^{-n} ∑_{k=0}^{2^n-1} μ{ (k+1)/2^n ≤ f }`. -/
noncomputable def dyadicL {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}

/-- Upper dyadic layer-cake sum `2^{-n} ∑_{k=0}^{2^n-1} μ{ k/2^n < f }`. -/
noncomputable def dyadicU {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x}

/-- Expectation of a `[0, 1]`-valued measurable function under a probability measure `μ`. -/
noncomputable def probExpect {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ n : ℕ, dyadicL n μ f

lemma ennreal_two_pow_ne_zero (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))

lemma ennreal_two_pow_ne_top (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.natCast_ne_top _

lemma ennreal_div_two_pow_double (m n : ℕ) :
    ((2 * m : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) =
      (m : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
  have h1 : ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) = 2 * ((2 ^ n : ℕ) : ℝ≥0∞) := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_ofNat, h1,
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

lemma sum_range_two_mul (M : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑ j ∈ Finset.range (2 * M), g j = ∑ k ∈ Finset.range M, (g (2 * k) + g (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_assoc]

lemma ennreal_div_lt_div_of_lt {a b : ℕ} (hab : a < b) (n : ℕ) :
    ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < ((b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm, mul_comm ((b : ℕ) : ℝ≥0∞)]
  exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n))
    (ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)) (by exact_mod_cast hab)

lemma dyadicL_le_dyadicU {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicL n μ f ≤ dyadicU n μ f := by
  unfold dyadicL dyadicU
  gcongr with k _
  refine μ.mono (hf.2.1 _) (hf.2.2 _) fun x hx => ?_
  exact lt_of_lt_of_le (ennreal_div_lt_div_of_lt (Nat.lt_succ_self k) n) hx

lemma dyadicU_le_dyadicL_add {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicU n μ f ≤ dyadicL n μ f + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold dyadicU dyadicL
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hsum : ∑ k ∈ Finset.range (2 ^ n),
      μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x}
      ≤ (∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}) + 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, Finset.sum_range_succ']
    calc (∑ k ∈ Finset.range m, μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) < f x}) +
          μ {x | ((0 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) < f x}
        ≤ (∑ k ∈ Finset.range m, μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) ≤ f x}) + 1 :=
          by
          refine add_le_add ?_ (μ.le_one (hf.2.2 _))
          exact Finset.sum_le_sum fun k _ => μ.mono (hf.2.2 _) (hf.2.1 _) fun x (hx : _ < f x) =>
            le_of_lt hx
      _ ≤ (∑ k ∈ Finset.range (m + 1), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) ≤ f x}) +
        1 := by
          refine add_le_add_left ?_ 1
          rw [Finset.sum_range_succ]
          exact le_self_add
  calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x}
      ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ((∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}) +
          1) := by
        gcongr
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        (∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}) +
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [mul_add, mul_one]

lemma dyadicL_mono_step {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicL n μ f ≤ dyadicL (n + 1) μ f := by
  unfold dyadicL
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  rw [hpow, sum_range_two_mul]
  have hinv : ((2 * 2 ^ n : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm]
  rw [hinv, mul_assoc]
  have h2 : ∀ k ∈ Finset.range (2 ^ n),
      2 * μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} ≤
      μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} +
      μ {x | ((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
    intro k _
    have heq : ((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) =
        ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, ← pow_succ' 2 n, ennreal_div_two_pow_double]
    have hle1 : ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤
        ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [← heq]
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.le_succ (2 * k + 1)) _
    rw [two_mul (μ _), heq]
    gcongr
    exact μ.mono (hf.2.1 _) (hf.2.1 _) fun x hx => le_trans hle1 hx
  have hsum := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at hsum
  calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}
      = (2 : ℝ≥0∞)⁻¹ * (2 * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x})) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (2 * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x})) := by
        rw [mul_left_comm (2 : ℝ≥0∞)]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n),
          (μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} +
           μ {x | ((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x})) := by
        gcongr

lemma dyadicU_anti_step {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicU (n + 1) μ f ≤ dyadicU n μ f := by
  unfold dyadicU
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  rw [hpow, sum_range_two_mul]
  have hinv : ((2 * 2 ^ n : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm]
  rw [hinv, mul_assoc]
  have h2 : ∀ k ∈ Finset.range (2 ^ n),
      μ {x | ((2 * k : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x} +
      μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x} ≤
      2 * μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x} := by
    intro k _
    have heq : ((2 * k : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) =
        ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [← pow_succ' 2 n, ennreal_div_two_pow_double]
    have hle1 : ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
        ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [← heq]
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.le_succ (2 * k)) _
    rw [two_mul (μ _), heq]
    gcongr
    exact μ.mono (hf.2.2 _) (hf.2.2 _) fun x hx => lt_of_le_of_lt hle1 hx
  have hsum := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at hsum
  calc (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n),
          (μ {x | ((2 * k : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x} +
           μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x}))
      ≤ (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (2 * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x})) := by
        gcongr
    _ = (2 : ℝ≥0∞)⁻¹ * (2 * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x})) := by
        rw [mul_left_comm (2 : ℝ≥0∞)]
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x} := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma dyadicL_mono {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : Monotone (fun n => dyadicL n μ f) :=
  monotone_nat_of_le_succ fun n => dyadicL_mono_step n μ hf

lemma dyadicU_anti {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : Antitone (fun n => dyadicU n μ f) :=
  antitone_nat_of_succ_le fun n => dyadicU_anti_step n μ hf

lemma dyadicL_le_probExpect {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : dyadicL n μ f ≤ probExpect μ f :=
  le_iSup (fun m => dyadicL m μ f) n

lemma probExpect_le_dyadicU {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : probExpect μ f ≤ dyadicU n μ f := by
  refine iSup_le fun m => ?_
  calc dyadicL m μ f ≤ dyadicL (max m n) μ f := dyadicL_mono μ hf (le_max_left m n)
    _ ≤ dyadicU (max m n) μ f := dyadicL_le_dyadicU _ μ hf
    _ ≤ dyadicU n μ f := dyadicU_anti μ hf (le_max_right m n)

lemma dyadicU_le_probExpect_add {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicU n μ f ≤ probExpect μ f + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
  (dyadicU_le_dyadicL_add n μ hf).trans (add_le_add_left (dyadicL_le_probExpect n μ f) _)

lemma probExpect_le_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : probExpect μ f ≤ 1 := by
  calc probExpect μ f ≤ dyadicU 0 μ f := probExpect_le_dyadicU 0 μ hf
    _ ≤ 1 := by
      simp only [dyadicU, pow_zero, Nat.cast_one, inv_one, one_mul, Finset.range_one,
        Finset.sum_singleton, Nat.cast_zero, ENNReal.zero_div]
      exact μ.le_one (hf.2.2 0)

lemma probExpect_mono {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) (h : ∀ x, f x ≤ g x) :
    probExpect μ f ≤ probExpect μ g := by
  refine iSup_le fun n => le_trans ?_ (dyadicL_le_probExpect n μ g)
  unfold dyadicL
  gcongr with k _
  exact μ.mono (hf.2.1 _) (hg.2.1 _) fun x hx => le_trans hx (h x)

lemma le_of_forall_add_inv_two_pow {a b : ℝ≥0∞}
    (h : ∀ n : ℕ, a ≤ b + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) : a ≤ b := by
  by_cases hb : b = ⊤
  · subst hb; exact le_top
  · by_contra hlt
    push Not at hlt
    have hpos : 0 < a - b := tsub_pos_of_lt hlt
    by_cases ha : a = ⊤
    · subst ha
      have h0 := h 0
      simp only [pow_zero, Nat.cast_one, inv_one, top_le_iff] at h0
      exact absurd h0 (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.one_ne_top⟩)
    · have hne : a - b ≠ ⊤ := ne_top_of_le_ne_top ha tsub_le_self
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
      have h2k : k + 1 ≤ 2 ^ (k + 1) := le_of_lt (Nat.lt_two_pow_self)
      have hinv_lt : ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ < a - b := by
        have hcast : ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_le_inv]
          exact_mod_cast h2k
        refine lt_of_le_of_lt hcast ?_
        have h1 : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1; norm_cast
        rw [h1, ← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne)).mpr hk
      have hle := h (k + 1)
      have hlt2 : b + ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ < a := by
        have h1 : b + ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ < b + (a - b) :=
          ENNReal.add_lt_add_left hb hinv_lt
        rwa [add_tsub_cancel_of_le hlt.le] at h1
      exact not_lt_of_ge hle hlt2

open Classical in
lemma probExpect_indicator {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {s : Set α} (hs : MeasurableSet s) (c : ℝ≥0∞) (hc : c ≤ 1) :
    probExpect μ (fun x => if x ∈ s then c else 0) = c * μ s := by
  have hf := IsUnitMeasurable.of_indicator hs c hc
  apply le_antisymm
  · refine le_of_forall_add_inv_two_pow fun n => ?_
    refine le_trans (probExpect_le_dyadicU n μ hf) ?_
    unfold dyadicU
    have hsplit : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < if x ∈ s then c else 0} =
        if ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c then μ s else 0 := by
      intro k _
      by_cases hkc : ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c
      · rw [ite_eq_left hkc]
        congr 1; ext x; by_cases hx : x ∈ s
        · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, hkc]
        · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, not_lt_zero]
      · rw [ite_eq_right hkc]
        have : {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < if x ∈ s then c else 0} = ∅ := by
          ext x; by_cases hx : x ∈ s
          · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, hkc, Set.mem_empty_iff_false]
          · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, not_lt_zero, Set.mem_empty_iff_false]
        rw [this, μ.empty]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc]
    set cnt := ((Finset.range (2 ^ n)).filter fun k =>
      ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c).card
    have hcnt : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) ≤ c + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
      by_cases h0 : cnt = 0
      · simp [h0]
      · have hne : ((Finset.range (2 ^ n)).filter fun k =>
            ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        set m := ((Finset.range (2 ^ n)).filter fun k =>
          ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c).max' hne
        have hm_mem := Finset.max'_mem _ hne
        have hm_lt : ((m : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c := (Finset.mem_filter.mp hm_mem).2
        have hcnt_le : cnt ≤ m + 1 := by
          calc cnt ≤ (Finset.range (m + 1)).card := by
                refine Finset.card_le_card fun k hk => Finset.mem_range.mpr ?_
                exact Nat.lt_succ_of_le (Finset.le_max' _ k hk)
            _ = m + 1 := Finset.card_range _
        calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞)
            ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞) := by gcongr
          _ = ((m : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_comm, div_eq_mul_inv]
          _ ≤ c + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := add_le_add_left hm_lt.le _
    calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) * μ s
        ≤ (c + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) * μ s := mul_le_mul_left hcnt _
      _ = c * μ s + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * μ s := add_mul _ _ _
      _ ≤ c * μ s + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * 1 := by gcongr; exact μ.le_one hs
      _ = c * μ s + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [mul_one]
  · refine le_of_forall_add_inv_two_pow fun n => ?_
    have hsplit : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ if x ∈ s then c else 0} =
        if ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c then μ s else 0 := by
      intro k _
      have hnz : ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact (ENNReal.div_pos (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
          (ennreal_two_pow_ne_top n)).ne'
      by_cases hkc : ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c
      · rw [ite_eq_left hkc]
        congr 1; ext x; by_cases hx : x ∈ s
        · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, hkc]
        · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, nonpos_iff_eq_zero, hnz]
      · rw [ite_eq_right hkc]
        have : {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ if x ∈ s then c else 0} = ∅ := by
          ext x; by_cases hx : x ∈ s
          · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, hkc, Set.mem_empty_iff_false]
          · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, nonpos_iff_eq_zero, hnz,
              Set.mem_empty_iff_false]
        rw [this, μ.empty]
    have hL : dyadicL n μ (fun x => if x ∈ s then c else 0) =
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          (((Finset.range (2 ^ n)).filter fun k =>
            ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c).card : ℝ≥0∞) * μ s := by
      unfold dyadicL
      rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc]
    set cnt := ((Finset.range (2 ^ n)).filter fun k =>
      ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c).card
    have hc_le : c ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
      by_cases hfull : cnt = 2 ^ n
      · rw [hfull, ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)]
        exact le_trans hc le_self_add
      · have hlt : cnt < 2 ^ n := lt_of_le_of_ne
          (le_trans (Finset.card_filter_le _ _) (by simp)) hfull
        have hnot : ¬ (((cnt + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c) := by
          intro hmem
          have hsub : Finset.range (cnt + 1) ⊆ (Finset.range (2 ^ n)).filter fun k =>
              ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c := by
            intro k hk
            rw [Finset.mem_range] at hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            refine le_trans ?_ hmem
            exact ENNReal.div_le_div_right (by exact_mod_cast Nat.succ_le_of_lt hk) _
          have := Finset.card_le_card hsub
          rw [Finset.card_range] at this
          omega
        have hltc : c < ((cnt + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := not_le.mp hnot
        calc c ≤ ((cnt + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := hltc.le
          _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, add_mul, one_mul, mul_comm]
    calc c * μ s
        ≤ (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) * μ s :=
          mul_le_mul_left hc_le _
      _ = dyadicL n μ (fun x => if x ∈ s then c else 0) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * μ s := by
          rw [add_mul, hL]
      _ ≤ probExpect μ (fun x => if x ∈ s then c else 0) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * 1 := by
          gcongr
          · exact dyadicL_le_probExpect n μ _
          · exact μ.le_one hs
      _ = probExpect μ (fun x => if x ∈ s then c else 0) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [mul_one]

lemma probExpect_const {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (c : ℝ≥0∞) (hc : c ≤ 1) : probExpect μ (fun _ => c) = c := by
  simpa [μ.univ] using probExpect_indicator μ MeasurableSet.univ c hc

lemma probExpect_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (e : α → β) (he : Measurable e) (f : β → ℝ≥0∞) :
    probExpect (μ.map e he) f = probExpect μ (fun x => f (e x)) := by
  rfl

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


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
