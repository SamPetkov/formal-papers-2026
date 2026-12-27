module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Unconditional Impossibility of Consistent and Everywhere-Nontrivial
Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction",
Hexagon 2612.00918v1 (1 December 2026), https://hexagonmath.org/2612.00918v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hr-gof-lean/tree/db7115ccf2bdbad16c307770f93df95fb476e4e5
-/

public import Papers.hr_gof.Part02

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 3)

Part 3 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section BorelAndProb
namespace SubProbMeasure
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

lemma expectApprox_mono_nat (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    Monotone (expectApprox μ f) := by
  refine monotone_nat_of_le_succ fun m => ?_
  unfold expectApprox
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpair : ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (m + 1)),
    μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        (μ.prob {ω | ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} +
         μ.prob {ω | ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω}) := by
    rw [Finset.sum_add_distrib]
    have hdisj : Disjoint ((Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k - 1))
        ((Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨k₂, _, h2⟩ := Finset.mem_image.mp hx2
      have := (Finset.mem_Icc.mp hk₁).1
      omega
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        (Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k - 1) ∪
        (Finset.Icc (1 : ℕ) (2 ^ m)).image (fun k => 2 * k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]
      constructor
      · rintro ⟨hj1, hj2⟩
        by_cases heven : j % 2 = 0
        · right; exact ⟨j / 2, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨(j + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
    · intro a _ b _ h; dsimp only at h; omega
    · intro a ha b hb h
      dsimp only at h
      have := (Finset.mem_Icc.mp (Finset.mem_coe.mp ha)).1
      have := (Finset.mem_Icc.mp (Finset.mem_coe.mp hb)).1
      omega
  rw [hpair]
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
      2 * μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ≤
        μ.prob {ω | ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} +
        μ.prob {ω | ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq2 : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (k : ℝ) / (2 : ℝ) ^ m := by
      push_cast; rw [pow_succ]; field_simp [h2m.ne']
    have hle1 : ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) ≤ (k : ℝ) / (2 : ℝ) ^ m := by
      rw [← heq2]
      gcongr
      exact_mod_cast (by omega : 2 * k - 1 ≤ 2 * k)
    have hsub : {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ⊆
        {ω | ((2 * k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) < f ω} := fun ω hω => lt_of_le_of_lt hle1 hω
    have hmono_k := μ.prob_mono (measurable_real_iff.mp hf _) (measurable_real_iff.mp hf _) hsub
    rw [heq2]
    linarith
  calc (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
    μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
      = (1 / (2 : ℝ) ^ (m + 1)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          (2 * μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}) := by
        rw [← Finset.mul_sum, pow_succ]; field_simp [h2m.ne']
    _ ≤ (1 / (2 : ℝ) ^ (m + 1)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), _ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)

lemma expectApprox_bddAbove (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    BddAbove (Set.range (expectApprox μ f)) := by
  refine ⟨μ.prob Set.univ, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact μ.expectApprox_le_univ hf m

lemma expectApprox_tendsto (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (expectApprox μ f) atTop (𝓝 (μ.expect f)) :=
  tendsto_atTop_ciSup (μ.expectApprox_mono_nat hf) (μ.expectApprox_bddAbove hf)

lemma expect_nonneg (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    0 ≤ μ.expect f :=
  le_trans (μ.expectApprox_nonneg f 0) (le_ciSup (μ.expectApprox_bddAbove hf) 0)

lemma expect_le_univ (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    μ.expect f ≤ μ.prob Set.univ :=
  ciSup_le (μ.expectApprox_le_univ hf)

lemma expect_mono (μ : SubProbMeasure Ω) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ ω, f ω ≤ g ω) : μ.expect f ≤ μ.expect g := by
  refine ciSup_le fun m => le_trans ?_ (le_ciSup (μ.expectApprox_bddAbove hg) m)
  unfold expectApprox
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact μ.prob_mono (measurable_real_iff.mp hf _) (measurable_real_iff.mp hg _)
    (fun ω hω => lt_of_lt_of_le hω (hfg ω))

lemma expect_congr (μ : SubProbMeasure Ω) {f g : Ω → ℝ} (hfg : ∀ ω, f ω = g ω) :
    μ.expect f = μ.expect g := by
  have heq : f = g := funext hfg
  rw [heq]

lemma expect_map (μ : SubProbMeasure Ω) {g : Ω → Ω'} (hg : Measurable g) (f : Ω' → ℝ) :
    (μ.map g hg).expect f = μ.expect (f ∘ g) := by
  unfold expect expectApprox map
  rfl

lemma expect_indicator (μ : SubProbMeasure Ω) {s : Set Ω} [DecidablePred (· ∈ s)] :
    μ.expect (fun ω => if ω ∈ s then (1 : ℝ) else 0) = μ.prob s := by
  have hterm : ∀ m : ℕ, expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0) m =
      (1 - 1 / (2 : ℝ) ^ m) * μ.prob s := by
    intro m
    unfold expectApprox
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ m) = insert (2 ^ m) (Finset.Icc (1 : ℕ) (2 ^ m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hnotmem : 2 ^ m ∉ Finset.Icc (1 : ℕ) (2 ^ m - 1) := by
      simp only [Finset.mem_Icc]; have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have htop : {ω | ((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m < if ω ∈ s then (1 : ℝ) else 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Nat.cast_pow,
        Nat.cast_ofNat, div_self h2m.ne']
      split_ifs <;> norm_num
    rw [htop, μ.prob_empty, zero_add]
    have hbot : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        {ω | (k : ℝ) / (2 : ℝ) ^ m < if ω ∈ s then (1 : ℝ) else 0} = s := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k < 2 ^ m := by
        have := (Finset.mem_Icc.mp hk).2; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      have hpos : (0 : ℝ) < (k : ℝ) / (2 : ℝ) ^ m := div_pos (Nat.cast_pos.mpr (by omega)) h2m
      have hlt1 : (k : ℝ) / (2 : ℝ) ^ m < 1 := (div_lt_one h2m).mpr (by exact_mod_cast hk2)
      ext ω
      simp only [Set.mem_ofPred_eq]
      by_cases hω : ω ∈ s
      · simp [hω, hlt1]
      · simp [hω, not_lt.mpr hpos.le]
    rw [Finset.sum_congr rfl fun k hk => by rw [hbot k hk]]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : 2 ^ m - 1 + 1 - 1 = 2 ^ m - 1 := by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    rw [hcard, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2m.ne']
  have ht :
    Tendsto (expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0)) atTop (𝓝 (μ.prob s)) := by
    refine Tendsto.congr (fun m => (hterm m).symm) ?_
    have hpow : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
        norm_num : (1 / 2 : ℝ) < 1)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const (μ.prob s)
  have hmono : Monotone (expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0)) := by
    intro m n hmn
    rw [hterm m, hterm n]
    refine mul_le_mul_of_nonneg_right ?_ (μ.prob_nonneg s)
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ m := one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hbdd : BddAbove (Set.range (expectApprox μ (fun ω => if ω ∈ s then (1 : ℝ) else 0))) := by
    refine ⟨μ.prob s, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [hterm m]
    have hpos : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    nlinarith [μ.prob_nonneg s]
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono hbdd) ht

lemma expect_const (μ : SubProbMeasure Ω) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    μ.expect (fun _ => c) = c * μ.prob Set.univ := by
  have hterm : ∀ m : ℕ, |expectApprox μ (fun _ => c) m - c * μ.prob Set.univ| ≤
      (1 / (2 : ℝ) ^ m) * μ.prob Set.univ := by
    intro m
    unfold expectApprox
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    -- Number of k ∈ Icc 1 (2^m) with k / 2^m < c is either 0 (if c = 0) or ⌈2^m c⌉ - 1!
    let S := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ m < c)
    have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω : Ω | (k : ℝ) / (2 : ℝ) ^ m < c} =
        (S.card : ℝ) * μ.prob Set.univ := by
      have h1 : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          μ.prob {ω : Ω | (k : ℝ) / (2 : ℝ) ^ m < c} =
            if (k : ℝ) / (2 : ℝ) ^ m < c then μ.prob Set.univ else 0 := fun k _ => by
        by_cases h : (k : ℝ) / (2 : ℝ) ^ m < c
        · simp [h]
        · simp [h, μ.prob_empty]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      simp [S]
    rw [hsum, ← mul_assoc]
    have hcard_bounds : c - 1 / (2 : ℝ) ^ m ≤ (S.card : ℝ) / (2 : ℝ) ^ m ∧
        (S.card : ℝ) / (2 : ℝ) ^ m ≤ c := by
      by_cases hc : c = 0
      · subst hc
        have hS0 : S = ∅ := by
          ext k; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
            not_and, not_lt]
          intro _; exact div_nonneg (Nat.cast_nonneg k) h2m.le
        simp [hS0]
      · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
        let K := Nat.ceil (c * (2 : ℝ) ^ m) - 1
        have hK_eq : S = Finset.Icc (1 : ℕ) K := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_Icc, K]
          constructor
          · rintro ⟨⟨hk1, _⟩, hlt⟩
            refine ⟨hk1, ?_⟩
            have hlt' : (k : ℝ) < c * (2 : ℝ) ^ m := (div_lt_iff₀ h2m).mp hlt
            have hlt_ceil : k < Nat.ceil (c * (2 : ℝ) ^ m) := Nat.lt_ceil.mpr hlt'
            omega
          · rintro ⟨hk1, hk2⟩
            have hceil_pos : 1 ≤ Nat.ceil (c * (2 : ℝ) ^ m) :=
              Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hc_pos h2m)).ne'
            have hlt_ceil : k < Nat.ceil (c * (2 : ℝ) ^ m) := by omega
            have hlt' : (k : ℝ) < c * (2 : ℝ) ^ m := Nat.lt_ceil.mp hlt_ceil
            have hle2m : k ≤ 2 ^ m := by
              have : (k : ℝ) < (2 : ℝ) ^ m := lt_of_lt_of_le hlt' (by nlinarith)
              exact_mod_cast this.le
            exact ⟨⟨hk1, hle2m⟩, (div_lt_iff₀ h2m).mpr hlt'⟩
        rw [hK_eq, Nat.card_Icc, Nat.add_sub_cancel]
        have hceil_pos : 1 ≤ Nat.ceil (c * (2 : ℝ) ^ m) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hc_pos h2m)).ne'
        have hK_cast : (K : ℝ) = (Nat.ceil (c * (2 : ℝ) ^ m) : ℝ) - 1 := by
          simp only [K]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        rw [hK_cast]
        have h1 : c * (2 : ℝ) ^ m ≤ (Nat.ceil (c * (2 : ℝ) ^ m) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (c * (2 : ℝ) ^ m) : ℝ) < c * (2 : ℝ) ^ m + 1 := Nat.ceil_lt_add_one (by
          positivity)
        constructor
        · rw [le_div_iff₀ h2m]; field_simp [h2m.ne']; linarith
        · rw [div_le_iff₀ h2m]; linarith
    have hdiff : 1 / (2 : ℝ) ^ m * (S.card : ℝ) * μ.prob Set.univ - c * μ.prob Set.univ =
        ((S.card : ℝ) / (2 : ℝ) ^ m - c) * μ.prob Set.univ := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (μ.prob_nonneg Set.univ)]
    refine mul_le_mul_of_nonneg_right ?_ (μ.prob_nonneg Set.univ)
    rw [abs_le]
    exact ⟨by linarith [hcard_bounds.1], by linarith [hcard_bounds.2]⟩
  have ht : Tendsto (expectApprox μ (fun _ => c)) atTop (𝓝 (c * μ.prob Set.univ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m) * μ.prob Set.univ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
          norm_num : (1 / 2 : ℝ) < 1)
      simpa using h0.mul_const (μ.prob Set.univ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 ε hε)
    exact ⟨N, fun m hm => lt_of_le_of_lt (by simpa [Real.dist_eq] using hterm m) (hN m hm)⟩
  exact tendsto_nhds_unique (μ.expectApprox_tendsto measurable_const) ht

/-- Monotone Convergence Theorem for `expect` on `[0, 1]`-valued measurable functions. -/
lemma expect_mct (μ : SubProbMeasure Ω) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hmono : ∀ ω, Monotone (fun n => f n ω))
    (hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => μ.expect (f n)) atTop (𝓝 (μ.expect g)) := by
  have hmono_exp : Monotone (fun n => μ.expect (f n)) := fun i j hij =>
    μ.expect_mono (hf i) (hf j) (fun ω => hmono ω hij)
  have hle_g : ∀ n, μ.expect (f n) ≤ μ.expect g := fun n =>
    μ.expect_mono (hf n) hg (fun ω =>
      ge_of_tendsto (hlim ω) (eventually_atTop.mpr ⟨n, fun m hm => hmono ω hm⟩))
  have hbdd : BddAbove (Set.range (fun n => μ.expect (f n))) :=
    ⟨μ.expect g, by rintro _ ⟨n, rfl⟩; exact hle_g n⟩
  have ht := tendsto_atTop_ciSup hmono_exp hbdd
  have heq : (⨆ n, μ.expect (f n)) = μ.expect g := by
    apply le_antisymm (ciSup_le hle_g)
    refine ciSup_le fun m => ?_
    -- Show expectApprox μ g m = lim_n expectApprox μ (f n) m ≤ ⨆ n, μ.expect (f n).
    have happrox_lim : Tendsto (fun n => expectApprox μ (f n) m) atTop (𝓝 (expectApprox μ g m)) :=
      by
      unfold expectApprox
      refine Tendsto.const_mul _ (tendsto_finsetSum (Finset.Icc (1 : ℕ) (2 ^ m)) fun k _ => ?_)
      have hunion : {ω | (k : ℝ) / (2 : ℝ) ^ m < g ω} = ⋃ n : ℕ,
        {ω | (k : ℝ) / (2 : ℝ) ^ m < f n ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp (hlim ω)).1 _ hlt)
          exact ⟨n, hn n le_rfl⟩
        · rintro ⟨n, hn⟩
          exact lt_of_lt_of_le hn (ge_of_tendsto (hlim ω) (eventually_atTop.mpr ⟨n, fun j hj =>
            hmono ω hj⟩))
      rw [hunion]
      exact μ.prob_tendsto_iUnion_mono (fun n => measurable_real_iff.mp (hf n) _)
        (fun i j hij ω hω => lt_of_lt_of_le hω (hmono ω hij))
    refine le_of_tendsto happrox_lim (Eventually.of_forall fun n => ?_)
    exact le_trans (le_ciSup (μ.expectApprox_bddAbove (hf n)) m) (le_ciSup hbdd n)
  rwa [heq] at ht

/-- Dyadic step approximation `t_m(ω) = 2^{-m} ∑_{k=1}^{2^m} 1_{f(ω) > k/2^m}`. -/
noncomputable def dyadicStep (f : Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
    if (k : ℝ) / (2 : ℝ) ^ m < f ω then (1 : ℝ) else 0

omit [MeasurableSpace Ω] in
lemma dyadicStep_bounds {f : Ω → ℝ} {ω : Ω} (hf0 : 0 ≤ f ω) (hf1 : f ω ≤ 1) (m : ℕ) :
    f ω - 1 / (2 : ℝ) ^ m ≤ dyadicStep f m ω ∧ dyadicStep f m ω ≤ f ω := by
  unfold dyadicStep
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let S := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ m < f ω)
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
    (if (k : ℝ) / (2 : ℝ) ^ m < f ω then (1 : ℝ) else 0) =
      (S.card : ℝ) := by
    rw [← Finset.sum_filter]; simp [S]
  rw [hsum, one_div_mul_eq_div]
  by_cases h0 : f ω = 0
  · rw [h0]
    have hS0 : S = ∅ := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
        not_and, not_lt]
      intro _; rw [h0]; exact div_nonneg (Nat.cast_nonneg k) h2m.le
    simp [hS0]
  · have hpos : 0 < f ω := lt_of_le_of_ne hf0 (Ne.symm h0)
    let K := Nat.ceil (f ω * (2 : ℝ) ^ m) - 1
    have hceil_pos : 1 ≤ Nat.ceil (f ω * (2 : ℝ) ^ m) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hpos h2m)).ne'
    have hK_eq : S = Finset.Icc (1 : ℕ) K := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_Icc, K]
      constructor
      · rintro ⟨⟨hk1, _⟩, hlt⟩
        exact ⟨hk1, by have := Nat.lt_ceil.mpr ((div_lt_iff₀ h2m).mp hlt); omega⟩
      · rintro ⟨hk1, hk2⟩
        have hlt' : (k : ℝ) < f ω * (2 : ℝ) ^ m := Nat.lt_ceil.mp (by omega)
        have hle2m : k ≤ 2 ^ m := by
          have : (k : ℝ) < (2 : ℝ) ^ m := lt_of_lt_of_le hlt' (by nlinarith)
          exact_mod_cast this.le
        exact ⟨⟨hk1, hle2m⟩, (div_lt_iff₀ h2m).mpr hlt'⟩
    rw [hK_eq, Nat.card_Icc, Nat.add_sub_cancel]
    have hK_cast : (K : ℝ) = (Nat.ceil (f ω * (2 : ℝ) ^ m) : ℝ) - 1 := by
      simp only [K]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    rw [hK_cast]
    have h1 : f ω * (2 : ℝ) ^ m ≤ (Nat.ceil (f ω * (2 : ℝ) ^ m) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (f ω * (2 : ℝ) ^ m) : ℝ) < f ω * (2 : ℝ) ^ m + 1 := Nat.ceil_lt_add_one (by
      positivity)
    constructor
    · rw [le_div_iff₀ h2m]; field_simp [h2m.ne']; linarith
    · rw [div_le_iff₀ h2m]; linarith

omit [MeasurableSpace Ω] in
lemma dyadicStep_count_eq {f : Ω → ℝ} {ω : Ω} (m : ℕ) :
    ∃ r : ℕ, r ≤ 2 ^ m ∧ dyadicStep f m ω = (r : ℝ) / (2 : ℝ) ^ m := by
  let S := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ m < f ω)
  refine ⟨S.card, ?_, ?_⟩
  · calc S.card ≤ (Finset.Icc (1 : ℕ) (2 ^ m)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ m := by simp
  · unfold dyadicStep
    rw [← Finset.sum_filter]
    simp [S, div_eq_inv_mul]

lemma expect_add_const_le (μ : SubProbMeasure Ω) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ ω, f ω ≤ g ω + ε) (_hf0 : ∀ ω, 0 ≤ f ω) (_hg0 : ∀ ω, 0 ≤ g ω)
    (_hg1 : ∀ ω, g ω ≤ 1) :
    μ.expect f ≤ μ.expect g + ε * μ.prob Set.univ := by
  have hbound : ∀ m : ℕ, expectApprox μ f m ≤
      expectApprox μ g m + (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ := by
    intro m
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let L := Nat.ceil (ε * (2 : ℝ) ^ m)
    have hL_ge : ε * (2 : ℝ) ^ m ≤ (L : ℝ) := Nat.le_ceil _
    have hL_lt : (L : ℝ) < ε * (2 : ℝ) ^ m + 1 := Nat.ceil_lt_add_one (by positivity)
    unfold expectApprox
    have hsplit : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ≤
        (L : ℝ) * μ.prob Set.univ +
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ m < g ω} := by
      have hpart :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) (2 ^ m)) (fun k => k ≤ L)
        (fun k => μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω})).symm
      rw [hpart]
      refine add_le_add ?_ ?_
      · calc ∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L),
          μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
            ≤ ∑ _k ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L), μ.prob Set.univ :=
              Finset.sum_le_sum fun k _ => μ.prob_le_univ (measurable_real_iff.mp hf _)
          _ = (((Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L)).card : ℝ) * μ.prob Set.univ := by simp
          _ ≤ (L : ℝ) * μ.prob Set.univ := by
              refine mul_le_mul_of_nonneg_right ?_ (μ.prob_nonneg Set.univ)
              have hsub : (Finset.Icc (1 : ℕ) (2 ^ m)).filter (· ≤ L) ⊆ Finset.Icc (1 : ℕ) L :=
                fun k hk => by
                have := Finset.mem_filter.mp hk
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp this.1).1, this.2⟩
              exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
      · let T := (Finset.Icc (1 : ℕ) (2 ^ m)).filter (fun k => ¬ k ≤ L)
        have hstep1 : ∑ k ∈ T, μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω} ≤
            ∑ k ∈ T, μ.prob {ω | ((k - L : ℕ) : ℝ) / (2 : ℝ) ^ m < g ω} := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_filter.mp hk
          have hL_lt_k : L < k := by omega
          refine μ.prob_mono (measurable_real_iff.mp hf _) (measurable_real_iff.mp hg _) fun ω
            hω => ?_
          have hω' : (k : ℝ) / (2 : ℝ) ^ m < f ω := hω
          have hcast : ((k - L : ℕ) : ℝ) = (k : ℝ) - (L : ℝ) := Nat.cast_sub hL_lt_k.le
          change ((k - L : ℕ) : ℝ) / (2 : ℝ) ^ m < g ω
          rw [hcast, sub_div]
          have hεL : ε ≤ (L : ℝ) / (2 : ℝ) ^ m := (le_div_iff₀ h2m).mpr hL_ge
          linarith [hfg ω]
        have hstep2 : ∑ k ∈ T, μ.prob {ω | ((k - L : ℕ) : ℝ) / (2 : ℝ) ^ m < g ω} =
            ∑ j ∈ T.image (fun k => k - L), μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ m < g ω} := by
          rw [Finset.sum_image]
          intro a ha b hb h
          dsimp only at h
          have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          omega
        have hsub_img : T.image (fun k => k - L) ⊆ Finset.Icc (1 : ℕ) (2 ^ m) := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have hk1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hk2 := (Finset.mem_filter.mp hk).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact le_trans hstep1 (hstep2.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => μ.prob_nonneg _))
    calc (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
      μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
        ≤ (1 / (2 : ℝ) ^ m) * ((L : ℝ) * μ.prob Set.univ +
            ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (j : ℝ) / (2 : ℝ) ^ m < g ω}) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = ((L : ℝ) / (2 : ℝ) ^ m) * μ.prob Set.univ + expectApprox μ g m := by
          unfold expectApprox; ring
      _ ≤ (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ + expectApprox μ g m := by
          have hL_div : (L : ℝ) / (2 : ℝ) ^ m ≤ ε + 1 / (2 : ℝ) ^ m := by
            rw [div_le_iff₀ h2m]; field_simp [h2m.ne']; linarith
          have hmul := mul_le_mul_of_nonneg_right hL_div (μ.prob_nonneg Set.univ)
          linarith
      _ = expectApprox μ g m + (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ := by ring
  have ht1 := μ.expectApprox_tendsto hf
  have ht2 : Tendsto (fun m : ℕ => expectApprox μ g m + (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ)
      atTop (𝓝 (μ.expect g + ε * μ.prob Set.univ)) := by
    have hpow : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
        norm_num : (1 / 2 : ℝ) < 1)
    have h2 :
      Tendsto (fun m : ℕ =>
      (ε + 1 / (2 : ℝ) ^ m) * μ.prob Set.univ) atTop (𝓝 (ε * μ.prob Set.univ)) := by
      simpa using ((tendsto_const_nhds (x := ε)).add hpow).mul_const (μ.prob Set.univ)
    exact (μ.expectApprox_tendsto hg).add h2
  exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hbound)

/-- Exact finite-valued expectation formula: if `h` takes values in `{r / N | r ∈ range (N + 1)}`,
then `expect μ h = ∑ r ∈ range (N + 1), (r / N) * μ {h = r / N}`. -/
lemma expect_fin_dyadic (μ : SubProbMeasure Ω) {h : Ω → ℝ} (hh : Measurable h) (m : ℕ)
    (hval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ h ω = (r : ℝ) / (2 : ℝ) ^ m) :
    μ.expect h = ∑ r ∈ Finset.range (2 ^ m + 1),
      ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let S := ∑ r ∈ Finset.range (2 ^ m + 1),
    ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m}
  let B := ∑ r ∈ Finset.range (2 ^ m + 1),
    (if 1 ≤ r then (1 : ℝ) else 0) * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m}
  have hcalc : ∀ d : ℕ, expectApprox μ h (m + d) = S - (1 / (2 : ℝ) ^ (m + d)) * B := by
    intro d
    unfold expectApprox
    have hlevel : ∀ r : ℕ, MeasurableSet {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := fun r =>
      hh (measurableSet_singleton_real _)
    have hdisj : ((Finset.range (2 ^ m + 1) : Set ℕ)).PairwiseDisjoint
        (fun r => {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m}) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro ω h1 h2
      have hcast : ((r₁ : ℝ) / (2 : ℝ) ^ m) = ((r₂ : ℝ) / (2 : ℝ) ^ m) := h1.symm.trans h2
      have hreq : (r₁ : ℝ) = (r₂ : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) hcast
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hne (Nat.cast_injective hreq)
    have hprob_k : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ (m + d)),
        μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ (m + d) < h ω} =
          ∑ r ∈ Finset.range (2 ^ m + 1),
            if k < r * 2 ^ d then μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} else 0 := by
      intro k _
      let R := (Finset.range (2 ^ m + 1)).filter (fun r => k < r * 2 ^ d)
      have hset : {ω | (k : ℝ) / (2 : ℝ) ^ (m + d) < h ω} =
          ⋃ r ∈ R, {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, R, Finset.mem_filter, Finset.mem_range]
        obtain ⟨r, hr_le, hr_eq⟩ := hval ω
        constructor
        · intro hlt
          refine ⟨r, ⟨by omega, ?_⟩, hr_eq⟩
          rw [hr_eq, pow_add, div_lt_div_iff₀ (by positivity) h2m] at hlt
          have hlt' : (k : ℝ) < (r : ℝ) * (2 : ℝ) ^ d := by
            have hmul : (k : ℝ) * (2 : ℝ) ^ m < ((r : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ m := by linarith
            exact lt_of_mul_lt_mul_right hmul h2m.le
          exact_mod_cast hlt'
        · rintro ⟨r', ⟨_, hkr'⟩, hreq⟩
          rw [hreq, pow_add, div_lt_div_iff₀ (by positivity) h2m]
          have hkr'' : (k : ℝ) < (r' : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hkr'
          have hmul : (k : ℝ) * (2 : ℝ) ^ m < ((r' : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ m :=
            mul_lt_mul_of_pos_right hkr'' h2m
          linarith
      rw [hset, μ.prob_finset_biUnion R (fun r _ => hlevel r)
        (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))), Finset.sum_filter]
    rw [Finset.sum_congr rfl hprob_k, Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range (2 ^ m + 1),
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (m + d)),
          (if k < r * 2 ^ d then μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} else 0) =
        ((r : ℝ) * (2 : ℝ) ^ d - if 1 ≤ r then (1 : ℝ) else 0) *
          μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} := by
      intro r hr
      have hr_le : r ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hr2d_le : r * 2 ^ d ≤ 2 ^ (m + d) := by
          rw [pow_add]; exact Nat.mul_le_mul_right _ hr_le
        have hfilt : (Finset.Icc (1 : ℕ) (2 ^ (m + d))).filter (fun k => k < r * 2 ^ d) =
            Finset.Icc (1 : ℕ) (r * 2 ^ d - 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
          have : 1 ≤ r * 2 ^ d := Nat.mul_pos hr1 h2d
          omega
        rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel, ite_eq_left hr1]
        have : 1 ≤ r * 2 ^ d := Nat.mul_pos hr1 h2d
        rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [Finset.sum_congr rfl hinner]
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
    have hA : (1 / (2 : ℝ) ^ (m + d)) * ∑ r ∈ Finset.range (2 ^ m + 1),
        (r : ℝ) * (2 : ℝ) ^ d * μ.prob {ω | h ω = (r : ℝ) / (2 : ℝ) ^ m} = S := by
      simp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]; field_simp [h2m.ne', h2d.ne']
    rw [hA]
  have ht1 : Tendsto (fun d => expectApprox μ h (m + d)) atTop (𝓝 (μ.expect h)) := by
    have hshift : Tendsto (fun d : ℕ => m + d) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat m
    exact (μ.expectApprox_tendsto hh).comp hshift
  have ht2 : Tendsto (fun d => S - (1 / (2 : ℝ) ^ (m + d)) * B) atTop (𝓝 S) := by
    have hpow : Tendsto (fun d : ℕ => (1 / (2 : ℝ) ^ (m + d))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 / (2 : ℝ) ^ k)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
          norm_num : (1 / 2 : ℝ) < 1)
      have hshift : Tendsto (fun d : ℕ => m + d) atTop atTop := by
        simpa [Nat.add_comm] using tendsto_add_atTop_nat m
      exact h0.comp hshift
    simpa using (tendsto_const_nhds (x := S)).sub (hpow.mul_const B)
  exact tendsto_nhds_unique ht1 (ht2.congr fun d => (hcalc d).symm)

lemma dyadicStep_measurable {f : Ω → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (dyadicStep f m) := by
  unfold dyadicStep
  refine measurable_const_mul_real _ (measurable_finset_sum_real (Finset.Icc (1 :
    ℕ) (2 ^ m)) fun k _ => ?_)
  exact measurable_ite_real (measurable_real_iff.mp hf _) measurable_const measurable_const

/-- Finite additivity of `expect` on `[0, 1]`-valued measurable functions with `f + g ≤ 1`. -/
lemma expect_add_fun (μ : SubProbMeasure Ω) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) (hfg1 : ∀ ω, f ω + g ω ≤ 1) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by linarith [hg0 ω, hfg1 ω]
  have hg1 : ∀ ω, g ω ≤ 1 := fun ω => by linarith [hf0 ω, hfg1 ω]
  -- For every m, dyadicStep f m + dyadicStep g m takes values in {r / 2^m | r ≤ 2^m},
  -- and its expectation equals expect (dyadicStep f m) + expect (dyadicStep g m)!
  have hstep_add : ∀ m : ℕ,
      μ.expect (fun ω => dyadicStep f m ω + dyadicStep g m ω) =
        μ.expect (dyadicStep f m) + μ.expect (dyadicStep g m) := by
    intro m
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let F := dyadicStep f m
    let G := dyadicStep g m
    have hFm : Measurable F := dyadicStep_measurable hf m
    have hGm : Measurable G := dyadicStep_measurable hg m
    have hFval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ F ω = (r : ℝ) / (2 : ℝ) ^ m :=
      fun ω => dyadicStep_count_eq m
    have hGval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ G ω = (r : ℝ) / (2 : ℝ) ^ m :=
      fun ω => dyadicStep_count_eq m
    have hFGval : ∀ ω, ∃ r : ℕ, r ≤ 2 ^ m ∧ F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m := fun ω => by
      obtain ⟨r₁, _, hr₁⟩ := hFval ω
      obtain ⟨r₂, _, hr₂⟩ := hGval ω
      have hsum_le : F ω + G ω ≤ 1 :=
        le_trans (add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2
          (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2) (hfg1 ω)
      have hle2m : r₁ + r₂ ≤ 2 ^ m := by
        rw [hr₁, hr₂, ← add_div, div_le_one h2m] at hsum_le
        have hcast : ((r₁ + r₂ : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hcast
      exact ⟨r₁ + r₂, hle2m, by rw [hr₁, hr₂, ← add_div]; push_cast; rfl⟩
    rw [μ.expect_fin_dyadic (measurable_add_real hFm hGm) m hFGval,
      μ.expect_fin_dyadic hFm m hFval, μ.expect_fin_dyadic hGm m hGval]
    let A : ℕ → ℕ → Set Ω := fun r₁ r₂ =>
      {ω | F ω = (r₁ : ℝ) / (2 : ℝ) ^ m} ∩ {ω | G ω = (r₂ : ℝ) / (2 : ℝ) ^ m}
    have hA_meas : ∀ r₁ r₂, MeasurableSet (A r₁ r₂) := fun r₁ r₂ =>
      (hFm (measurableSet_singleton_real _)).inter (hGm (measurableSet_singleton_real _))
    -- Express each single-variable level set as a disjoint union of A r₁ r₂!
    have hF_split : ∀ r₁ ∈ Finset.range (2 ^ m + 1),
        μ.prob {ω | F ω = (r₁ : ℝ) / (2 : ℝ) ^ m} =
          ∑ r₂ ∈ Finset.range (2 ^ m + 1), μ.prob (A r₁ r₂) := by
      intro r₁ _
      have hunion : {ω | F ω = (r₁ : ℝ) / (2 : ℝ) ^ m} =
          ⋃ r₂ ∈ Finset.range (2 ^ m + 1), A r₁ r₂ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, Set.mem_inter_iff, Finset.mem_range]
        constructor
        · intro h1; obtain ⟨r₂, hr₂, h2⟩ := hGval ω; exact ⟨r₂, by omega, h1, h2⟩
        · rintro ⟨_, _, h1, _⟩; exact h1
      rw [hunion]
      refine μ.prob_finset_biUnion _ (fun r₂ _ => hA_meas r₁ r₂) ?_
      intro a _ b _ hab
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro ω ⟨_, ha⟩ ⟨_, hb⟩
      have heq : ((a : ℝ) / (2 : ℝ) ^ m) = ((b : ℝ) / (2 : ℝ) ^ m) := ha.symm.trans hb
      have hcast : (a : ℝ) = (b : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) heq
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hab (Nat.cast_injective hcast)
    have hG_split : ∀ r₂ ∈ Finset.range (2 ^ m + 1),
        μ.prob {ω | G ω = (r₂ : ℝ) / (2 : ℝ) ^ m} =
          ∑ r₁ ∈ Finset.range (2 ^ m + 1), μ.prob (A r₁ r₂) := by
      intro r₂ _
      have hunion : {ω | G ω = (r₂ : ℝ) / (2 : ℝ) ^ m} =
          ⋃ r₁ ∈ Finset.range (2 ^ m + 1), A r₁ r₂ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, Set.mem_inter_iff, Finset.mem_range]
        constructor
        · intro h2; obtain ⟨r₁, hr₁, h1⟩ := hFval ω; exact ⟨r₁, by omega, h1, h2⟩
        · rintro ⟨_, _, _, h2⟩; exact h2
      rw [hunion]
      refine μ.prob_finset_biUnion _ (fun r₁ _ => hA_meas r₁ r₂) ?_
      intro a _ b _ hab
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro ω ⟨ha, _⟩ ⟨hb, _⟩
      have heq : ((a : ℝ) / (2 : ℝ) ^ m) = ((b : ℝ) / (2 : ℝ) ^ m) := ha.symm.trans hb
      have hcast : (a : ℝ) = (b : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) heq
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hab (Nat.cast_injective hcast)
    have hFG_split : ∀ r ∈ Finset.range (2 ^ m + 1),
        μ.prob {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m} =
          ∑ p ∈ (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p =>
            p.1 + p.2 = r),
            μ.prob (A p.1 p.2) := by
      intro r _
      let P := (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p =>
        p.1 + p.2 = r)
      have hunion : {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m} = ⋃ p ∈ P, A p.1 p.2 := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, A, Set.mem_inter_iff]
        constructor
        · intro hsum
          obtain ⟨r₁, hr₁, h1⟩ := hFval ω
          obtain ⟨r₂, hr₂, h2⟩ := hGval ω
          refine ⟨(r₁, r₂), ⟨⟨by omega, by omega⟩, ?_⟩, h1, h2⟩
          rw [h1, h2, ← add_div] at hsum
          have hcast : (r₁ : ℝ) + (r₂ : ℝ) = (r : ℝ) := by
            have := congrArg (· * (2 : ℝ) ^ m) hsum
            simpa [div_mul_cancel₀ _ h2m.ne'] using this
          exact_mod_cast hcast
        · rintro ⟨⟨r₁, r₂⟩, ⟨_, hadd⟩, h1, h2⟩
          rw [h1, h2, ← add_div, ← hadd]; push_cast; rfl
      rw [hunion]
      refine μ.prob_finset_biUnion P (fun p _ => hA_meas p.1 p.2) ?_
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro ω ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
      have heq1 : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) (h1a.symm.trans h2a)
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      have heq2 : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by
        have := congrArg (· * (2 : ℝ) ^ m) (h1b.symm.trans h2b)
        simpa [div_mul_cancel₀ _ h2m.ne'] using this
      exact hne (Prod.ext (Nat.cast_injective heq1) (Nat.cast_injective heq2))
    have hA_zero : ∀ r₁ ∈ Finset.range (2 ^ m + 1), ∀ r₂ ∈ Finset.range (2 ^ m + 1),
        2 ^ m < r₁ + r₂ → μ.prob (A r₁ r₂) = 0 := by
      intro r₁ _ r₂ _ hgt
      have hemp : A r₁ r₂ = ∅ := by
        ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, h2⟩
        have hsum_le : F ω + G ω ≤ 1 :=
          le_trans (add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2
            (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2) (hfg1 ω)
        rw [h1, h2, ← add_div, div_le_one h2m] at hsum_le
        have : r₁ + r₂ ≤ 2 ^ m := by exact_mod_cast (by
          push_cast; linarith : ((r₁ + r₂ : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ))
        omega
      rw [hemp, μ.prob_empty]
    -- Now both sides equal ∑_{r₁} ∑_{r₂} ((r₁ + r₂) / 2^m) * μ.prob (A r₁ r₂)!
    have hLHS : ∑ r ∈ Finset.range (2 ^ m + 1),
        ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m} =
        ∑ p ∈ Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1),
          (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
      calc ∑ r ∈ Finset.range (2 ^ m + 1),
            ((r : ℝ) / (2 : ℝ) ^ m) * μ.prob {ω | F ω + G ω = (r : ℝ) / (2 : ℝ) ^ m}
          = ∑ r ∈ Finset.range (2 ^ m + 1),
              ∑ p ∈ (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p =>
                p.1 + p.2 = r),
                (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hFG_split r hr, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpr : p.1 + p.2 = r := (Finset.mem_filter.mp hp).2
            rw [← hpr]; push_cast; rfl
        _ = ∑ p ∈ (Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1)).filter (fun p =>
          p.1 + p.2 ≤ 2 ^ m),
              (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
                Finset.mem_product]
              constructor
              · rintro ⟨r, hr, hp, hpr⟩; exact ⟨hp, by omega⟩
              · rintro ⟨hp, hle⟩; exact ⟨p.1 + p.2, by omega, hp, rfl⟩
            · intro r₁ _ r₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp1 hp2
              exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
        _ = ∑ p ∈ Finset.range (2 ^ m + 1) ×ˢ Finset.range (2 ^ m + 1),
              (((p.1 : ℝ) + (p.2 : ℝ)) / (2 : ℝ) ^ m) * μ.prob (A p.1 p.2) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
            have hgt : 2 ^ m < p.1 + p.2 := by
              have := Finset.mem_filter.not.mp hpnot
              push Not at this; exact this hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
            rw [hA_zero p.1 hp1 p.2 hp2 hgt, mul_zero]
    rw [hLHS, Finset.sum_product]
    simp_rw [add_div, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
      rw [hF_split r₁ hr₁, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
      rw [hG_split r₂ hr₂, Finset.mul_sum]
  -- Sandwich f + g between dyadicStep f m + dyadicStep g m and dyadicStep f m + dyadicStep g m +
  -- 2/2^m!
  have hclose : ∀ m : ℕ,
      |μ.expect (fun ω => f ω + g ω) - (μ.expect f + μ.expect g)| ≤
        (4 / (2 : ℝ) ^ m) * μ.prob Set.univ := by
    intro m
    have hFm := dyadicStep_measurable hf m
    have hGm := dyadicStep_measurable hg m
    have hF0 : ∀ ω, 0 ≤ dyadicStep f m ω := fun ω => by
      obtain ⟨r, _, hr⟩ := dyadicStep_count_eq (f := f) (ω := ω) m; rw [hr]; positivity
    have hG0 : ∀ ω, 0 ≤ dyadicStep g m ω := fun ω => by
      obtain ⟨r, _, hr⟩ := dyadicStep_count_eq (f := g) (ω := ω) m; rw [hr]; positivity
    have hF1 : ∀ ω, dyadicStep f m ω ≤ 1 :=
      fun ω => le_trans (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2 (hf1 ω)
    have hG1 : ∀ ω, dyadicStep g m ω ≤ 1 :=
      fun ω => le_trans (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2 (hg1 ω)
    have hFG1 : ∀ ω, dyadicStep f m ω + dyadicStep g m ω ≤ 1 := fun ω =>
      le_trans
        (add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2
        (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2) (hfg1 ω)
    have h1 : μ.expect (dyadicStep f m) ≤ μ.expect f :=
      μ.expect_mono hFm hf fun ω => (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2
    have h2 : μ.expect f ≤ μ.expect (dyadicStep f m) + (1 / (2 : ℝ) ^ m) * μ.prob Set.univ :=
      μ.expect_add_const_le hf hFm (by
        positivity) (fun ω => by linarith [(dyadicStep_bounds (hf0 ω) (hf1 ω) m).1])
        hf0 hF0 hF1
    have h3 : μ.expect (dyadicStep g m) ≤ μ.expect g :=
      μ.expect_mono hGm hg fun ω => (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2
    have h4 : μ.expect g ≤ μ.expect (dyadicStep g m) + (1 / (2 : ℝ) ^ m) * μ.prob Set.univ :=
      μ.expect_add_const_le hg hGm (by
        positivity) (fun ω => by linarith [(dyadicStep_bounds (hg0 ω) (hg1 ω) m).1])
        hg0 hG0 hG1
    have h5 : μ.expect (fun ω => dyadicStep f m ω + dyadicStep g m ω) ≤
      μ.expect (fun ω => f ω + g ω) :=
      μ.expect_mono (measurable_add_real hFm hGm) (measurable_add_real hf hg) fun ω =>
        add_le_add (dyadicStep_bounds (hf0 ω) (hf1 ω) m).2 (dyadicStep_bounds (hg0 ω) (hg1 ω) m).2
    have h6 : μ.expect (fun ω => f ω + g ω) ≤
        μ.expect (fun ω => dyadicStep f m ω + dyadicStep g m ω) +
          (2 / (2 : ℝ) ^ m) * μ.prob Set.univ :=
      μ.expect_add_const_le (measurable_add_real hf hg) (measurable_add_real hFm hGm) (by
        positivity)
        (fun ω => by
          have hb1 := (dyadicStep_bounds (hf0 ω) (hf1 ω) m).1
          have hb2 := (dyadicStep_bounds (hg0 ω) (hg1 ω) m).1
          have h2eq : (2 : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by ring
          linarith)
        (fun ω => add_nonneg (hf0 ω) (hg0 ω)) (fun ω => add_nonneg (hF0 ω) (hG0 ω)) hFG1
    rw [hstep_add m] at h5 h6
    rw [abs_le]
    have hpu : 0 ≤ μ.prob Set.univ := μ.prob_nonneg Set.univ
    have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
    have h4' : (4 / (2 : ℝ) ^ m) * μ.prob Set.univ = 4 * ((1 / (2 : ℝ) ^ m) * μ.prob Set.univ) :=
      by ring
    have h2' : (2 / (2 : ℝ) ^ m) * μ.prob Set.univ = 2 * ((1 / (2 : ℝ) ^ m) * μ.prob Set.univ) :=
      by ring
    have hnn : 0 ≤ (1 / (2 : ℝ) ^ m) * μ.prob Set.univ := mul_nonneg hinv_pos.le hpu
    constructor <;> linarith only [h1, h2, h3, h4, h4', h5, h6, h2', hnn]
  have hzero : |μ.expect (fun ω => f ω + g ω) - (μ.expect f + μ.expect g)| ≤ 0 := by
    have ht : Tendsto (fun m : ℕ => (4 / (2 : ℝ) ^ m) * μ.prob Set.univ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
          norm_num : (1 / 2 : ℝ) < 1)
      simpa [div_eq_mul_inv] using (h0.const_mul 4).mul_const (μ.prob Set.univ)
    exact ge_of_tendsto ht (Eventually.of_forall hclose)
  have heq0 : |μ.expect (fun ω => f ω + g ω) - (μ.expect f + μ.expect g)| = 0 :=
    le_antisymm hzero (abs_nonneg _)
  linarith [abs_eq_zero.mp heq0]

lemma expect_finset_sum_fun (μ : SubProbMeasure Ω) {ι : Type*} (I : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ I, Measurable (f i))
    (hf0 : ∀ i ∈ I, ∀ ω, 0 ≤ f i ω) (hsum1 : ∀ ω, ∑ i ∈ I, f i ω ≤ 1) :
    μ.expect (fun ω => ∑ i ∈ I, f i ω) = ∑ i ∈ I, μ.expect (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using μ.expect_const (c := 0) le_rfl zero_le_one
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Measurable (fun ω => ∑ i ∈ s, f i ω) :=
      measurable_finset_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa0 : ∀ ω, 0 ≤ f a ω := hf0 a (Finset.mem_insert_self a s)
    have hfs0 : ∀ ω, 0 ≤ ∑ i ∈ s, f i ω := fun ω =>
      Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi) ω
    have hsum1' : ∀ ω, f a ω + ∑ i ∈ s, f i ω ≤ 1 := fun ω => by
      simpa [Finset.sum_insert ha] using hsum1 ω
    rw [μ.expect_add_fun hfa hfs hfa0 hfs0 hsum1',
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun ω => by linarith [hfa0 ω, hsum1' ω])]

lemma expect_const_mul_fun (μ : SubProbMeasure Ω) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  -- First prove for dyadic rationals k / 2^n by induction/sum, then sandwich c between k/2^n and
  -- (k+1)/2^n!
  have hdiv_pow2 : ∀ (n : ℕ) (g : Ω → ℝ), Measurable g → (∀ ω, 0 ≤ g ω) → (∀ ω, g ω ≤ 1) →
      μ.expect (fun ω => (1 / (2 : ℝ) ^ n) * g ω) = (1 / (2 : ℝ) ^ n) * μ.expect g := by
    intro n
    induction n with
    | zero => intro g _ _ _; simp
    | succ n ih =>
      intro g hg hg0 hg1
      have hhalf : μ.expect (fun ω => (1 / 2 : ℝ) * g ω) = (1 / 2 : ℝ) * μ.expect g := by
        have hadd := μ.expect_add_fun (measurable_const_mul_real (1 / 2) hg)
          (measurable_const_mul_real (1 / 2) hg)
          (fun ω => by linarith [hg0 ω]) (fun ω => by linarith [hg0 ω])
          (fun ω => by linarith [hg1 ω])
        have heq : (fun ω => (1 / 2 : ℝ) * g ω + (1 / 2 : ℝ) * g ω) = g := by ext ω; ring
        rw [heq] at hadd
        linarith
      have heq2 : (fun ω => (1 / (2 : ℝ) ^ (n + 1)) * g ω) =
          fun ω => (1 / (2 : ℝ) ^ n) * ((1 / 2 : ℝ) * g ω) := by
        ext ω; rw [pow_succ]; ring
      rw [heq2, ih _ (measurable_const_mul_real (1 / 2) hg) (fun ω => by linarith [hg0 ω])
        (fun ω => by linarith [hg1 ω]), hhalf, pow_succ]
      ring
  have hdyad : ∀ (n k : ℕ), k ≤ 2 ^ n →
      μ.expect (fun ω => ((k : ℝ) / (2 : ℝ) ^ n) * f ω) = ((k : ℝ) / (2 : ℝ) ^ n) * μ.expect f := by
    intro n k hk
    have hsum_eq : (fun ω => ((k : ℝ) / (2 : ℝ) ^ n) * f ω) =
        fun ω => ∑ _i ∈ Finset.range k, (1 / (2 : ℝ) ^ n) * f ω := by
      ext ω; simp [div_eq_mul_inv]; ring
    rw [hsum_eq, μ.expect_finset_sum_fun (Finset.range k)
      (fun _ _ => measurable_const_mul_real _ hf)
      (fun _ _ ω => mul_nonneg (by positivity) (hf0 ω))
      (fun ω => by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hk_le : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hk)
        calc (k : ℝ) * (1 / (2 : ℝ) ^ n * f ω) = ((k : ℝ) / (2 : ℝ) ^ n) * f ω := by ring
          _ ≤ 1 * 1 := mul_le_mul hk_le (hf1 ω) (hf0 ω) zero_le_one
          _ = 1 := one_mul 1)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdiv_pow2 n f hf hf0 hf1]
    ring
  -- Sandwich c between ⌊c * 2^n⌋ / 2^n and (⌊c * 2^n⌋ + 1) / 2^n!
  have hclose : ∀ n : ℕ,
    |μ.expect (fun ω => c * f ω) - c * μ.expect f| ≤ (1 / (2 : ℝ) ^ n) * μ.prob Set.univ := by
    intro n
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let k := Nat.floor (c * (2 : ℝ) ^ n)
    have hk_le : k ≤ 2 ^ n := by
      have h1 : (k : ℝ) ≤ c * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      have h2 : c * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hc1 h2n.le
      have h3 : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hk_low : (k : ℝ) / (2 : ℝ) ^ n ≤ c := (div_le_iff₀ h2n).mpr (Nat.floor_le (by positivity))
    have hk_high : c ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ h2n]; exact le_of_lt (Nat.lt_floor_add_one _)
    have hlow_exp : ((k : ℝ) / (2 : ℝ) ^ n) * μ.expect f ≤ μ.expect (fun ω => c * f ω) := by
      rw [← hdyad n k hk_le]
      exact μ.expect_mono (measurable_const_mul_real _ hf) (measurable_const_mul_real _ hf)
        (fun ω => mul_le_mul_of_nonneg_right hk_low (hf0 ω))
    have hhigh_exp : μ.expect (fun ω => c * f ω) ≤
        ((k : ℝ) / (2 : ℝ) ^ n) * μ.expect f + (1 / (2 : ℝ) ^ n) * μ.prob Set.univ := by
      rw [← hdyad n k hk_le]
      refine μ.expect_add_const_le (measurable_const_mul_real _ hf) (measurable_const_mul_real _ hf)
        (by positivity) (fun ω => ?_) (fun ω => mul_nonneg hc0 (hf0 ω))
        (fun ω => mul_nonneg (by positivity) (hf0 ω))
        (fun ω => by
          have hk1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := le_trans hk_low hc1
          exact le_trans (mul_le_mul hk1 (hf1 ω) (hf0 ω) zero_le_one) (by norm_num))
      have hc_gap : c - (k : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
        rw [add_div] at hk_high; linarith
      have hmul : (c - (k : ℝ) / (2 : ℝ) ^ n) * f ω ≤ (1 / (2 : ℝ) ^ n) * 1 :=
        mul_le_mul hc_gap (hf1 ω) (hf0 ω) (by positivity)
      linarith
    have hExp_bounds : 0 ≤ μ.expect f ∧ μ.expect f ≤ μ.prob Set.univ :=
      ⟨μ.expect_nonneg hf, μ.expect_le_univ hf⟩
    rw [abs_le]
    have hc_gap : c - (k : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
      rw [add_div] at hk_high; linarith
    have hdiff_le : (c - (k : ℝ) / (2 : ℝ) ^ n) * μ.expect f ≤
      (1 / (2 : ℝ) ^ n) * μ.prob Set.univ :=
      mul_le_mul hc_gap hExp_bounds.2 hExp_bounds.1 (by positivity)
    have hdiff_nn : 0 ≤ (c - (k : ℝ) / (2 : ℝ) ^ n) * μ.expect f :=
      mul_nonneg (by linarith) hExp_bounds.1
    constructor <;> linarith only [hlow_exp, hhigh_exp, hdiff_le, hdiff_nn]
  have hzero : |μ.expect (fun ω => c * f ω) - c * μ.expect f| ≤ 0 := by
    have ht : Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n) * μ.prob Set.univ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by
          norm_num : (1 / 2 : ℝ) < 1)
      simpa using h0.mul_const (μ.prob Set.univ)
    exact ge_of_tendsto ht (Eventually.of_forall hclose)
  linarith [abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))]

lemma expect_probEq {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν) {f : Ω → ℝ} (hf : Measurable f) :
    μ.expect f = ν.expect f := by
  unfold expect expectApprox
  congr 1; ext m; congr 1
  refine Finset.sum_congr rfl fun k _ => h _ (measurable_real_iff.mp hf _)

/-- Sum of two sub-probability measures whose total masses sum to at most `1`. -/
def add (μ ν : SubProbMeasure Ω) (hsum : μ.prob Set.univ + ν.prob Set.univ ≤ 1) :
    SubProbMeasure Ω where
  prob s := μ.prob s + ν.prob s
  prob_nonneg s := add_nonneg (μ.prob_nonneg s) (ν.prob_nonneg s)
  prob_univ_le_one := hsum
  prob_empty := by simp [μ.prob_empty, ν.prob_empty]
  prob_mono s t hs ht hst := add_le_add (μ.prob_mono hs ht hst) (ν.prob_mono hs ht hst)
  prob_iUnion f hf hdisj := (μ.prob_iUnion f hf hdisj).add (ν.prob_iUnion f hf hdisj)

lemma expect_add_measure (μ ν : SubProbMeasure Ω) (hsum : μ.prob Set.univ + ν.prob Set.univ ≤ 1)
    {f : Ω → ℝ} (hf : Measurable f) :
    (μ.add ν hsum).expect f = μ.expect f + ν.expect f := by
  have ht1 := (μ.add ν hsum).expectApprox_tendsto hf
  have ht2 := (μ.expectApprox_tendsto hf).add (ν.expectApprox_tendsto hf)
  have heq : ∀ m, expectApprox (μ.add ν hsum) f m = expectApprox μ f m + expectApprox ν f m := by
    intro m
    simp only [expectApprox, add, Finset.sum_add_distrib, mul_add]
  exact tendsto_nhds_unique ht1 (ht2.congr fun m => (heq m).symm)

/-- Common-minorant expectation bound for a single draw: if `μ = τ + σ₁` and `ν = τ + σ₂`
with `σ₁(univ) ≤ m` and `σ₂(univ) ≤ m`, then `|E_μ[f] - E_ν[f]| ≤ m`. -/
lemma expect_minorant_bound {μ ν τ σ₁ σ₂ : SubProbMeasure Ω} {m : ℝ}
    (hs1 : τ.prob Set.univ + σ₁.prob Set.univ ≤ 1)
    (hs2 : τ.prob Set.univ + σ₂.prob Set.univ ≤ 1)
    (hμ : SubProbEq μ (τ.add σ₁ hs1)) (hν : SubProbEq ν (τ.add σ₂ hs2))
    (hm1 : σ₁.prob Set.univ ≤ m) (hm2 : σ₂.prob Set.univ ≤ m)
    {f : Ω → ℝ} (hf : Measurable f) :
    |μ.expect f - ν.expect f| ≤ m := by
  rw [expect_probEq hμ hf, expect_probEq hν hf, expect_add_measure τ σ₁ hs1 hf,
    expect_add_measure τ σ₂ hs2 hf]
  have h1 : 0 ≤ σ₁.expect f ∧ σ₁.expect f ≤ m :=
    ⟨σ₁.expect_nonneg hf, le_trans (σ₁.expect_le_univ hf) hm1⟩
  have h2 : 0 ≤ σ₂.expect f ∧ σ₂.expect f ≤ m :=
    ⟨σ₂.expect_nonneg hf, le_trans (σ₂.expect_le_univ hf) hm2⟩
  rw [abs_le]
  constructor <;> linarith

/-- Sub-probability measure weighted by a measurable `[0, 1]`-valued density `w`. -/
noncomputable def withDensity (μ : SubProbMeasure Ω) (w : Ω → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) : SubProbMeasure Ω where
  prob s := by
    classical
    exact μ.expect (fun x => if x ∈ s then w x else 0)
  prob_nonneg s := by
    classical
    by_cases hs : MeasurableSet s
    · exact μ.expect_nonneg (measurable_ite_real hs hw measurable_const)
    · unfold expect
      by_cases hbdd : BddAbove (Set.range (expectApprox μ (fun x => if x ∈ s then w x else 0)))
      · exact le_trans (μ.expectApprox_nonneg _ 0) (le_ciSup hbdd 0)
      · simp [Real.iSup_of_not_bddAbove hbdd]
  prob_univ_le_one := by
    rw [μ.expect_congr (g := w) fun x => by simp]
    exact le_trans (μ.expect_le_univ hw) μ.prob_univ_le_one
  prob_empty := by
    rw [μ.expect_congr (g := fun _ => 0) fun x => by simp]
    simpa using μ.expect_const (c := 0) le_rfl zero_le_one
  prob_mono s t hs ht hst := by
    classical
    refine μ.expect_mono (measurable_ite_real hs hw measurable_const)
      (measurable_ite_real ht hw measurable_const) fun x => ?_
    by_cases hxs : x ∈ s
    · simp [hxs, hst hxs]
    · by_cases hxt : x ∈ t <;> simp [hxs, hxt, hw0 x]
  prob_iUnion f hf hdisj := by
    classical
    -- Partial sums ∑_{k < N} 1_{f k} * w increase monotonically to 1_{⋃ k, f k} * w!
    let g : ℕ → Ω → ℝ := fun N x => ∑ k ∈ Finset.range N, if x ∈ f k then w x else 0
    have hg_meas : ∀ N, Measurable (g N) := fun N =>
      measurable_finset_sum_real _ fun k _ => measurable_ite_real (hf k) hw measurable_const
    have hg_mono : ∀ x, Monotone (fun N => g N x) := fun x =>
      monotone_nat_of_le_succ fun N => by
        simp only [g, Finset.sum_range_succ]
        have hnn : 0 ≤ if x ∈ f N then w x else 0 := by split_ifs <;> [exact hw0 x; exact le_rfl]
        linarith
    have hg_le1 : ∀ N x, g N x ≤ 1 := fun N x => by
      by_cases hex : ∃ k ∈ Finset.range N, x ∈ f k
      · obtain ⟨k, hk, hxk⟩ := hex
        have hsingle : g N x = w x := by
          simp only [g]
          rw [Finset.sum_eq_single k]
          · simp [hxk]
          · intro j hj hjk
            have hnot : x ∉ f j := Set.disjoint_left.mp (hdisj hjk.symm) hxk
            simp [hnot]
          · intro hk'; exact (hk' hk).elim
        rw [hsingle]; exact hw1 x
      · push Not at hex
        have hzero : g N x = 0 := by
          simp only [g]
          exact Finset.sum_eq_zero fun k hk => by simp [hex k hk]
        rw [hzero]; exact zero_le_one
    have hg_lim : ∀ x, Tendsto (fun N => g N x) atTop
        (𝓝 (if x ∈ ⋃ n, f n then w x else 0)) := fun x => by
      by_cases hx : x ∈ ⋃ n, f n
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        rw [ite_eq_left hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (k + 1)] with N hN
        simp only [g]
        symm
        rw [Finset.sum_eq_single k]
        · simp [hxk]
        · intro j _ hjk
          have hnot : x ∉ f j := Set.disjoint_left.mp (hdisj hjk.symm) hxk
          simp [hnot]
        · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hx]
        refine tendsto_const_nhds.congr fun N => ?_
        symm
        simp only [g]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : x ∉ f k := fun h => hx (Set.mem_iUnion.mpr ⟨k, h⟩)
        simp [hnot]
    have hmct :=
      μ.expect_mct hg_meas (measurable_ite_real (MeasurableSet.iUnion hf) hw measurable_const)
      hg_mono hg_lim
    have hpart : ∀ N, μ.expect (g N) = ∑ k ∈ Finset.range N,
        μ.expect (fun x => if x ∈ f k then w x else 0) := fun N =>
      μ.expect_finset_sum_fun (Finset.range N)
        (fun k _ => measurable_ite_real (hf k) hw measurable_const)
        (fun k _ x => by split_ifs <;> [exact hw0 x; exact le_rfl])
        (hg_le1 N)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k =>
      μ.expect_nonneg (measurable_ite_real (hf k) hw measurable_const))]
    exact hmct.congr hpart

/-- Measurability of slice probabilities `x ↦ ν.prob {y | (x, y) ∈ A}` for every product-measurable
set `A`, proved by Dynkin's `π-λ` theorem (`MeasurableSpace.induction_on_inter`). -/
lemma measurable_prod_slice (ν : SubProbMeasure Ω') {A : Set (Ω × Ω')} (hA : MeasurableSet A) :
    Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ A}) := by
  let C : ∀ s : Set (Ω × Ω'), MeasurableSet s → Prop :=
    fun s _ => Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ s})
  refine MeasurableSpace.induction_on_inter (C := C)
    (s := Set.image2 (· ×ˢ ·) {s : Set Ω | MeasurableSet s} {t : Set Ω' | MeasurableSet t})
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ A hA
  · -- Empty set
    dsimp only [C]
    have h0 : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ (∅ : Set (Ω × Ω'))}) = fun _ => 0 := by
      ext x; simpa using ν.prob_empty
    rw [h0]; exact measurable_const
  · -- Measurable rectangles s ×ˢ t
    rintro _ ⟨s, hs, t, ht, rfl⟩
    dsimp only [C]
    change MeasurableSet s at hs
    classical
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ s ×ˢ t}) =
        fun x => if x ∈ s then ν.prob t else 0 := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, ν.prob_empty]
    rw [heq]
    exact measurable_ite_real hs measurable_const measurable_const
  · -- Complements
    intro s hs ih
    dsimp only [C] at ih ⊢
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ sᶜ}) =
        fun x => ν.prob Set.univ - ν.prob {y : Ω' | (x, y) ∈ s} := by
      ext x
      have hslice_m : MeasurableSet {y : Ω' | (x, y) ∈ s} :=
        (measurable_const.prodMk measurable_id) hs
      have hcompl : {y : Ω' | (x, y) ∈ sᶜ} = ({y : Ω' | (x, y) ∈ s})ᶜ := rfl
      rw [hcompl, ν.prob_compl hslice_m]
    rw [heq]
    exact measurable_sub_real measurable_const ih
  · -- Countable pairwise-disjoint unions
    intro f hdisj hf ih
    dsimp only [C] at ih ⊢
    have hslice_m : ∀ n x, MeasurableSet {y : Ω' | (x, y) ∈ f n} := fun n x =>
      (measurable_const.prodMk measurable_id) (hf n)
    have hpart_mono : ∀ x, Monotone (fun N => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k}) :=
      fun x => monotone_nat_of_le_succ fun N => by
        rw [Finset.sum_range_succ]; linarith [ν.prob_nonneg {y | (x, y) ∈ f N}]
    have hpart_lim : ∀ x, Tendsto (fun N => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k})
        atTop (𝓝 (ν.prob {y | (x, y) ∈ ⋃ n, f n})) := fun x => by
      have hunion : {y : Ω' | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y : Ω' | (x, y) ∈ f n} := by
        ext y; simp
      rw [hunion]
      have hdisj_x : Pairwise (Disjoint on fun n => {y : Ω' | (x, y) ∈ f n}) := by
        intro i j hij
        change Disjoint _ _
        rw [Set.disjoint_left]; intro y h1 h2
        exact Set.disjoint_left.mp (hdisj hij) h1 h2
      exact (ν.prob_iUnion _ (fun n => hslice_m n x) hdisj_x).tendsto_sum_nat
    have hbdd : ∀ x,
      BddAbove (Set.range (fun N => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k})) :=
      fun x => ⟨ν.prob {y | (x, y) ∈ ⋃ n, f n}, by
        rintro _ ⟨N, rfl⟩
        exact ge_of_tendsto (hpart_lim x) (eventually_atTop.mpr ⟨N, fun M hM => hpart_mono x hM⟩)⟩
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ ⋃ n, f n}) =
        fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k} := by
      ext x
      exact tendsto_nhds_unique (hpart_lim x) (tendsto_atTop_ciSup (hpart_mono x) (hbdd x))
    rw [heq]
    exact measurable_iSup_monotone_real
      (fun N => measurable_finset_sum_real _ fun k _ => ih k) hbdd


end SubProbMeasure
end BorelAndProb
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
