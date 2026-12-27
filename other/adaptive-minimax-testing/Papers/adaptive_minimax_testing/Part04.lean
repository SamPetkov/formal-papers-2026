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

public import Papers.adaptive_minimax_testing.Part03

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 4)

Part 4 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section MeasureAndIntegral

lemma dyadicApprox_mono_k {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    (f : Ω → ℝ≥0∞) : Monotone (dyadicApprox μ f) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold dyadicApprox
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2k_ne : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k h2ne
  have h2k_top : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top h2top
  rw [pow_succ, ENNReal.mul_inv (Or.inl h2k_ne) (Or.inl h2k_top), mul_assoc]
  gcongr
  have hstep : ∀ j : ℕ,
      2 * μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω} ≤
        μ {ω | ((2 * j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} +
        μ {ω | ((2 * j + 2 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} := by
    intro j
    have heq2 : ((2 * j + 2 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) =
        ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := by
      rw [show 2 * j + 2 = (j + 1) * 2 by omega, Nat.cast_mul, Nat.cast_ofNat, pow_succ,
        ENNReal.mul_div_mul_right _ _ h2ne h2top]
    have hle1 : ((2 * j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) ≤
        ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := by
      rw [← heq2]
      exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * j + 2)) _
    have hm1 : μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω} ≤
        μ {ω | ((2 * j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} :=
      μ.mono fun ω hω => lt_of_le_of_lt hle1 hω
    have hm2 : μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω} =
        μ {ω | ((2 * j + 2 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} := by
      rw [heq2]
    rw [two_mul, ← hm2]
    exact add_le_add hm1 le_rfl
  have h2le : 2 * ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω} ≤
      ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' j : ℕ, 2 * μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω}
        ≤ ∑' j : ℕ, (μ {ω | ((2 * j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} +
                     μ {ω | ((2 * j + 2 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω}) :=
          tsum_le_tsum hstep
      _ ≤ ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} := by
          rw [ENNReal.tsum_eq_iSup_nat]
          refine iSup_le fun N => ?_
          have hsum_eq : ∑ j ∈ Finset.range N,
              (μ {ω | ((2 * j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} +
               μ {ω | ((2 * j + 2 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω}) =
              ∑ i ∈ Finset.range (2 * N),
                μ {ω | ((i + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} := by
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
                Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
          rw [hsum_eq]
          exact sum_le_tsum _
  calc ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω}
      = 2⁻¹ * (2 * ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne h2top, one_mul]
    _ ≤ 2⁻¹ * ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) < f ω} :=
        mul_le_mul_of_nonneg_left h2le (zero_le)
    _ = 2⁻¹ * ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k * 2) < f ω} := by
        simp_rw [pow_succ]

/-- **Monotone Convergence Theorem** for `lintegral`. -/
theorem lintegral_iSup {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {f : ℕ → Ω → ℝ≥0∞} (hm : ∀ n, Measurable (f n)) (hmono : Monotone f) :
    lintegral μ (fun ω => ⨆ n, f n ω) = ⨆ n, lintegral μ (f n) := by
  unfold lintegral
  rw [iSup_comm]
  refine iSup_congr fun k => ?_
  unfold dyadicApprox
  rw [← ENNReal.mul_iSup]
  congr 1
  rw [ENNReal.tsum_eq_iSup_nat]
  have hinner : ∀ j : ℕ,
      μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < ⨆ n, f n ω} =
        ⨆ n, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f n ω} := by
    intro j
    have heq : {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < ⨆ n, f n ω} =
        ⋃ n, {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f n ω} := by
      ext ω; simp [lt_iSup_iff]
    rw [heq]
    exact μ.iUnion_monotone (fun n => measurable_iff_Ioi_ennreal.mp (hm n) _)
      (fun a b hab ω hω => lt_of_lt_of_le hω (hmono hab ω))
  simp_rw [hinner]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N => ?_
    have hfin : (∑ j ∈ Finset.range N, ⨆ n, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f n ω}) =
        ⨆ n, ∑ j ∈ Finset.range N, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f n ω} := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        simp_rw [Finset.sum_range_succ]
        refine le_antisymm ?_ ?_
        · rw [ENNReal.iSup_add, iSup_le_iff]; intro n₁
          rw [ENNReal.add_iSup, iSup_le_iff]; intro n₂
          refine le_iSup_of_le (max n₁ n₂) (add_le_add ?_ ?_)
          · exact Finset.sum_le_sum fun j _ => μ.mono fun ω hω =>
              lt_of_lt_of_le hω (hmono (le_max_left _ _) ω)
          · exact μ.mono fun ω hω => lt_of_lt_of_le hω (hmono (le_max_right _ _) ω)
        · exact iSup_le fun n => add_le_add
            (le_iSup (fun m =>
              ∑ j ∈ Finset.range N, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f m ω}) n)
            (le_iSup (fun m => μ {ω | ((N + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f m ω}) n)
    rw [hfin]
    exact iSup_mono fun n => sum_le_tsum _
  · refine iSup_le fun n => ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_mono fun N => Finset.sum_le_sum fun j _ =>
      le_iSup (fun m => μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f m ω}) n

lemma lintegral_zero {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω) :
    lintegral μ (fun _ => 0) = 0 := by
  unfold lintegral dyadicApprox
  simp

lemma lintegral_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    (A : Set Ω) [DecidablePred (· ∈ A)] (c : ℝ≥0∞) :
    lintegral μ (fun ω => if ω ∈ A then c else 0) = c * μ A := by
  by_cases hc0 : c = 0
  · subst hc0; simp [lintegral_zero]
  by_cases hctop : c = ⊤
  · subst hctop
    by_cases hA : μ A = 0
    · unfold lintegral dyadicApprox
      have h0 : ∀ k j : ℕ,
        μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < if ω ∈ A then (⊤ : ℝ≥0∞) else 0} = 0 := by
        intro k j
        have hsub :
          {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < if ω ∈ A then (⊤ : ℝ≥0∞) else 0} ⊆ A := by
          intro ω hω; by_contra hna; simp [hna] at hω
        exact le_antisymm ((μ.mono hsub).trans hA.le) (zero_le)
      simp_rw [h0]
      simp [hA]
    · rw [ENNReal.top_mul hA]
      rw [eq_top_iff]
      refine le_trans ?_ (le_iSup (dyadicApprox μ (fun ω => if ω ∈ A then (⊤ : ℝ≥0∞) else 0)) 0)
      unfold dyadicApprox
      simp only [pow_zero, inv_one, one_mul, div_one]
      have hterm : ∀ j : ℕ, {ω | ((j + 1 : ℕ) : ℝ≥0∞) < if ω ∈ A then (⊤ : ℝ≥0∞) else 0} = A := by
        intro j; ext ω
        by_cases h : ω ∈ A
        · simp [h, ENNReal.natCast_lt_top]
        · simp [h]
      simp_rw [hterm]
      rw [ENNReal.tsum_const_eq_top_of_ne_zero hA]
  · -- Finite positive `0 < c < ⊤`
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
    have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hctop
    unfold lintegral dyadicApprox
    have hset : ∀ k j : ℕ,
        {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < if ω ∈ A then c else 0} =
          if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < c then A else ∅ := by
      intro k j; ext ω
      by_cases hω : ω ∈ A <;> by_cases hj : ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k <
        c <;> simp [hω]
    simp_rw [hset]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun k => ?_
      -- Count how many `j : ℕ` satisfy `(j + 1) / 2^k < c`: at most `c * 2^k`
      let S := (Finset.range (Nat.ceil (c.toReal * (2 : ℝ) ^ k))).filter
        (fun j => ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < c)
      have htsum : (∑' j : ℕ, μ (if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < c then A else ∅)) =
          (S.card : ℝ≥0∞) * μ A := by
        rw [tsum_eq_sum (s := S)]
        · rw [Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_filter.mp hj).2]]
          rw [Finset.sum_const, nsmul_eq_mul]
        · intro j hj
          by_cases hlt : ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < c
          · exfalso; apply hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hlt⟩
            have hlt_r : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k < c.toReal := by
              have hne : ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k ≠ ⊤ :=
                ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero k (by norm_num))
              have := (ENNReal.toReal_lt_toReal hne hctop).mpr hlt
              simpa [ENNReal.toReal_div,
                ENNReal.toReal_add (ENNReal.natCast_ne_top j) ENNReal.one_ne_top] using this
            have hlt2 : (j : ℝ) < c.toReal * (2 : ℝ) ^ k := by
              rw [div_lt_iff₀ (by positivity)] at hlt_r; push_cast at hlt_r; linarith
            exact Nat.lt_ceil.mpr hlt2
          · rw [ite_eq_right hlt, μ.empty]
      rw [htsum, ← mul_assoc]
      have hcard_le : ((2 : ℝ≥0∞) ^ k)⁻¹ * (S.card : ℝ≥0∞) ≤ c := by
        by_cases hemp : S = ∅
        · simp [hemp]
        · obtain ⟨j0, hj0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
          let m := S.max' ⟨j0, hj0⟩
          have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨j0, hj0⟩)
          have hsub : S ⊆ Finset.range (m + 1) := fun j hj =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
          have hcard : S.card ≤ m + 1 := (Finset.card_le_card hsub).trans (by simp)
          calc ((2 : ℝ≥0∞) ^ k)⁻¹ * (S.card : ℝ≥0∞)
              ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞) := by gcongr
            _ = ((m + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := by rw [div_eq_mul_inv, mul_comm]
            _ ≤ c := hm_mem.2.le
      exact mul_le_mul_of_nonneg_right hcard_le (zero_le)
    -- Lower bound: for every `ε > 0`, pick `k` with `1 / 2^k < ε / 2` and show `(c - ε) * μ A ≤
    -- dyadicApprox`
    · conv_lhs => rw [← hc_eq]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      by_cases hlt_eps : c.toReal ≤ (ε : ℝ)
      · calc ENNReal.ofReal c.toReal * μ A ≤ (ε : ℝ≥0∞) * 1 := by
              apply mul_le_mul' (by
                simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hlt_eps)
                (μ.le_one A)
          _ = (ε : ℝ≥0∞) := mul_one _
          _ ≤ (⨆ k, _) + ε := le_add_self
      · push Not at hlt_eps
        have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        have htend : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
          simpa [inv_pow, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by
            norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend ((ε : ℝ) / 2) (by linarith)
        have hstep_lt : ((2 : ℝ) ^ k)⁻¹ < (ε : ℝ) / 2 := by
          have := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
        let M := Nat.floor ((c.toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k)
        have hM_ge : (c.toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k - 1 < (M : ℝ) := by
          have := Nat.lt_floor_add_one ((c.toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k); linarith
        have hM_le : ∀ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < c := by
          intro j hj
          have hj1 : j + 1 ≤ M := Finset.mem_range.mp hj
          have h1 : ((j + 1 : ℕ) : ℝ) ≤ (c.toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k :=
            (by exact_mod_cast hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans
              (Nat.floor_le (mul_nonneg (by linarith) (by positivity)))
          have h2 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k < c.toReal := by
            rw [div_lt_iff₀ (by positivity)]
            have : (0 : ℝ) < ((ε : ℝ) / 2) * (2 : ℝ) ^ k := mul_pos (by linarith) (by positivity)
            linarith
          rw [← hc_eq]
          have hdiv_eq : ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k =
            ENNReal.ofReal (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_div_of_pos (by
              positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
            simp
          rw [hdiv_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr h2
        have hsum_ge : (M : ℝ≥0∞) * μ A ≤
            ∑' j : ℕ, μ (if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < c then A else ∅) := by
          calc (M : ℝ≥0∞) * μ A = ∑ _j ∈ Finset.range M, μ A := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = ∑ j ∈ Finset.range M,
              μ (if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < c then A else ∅) :=
                Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (hM_le j hj)]
            _ ≤ _ := sum_le_tsum _
        have hterm_ge : ENNReal.ofReal (c.toReal - (ε : ℝ)) * μ A ≤
            ((2 : ℝ≥0∞) ^ k)⁻¹ * ((M : ℝ≥0∞) * μ A) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (zero_le)
          have hreal : c.toReal - (ε : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ * (M : ℝ) := by
            rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
            have h2 : (1 : ℝ) < ((ε : ℝ) / 2) * (2 : ℝ) ^ k := by
              have := mul_lt_mul_of_pos_right hstep_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
              rwa [inv_mul_cancel₀ (by positivity)] at this
            linarith
          have hcast : ((2 : ℝ≥0∞) ^ k)⁻¹ * (M : ℝ≥0∞) =
            ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ * (M : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
              ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast]; simp
          rw [hcast]
          exact ENNReal.ofReal_le_ofReal hreal
        have hsup_ge : ENNReal.ofReal (c.toReal - (ε : ℝ)) * μ A ≤
            ⨆ k', ((2 : ℝ≥0∞) ^ k')⁻¹ * ∑' j : ℕ,
              μ (if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k' < c then A else ∅) :=
          hterm_ge.trans ((mul_le_mul_of_nonneg_left hsum_ge (zero_le)).trans
            (le_iSup (fun k' =>
              ((2 : ℝ≥0∞) ^ k')⁻¹ * ∑' j : ℕ,
              μ (if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k' < c then A else ∅)) k))
        have hle_c : ENNReal.ofReal c.toReal = ENNReal.ofReal (c.toReal - (ε : ℝ)) + (ε : ℝ≥0∞) :=
          by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by
            linarith) hε_pos.le, sub_add_cancel]
        calc ENNReal.ofReal c.toReal * μ A
            = ENNReal.ofReal (c.toReal - (ε : ℝ)) * μ A + (ε : ℝ≥0∞) * μ A := by rw [hle_c, add_mul]
          _ ≤ (⨆ k', _) + (ε : ℝ≥0∞) * 1 :=
            add_le_add hsup_ge (mul_le_mul_of_nonneg_left (μ.le_one A) (zero_le))
          _ = (⨆ k', _) + (ε : ℝ≥0∞) := by rw [mul_one]

lemma lintegral_const {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω) (c : ℝ≥0∞) :
    lintegral μ (fun _ => c) = c := by
  have h := lintegral_indicator μ Set.univ c
  simpa using h

lemma lintegral_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ProbMeasure Ω) (T : Ω → Ω') (hT : Measurable T) (f : Ω' → ℝ≥0∞) :
    lintegral (μ.map T hT) f = lintegral μ (fun ω => f (T ω)) := by
  rfl

/-- Markov's inequality for `lintegral`. -/
lemma lintegral_markov {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    (f : Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    c * μ {ω | c ≤ f ω} ≤ lintegral μ f := by
  classical
  calc c * μ {ω | c ≤ f ω}
      = lintegral μ (fun ω => if ω ∈ {ω | c ≤ f ω} then c else 0) :=
        (lintegral_indicator μ _ c).symm
    _ ≤ lintegral μ f := lintegral_mono μ fun ω => by
        by_cases h : c ≤ f ω <;> simp [h]

/-- Exact evaluation of `lintegral` on bounded measurable dyadic step functions `g(ω) / 2^K`. -/
lemma lintegral_dyadic_step {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    (K M : ℕ) (g : Ω → ℕ) (hg_le : ∀ ω, g ω ≤ M)
    (hg_meas : ∀ m ≤ M, MeasurableSet {ω | g ω = m}) :
    lintegral μ (fun ω => (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) =
      ∑ m ∈ Finset.range (M + 1), ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) * μ {ω | g ω = m} := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2K_ne : (2 : ℝ≥0∞) ^ K ≠ 0 := pow_ne_zero K h2ne
  have h2K_top : (2 : ℝ≥0∞) ^ K ≠ ⊤ := ENNReal.pow_ne_top h2top
  -- Compute `dyadicApprox` at level `K + r`
  have hlevel : ∀ r : ℕ,
      dyadicApprox μ (fun ω => (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) (K + r) =
        ∑ m ∈ Finset.range (M + 1),
          ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * (((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m}) := by
    intro r
    unfold dyadicApprox
    have h2r_pos : 0 < 2 ^ r := by positivity
    have h2r_ne : (2 : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero r h2ne
    have h2r_top : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.pow_ne_top h2top
    have hset : ∀ j : ℕ,
        {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (K + r) < (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K} =
          ⋃ m ∈ (Finset.range (M + 1)).filter (fun m => j + 1 < m * 2 ^ r), {ω | g ω = m} := by
      intro j
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      have hrew : (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K =
        ((g ω * 2 ^ r : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (K + r) := by
        rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          ENNReal.mul_div_mul_right _ _ h2r_ne h2r_top]
      rw [hrew]
      have hdiv_lt : ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (K + r) <
          ((g ω * 2 ^ r : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (K + r) ↔ j + 1 < g ω * 2 ^ r := by
        have hne : (2 : ℝ≥0∞) ^ (K + r) ≠ 0 := pow_ne_zero _ h2ne
        have htop : (2 : ℝ≥0∞) ^ (K + r) ≠ ⊤ := ENNReal.pow_ne_top h2top
        constructor
        · intro hlt
          by_contra hge; push Not at hge
          exact not_lt_of_ge (ENNReal.div_le_div_right (by exact_mod_cast hge) _) hlt
        · intro hlt
          rw [div_eq_mul_inv, div_eq_mul_inv,
            mul_comm _ ((2 : ℝ≥0∞) ^ (K + r))⁻¹, mul_comm _ ((2 : ℝ≥0∞) ^ (K + r))⁻¹]
          exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hne)
            (by exact_mod_cast hlt)
      rw [hdiv_lt]
      constructor
      · intro hlt; exact ⟨g ω, ⟨Nat.lt_succ_of_le (hg_le ω), hlt⟩, rfl⟩
      · rintro ⟨m, ⟨_, hlt⟩, hEq⟩; rwa [hEq]
    have hmeas_j : ∀ j : ℕ,
        μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (K + r) < (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K} =
          ∑ m ∈ (Finset.range (M + 1)).filter (fun m => j + 1 < m * 2 ^ r), μ {ω | g ω = m} := by
      intro j
      rw [hset j]
      refine μ.biUnion_finset_disjoint _ _ (fun m hm =>
        hg_meas m (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))) ?_
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
    simp_rw [hmeas_j]
    rw [tsum_eq_sum (s := Finset.range (M * 2 ^ r))]
    · rw [Finset.mul_sum]
      have hswap : (∑ j ∈ Finset.range (M * 2 ^ r),
          ∑ m ∈ (Finset.range (M + 1)).filter (fun m => j + 1 < m * 2 ^ r), μ {ω | g ω = m}) =
          ∑ m ∈ Finset.range (M + 1), (((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m}) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : (Finset.range (M * 2 ^ r)).filter (fun j => j + 1 < m * 2 ^ r) =
            Finset.range (m * 2 ^ r - 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          have hle : m * 2 ^ r ≤ M * 2 ^ r := Nat.mul_le_mul_right _ hmM
          omega
        rw [hfilt, Finset.card_range]
      rw [← Finset.mul_sum, hswap, Finset.mul_sum]
    · intro j hj
      have hjge : M * 2 ^ r ≤ j := by simpa [Finset.mem_range] using hj
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hlt : j + 1 < m * 2 ^ r := (Finset.mem_filter.mp hm).2
      have : m * 2 ^ r ≤ M * 2 ^ r := Nat.mul_le_mul_right _ hmM
      omega
  have hsup_shift : lintegral μ (fun ω => (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) =
      ⨆ r : ℕ, dyadicApprox μ (fun ω => (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) (K + r) := by
    unfold lintegral
    refine le_antisymm ?_ (iSup_le fun r => le_iSup _ (K + r))
    refine iSup_le fun k => ?_
    exact (dyadicApprox_mono_k μ (fun ω =>
      (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) (Nat.le_add_left k K)).trans
      (le_iSup (fun r => dyadicApprox μ (fun ω => (g ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) (K + r)) k)
  rw [hsup_shift]
  simp_rw [hlevel]
  -- Each summand `m` is monotone in `r` and converges to `(m / 2^K) * μ {g = m}`
  have hterm_mono : ∀ m : ℕ, Monotone (fun r : ℕ =>
      ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * (((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m})) := by
    intro m
    refine monotone_nat_of_le_succ fun r => ?_
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (zero_le)
    have h2r_ne : (2 : ℝ≥0∞) ^ (K + r) ≠ 0 := pow_ne_zero _ h2ne
    have h2r_top : (2 : ℝ≥0∞) ^ (K + r) ≠ ⊤ := ENNReal.pow_ne_top h2top
    rw [show K + (r + 1) = (K + r) + 1 by omega, pow_succ,
      ENNReal.mul_inv (Or.inl h2r_ne) (Or.inl h2r_top), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le)
    have hnat : (m * 2 ^ r - 1) * 2 ≤ m * 2 ^ (r + 1) - 1 := by
      rw [pow_succ]; cases m with | zero => simp | succ m' =>
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        have h2 : 1 ≤ (m' + 1) * 2 ^ r := Nat.mul_pos (Nat.succ_pos m') h1
        have h3 : (m' + 1) * (2 ^ r * 2) = ((m' + 1) * 2 ^ r) * 2 := by ring
        rw [h3]
        omega
    calc ((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞)
        = (2 : ℝ≥0∞)⁻¹ * (((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * 2) := by
          rw [mul_comm _ (2 : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel h2ne h2top, one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((m * 2 ^ (r + 1) - 1 : ℕ) : ℝ≥0∞) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le)
          exact_mod_cast hnat
  have hterm_sup : ∀ m : ℕ,
      (⨆ r : ℕ, ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * (((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m})) =
        ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) * μ {ω | g ω = m} := by
    intro m
    cases m with
    | zero => simp
    | succ m' =>
      refine le_antisymm ?_ ?_
      · refine iSup_le fun r => ?_
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (zero_le)
        have hle : ((m' + 1) * 2 ^ r - 1 : ℕ) ≤ (m' + 1) * 2 ^ r := Nat.sub_le _ _
        calc ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * ((((m' + 1) * 2 ^ r - 1 : ℕ) : ℝ≥0∞))
            ≤ ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * ((((m' + 1) * 2 ^ r : ℕ) : ℝ≥0∞)) := by gcongr
          _ = (((m' + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) := by
              have h2r_ne : (2 : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero r h2ne
              have h2r_top : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.pow_ne_top h2top
              rw [mul_comm, ← div_eq_mul_inv, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                ENNReal.mul_div_mul_right _ _ h2r_ne h2r_top]
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have htend : Tendsto (fun r : ℕ => ((2 : ℝ) ^ (K + r))⁻¹) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r : ℕ => ((1 / 2 : ℝ) ^ r)) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa [pow_add, mul_inv, inv_pow, one_div, mul_comm] using h1.const_mul ((2 : ℝ) ^ K)⁻¹
        obtain ⟨r, hr⟩ := Metric.tendsto_atTop.mp htend (ε : ℝ) (by exact_mod_cast hε)
        have hlt_eps : ((2 : ℝ≥0∞) ^ (K + r))⁻¹ ≤ (ε : ℝ≥0∞) := by
          have h1 := hr r le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
          have hcast : ((2 : ℝ≥0∞) ^ (K + r))⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ (K + r))⁻¹) := by
            rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
          rw [hcast, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal h1.le
        have h1pos : 1 ≤ (m' + 1) * 2 ^ r :=
          Nat.mul_pos (Nat.succ_pos m') (Nat.one_le_pow r 2 (by norm_num))
        have hadd1 : (((m' + 1) * 2 ^ r - 1 : ℕ) : ℝ≥0∞) + 1 = (((m' + 1) * 2 ^ r : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.sub_add_cancel h1pos
        have hfrac : (((m' + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) =
            ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * (((m' + 1) * 2 ^ r - 1 : ℕ) : ℝ≥0∞) +
              ((2 : ℝ≥0∞) ^ (K + r))⁻¹ := by
          have h2r_ne : (2 : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero r h2ne
          have h2r_top : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.pow_ne_top h2top
          calc (((m' + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K)
              = (((m' + 1) * 2 ^ r : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (K + r) := by
                  rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                    ENNReal.mul_div_mul_right _ _ h2r_ne h2r_top]
            _ = ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * ((((m' + 1) * 2 ^ r - 1 : ℕ) : ℝ≥0∞) + 1) := by
                  rw [hadd1, div_eq_mul_inv, mul_comm]
            _ = _ := by rw [mul_add, mul_one]
        calc (((m' + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) * μ {ω | g ω = m' + 1}
            = ((2 : ℝ≥0∞) ^ (K + r))⁻¹ *
              ((((m' + 1) * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m' + 1}) +
                ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * μ {ω | g ω = m' + 1} := by rw [hfrac, add_mul, mul_assoc]
          _ ≤ (⨆ r',
            ((2 : ℝ≥0∞) ^ (K + r'))⁻¹ *
            ((((m' + 1) * 2 ^ r' - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m' + 1})) +
                (ε : ℝ≥0∞) * 1 :=
                  add_le_add (le_iSup (fun r' =>
                  ((2 : ℝ≥0∞) ^ (K + r'))⁻¹ *
                  ((((m' + 1) * 2 ^ r' - 1 : ℕ) : ℝ≥0∞) *
                  μ {ω | g ω = m' + 1})) r) (mul_le_mul' hlt_eps (μ.le_one _))
          _ = _ := by rw [mul_one]
  -- Commute `⨆ r` with the finite sum over `m ∈ range (M + 1)` using monotonicity in `r`
  have hcomm : ∀ N : ℕ,
      (⨆ r : ℕ, ∑ m ∈ Finset.range N,
        ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * (((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m})) =
        ∑ m ∈ Finset.range N, ⨆ r : ℕ,
          ((2 : ℝ≥0∞) ^ (K + r))⁻¹ * (((m * 2 ^ r - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m}) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      rw [← ih]
      refine le_antisymm ?_ ?_
      · exact iSup_le fun r => add_le_add
          (le_iSup (fun r' =>
            ∑ m ∈ Finset.range N,
            ((2 : ℝ≥0∞) ^ (K + r'))⁻¹ * (((m * 2 ^ r' - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = m})) r)
          (le_iSup (fun r' =>
            ((2 : ℝ≥0∞) ^ (K + r'))⁻¹ * (((N * 2 ^ r' - 1 : ℕ) : ℝ≥0∞) * μ {ω | g ω = N})) r)
      · rw [ENNReal.iSup_add, iSup_le_iff]; intro r₁
        rw [ENNReal.add_iSup, iSup_le_iff]; intro r₂
        refine le_iSup_of_le (max r₁ r₂) (add_le_add ?_ (hterm_mono N (le_max_right _ _)))
        exact Finset.sum_le_sum fun m _ => hterm_mono m (le_max_left _ _)
  rw [hcomm (M + 1)]
  exact Finset.sum_congr rfl fun m _ => hterm_sup m

/-- Explicit monotone dyadic step level approximating `f : Ω → ℝ≥0∞`. -/
noncomputable def stepLevel {Ω : Type*} (f : Ω → ℝ≥0∞) (k : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range (k * 2 ^ k), if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω then 1 else 0

lemma stepLevel_le {Ω : Type*} (f : Ω → ℝ≥0∞) (k : ℕ) (ω : Ω) :
    stepLevel f k ω ≤ k * 2 ^ k := by
  unfold stepLevel
  calc ∑ j ∈ Finset.range (k * 2 ^ k),
    (if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω then 1 else 0)
      ≤ ∑ _j ∈ Finset.range (k * 2 ^ k), 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    _ = k * 2 ^ k := by simp

lemma stepLevel_ge_iff {Ω : Type*} (f : Ω →
  ℝ≥0∞) (k m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ k * 2 ^ k) (ω : Ω) :
    m ≤ stepLevel f k ω ↔ (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2k_ne : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k h2ne
  have h2k_top : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top h2top
  have hmono_j : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ →
      ((j₂ + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω →
      ((j₁ + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω := by
    intro j₁ j₂ hle hlt
    exact lt_of_le_of_lt (by gcongr) hlt
  constructor
  · intro hge
    by_contra hnot
    have hlt_all : ∀ j ∈ Finset.range (k * 2 ^ k), m - 1 ≤ j →
        ¬ (((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω) := by
      intro j _ hj hlt
      apply hnot
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq]
      exact hmono_j (m - 1) j hj hlt
    have hbound : stepLevel f k ω ≤ m - 1 := by
      unfold stepLevel
      have hsub :
        (Finset.range (k * 2 ^ k)).filter (fun j => ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω) ⊆
          Finset.range (m - 1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        by_contra hge'; push Not at hge'
        exact hlt_all j (Finset.mem_range.mpr hj.1) hge' hj.2
      have heq :
        (∑ j ∈ Finset.range (k * 2 ^ k),
        if ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω then 1 else 0) =
          ((Finset.range (k * 2 ^ k)).filter (fun j =>
            ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [heq]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · intro hlt
    have hsub : Finset.range m ⊆
        (Finset.range (k * 2 ^ k)).filter (fun j => ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω) :=
          by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq] at hlt
      exact hmono_j j (m - 1) (by omega) hlt
    have heq : stepLevel f k ω =
        ((Finset.range (k * 2 ^ k)).filter (fun j =>
          ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω)).card := by
      unfold stepLevel; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [heq]
    exact (by simp : m = (Finset.range m).card) ▸ Finset.card_le_card hsub

lemma stepLevel_measurableSet_eq {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ≥0∞}
    (hf : Measurable f) (k m : ℕ) (_hm : m ≤ k * 2 ^ k) :
    MeasurableSet {ω | stepLevel f k ω = m} := by
  have hge_meas : ∀ n : ℕ, MeasurableSet {ω | n ≤ stepLevel f k ω} := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp
    by_cases hn2 : n ≤ k * 2 ^ k
    · have heq : {ω | n ≤ stepLevel f k ω} = {ω | (n : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω} := by
        ext ω; exact stepLevel_ge_iff f k n (by omega) hn2 ω
      rw [heq]; exact measurable_iff_Ioi_ennreal.mp hf _
    · have heq : {ω | n ≤ stepLevel f k ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have := stepLevel_le f k ω; omega
      rw [heq]; exact MeasurableSet.empty
  have heq : {ω | stepLevel f k ω = m} =
    {ω | m ≤ stepLevel f k ω} \ {ω | m + 1 ≤ stepLevel f k ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
  rw [heq]
  exact (hge_meas m).diff (hge_meas (m + 1))

/-- Auxiliary definition `stepApprox`. -/
noncomputable def stepApprox {Ω : Type*} (f : Ω → ℝ≥0∞) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (stepLevel f k ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k

lemma stepApprox_measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ≥0∞}
    (hf : Measurable f) (k : ℕ) : Measurable (stepApprox f k) := by
  rw [measurable_iff_Ioi_ennreal]
  intro c
  have heq : {ω | c < stepApprox f k ω} =
      ⋃ m ∈ (Finset.range (k * 2 ^ k + 1)).filter (fun m : ℕ => c < (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k),
        {ω | stepLevel f k ω = m} := by
    ext ω
    simp only [stepApprox, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hlt; exact ⟨stepLevel f k ω, ⟨Nat.lt_succ_of_le (stepLevel_le f k ω), hlt⟩, rfl⟩
    · rintro ⟨m, ⟨_, hlt⟩, hEq⟩; rwa [hEq]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun m hm =>
    stepLevel_measurableSet_eq hf k m
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))

lemma stepApprox_mono {Ω : Type*} (f : Ω → ℝ≥0∞) : Monotone (stepApprox f) := by
  refine monotone_nat_of_le_succ fun k ω => ?_
  unfold stepApprox
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2k : (stepLevel f k ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k =
      ((2 * stepLevel f k ω : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞),
      ENNReal.mul_div_mul_right _ _ h2ne h2top]
  rw [h2k]
  gcongr
  -- Show `2 * stepLevel f k ω ≤ stepLevel f (k + 1) ω`
  by_cases h0 : stepLevel f k ω = 0
  · simp [h0]
  · have hm1 : 1 ≤ stepLevel f k ω := by omega
    have hm2 : stepLevel f k ω ≤ k * 2 ^ k := stepLevel_le f k ω
    have hlt := (stepLevel_ge_iff f k (stepLevel f k ω) hm1 hm2 ω).mp le_rfl
    have hle_top : 2 * stepLevel f k ω ≤ (k + 1) * 2 ^ (k + 1) := by
      rw [pow_succ]; nlinarith
    refine (stepLevel_ge_iff f (k + 1) (2 * stepLevel f k ω) (by omega) hle_top ω).mpr ?_
    rwa [← h2k]

lemma iSup_stepApprox {Ω : Type*} (f : Ω → ℝ≥0∞) (ω : Ω) :
    (⨆ k : ℕ, stepApprox f k ω) = f ω := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k => ?_
    unfold stepApprox
    by_cases h0 : stepLevel f k ω = 0
    · simp [h0]
    · exact ((stepLevel_ge_iff f k (stepLevel f k ω) (by
        omega) (stepLevel_le f k ω) ω).mp le_rfl).le
  · rcases eq_or_ne (f ω) 0 with h0 | hne0
    · rw [h0]; exact zero_le
    rcases eq_or_ne (f ω) ⊤ with htop | hnetop
    · rw [htop]
      have hN : ∀ k : ℕ, (k : ℝ≥0∞) ≤ stepApprox f k ω := by
        intro k
        unfold stepApprox
        have hall : stepLevel f k ω = k * 2 ^ k := by
          unfold stepLevel
          have h1 : ∀ j ∈ Finset.range (k * 2 ^ k),
              ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω := by
            intro j _
            rw [htop]
            exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (pow_ne_zero k (by norm_num))
          rw [Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (h1 j hj)]]
          simp
        rw [hall, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          ENNReal.mul_div_cancel_right (pow_ne_zero k (by norm_num)) (ENNReal.pow_ne_top (by
            norm_num))]
      rw [← ENNReal.iSup_natCast]
      exact iSup_le fun k => (hN k).trans (le_iSup (fun n => stepApprox f n ω) k)
    · -- `0 < f ω < ⊤`
      have hpos : 0 < (f ω).toReal := ENNReal.toReal_pos hne0 hnetop
      have hfeq : ENNReal.ofReal (f ω).toReal = f ω := ENNReal.ofReal_toReal hnetop
      rw [← hfeq]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      by_cases hle : (f ω).toReal ≤ (ε : ℝ)
      · calc ENNReal.ofReal (f ω).toReal ≤ (ε : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hle
          _ ≤ (⨆ k, stepApprox f k ω) + ε := le_add_self
      · push Not at hle
        have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        obtain ⟨K₁, hK₁⟩ := exists_nat_gt (f ω).toReal
        have htend : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
          simpa [inv_pow, one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by
            norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp htend ((ε : ℝ) / 2) (by linarith)
        let k := max K₁ K₂
        have hk_gt : (f ω).toReal < (k : ℝ) := hK₁.trans_le (by exact_mod_cast le_max_left K₁ K₂)
        have hstep_lt : ((2 : ℝ) ^ k)⁻¹ < (ε : ℝ) / 2 := by
          have := hK₂ k (le_max_right K₁ K₂)
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
        let m := Nat.floor (((f ω).toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k)
        have hm_le_real : (m : ℝ) ≤ ((f ω).toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k :=
          Nat.floor_le (mul_nonneg (by linarith) (by positivity))
        have hm_gt_real : ((f ω).toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k - 1 < (m : ℝ) := by
          have := Nat.lt_floor_add_one (((f ω).toReal - (ε : ℝ) / 2) * (2 : ℝ) ^ k); linarith
        have hm_le_cap : m ≤ k * 2 ^ k := by
          have hreal : (m : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k := by
            have : (f ω).toReal - (ε : ℝ) / 2 ≤ (k : ℝ) := by linarith
            exact hm_le_real.trans (mul_le_mul_of_nonneg_right this (by positivity))
          exact_mod_cast hreal
        have hstep_ge : ENNReal.ofReal ((f ω).toReal - (ε : ℝ)) ≤ stepApprox f k ω := by
          have hm_step : m ≤ stepLevel f k ω := by
            by_cases hm0 : m = 0
            · omega
            · refine (stepLevel_ge_iff f k m (by omega) hm_le_cap ω).mpr ?_
              have hdiv_lt : (m : ℝ) / (2 : ℝ) ^ k < (f ω).toReal := by
                rw [div_lt_iff₀ (by positivity)]
                have : (0 : ℝ) < ((ε : ℝ) / 2) * (2 : ℝ) ^ k := mul_pos (by linarith) (by
                  positivity)
                linarith
              have hdiv_eq : (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k =
                ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ k) := by
                rw [ENNReal.ofReal_div_of_pos (by
                  positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
                simp
              rw [hdiv_eq, ← hfeq]
              exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hdiv_lt
          have hreal_ge : (f ω).toReal - (ε : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := by
            rw [le_div_iff₀ (by positivity)]
            have h1 : (1 : ℝ) < ((ε : ℝ) / 2) * (2 : ℝ) ^ k := by
              have := mul_lt_mul_of_pos_right hstep_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
              rwa [inv_mul_cancel₀ (by positivity)] at this
            linarith
          have hdiv_eq : (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_div_of_pos (by
              positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
            simp
          calc ENNReal.ofReal ((f ω).toReal - (ε : ℝ))
              ≤ ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hreal_ge
            _ = (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := hdiv_eq.symm
            _ ≤ stepApprox f k ω := by unfold stepApprox; gcongr
        have hsplit : ENNReal.ofReal (f ω).toReal =
          ENNReal.ofReal ((f ω).toReal - (ε : ℝ)) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by
            linarith) hε_pos.le, sub_add_cancel]
        rw [hsplit]
        exact add_le_add (hstep_ge.trans (le_iSup (fun n => stepApprox f n ω) k)) le_rfl

/-- Additivity of `lintegral` for all measurable `f, g : Ω → ℝ≥0∞`. -/
theorem lintegral_add {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    lintegral μ (fun ω => f ω + g ω) = lintegral μ f + lintegral μ g := by
  have hstep_add : ∀ k : ℕ,
      lintegral μ (fun ω => stepApprox f k ω + stepApprox g k ω) =
        lintegral μ (stepApprox f k) + lintegral μ (stepApprox g k) := by
    intro k
    let M := k * 2 ^ k
    have hsum_fn : (fun ω => stepApprox f k ω + stepApprox g k ω) =
        fun ω => ((stepLevel f k ω + stepLevel g k ω : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k := by
      ext ω; unfold stepApprox; rw [Nat.cast_add, ENNReal.add_div]
    rw [hsum_fn]
    have hmeas_sum : ∀ s ≤ 2 * M, MeasurableSet {ω | stepLevel f k ω + stepLevel g k ω = s} := by
      intro s _
      have heq : {ω | stepLevel f k ω + stepLevel g k ω = s} =
          ⋃ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => p.1 + p.2 = s),
            ({ω | stepLevel f k ω = p.1} ∩ {ω | stepLevel g k ω = p.2}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Set.mem_inter_iff]
        constructor
        · intro hs
          exact ⟨(stepLevel f k ω, stepLevel g k ω),
            ⟨⟨Nat.lt_succ_of_le (stepLevel_le f k ω), Nat.lt_succ_of_le (stepLevel_le g k ω)⟩, hs⟩,
              rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, rfl, rfl⟩; exact hab
      rw [heq]
      refine Finset.measurableSet_biUnion _ fun ⟨a, b⟩ hp => ?_
      have hp' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
      exact (stepLevel_measurableSet_eq hf k a
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))).inter
        (stepLevel_measurableSet_eq hg k b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2)))
    rw [lintegral_dyadic_step μ k (2 * M) (fun ω => stepLevel f k ω + stepLevel g k ω)
        (fun ω => by have h1 := stepLevel_le f k ω; have h2 :=
          stepLevel_le g k ω; change _ + _ ≤ 2 * (k * 2 ^ k); omega) hmeas_sum]
    change _ = lintegral μ (fun ω => (stepLevel f k ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) +
      lintegral μ (fun ω => (stepLevel g k ω : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)
    rw [lintegral_dyadic_step μ k M (stepLevel f k) (stepLevel_le f k)
        (fun m hm => stepLevel_measurableSet_eq hf k m hm)]
    rw [lintegral_dyadic_step μ k M (stepLevel g k) (stepLevel_le g k)
        (fun m hm => stepLevel_measurableSet_eq hg k m hm)]
    -- Decompose each level set `{stepLevel f + stepLevel g = s}` over pairs `(a, b)`
    let R := Finset.range (M + 1)
    have hcell : ∀ s ∈ Finset.range (2 * M + 1),
        μ {ω | stepLevel f k ω + stepLevel g k ω = s} =
          ∑ p ∈ (R ×ˢ R).filter (fun p => p.1 + p.2 = s),
            μ ({ω | stepLevel f k ω = p.1} ∩ {ω | stepLevel g k ω = p.2}) := by
      intro s _
      have heq : {ω | stepLevel f k ω + stepLevel g k ω = s} =
          ⋃ p ∈ (R ×ˢ R).filter (fun p => p.1 + p.2 = s),
            ({ω | stepLevel f k ω = p.1} ∩ {ω | stepLevel g k ω = p.2}) := by
        ext ω
        simp only [R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Set.mem_inter_iff]
        constructor
        · intro hs
          exact ⟨(stepLevel f k ω, stepLevel g k ω),
            ⟨⟨Nat.lt_succ_of_le (stepLevel_le f k ω), Nat.lt_succ_of_le (stepLevel_le g k ω)⟩, hs⟩,
              rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, rfl, rfl⟩; exact hab
      rw [heq]
      refine μ.biUnion_finset_disjoint _ _ (fun ⟨a, b⟩ hp => ?_) ?_
      · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact (stepLevel_measurableSet_eq hf k a
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))).inter
          (stepLevel_measurableSet_eq hg k b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2)))
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]; rw [Set.disjoint_left]
        intro ω h1 h2; apply hne; exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
    have hL :
      (∑ s ∈ Finset.range (2 * M + 1),
      ((s : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * μ {ω | stepLevel f k ω + stepLevel g k ω = s}) =
        ∑ p ∈ R ×ˢ R, (((p.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) + ((p.2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)) *
          μ ({ω | stepLevel f k ω = p.1} ∩ {ω | stepLevel g k ω = p.2}) := by
      have h1 : ∀ s ∈ Finset.range (2 * M + 1),
          ((s : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) * μ {ω | stepLevel f k ω + stepLevel g k ω = s} =
            ∑ p ∈ (R ×ˢ R).filter (fun p => p.1 + p.2 = s),
              (((p.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) + ((p.2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)) *
                μ ({ω | stepLevel f k ω = p.1} ∩ {ω | stepLevel g k ω = p.2}) := by
        intro s hs
        rw [hcell s hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hps : p.1 + p.2 = s := (Finset.mem_filter.mp hp).2
        rw [← hps, Nat.cast_add, ENNReal.add_div]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨a, b⟩
        simp only [R, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨_, _, h, _⟩; exact h
        · rintro ⟨ha, hb⟩; exact ⟨a + b, by omega, ⟨ha, hb⟩, rfl⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2;
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hmarg1 : ∀ a ∈ R, μ {ω | stepLevel f k ω = a} =
        ∑ b ∈ R, μ ({ω | stepLevel f k ω = a} ∩ {ω | stepLevel g k ω = b}) := by
      intro a ha
      have heq : {ω | stepLevel f k ω = a} = ⋃ b ∈ R,
        ({ω | stepLevel f k ω = a} ∩ {ω | stepLevel g k ω = b}) := by
        ext ω; simp only [R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
        exact ⟨fun h =>
          ⟨stepLevel g k ω, Nat.lt_succ_of_le (stepLevel_le g k ω), h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      conv_lhs => rw [heq]
      refine μ.biUnion_finset_disjoint _ _ (fun b hb =>
        (stepLevel_measurableSet_eq hf k a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).inter
        (stepLevel_measurableSet_eq hg k b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))) ?_
      intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]; rw [Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hmarg2 : ∀ b ∈ R, μ {ω | stepLevel g k ω = b} =
        ∑ a ∈ R, μ ({ω | stepLevel f k ω = a} ∩ {ω | stepLevel g k ω = b}) := by
      intro b hb
      have heq : {ω | stepLevel g k ω = b} = ⋃ a ∈ R,
        ({ω | stepLevel f k ω = a} ∩ {ω | stepLevel g k ω = b}) := by
        ext ω; simp only [R, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
        exact ⟨fun h =>
          ⟨stepLevel f k ω, Nat.lt_succ_of_le (stepLevel_le f k ω), rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
      conv_lhs => rw [heq]
      refine μ.biUnion_finset_disjoint _ _ (fun a ha =>
        (stepLevel_measurableSet_eq hf k a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).inter
        (stepLevel_measurableSet_eq hg k b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))) ?_
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]; rw [Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.1.symm.trans h2.1)
    rw [hL]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [hmarg1 a ha, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [hmarg2 b hb, Finset.mul_sum]
  -- Pass to `k → ∞` via Monotone Convergence Theorem
  have hsup_fg : (fun ω => f ω + g ω) = fun ω => ⨆ k : ℕ, (stepApprox f k ω + stepApprox g k ω) :=
    by
    ext ω
    rw [← iSup_stepApprox f ω, ← iSup_stepApprox g ω]
    refine le_antisymm ?_ (iSup_le fun k =>
      add_le_add (le_iSup (fun n => stepApprox f n ω) k) (le_iSup (fun n => stepApprox g n ω) k))
    rw [ENNReal.iSup_add, iSup_le_iff]; intro k₁
    rw [ENNReal.add_iSup, iSup_le_iff]; intro k₂
    exact le_iSup_of_le (max k₁ k₂)
      (add_le_add (stepApprox_mono f (le_max_left _ _) ω) (stepApprox_mono g (le_max_right _ _) ω))
  have hmono_fg : Monotone (fun k ω => stepApprox f k ω + stepApprox g k ω) :=
    fun a b hab ω => add_le_add (stepApprox_mono f hab ω) (stepApprox_mono g hab ω)
  have hm_fg : ∀ k, Measurable (fun ω => stepApprox f k ω + stepApprox g k ω) :=
    fun k => measurable_ennreal_add (stepApprox_measurable hf k) (stepApprox_measurable hg k)
  rw [hsup_fg, lintegral_iSup μ hm_fg hmono_fg]
  simp_rw [hstep_add]
  have hf_sup : lintegral μ f = ⨆ k, lintegral μ (stepApprox f k) := by
    conv_lhs =>
      rw [show f = fun ω => ⨆ k, stepApprox f k ω from funext (fun ω => (iSup_stepApprox f ω).symm)]
    exact lintegral_iSup μ (stepApprox_measurable hf) (stepApprox_mono f)
  have hg_sup : lintegral μ g = ⨆ k, lintegral μ (stepApprox g k) := by
    conv_lhs =>
      rw [show g = fun ω => ⨆ k, stepApprox g k ω from funext (fun ω => (iSup_stepApprox g ω).symm)]
    exact lintegral_iSup μ (stepApprox_measurable hg) (stepApprox_mono g)
  rw [hf_sup, hg_sup]
  refine le_antisymm ?_ ?_
  · exact iSup_le fun k => add_le_add
      (le_iSup (fun n => lintegral μ (stepApprox f n)) k)
      (le_iSup (fun n => lintegral μ (stepApprox g n)) k)
  · rw [ENNReal.iSup_add, iSup_le_iff]; intro k₁
    rw [ENNReal.add_iSup, iSup_le_iff]; intro k₂
    exact le_iSup_of_le (max k₁ k₂)
      (add_le_add (lintegral_mono μ (stepApprox_mono f (le_max_left _ _)))
                  (lintegral_mono μ (stepApprox_mono g (le_max_right _ _))))

lemma lintegral_finset_sum {Ω α : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    (s : Finset α) (f : α → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    lintegral μ (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, lintegral μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lintegral_zero]
  | insert a s ha ih =>
    have hrew : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have hms : Measurable (fun ω => ∑ i ∈ s, f i ω) := by
      have hf_s : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ih ha hf hrew
      induction s using Finset.induction_on with
      | empty => simp [measurable_const]
      | insert b t hb iht =>
        have hrew' : (fun ω => ∑ i ∈ insert b t, f i ω) = fun ω => f b ω + ∑ i ∈ t, f i ω := by
          ext ω; exact Finset.sum_insert hb
        rw [hrew']
        exact measurable_ennreal_add (hf_s b (Finset.mem_insert_self _ _))
          (iht fun i hi => hf_s i (Finset.mem_insert_of_mem hi))
    rw [hrew, lintegral_add μ (hf a (Finset.mem_insert_self _ _)) hms, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma lintegral_const_mul {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    (c : ℝ≥0∞) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    lintegral μ (fun ω => c * f ω) = c * lintegral μ f := by
  -- Prove for stepApprox via `lintegral_finset_sum` + `lintegral_indicator`, then pass to `⨆ k`
  -- by MCT!
  have hstep : ∀ k : ℕ,
    lintegral μ (fun ω => c * stepApprox f k ω) = c * lintegral μ (stepApprox f k) := by
    intro k
    let M := k * 2 ^ k
    have hdecomp : (fun ω => c * stepApprox f k ω) =
        fun ω => ∑ m ∈ Finset.range (M + 1),
          if ω ∈ {ω | stepLevel f k ω = m} then c * ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0 := by
      ext ω
      rw [Finset.sum_eq_single (stepLevel f k ω)]
      · simp [stepApprox]
      · intro b _ hne; simp [hne.symm]
      · intro hnot; exfalso;
          exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (stepLevel_le f k ω)))
    have hmeas_ind : ∀ m ∈ Finset.range (M + 1),
        Measurable (fun ω =>
          if ω ∈ {ω | stepLevel f k ω = m} then c * ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0) := by
      intro m hm
      rw [measurable_iff_Ioi_ennreal]
      intro d
      by_cases hd : d < c * ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)
      · have heq :
          {ω | d < if ω ∈ {ω | stepLevel f k ω = m} then c * ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0} =
            {ω | stepLevel f k ω = m} := by
          ext ω; by_cases h : stepLevel f k ω = m <;> simp [h, hd]
        rw [heq];
          exact stepLevel_measurableSet_eq hf k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      · have heq :
          {ω | d <
          if ω ∈ {ω | stepLevel f k ω = m} then c * ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k) else 0} = ∅ := by
          ext ω; by_cases h : stepLevel f k ω = m <;> simp [h, hd]
        rw [heq]; exact MeasurableSet.empty
    rw [hdecomp, lintegral_finset_sum μ _ _ hmeas_ind]
    simp_rw [lintegral_indicator, mul_assoc]
    rw [← Finset.mul_sum, ← lintegral_dyadic_step μ k M (stepLevel f k) (stepLevel_le f k)
      (fun m hm => stepLevel_measurableSet_eq hf k m hm)]
    rfl
  have hm_cf : ∀ k, Measurable (fun ω => c * stepApprox f k ω) := by
    intro k
    rw [measurable_iff_Ioi_ennreal]
    intro d
    let M := k * 2 ^ k
    have heq : {ω | d < c * stepApprox f k ω} =
        ⋃ m ∈ (Finset.range (M + 1)).filter (fun m : ℕ => d < c * ((m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k)),
          {ω | stepLevel f k ω = m} := by
      ext ω
      simp only [stepApprox, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨stepLevel f k ω, ⟨Nat.lt_succ_of_le (stepLevel_le f k ω), h⟩, rfl⟩,
             fun ⟨m, ⟨_, h⟩, hEq⟩ => hEq ▸ h⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun m hm =>
      stepLevel_measurableSet_eq hf k m
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))
  have hsup_cf : (fun ω => c * f ω) = fun ω => ⨆ k, c * stepApprox f k ω := by
    ext ω; rw [← ENNReal.mul_iSup, iSup_stepApprox]
  rw [hsup_cf,
    lintegral_iSup μ hm_cf (fun a b hab ω =>
    mul_le_mul_of_nonneg_left (stepApprox_mono f hab ω) (zero_le))]
  simp_rw [hstep]
  rw [← ENNReal.mul_iSup]
  congr 1
  conv_rhs =>
    rw [show f = fun ω => ⨆ k, stepApprox f k ω from funext (fun ω => (iSup_stepApprox f ω).symm)]
  exact (lintegral_iSup μ (stepApprox_measurable hf) (stepApprox_mono f)).symm

/-- Cauchy–Schwarz for `lintegral` on `ℝ≥0∞`: `(∫⁻ f * g)^2 ≤ (∫⁻ f^2) * (∫⁻ g^2)` for finite `L²`
functions. -/
lemma lintegral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (_hf0 : ∀ ω, 0 ≤ f ω) (_hg0 : ∀ ω, 0 ≤ g ω)
    (hfsq : lintegral μ (fun ω => ENNReal.ofReal ((f ω) ^ 2)) ≠ ⊤)
    (hgsq : lintegral μ (fun ω => ENNReal.ofReal ((g ω) ^ 2)) ≠ ⊤) :
    (lintegral μ (fun ω => ENNReal.ofReal (f ω * g ω))).toReal ^ 2 ≤
      (lintegral μ (fun ω => ENNReal.ofReal ((f ω) ^ 2))).toReal *
      (lintegral μ (fun ω => ENNReal.ofReal ((g ω) ^ 2))).toReal := by
  let A := (lintegral μ (fun ω => ENNReal.ofReal ((f ω) ^ 2))).toReal
  let B := (lintegral μ (fun ω => ENNReal.ofReal ((g ω) ^ 2))).toReal
  let C := (lintegral μ (fun ω => ENNReal.ofReal (f ω * g ω))).toReal
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  -- For every `t > 0`, `2 * f * g ≤ t * f^2 + t⁻¹ * g^2` pointwise
  have hbound : ∀ t : ℝ, 0 < t → 2 * C ≤ t * A + t⁻¹ * B := by
    intro t ht
    have hpt : ∀ ω, ENNReal.ofReal (2 * (f ω * g ω)) ≤
        ENNReal.ofReal t * ENNReal.ofReal ((f ω) ^ 2) +
        ENNReal.ofReal t⁻¹ * ENNReal.ofReal ((g ω) ^ 2) := by
      intro ω
      rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
        ← ENNReal.ofReal_add (mul_nonneg ht.le (sq_nonneg _))
          (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have hsq : 0 ≤ (Real.sqrt t * f ω - (Real.sqrt t)⁻¹ * g ω) ^ 2 := sq_nonneg _
      have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hexp : (Real.sqrt t * f ω - (Real.sqrt t)⁻¹ * g ω) ^ 2 =
          t * (f ω) ^ 2 + t⁻¹ * (g ω) ^ 2 - 2 * (f ω * g ω) := by
        have h1 : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hst]
        have h2 : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hne
        calc (Real.sqrt t * f ω - (Real.sqrt t)⁻¹ * g ω) ^ 2
            = (Real.sqrt t) ^ 2 * (f ω) ^ 2 + (Real.sqrt t)⁻¹ ^ 2 * (g ω) ^ 2 -
              2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (f ω * g ω) := by ring
          _ = t * (f ω) ^ 2 + t⁻¹ * (g ω) ^ 2 - 2 * (f ω * g ω) := by rw [hst, h1, h2]; ring
      linarith
    have hL : lintegral μ (fun ω => ENNReal.ofReal (2 * (f ω * g ω))) =
        2 * lintegral μ (fun ω => ENNReal.ofReal (f ω * g ω)) := by
      have hrew : (fun ω => ENNReal.ofReal (2 * (f ω * g ω))) =
          fun ω => (2 : ℝ≥0∞) * ENNReal.ofReal (f ω * g ω) := by
        ext ω; rw [ENNReal.ofReal_mul (by norm_num)]; simp
      rw [hrew, lintegral_const_mul μ 2 (measurable_ofReal_comp (measurable_mul_real hf hg))]
    have hR : lintegral μ (fun ω => ENNReal.ofReal t * ENNReal.ofReal ((f ω) ^ 2) +
          ENNReal.ofReal t⁻¹ * ENNReal.ofReal ((g ω) ^ 2)) =
        ENNReal.ofReal t * lintegral μ (fun ω => ENNReal.ofReal ((f ω) ^ 2)) +
        ENNReal.ofReal t⁻¹ * lintegral μ (fun ω => ENNReal.ofReal ((g ω) ^ 2)) := by
      have hm1 : Measurable (fun ω => ENNReal.ofReal t * ENNReal.ofReal ((f ω) ^ 2)) := by
        have : (fun ω => ENNReal.ofReal t * ENNReal.ofReal ((f ω) ^ 2)) =
            fun ω => ENNReal.ofReal (t * (f ω) ^ 2) := by
          ext ω; rw [ENNReal.ofReal_mul ht.le]
        rw [this];
          exact measurable_ofReal_comp (measurable_const_mul_real t (measurable_sq_real hf))
      have hm2 : Measurable (fun ω => ENNReal.ofReal t⁻¹ * ENNReal.ofReal ((g ω) ^ 2)) := by
        have : (fun ω => ENNReal.ofReal t⁻¹ * ENNReal.ofReal ((g ω) ^ 2)) =
            fun ω => ENNReal.ofReal (t⁻¹ * (g ω) ^ 2) := by
          ext ω; rw [ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
        rw [this];
          exact measurable_ofReal_comp (measurable_const_mul_real t⁻¹ (measurable_sq_real hg))
      rw [lintegral_add μ hm1 hm2,
        lintegral_const_mul μ _ (measurable_ofReal_comp (measurable_sq_real hf)),
        lintegral_const_mul μ _ (measurable_ofReal_comp (measurable_sq_real hg))]
    have hineq := lintegral_mono μ hpt
    rw [hL, hR] at hineq
    have hR_ne : ENNReal.ofReal t * lintegral μ (fun ω => ENNReal.ofReal ((f ω) ^ 2)) +
        ENNReal.ofReal t⁻¹ * lintegral μ (fun ω => ENNReal.ofReal ((g ω) ^ 2)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfsq,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgsq⟩
    have hto := ENNReal.toReal_mono hR_ne hineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfsq)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgsq),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
      ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)] at hto
    simpa [A, B, C] using hto
  by_cases hA : A = 0
  · have hC0 : C ≤ 0 := by
      by_contra hpos; push Not at hpos
      have h1 := hbound (B / C + 1) (by positivity)
      rw [hA, mul_zero, zero_add] at h1
      have hinv : (B / C + 1)⁻¹ * B < C := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        have : B < (B / C + 1) * C := by
          have : (B / C + 1) * C = B + C := by field_simp [hpos.ne']
          linarith
        linarith
      linarith
    have hCeq : C = 0 := le_antisymm hC0 ENNReal.toReal_nonneg
    change C ^ 2 ≤ A * B
    rw [hCeq, hA]; norm_num
  · by_cases hB : B = 0
    · have hC0 : C ≤ 0 := by
        by_contra hpos; push Not at hpos
        have h1 := hbound (C / A) (div_pos hpos (lt_of_le_of_ne hA0 (Ne.symm hA)))
        rw [hB, mul_zero, add_zero, div_mul_cancel₀ _ hA] at h1
        linarith
      have hCeq : C = 0 := le_antisymm hC0 ENNReal.toReal_nonneg
      change C ^ 2 ≤ A * B
      rw [hCeq, hB]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      have h1 := hbound (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
      have hterm1 : Real.sqrt (B / A) * A = Real.sqrt (A * B) := by
        have : Real.sqrt (B / A) * A = Real.sqrt (B / A * A ^ 2) := by
          rw [Real.sqrt_mul (div_nonneg hBpos.le hApos.le), Real.sqrt_sq hApos.le]
        rw [this]; congr 1; field_simp [hA]
      have hterm2 : (Real.sqrt (B / A))⁻¹ * B = Real.sqrt (A * B) := by
        have hsq : Real.sqrt (B / A) * Real.sqrt (A * B) = B := by
          rw [← Real.sqrt_mul (div_nonneg hBpos.le hApos.le)]
          have : B / A * (A * B) = B ^ 2 := by field_simp [hA]
          rw [this, Real.sqrt_sq hBpos.le]
        rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (div_pos hBpos hApos)).ne', hsq]
      rw [hterm1, hterm2] at h1
      have hC_le : C ≤ Real.sqrt (A * B) := by linarith
      calc C ^ 2 ≤ (Real.sqrt (A * B)) ^ 2 := by
            nlinarith [ENNReal.toReal_nonneg (a :=
              lintegral μ (fun ω => ENNReal.ofReal (f ω * g ω)))]
        _ = A * B := Real.sq_sqrt (mul_nonneg hA0 hB0)

/-- Expectation of a bounded measurable test `ψ : Ω → [0, 1]`. -/
noncomputable def expectTest {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω) (ψ : Ω → ℝ) : ℝ :=
  (lintegral μ (fun ω => ENNReal.ofReal (ψ ω))).toReal

lemma expectTest_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω) (ψ : Ω → ℝ) :
    0 ≤ expectTest μ ψ := ENNReal.toReal_nonneg

lemma expectTest_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω) {ψ : Ω → ℝ}
    (h1 : ∀ ω, ψ ω ≤ 1) : expectTest μ ψ ≤ 1 := by
  unfold expectTest
  have hle : lintegral μ (fun ω => ENNReal.ofReal (ψ ω)) ≤ 1 := by
    calc lintegral μ (fun ω => ENNReal.ofReal (ψ ω))
        ≤ lintegral μ (fun _ => 1) := lintegral_mono μ fun ω => by
            simpa using ENNReal.ofReal_le_ofReal (h1 ω)
      _ = 1 := lintegral_const μ 1
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

lemma expectTest_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω) {ψ : Ω → ℝ}
    (hm : Measurable ψ) (h0 : ∀ ω, 0 ≤ ψ ω) (h1 : ∀ ω, ψ ω ≤ 1) :
    expectTest μ (fun ω => 1 - ψ ω) = 1 - expectTest μ ψ := by
  unfold expectTest
  have hadd : (fun ω => ENNReal.ofReal (ψ ω) + ENNReal.ofReal (1 - ψ ω)) = fun _ => 1 := by
    ext ω; rw [← ENNReal.ofReal_add (h0 ω) (sub_nonneg.mpr (h1 ω)), add_sub_cancel,
      ENNReal.ofReal_one]
  have hint := lintegral_add μ (measurable_ofReal_comp hm)
    (measurable_ofReal_comp (measurable_sub_real (measurable_const (a := (1 : ℝ))) hm))
  rw [hadd, lintegral_const] at hint
  have hne1 : lintegral μ (fun ω => ENNReal.ofReal (ψ ω)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [hint]; exact le_self_add)
  have hne2 : lintegral μ (fun ω => ENNReal.ofReal (1 - ψ ω)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [hint]; exact le_add_self)
  have hto := congr_arg ENNReal.toReal hint
  rw [ENNReal.toReal_one, ENNReal.toReal_add hne1 hne2] at hto
  linarith

lemma expectTest_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    (A : Set Ω) [DecidablePred (· ∈ A)] :
    expectTest μ (fun ω => if ω ∈ A then (1 : ℝ) else 0) = (μ A).toReal := by
  unfold expectTest
  have hrew : (fun ω => ENNReal.ofReal (if ω ∈ A then (1 : ℝ) else 0)) =
      fun ω => if ω ∈ A then (1 : ℝ≥0∞) else 0 := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  rw [hrew, lintegral_indicator, one_mul]

lemma expectTest_const {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω) {c : ℝ} (hc : 0 ≤ c) :
    expectTest μ (fun _ => c) = c := by
  unfold expectTest
  rw [lintegral_const, ENNReal.toReal_ofReal hc]

lemma expectTest_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ProbMeasure Ω) (T : Ω → Ω') (hT : Measurable T) (ψ : Ω' → ℝ) :
    expectTest (μ.map T hT) ψ = expectTest μ (fun ω => ψ (T ω)) := rfl

/-! ### Fair-Coin Product Measure `coinProb` on Compact Cantor Space `ℕ → Bool` -/

/-- Clopen cylinder set in Cantor space `ℕ → Bool` depending on the first `N` bits. -/
def coinCyl (N : ℕ) (S : Finset (Fin N → Bool)) : Set (ℕ → Bool) :=
  {b | (fun i : Fin N => b i) ∈ S}

/-- Fair-coin pre-measure `|S| / 2^N` on cylinders. -/
noncomputable def coinPre (N : ℕ) (S : Finset (Fin N → Bool)) : ℝ≥0∞ :=
  (S.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ N

lemma isOpen_coinCyl (N : ℕ) (S : Finset (Fin N → Bool)) : IsOpen (coinCyl N S) := by
  have hcont : Continuous (fun b : ℕ → Bool => fun i : Fin N => b i) :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  exact (isOpen_discrete (S : Set (Fin N → Bool))).preimage hcont

lemma isClosed_coinCyl (N : ℕ) (S : Finset (Fin N → Bool)) : IsClosed (coinCyl N S) := by
  have hcont : Continuous (fun b : ℕ → Bool => fun i : Fin N => b i) :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  exact (Set.toFinite (S : Set (Fin N → Bool))).isClosed.preimage hcont

lemma isCompact_coinCyl (N : ℕ) (S : Finset (Fin N → Bool)) : IsCompact (coinCyl N S) :=
  (isClosed_coinCyl N S).isCompact


end MeasureAndIntegral
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
