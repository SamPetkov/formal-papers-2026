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

public import Papers.hr_gof.Part10

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 11)

Part 11 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section QEtaEngine

lemma SubProbMeasure.withDensity_congr {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (heq : ∀ x, w₁ x = w₂ x) :
    SubProbEq (μ.withDensity w₁ hw₁ hw₁0 hw₁1) (μ.withDensity w₂ hw₂ hw₂0 hw₂1) := by
  intro s _
  classical
  change μ.expect (fun x => if x ∈ s then w₁ x else 0) =
    μ.expect (fun x => if x ∈ s then w₂ x else 0)
  exact μ.expect_congr fun x => by rw [heq x]

lemma SubProbMeasure.withDensity_le {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hle : ∀ x, w₁ x ≤ w₂ x) {s : Set Ω} (hs : MeasurableSet s) :
    (μ.withDensity w₁ hw₁ hw₁0 hw₁1).prob s ≤ (μ.withDensity w₂ hw₂ hw₂0 hw₂1).prob s := by
  classical
  exact μ.expect_mono (measurable_ite_real hs hw₁ measurable_const)
    (measurable_ite_real hs hw₂ measurable_const) fun x => by
      split_ifs
      · exact hle x
      · exact le_rfl

lemma SubProbMeasure.withDensity_prod_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hle : ∀ x, w₁ x ≤ w₂ x) {A : Set (Ω × Ω')} (hA : MeasurableSet A) :
    ((μ.withDensity w₁ hw₁ hw₁0 hw₁1).prod ν).prob A ≤
      ((μ.withDensity w₂ hw₂ hw₂0 hw₂1).prod ν).prob A := by
  have h1 : Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ A}) := measurable_prod_slice ν hA
  -- Compare expectApprox term-by-term!
  refine ciSup_le fun m => le_trans ?_
    (le_ciSup ((μ.withDensity w₂ hw₂ hw₂0 hw₂1).expectApprox_bddAbove h1) m)
  unfold SubProbMeasure.expectApprox
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact μ.withDensity_le hw₁ hw₂ hw₁0 hw₁1 hw₂0 hw₂1 hle (measurable_real_iff.mp h1 _)

lemma SubProbMeasure.withDensity_const_mul {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) :
    (μ.withDensity (fun x => c * w x) (measurable_const_mul_real c hw)
      (fun x => mul_nonneg hc0 (hw0 x))
        (fun x => (mul_le_of_le_one_left (hw0 x) hc1).trans (hw1 x))).prob s =
      c * (μ.withDensity w hw hw0 hw1).prob s := by
  classical
  change μ.expect (fun x => if x ∈ s then c * w x else 0) =
    c * μ.expect (fun x => if x ∈ s then w x else 0)
  have heq : (fun x => if x ∈ s then c * w x else 0) = fun x => c * (if x ∈ s then w x else 0) := by
    ext x; split_ifs <;> ring
  rw [heq, μ.expect_const_mul_fun hc0 hc1 (measurable_ite_real hs hw measurable_const)
    (fun x => by split_ifs <;> [exact hw0 x; exact le_rfl])
    (fun x => by split_ifs <;> [exact hw1 x; exact zero_le_one])]

lemma SubProbMeasure.withDensity_prob_univ {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    (μ.withDensity w hw hw0 hw1).prob Set.univ = μ.expect w := by
  unfold SubProbMeasure.withDensity
  simp only [Set.mem_univ, ↓reduceIte]

lemma SubProbMeasure.withDensity_add_prob_univ_le {Ω : Type*} [MeasurableSpace Ω] (μ :
  SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hsum : ∀ x, w₁ x + w₂ x ≤ 1) :
    (μ.withDensity w₁ hw₁ hw₁0 hw₁1).prob Set.univ +
      (μ.withDensity w₂ hw₂ hw₂0 hw₂1).prob Set.univ ≤ 1 := by
  rw [μ.withDensity_prob_univ, μ.withDensity_prob_univ, ← μ.expect_add_fun hw₁ hw₂ hw₁0 hw₂0 hsum]
  exact le_trans (μ.expect_le_univ (measurable_add_real hw₁ hw₂)) μ.prob_univ_le_one

lemma SubProbMeasure.withDensity_const_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {A : Set (Ω × Ω')} (hA : MeasurableSet A) :
    ((μ.withDensity (fun x => c * w x) (measurable_const_mul_real c hw)
      (fun x => mul_nonneg hc0 (hw0 x))
        (fun x => (mul_le_of_le_one_left (hw0 x) hc1).trans (hw1 x))).prod ν).prob A =
      c * ((μ.withDensity w hw hw0 hw1).prod ν).prob A := by
  let μc := μ.withDensity (fun x => c * w x) (measurable_const_mul_real c hw)
    (fun x => mul_nonneg hc0 (hw0 x)) (fun x => (mul_le_of_le_one_left (hw0 x) hc1).trans (hw1 x))
  have hslice_m : Measurable (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ A}) :=
    SubProbMeasure.measurable_prod_slice ν hA
  have hterm : ∀ m : ℕ, SubProbMeasure.expectApprox μc
      (fun x => ν.prob {y | (x, y) ∈ A}) m =
      c * SubProbMeasure.expectApprox (μ.withDensity w hw hw0 hw1)
        (fun x => ν.prob {y | (x, y) ∈ A}) m := fun m => by
    unfold SubProbMeasure.expectApprox
    have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        μc.prob {x | (k : ℝ) / (2 : ℝ) ^ m < ν.prob {y | (x, y) ∈ A}} =
        c * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          (μ.withDensity w hw hw0 hw1).prob {x | (k : ℝ) / (2 : ℝ) ^ m <
            ν.prob {y | (x, y) ∈ A}} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ =>
        μ.withDensity_const_mul hc0 hc1 hw hw0 hw1 (measurable_real_iff.mp hslice_m _)
    rw [hsum]; ring
  have ht1 := μc.expectApprox_tendsto hslice_m
  have ht2 := ((μ.withDensity w hw hw0 hw1).expectApprox_tendsto hslice_m).const_mul c
  exact tendsto_nhds_unique ht1 (ht2.congr fun m => (hterm m).symm)

lemma SubProbEq.iidSubProb {Ω : Type*} [MeasurableSpace Ω] {μ ν : SubProbMeasure Ω}
    (h : SubProbEq μ ν) (n : ℕ) :
      SubProbEq (SubProbMeasure.iidSubProb μ n) (SubProbMeasure.iidSubProb ν n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact (SubProbMeasure.prod_congr h ih).map SubProbMeasure.measurable_finCons

/-! #### 5C.2 Fixed Univariate Marginal `rho0`, CDF `F0`, and Standardization `psi` -/

/-- Common raw univariate marginal `ρ₀ = Law(R * W)` for `R ~ Pareto(1)`, `W ~ logNormal1`. -/
noncomputable def rho0 : SubProbMeasure ℝ :=
  (pareto1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2)
    (measurable_mul_real measurable_fst measurable_snd)

lemma rho0_univ : rho0.prob Set.univ = 1 := by
  change (pareto1.prod logNormal1).prob Set.univ = 1
  rw [SubProbMeasure.prod_univ, pareto1_univ, logNormal1_univ, mul_one]

/-- Fixed univariate marginal CDF `F₀(x) = ρ₀((-∞, x])`. -/
noncomputable def F0 (x : ℝ) : ℝ := rho0.prob (Set.Iic x)

lemma F0_mono : Monotone F0 := fun _ _ hxy =>
  rho0.prob_mono (measurableSet_Iic_real _) (measurableSet_Iic_real _) (Set.Iic_subset_Iic.mpr hxy)

lemma F0_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : F0 x = 0 := by
  apply le_antisymm _ (rho0.prob_nonneg _)
  have hle : F0 x ≤ rho0.prob (Set.Iic 0) := F0_mono hx
  refine le_trans hle ?_
  change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | p.1 * p.2 ≤ 0} ≤ 0
  have hsub :
    {p : ℝ × ℝ | p.1 * p.2 ≤ 0} ⊆ Set.Iic (0 : ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    rintro ⟨r, w⟩ hrw
    simp only [Set.mem_ofPred_eq] at hrw
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, true_and]
    by_contra hnot; push Not at hnot
    linarith [mul_pos hnot.1 hnot.2]
  have hA_m : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ 0} :=
    (measurable_mul_real measurable_fst measurable_snd) (measurableSet_Iic_real 0)
  have hB1 : MeasurableSet (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_Iic_real 0).prod MeasurableSet.univ
  have hB2 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Iic (0 : ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_Iic_real 0)
  have h1 := le_trans ((pareto1.prod logNormal1).prob_mono hA_m (hB1.union hB2) hsub)
    ((pareto1.prod logNormal1).prob_union_le hB1 hB2)
  rw [SubProbMeasure.prod_rect _ _ (measurableSet_Iic_real 0) MeasurableSet.univ,
    SubProbMeasure.prod_rect _ _ MeasurableSet.univ (measurableSet_Iic_real 0)] at h1
  have hp0 : pareto1.prob (Set.Iic 0) = 0 := by rw [pareto1_Iic]; simp [paretoCDF]
  have hw0 : logNormal1.prob (Set.Iic 0) = 0 := by
    change stdNormal.prob {z : ℝ | rexp (z - 1 / 2) ≤ 0} = 0
    have hemp : {z : ℝ | rexp (z - 1 / 2) ≤ 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le];
        exact rexp_pos _
    rw [hemp, stdNormal.prob_empty]
  rw [hp0, hw0, zero_mul, mul_zero, add_zero] at h1
  exact h1

lemma one_sub_F0_eq_expect {x : ℝ} (hx : 0 < x) :
    1 - F0 x = stdNormal.expect (fun z => min 1 (rexp (z - 1 / 2) / x)) := by
  have hcompl : 1 - F0 x = rho0.prob (Set.Ioi x) := by
    have h := rho0.prob_compl (measurableSet_Iic_real x)
    have hset : (Set.Iic x)ᶜ = Set.Ioi x := by ext t; simp
    rw [hset, rho0_univ] at h; unfold F0; linarith
  rw [hcompl]
  change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | x < p.1 * p.2} = _
  have hcomm := SubProbMeasure.prod_comm pareto1 logNormal1 {p : ℝ × ℝ | x < p.2 * p.1}
    (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) x)
  change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | x < p.1 * p.2} =
    (logNormal1.prod pareto1).prob {p : ℝ × ℝ | x < p.2 * p.1} at hcomm
  rw [hcomm]
  change logNormal1.expect (fun w => pareto1.prob {r : ℝ | x < r * w}) = _
  rw [logNormal1, SubProbMeasure.expect_map]
  refine stdNormal.expect_congr fun z => ?_
  dsimp only [Function.comp_apply]
  have hw_pos : 0 < rexp (z - 1 / 2) := rexp_pos _
  have hset : {r : ℝ | x < r * rexp (z - 1 / 2)} = Set.Ioi (x / rexp (z - 1 / 2)) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
  rw [hset, pareto1_Ioi]
  rcases le_total 1 (x / rexp (z - 1 / 2)) with hle | hge
  · rw [max_eq_right hle]
    have hinv : rexp (z - 1 / 2) / x ≤ 1 := by rw [div_le_one hx]; exact (one_le_div hw_pos).mp hle
    rw [min_eq_right hinv]; field_simp [hx.ne', hw_pos.ne']
  · rw [max_eq_left hge, div_one]
    have hinv : 1 ≤ rexp (z - 1 / 2) / x := by rw [one_le_div hx]; exact (div_le_one hw_pos).mp hge
    rw [min_eq_left hinv]

lemma one_sub_F0_pos (x : ℝ) : 0 < 1 - F0 x := by
  by_cases hx : x ≤ 0
  · rw [F0_eq_zero_of_nonpos hx]; norm_num
  · push Not at hx
    rw [one_sub_F0_eq_expect hx]
    have hge : stdNormal.prob (Set.Ioi (rlog x + 1 / 2)) ≤
        stdNormal.expect (fun z => min 1 (rexp (z - 1 / 2) / x)) := by
      classical
      rw [← stdNormal.expect_indicator]
      refine stdNormal.expect_mono
        (measurable_ite_real (measurableSet_Ioi_real _) measurable_const measurable_const)
        (measurable_of_continuous_real (continuous_const.min
          ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x))) fun z => ?_
      by_cases hz : z ∈ Set.Ioi (rlog x + 1 / 2)
      · rw [ite_eq_left hz]
        have h1 : x ≤ rexp (z - 1 / 2) := by
          rw [← rexp_rlog hx]; exact rexp_strictMono.monotone (by linarith [Set.mem_Ioi.mp hz])
        rw [min_eq_left ((one_le_div hx).mpr h1)]
      · rw [ite_eq_right hz]
        exact le_min zero_le_one (div_nonneg (rexp_pos _).le hx.le)
    rw [stdNormal_Ioi] at hge
    linarith [normalCDF_lt_one (rlog x + 1 / 2)]

lemma F0_strictMonoOn : StrictMonoOn F0 (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ h12
  have hx₁_pos : 0 < x₁ := hx₁
  have hx₂_pos : 0 < x₂ := hx₂
  suffices h : 1 - F0 x₂ < 1 - F0 x₁ by linarith
  rw [one_sub_F0_eq_expect hx₁_pos, one_sub_F0_eq_expect hx₂_pos]
  let f1 : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / x₁)
  let f2 : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / x₂)
  have hf1_m : Measurable f1 := measurable_of_continuous_real
    (continuous_const.min
      ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x₁))
  have hf2_m : Measurable f2 := measurable_of_continuous_real
    (continuous_const.min
      ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x₂))
  let a : ℝ := rlog x₁ - 1 / 2
  let b : ℝ := rlog x₁ + 1 / 2
  have ha_def : a = rlog x₁ - 1 / 2 := rfl
  have hb_def : b = rlog x₁ + 1 / 2 := rfl
  let δ : ℝ := min (1 / 2) (rexp (a - 1 / 2) * (1 / x₁ - 1 / x₂))
  have hδ_pos : 0 < δ := lt_min (by
    norm_num) (mul_pos (rexp_pos _) (sub_pos.mpr (one_div_lt_one_div_of_lt hx₁_pos h12)))
  classical
  let bump : ℝ → ℝ := fun z => if z ∈ Set.Ioo a b then δ else 0
  have hbump_m : Measurable bump :=
    measurable_ite_real (measurableSet_Ioo_real a b) measurable_const measurable_const
  have hle : ∀ z : ℝ, f2 z + bump z ≤ f1 z := fun z => by
    by_cases hz : z ∈ Set.Ioo a b
    · rw [show bump z = δ from ite_eq_left hz]
      have hlt1 : rexp (z - 1 / 2) < x₁ := by
        rw [← rexp_rlog hx₁_pos]; exact rexp_strictMono (by linarith [hz.2, hb_def])
      have hlt2 : rexp (z - 1 / 2) < x₂ := lt_trans hlt1 h12
      have hge_a : rexp (a - 1 / 2) ≤ rexp (z - 1 / 2) := rexp_strictMono.monotone (by
        linarith [hz.1])
      have hf1z : f1 z = rexp (z - 1 / 2) / x₁ := min_eq_right ((div_le_one hx₁_pos).mpr hlt1.le)
      have hf2z : f2 z = rexp (z - 1 / 2) / x₂ := min_eq_right ((div_le_one hx₂_pos).mpr hlt2.le)
      rw [hf1z, hf2z]
      have hdiff : rexp (z - 1 / 2) / x₁ - rexp (z - 1 / 2) / x₂ =
        rexp (z - 1 / 2) * (1 / x₁ - 1 / x₂) := by ring
      have hδ_le : δ ≤ rexp (a - 1 / 2) * (1 / x₁ - 1 / x₂) := min_le_right _ _
      have hmul :=
        mul_le_mul_of_nonneg_right hge_a (sub_nonneg.mpr (one_div_le_one_div_of_le hx₁_pos h12.le))
      linarith
    · rw [show bump z = 0 from ite_eq_right hz, add_zero]
      exact min_le_min_left 1 (div_le_div_of_nonneg_left (rexp_pos _).le hx₁_pos h12.le)
  have hsum1 : ∀ z : ℝ, f2 z + bump z ≤ 1 := fun z => le_trans (hle z) (min_le_left _ _)
  have hexp_le := stdNormal.expect_mono (measurable_add_real hf2_m hbump_m) hf1_m hle
  rw [stdNormal.expect_add_fun hf2_m hbump_m
    (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hx₂_pos.le))
    (fun z => by simp only [bump]; split_ifs <;> [exact hδ_pos.le; exact le_rfl]) hsum1] at hexp_le
  have hbump_eq : stdNormal.expect bump = δ * (normalCDF b - normalCDF a) := by
    have h1 : bump = fun z => δ * (if z ∈ Set.Ioo a b then (1 : ℝ) else 0) := by
      ext z; simp only [bump]; split_ifs <;> ring
    rw [h1, stdNormal.expect_const_mul_fun hδ_pos.le (le_trans (min_le_left _ _) (by norm_num))
      (measurable_ite_real (measurableSet_Ioo_real a b) measurable_const measurable_const)
      (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
      stdNormal.expect_indicator, stdNormal_Ioo (by linarith [ha_def, hb_def] : a ≤ b)]
  have hpos_bump : 0 < stdNormal.expect bump := by
    rw [hbump_eq];
      exact mul_pos hδ_pos (sub_pos.mpr (normalCDF_strictMono (by linarith [ha_def, hb_def])))
  linarith

lemma abs_min_one_div_sub_le {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    |min 1 (a / y) - min 1 (a / x)| ≤ |y - x| / min x y := by
  have hstep : ∀ u v : ℝ, 0 < u → u ≤ v →
      0 ≤ min 1 (a / u) - min 1 (a / v) ∧ min 1 (a / u) - min 1 (a / v) ≤ (v - u) / u := by
    intro u v hu huv
    have hv : 0 < v := lt_of_lt_of_le hu huv
    have hle : a / v ≤ a / u := div_le_div_of_nonneg_left ha hu huv
    refine ⟨sub_nonneg.mpr (min_le_min_left 1 hle), ?_⟩
    by_cases h1 : 1 ≤ a / v
    · rw [min_eq_left h1, min_eq_left (le_trans h1 hle), sub_self]; exact div_nonneg (by
        linarith) hu.le
    · push Not at h1
      rw [min_eq_right h1.le]
      by_cases h2 : a / u ≤ 1
      · rw [min_eq_right h2]
        have hdiff : a / u - a / v = (a / v) * ((v - u) / u) := by field_simp [hu.ne', hv.ne']
        rw [hdiff]
        have := mul_le_mul_of_nonneg_right h1.le (div_nonneg (sub_nonneg.mpr huv) hu.le)
        linarith
      · push Not at h2
        rw [min_eq_left h2.le]
        have ha_gt : u < a := (one_lt_div hu).mp h2
        have hdiff : 1 - a / v = (v - a) / v := by field_simp [hv.ne']
        rw [hdiff]
        calc (v - a) / v ≤ (v - u) / v := div_le_div_of_nonneg_right (by linarith) hv.le
          _ ≤ (v - u) / u := div_le_div_of_nonneg_left (by linarith) hu huv
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, hup⟩ := hstep x y hx hxy
    rw [abs_sub_comm, abs_of_nonneg h0, min_eq_left hxy, abs_of_nonneg (by linarith)]
    exact hup
  · obtain ⟨h0, hup⟩ := hstep y x hy hyx
    rw [abs_of_nonneg h0, min_eq_right hyx, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hup

lemma F0_continuous : Continuous F0 := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · -- x < 0: F0 = 0 on (-∞, 0]
    refine ⟨-x / 2, by linarith, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy0 : y ≤ 0 := by linarith [(abs_lt.mp hy).2]
    rw [F0_eq_zero_of_nonpos hx_neg.le, F0_eq_zero_of_nonpos hy0, sub_self, abs_zero]
    exact hε
  · -- x = 0: F0 y ≤ normalCDF (rlog y + 1/2) → 0 as y → 0+!
    obtain ⟨M, hM⟩ := eventually_atBot.mp ((tendsto_order.mp normalCDF_tendsto_atBot).2 ε hε)
    refine ⟨rexp (M - 1 / 2), rexp_pos _, fun y hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq, F0_eq_zero_of_nonpos le_rfl, sub_zero]
    by_cases hy0 : y ≤ 0
    · rw [F0_eq_zero_of_nonpos hy0, abs_zero]; exact hε
    · push Not at hy0
      have hylt : y < rexp (M - 1 / 2) := (abs_lt.mp hy).2
      have hlog : rlog y < M - 1 / 2 := by
        rw [← rlog_rexp (M - 1 / 2)]
        exact rlog_strictMonoOn (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr (rexp_pos _)) hylt
      have hge : 1 - normalCDF (rlog y + 1 / 2) ≤ 1 - F0 y := by
        rw [one_sub_F0_eq_expect hy0, ← stdNormal_Ioi]
        classical
        rw [← stdNormal.expect_indicator]
        refine stdNormal.expect_mono
          (measurable_ite_real (measurableSet_Ioi_real _) measurable_const measurable_const)
          (measurable_of_continuous_real (continuous_const.min
            ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const y))) fun z => ?_
        by_cases hz : z ∈ Set.Ioi (rlog y + 1 / 2)
        · rw [ite_eq_left hz]
          have h1 : y ≤ rexp (z - 1 / 2) := by
            rw [← rexp_rlog hy0]; exact rexp_strictMono.monotone (by linarith [Set.mem_Ioi.mp hz])
          rw [min_eq_left ((one_le_div hy0).mpr h1)]
        · rw [ite_eq_right hz]; exact le_min zero_le_one (div_nonneg (rexp_pos _).le hy0.le)
      have hF0_nn : 0 ≤ F0 y := rho0.prob_nonneg _
      rw [abs_of_nonneg hF0_nn]
      have hlt_eps : normalCDF (rlog y + 1 / 2) < ε := hM (rlog y + 1 / 2) (by linarith)
      linarith
  · -- x > 0: local Lipschitz |F0 y - F0 x| ≤ |y - x| / (x / 2)!
    refine ⟨min (x / 2) (ε * (x / 2)), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hlt1 : |y - x| < x / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hlt2 : |y - x| < ε * (x / 2) := lt_of_lt_of_le hy (min_le_right _ _)
    have hy_gt : x / 2 < y := by linarith [(abs_lt.mp hlt1).1]
    have hy_pos : 0 < y := by linarith
    have hmin_ge : x / 2 ≤ min x y := le_min (by linarith) hy_gt.le
    let fx : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / x)
    let fy : ℝ → ℝ := fun z => min 1 (rexp (z - 1 / 2) / y)
    have hfx_m : Measurable fx := measurable_of_continuous_real
      (continuous_const.min
        ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const x))
    have hfy_m : Measurable fy := measurable_of_continuous_real
      (continuous_const.min
        ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const y))
    have hpw : ∀ z : ℝ, |fy z - fx z| ≤ |y - x| / (x / 2) := fun z =>
      le_trans (abs_min_one_div_sub_le (rexp_pos _).le hx_pos hy_pos)
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin_ge)
    have hdiff_eq : F0 y - F0 x = stdNormal.expect fx - stdNormal.expect fy := by
      have h1 := one_sub_F0_eq_expect hx_pos
      have h2 := one_sub_F0_eq_expect hy_pos
      linarith
    rw [hdiff_eq]
    have habs_le : |stdNormal.expect fx - stdNormal.expect fy| ≤ |y - x| / (x / 2) := by
      rw [abs_le]; constructor
      · have h := stdNormal.expect_add_const_le (ε := |y - x| / (x / 2)) hfy_m hfx_m (by positivity)
          (fun z => by linarith [(abs_le.mp (hpw z)).2])
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hy_pos.le))
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hx_pos.le))
          (fun z => min_le_left _ _)
        rw [stdNormal_univ, mul_one] at h; linarith
      · have h := stdNormal.expect_add_const_le (ε := |y - x| / (x / 2)) hfx_m hfy_m (by positivity)
          (fun z => by linarith [(abs_le.mp (hpw z)).1])
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hx_pos.le))
          (fun z => le_min zero_le_one (div_nonneg (rexp_pos _).le hy_pos.le))
          (fun z => min_le_left _ _)
        rw [stdNormal_univ, mul_one] at h; linarith
    have hlt_eps : |y - x| / (x / 2) < ε := (div_lt_iff₀ (by positivity)).mpr hlt2
    linarith

lemma F0_tail_tendsto : Tendsto (fun x : ℝ => x * (1 - F0 x)) atTop (𝓝 1) := by
  have h1 := pareto_prod_logNormal1_tail_tendsto (c := 1) one_pos
  simp only [mul_one, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcompl : 1 - F0 x = rho0.prob (Set.Ioi x) := by
    have h := rho0.prob_compl (measurableSet_Iic_real x)
    have hset : (Set.Iic x)ᶜ = Set.Ioi x := by ext t; simp
    rw [hset, rho0_univ] at h; unfold F0; linarith
  rw [hcompl]
  rfl

lemma F0_tendsto_atTop : Tendsto F0 atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => 1 - F0 x) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ => x⁻¹ * (x * (1 - F0 x))) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul F0_tail_tendsto
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  simpa using h

/-- Exact Pareto marginal standardization transform `ψ(x) = 1 / (1 - F₀(x))`. -/
noncomputable def psi (x : ℝ) : ℝ := 1 / (1 - F0 x)

lemma psi_continuous : Continuous psi :=
  continuous_const.div (continuous_const.sub F0_continuous) fun x => (one_sub_F0_pos x).ne'

lemma psi_eq_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi x = 1 := by
  simp [psi, F0_eq_zero_of_nonpos hx]

lemma psi_strictMonoOn : StrictMonoOn psi (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold psi
  exact one_div_lt_one_div_of_lt (one_sub_F0_pos y) (by linarith [F0_strictMonoOn hx hy hxy])

lemma psi_pos_of_pos {x : ℝ} (hx : 0 < x) : 1 < psi x := by
  have hF0_pos : 0 < F0 x := by
    have h1 := F0_strictMonoOn (Set.mem_Ioi.mpr (by linarith : 0 < x / 2)) (Set.mem_Ioi.mpr hx) (by
      linarith)
    have h0 : 0 ≤ F0 (x / 2) := rho0.prob_nonneg _
    linarith
  unfold psi
  rw [one_lt_div (one_sub_F0_pos x)]
  linarith

lemma psi_div_id_tendsto_one : Tendsto (fun x : ℝ => psi x / x) atTop (𝓝 1) := by
  have h := F0_tail_tendsto.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [psi]
  field_simp [hx.ne', (one_sub_F0_pos x).ne']

/-- Pushing `rho0` forward by `psi` produces the EXACT standard `pareto1` measure! -/
lemma rho0_map_psi_eq_pareto1 :
    SubProbEq (rho0.map psi (measurable_of_continuous_real psi_continuous)) pareto1 := by
  refine SubProbMeasure.ext_of_Iic (rho0_univ.trans pareto1_univ.symm) fun t => ?_
  rw [pareto1_Iic]
  change rho0.prob {x : ℝ | psi x ≤ t} = paretoCDF t
  by_cases ht : t ≤ 1
  · rw [paretoCDF, ite_eq_left ht]
    have hsub : {x : ℝ | psi x ≤ t} ⊆ Set.Iic 0 := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Set.mem_Iic]
      by_contra hpos; push Not at hpos
      linarith [psi_pos_of_pos hpos]
    exact le_antisymm
      (le_trans
      (rho0.prob_mono (measurable_of_continuous_real psi_continuous (measurableSet_Iic_real t))
      (measurableSet_Iic_real 0) hsub) (F0_eq_zero_of_nonpos le_rfl).le) (rho0.prob_nonneg _)
  · push Not at ht
    rw [paretoCDF, ite_eq_right (not_le.mpr ht)]
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have hval_lt1 : 1 - 1 / t < 1 := by linarith [div_pos one_pos ht_pos]
    obtain ⟨B, hB⟩ :=
      eventually_atTop.mp ((tendsto_order.mp F0_tendsto_atTop).1 (1 - 1 / t) hval_lt1)
    let M := max B 1
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
    have hFM : 1 - 1 / t ≤ F0 M := (hB M (le_max_left _ _)).le
    have hF0_0 : F0 0 = 0 := F0_eq_zero_of_nonpos le_rfl
    have htarget_mem : 1 - 1 / t ∈ Set.Icc (F0 0) (F0 M) :=
      ⟨by rw [hF0_0]; exact sub_nonneg.mpr ((div_le_one ht_pos).mpr ht.le), hFM⟩
    obtain ⟨x_t, hx_mem, hx_eq⟩ :=
      intermediate_value_Icc hM_nn F0_continuous.continuousOn htarget_mem
    have hxt_pos : 0 < x_t := by
      by_contra hle; push Not at hle
      rw [F0_eq_zero_of_nonpos hle] at hx_eq
      have h1t : 1 / t < 1 := (div_lt_one ht_pos).mpr ht
      linarith
    have hset : {x : ℝ | psi x ≤ t} = Set.Iic x_t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      have hiff_F : psi x ≤ t ↔ F0 x ≤ 1 - 1 / t := by
        unfold psi
        rw [div_le_iff₀ (one_sub_F0_pos x)]
        constructor
        · intro h
          have := (div_le_iff₀ ht_pos).mpr (by linarith : 1 ≤ (1 - F0 x) * t)
          linarith
        · intro h
          have h1 : 1 / t ≤ 1 - F0 x := by linarith
          have := (div_le_iff₀ ht_pos).mp h1
          linarith
      rw [hiff_F, ← hx_eq]
      constructor
      · intro hF
        by_contra hgt; push Not at hgt
        linarith
          [F0_strictMonoOn (Set.mem_Ioi.mpr hxt_pos) (Set.mem_Ioi.mpr (lt_trans hxt_pos hgt)) hgt]
      · intro hle; exact F0_mono hle
    rw [hset]
    exact hx_eq

/-- Coordinatewise standardization map `Ψ(v)_j = ψ(v_j)` on `ℝ^d`. -/
noncomputable def Psi {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ := fun j => psi (v j)

lemma measurable_Psi {d : ℕ} : Measurable (Psi (d := d)) :=
  measurable_pi_iff.mpr fun j =>
    (measurable_of_continuous_real psi_continuous).comp (measurable_pi_apply j)

/-- Radial-spectral scaling map `(r, w) ↦ (r * w_j)_j`. -/
def scaleVec {d : ℕ} (p : ℝ × (Fin d → ℝ)) : Fin d → ℝ := fun j => p.1 * p.2 j

lemma measurable_scaleVec {d : ℕ} : Measurable (scaleVec (d := d)) :=
  measurable_pi_iff.mpr fun j =>
    measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)

/-! #### 5C.3 Unified Exact-Pareto Family `pEta` & `qEta`, Exact Margins & Common-Minorant Bound
-/

/-- Pre-standardized radial mixture `P_η`: with radial probability `1 - η(r)` draw `W ~ ν₀`,
with probability `η(r)` draw `W ~ ν₁`, and output `r • W`. -/
noncomputable def pEta {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) : SubProbMeasure (Fin d → ℝ) :=
  let μ0 := ((pareto1.withDensity (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
    (fun r => sub_nonneg.mpr (hη1 r)) (fun r =>
      by linarith [hη0 r])).prod (nu0 d)).map scaleVec measurable_scaleVec
  let μ1 := ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).map scaleVec measurable_scaleVec
  μ0.add μ1 (by
    change ((pareto1.withDensity (fun r => 1 - η r) _ _ _).prod (nu0 d)).prob Set.univ +
      ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob Set.univ ≤ 1
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one, mul_one]
    exact pareto1.withDensity_add_prob_univ_le _ _ _ _ _ _ fun r => by linarith)

/-- Standardized radial mixture `Q_η = Ψ_* P_η`, possessing EXACT standard `Pareto(1)` univariate
margins! -/
noncomputable def qEta {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) : SubProbMeasure (Fin d → ℝ) :=
  (pEta hd η hη_m hη0 hη1).map Psi measurable_Psi

lemma P_eta_marginal_rho0 {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) (j : Fin d) :
    SubProbEq ((pEta hd η hη_m hη0 hη1).map (fun v => v j) (measurable_pi_apply j)) rho0 := by
  let w0 : ℝ → ℝ := fun r => 1 - η r
  have hw0_m : Measurable w0 := measurable_sub_real measurable_const hη_m
  have hw0_0 : ∀ r, 0 ≤ w0 r := fun r => sub_nonneg.mpr (hη1 r)
  have hw0_1 : ∀ r, w0 r ≤ 1 := fun r => by simp only [w0]; linarith [hη0 r]
  let ρw0 := pareto1.withDensity w0 hw0_m hw0_0 hw0_1
  let ρw1 := pareto1.withDensity η hη_m hη0 hη1
  have hsum_w : ρw0.prob Set.univ + ρw1.prob Set.univ ≤ 1 :=
    pareto1.withDensity_add_prob_univ_le hw0_m hη_m hw0_0 hw0_1 hη0 hη1 fun r => by simp [w0]
  have hρ_sum : SubProbEq (ρw0.add ρw1 hsum_w) pareto1 := by
    refine (pareto1.withDensity_add hw0_m hη_m hw0_0 hw0_1 hη0 hη1 (fun r =>
      by simp [w0]) hsum_w).trans ?_
    exact (pareto1.withDensity_congr _ measurable_const _ _ (fun _ => zero_le_one) (fun _ => le_rfl)
      (fun r => by simp [w0])).trans pareto1.withDensity_one
  have hmul_m : Measurable (fun p : ℝ × ℝ => p.1 * p.2) :=
    measurable_mul_real measurable_fst measurable_snd
  have hcomp0 : SubProbEq (((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map
        (fun v => v j) (measurable_pi_apply j))
      ((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) := by
    refine (SubProbMeasure.map_comp _ _ _).trans ?_
    have hfun : ∀ p : ℝ × (Fin d → ℝ), ((fun v : Fin d → ℝ => v j) ∘ scaleVec) p =
        ((fun q : ℝ × ℝ => q.1 * q.2) ∘ Prod.map id (fun w : Fin d → ℝ => w j)) p := fun p => rfl
    refine (SubProbMeasure.map_congr _ _
      (hmul_m.comp (measurable_id.prodMap (measurable_pi_apply j))) hfun).trans ?_
    refine (SubProbMeasure.map_comp _ (measurable_id.prodMap (measurable_pi_apply j))
      hmul_m).symm.trans ?_
    have hpm := (SubProbMeasure.prod_map ρw0 (nu0 d) measurable_id (measurable_pi_apply j)).symm
    have hc :=
      SubProbMeasure.prod_congr (μ₁ := ρw0.map id measurable_id) (μ₂ :=
      ρw0) (fun _ _ => rfl) (nu0_marginal d j)
    exact (hpm.trans hc).map hmul_m
  have hcomp1 : SubProbEq (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map
        (fun v => v j) (measurable_pi_apply j))
      ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) := by
    refine (SubProbMeasure.map_comp _ _ _).trans ?_
    have hfun : ∀ p : ℝ × (Fin d → ℝ), ((fun v : Fin d → ℝ => v j) ∘ scaleVec) p =
        ((fun q : ℝ × ℝ => q.1 * q.2) ∘ Prod.map id (fun w : Fin d → ℝ => w j)) p := fun p => rfl
    refine (SubProbMeasure.map_congr _ _
      (hmul_m.comp (measurable_id.prodMap (measurable_pi_apply j))) hfun).trans ?_
    refine (SubProbMeasure.map_comp _ (measurable_id.prodMap (measurable_pi_apply j))
      hmul_m).symm.trans ?_
    have hpm := (SubProbMeasure.prod_map ρw1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
    have hc :=
      SubProbMeasure.prod_congr (μ₁ := ρw1.map id measurable_id) (μ₂ :=
      ρw1) (fun _ _ => rfl) (nu1_marginal hd j)
    exact (hpm.trans hc).map hmul_m
  have hsum_prod : (ρw0.prod logNormal1).prob Set.univ + (ρw1.prod logNormal1).prob Set.univ ≤ 1 :=
    by
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, logNormal1_univ, mul_one, mul_one];
      exact hsum_w
  have hsum_m : ((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).prob Set.univ +
      ((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).prob Set.univ ≤ 1 := by
    change ((ρw0.prod (nu0 d)).prob Set.univ) + ((ρw1.prod (nu1 hd)).prob Set.univ) ≤ 1
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one, mul_one]
    exact hsum_w
  have hs1 : SubProbEq ((pEta hd η hη_m hη0 hη1).map (fun v => v j) (measurable_pi_apply j))
      ((((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map (fun v =>
        v j) (measurable_pi_apply j)).add
       (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map (fun v =>
         v j) (measurable_pi_apply j))
       hsum_m) :=
    SubProbMeasure.map_add ((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec)
      ((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec) hsum_m (measurable_pi_apply j)
  have hsum_m' :
    (((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map (fun v =>
    v j) (measurable_pi_apply j)).prob Set.univ +
      (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map (fun v =>
        v j) (measurable_pi_apply j)).prob Set.univ ≤ 1 :=
    hsum_m
  have hsum_prod' : ((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).prob Set.univ +
      ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).prob Set.univ ≤ 1 :=
    hsum_prod
  have hs2 : SubProbEq
      ((((ρw0.prod (nu0 d)).map scaleVec measurable_scaleVec).map (fun v =>
        v j) (measurable_pi_apply j)).add
       (((ρw1.prod (nu1 hd)).map scaleVec measurable_scaleVec).map (fun v =>
         v j) (measurable_pi_apply j)) hsum_m)
      (((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).add
       ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) hsum_prod) :=
    SubProbEq.add (h1 := hsum_m') (h2 := hsum_prod') hcomp0 hcomp1
  have hs3 : SubProbEq
      (((ρw0.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m).add
       ((ρw1.prod logNormal1).map (fun p : ℝ × ℝ => p.1 * p.2) hmul_m) hsum_prod)
      (((ρw0.prod logNormal1).add (ρw1.prod logNormal1) hsum_prod).map (fun p : ℝ × ℝ =>
        p.1 * p.2) hmul_m) :=
    (SubProbMeasure.map_add (ρw0.prod logNormal1) (ρw1.prod logNormal1) hsum_prod hmul_m).symm
  have hs4 : SubProbEq
      (((ρw0.prod logNormal1).add (ρw1.prod logNormal1) hsum_prod).map (fun p : ℝ × ℝ =>
        p.1 * p.2) hmul_m)
      rho0 :=
    ((SubProbMeasure.add_prod ρw0 ρw1 logNormal1 hsum_w hsum_prod).symm.trans
      (SubProbMeasure.prod_congr hρ_sum (fun _ _ => rfl))).map hmul_m
  exact hs1.trans (hs2.trans (hs3.trans hs4))

lemma Q_eta_marginal_pareto1 {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) (j : Fin d) :
    SubProbEq ((qEta hd η hη_m hη0 hη1).map (fun v => v j) (measurable_pi_apply j)) pareto1 := by
  have hpsi_m : Measurable psi := measurable_of_continuous_real psi_continuous
  refine (SubProbMeasure.map_comp _ _ _).trans ?_
  have hfun : ∀ v : Fin d → ℝ, ((fun u : Fin d → ℝ => u j) ∘ Psi) v = (psi ∘ fun v => v j) v :=
    fun _ => rfl
  refine (SubProbMeasure.map_congr _ _ (hpsi_m.comp (measurable_pi_apply j)) hfun).trans ?_
  refine (SubProbMeasure.map_comp _ (measurable_pi_apply j) hpsi_m).symm.trans ?_
  exact ((P_eta_marginal_rho0 hd η hη_m hη0 hη1 j).map hpsi_m).trans rho0_map_psi_eq_pareto1

lemma Q_eta_univ {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) :
    (qEta hd η hη_m hη0 hη1).prob Set.univ = 1 := by
  have h := Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 ⟨0, by omega⟩ Set.univ MeasurableSet.univ
  simpa [SubProbMeasure.map, pareto1_univ] using h

lemma Q_eta_hasContinuousMargins {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) :
    HasContinuousMargins (qEta hd η hη_m hη0 hη1) := by
  refine ⟨Q_eta_univ hd η hη_m hη0 hη1, fun j => ?_⟩
  have heq : marginalCDF (qEta hd η hη_m hη0 hη1) j = paretoCDF := by
    ext t
    have h := Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 j (Set.Iic t) (measurableSet_Iic_real t)
    rw [pareto1_Iic] at h
    exact h
  rw [heq]; exact paretoCDF_continuous

/-- Under `qEta`, the marginally standardized vector `U = standardizedVec (qEta ...) X`
equals `X` a.s., so `qEta.map (standardizedVec qEta)` equals `qEta` identically! -/
lemma Q_eta_standardized_eq {d : ℕ} (hd : 2 ≤ d) (η : ℝ → ℝ) (hη_m : Measurable η)
    (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1) :
    SubProbEq ((qEta hd η hη_m hη0 hη1).map (standardizedVec (qEta hd η hη_m hη0 hη1))
      (measurable_standardizedVec (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)))
      (qEta hd η hη_m hη0 hη1) := by
  let Q := qEta hd η hη_m hη0 hη1
  let G : Set (Fin d → ℝ) := {v | ∀ j : Fin d, 1 < v j}
  have hG_m : MeasurableSet G := by
    have : G = ⋂ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi 1 := by ext v; simp [G]
    rw [this]; exact MeasurableSet.iInter fun j =>
      (measurable_pi_apply j) (measurableSet_Ioi_real 1)
  have hGc0 : Q.prob Gᶜ = 0 := by
    have hcompl : Gᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin d)), {v : Fin d → ℝ | v j ≤ 1} := by
      ext v; simp [G]
    rw [hcompl]
    have hle := Q.prob_finset_biUnion_le Finset.univ (f := fun j => {v : Fin d → ℝ | v j ≤ 1})
      (fun j _ => by
        change MeasurableSet ((fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic 1)
        exact (measurable_pi_apply j) (measurableSet_Iic_real 1))
    have hsum0 : ∑ j : Fin d, Q.prob {v : Fin d → ℝ | v j ≤ 1} = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have h := Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 j (Set.Iic 1) (measurableSet_Iic_real 1)
        change Q.prob {v : Fin d → ℝ | v j ≤ 1} = pareto1.prob (Set.Iic 1) at h
        rw [pareto1_Iic] at h; simpa [paretoCDF] using h
    exact le_antisymm (by linarith) (Q.prob_nonneg _)
  have hstd_id : ∀ v ∈ G, standardizedVec Q v = v := fun v hv => by
    ext j
    unfold standardizedVec
    have hmarg : marginalCDF Q j (v j) = paretoCDF (v j) := by
      have h :=
        Q_eta_marginal_pareto1 hd η hη_m hη0 hη1 j (Set.Iic (v j)) (measurableSet_Iic_real _)
      rwa [pareto1_Iic] at h
    have hv1 : 1 < v j := hv j
    have hv0 : 0 < v j := lt_trans zero_lt_one hv1
    rw [hmarg, paretoCDF, ite_eq_right (not_le.mpr hv1)]
    field_simp [hv0.ne']; ring
  intro A hA
  change Q.prob (standardizedVec Q ⁻¹' A) = Q.prob A
  have hA1 := (measurable_standardizedVec (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)) hA
  have hdrop : ∀ S : Set (Fin d → ℝ), MeasurableSet S → Q.prob S = Q.prob (S ∩ G) := fun S hS => by
    have hsplit : S = (S ∩ G) ∪ (S ∩ Gᶜ) := by
      ext v; by_cases hv : v ∈ G <;> simp
    have hdisj : Disjoint (S ∩ G) (S ∩ Gᶜ) := by
      rw [Set.disjoint_left]; rintro v ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
    have h0 : Q.prob (S ∩ Gᶜ) = 0 :=
      le_antisymm
        (le_trans (Q.prob_mono (hS.inter hG_m.compl) hG_m.compl Set.inter_subset_right) hGc0.le)
        (Q.prob_nonneg _)
    calc Q.prob S = Q.prob ((S ∩ G) ∪ (S ∩ Gᶜ)) := congrArg Q.prob hsplit
      _ = Q.prob (S ∩ G) + Q.prob (S ∩ Gᶜ) :=
        Q.prob_union (hS.inter hG_m) (hS.inter hG_m.compl) hdisj
      _ = Q.prob (S ∩ G) := by linarith
  rw [hdrop _ hA1, hdrop A hA]
  congr 1; ext v; simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩; rw [hstd_id v h2] at h1; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rwa [hstd_id v h2], h2⟩

/-- **Common-Minorant Bound for `qEta`:** if `η₁` and `η₂` agree on `(-∞, R)` (`1 ≤ R`), then for
every `n` and every measurable `[0, 1]`-valued test `φ`,
`|E_{(qEta η₁)^n}[φ] - E_{(qEta η₂)^n}[φ]| ≤ n / R`! -/
theorem Q_eta_iid_minorant_bound {d : ℕ} (hd : 2 ≤ d)
    {η₁ η₂ : ℝ → ℝ} (hη₁_m : Measurable η₁) (hη₁_0 : ∀ r, 0 ≤ η₁ r) (hη₁_1 : ∀ r, η₁ r ≤ 1)
    (hη₂_m : Measurable η₂) (hη₂_0 : ∀ r, 0 ≤ η₂ r) (hη₂_1 : ∀ r, η₂ r ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hagree : ∀ r < R, η₁ r = η₂ r)
    (n : ℕ) {φ : (Fin n → Fin d → ℝ) → ℝ} (hφ : Measurable φ) :
    |(SubProbMeasure.iidSubProb (qEta hd η₁ hη₁_m hη₁_0 hη₁_1) n).expect φ -
     (SubProbMeasure.iidSubProb (qEta hd η₂ hη₂_m hη₂_0 hη₂_1) n).expect φ| ≤ (n : ℝ) / R := by
  classical
  -- Decompose any qEta η into low-R piece (r < R) + high-R piece (R ≤ r)!
  let Ilow : Set ℝ := Set.Iio R
  let Ihi : Set ℝ := Set.Ici R
  have hIlow_m : MeasurableSet Ilow := measurableSet_Iio_real R
  have hIhi_m : MeasurableSet Ihi := measurableSet_Ici_real R
  let mkPart : (η : ℝ → ℝ) → Measurable η → (∀ r, 0 ≤ η r) → (∀ r, η r ≤ 1) →
      (S : Set ℝ) → MeasurableSet S → SubProbMeasure (Fin d → ℝ) :=
    fun η hη_m hη0 hη1 S hS =>
      let w0 : ℝ → ℝ := fun r => if r ∈ S then 1 - η r else 0
      let w1 : ℝ → ℝ := fun r => if r ∈ S then η r else 0
      have hw0_m : Measurable w0 :=
        measurable_ite_real hS (measurable_sub_real measurable_const hη_m) measurable_const
      have hw1_m : Measurable w1 := measurable_ite_real hS hη_m measurable_const
      have hw0_0 : ∀ r, 0 ≤ w0 r :=
        fun r => by simp only [w0]; split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl]
      have hw0_1 : ∀ r, w0 r ≤ 1 :=
        fun r => by simp only [w0]; split_ifs <;> [linarith [hη0 r]; exact zero_le_one]
      have hw1_0 : ∀ r, 0 ≤ w1 r :=
        fun r => by simp only [w1]; split_ifs <;> [exact hη0 r; exact le_rfl]
      have hw1_1 : ∀ r, w1 r ≤ 1 :=
        fun r => by simp only [w1]; split_ifs <;> [exact hη1 r; exact zero_le_one]
      let m0 :=
        ((pareto1.withDensity w0 hw0_m hw0_0 hw0_1).prod (nu0 d)).map scaleVec measurable_scaleVec
      let m1 :=
        ((pareto1.withDensity w1 hw1_m hw1_0 hw1_1).prod (nu1 hd)).map scaleVec measurable_scaleVec
      (m0.add m1 (by
        change ((pareto1.withDensity w0 hw0_m hw0_0 hw0_1).prod (nu0 d)).prob Set.univ +
          ((pareto1.withDensity w1 hw1_m hw1_0 hw1_1).prod (nu1 hd)).prob Set.univ ≤ 1
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one,
          mul_one]
        exact pareto1.withDensity_add_prob_univ_le hw0_m hw1_m hw0_0 hw0_1 hw1_0 hw1_1
          fun r => by simp only [w0, w1]; split_ifs <;> norm_num)).map Psi measurable_Psi
  have hmk_univ : ∀ (η : ℝ → ℝ) (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
      (S : Set ℝ) (hS : MeasurableSet S),
      (mkPart η hη_m hη0 hη1 S hS).prob Set.univ = pareto1.prob S := by
    intro η hη_m hη0 hη1 S hS
    change ((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob Set.univ +
      ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob Set.univ = pareto1.prob S
    rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu0_univ, nu1_univ, mul_one, mul_one,
      pareto1.withDensity_prob_univ, pareto1.withDensity_prob_univ]
    rw [← pareto1.expect_add_fun
      (measurable_ite_real hS (measurable_sub_real measurable_const hη_m) measurable_const)
      (measurable_ite_real hS hη_m measurable_const)
      (fun r => by split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl])
      (fun r => by split_ifs <;> [exact hη0 r; exact le_rfl])
      (fun r => by split_ifs <;> norm_num)]
    have h1 : (fun r => (if r ∈ S then 1 - η r else 0) + (if r ∈ S then η r else 0)) =
        fun r => if r ∈ S then (1 : ℝ) else 0 := by ext r; split_ifs <;> ring
    rw [h1, pareto1.expect_indicator]
  have hdecomp : ∀ (η : ℝ → ℝ) (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
      (hs : (mkPart η hη_m hη0 hη1 Ilow hIlow_m).prob Set.univ +
            (mkPart η hη_m hη0 hη1 Ihi hIhi_m).prob Set.univ ≤ 1),
      SubProbEq (qEta hd η hη_m hη0 hη1)
        ((mkPart η hη_m hη0 hη1 Ilow hIlow_m).add (mkPart η hη_m hη0 hη1 Ihi hIhi_m) hs) := by
    intro η hη_m hη0 hη1 hs A hA
    -- Expand both sides on the preimage B = scaleVec⁻¹ (Psi⁻¹ A)!
    let B : Set (ℝ × (Fin d → ℝ)) := scaleVec ⁻¹' (Psi ⁻¹' A)
    have hB_m : MeasurableSet B := measurable_scaleVec (measurable_Psi hA)
    have hsplit_w : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∀ r, w r ≤ 1)
        (ν : SubProbMeasure (Fin d → ℝ)) (hν : ν.prob Set.univ = 1),
        ((pareto1.withDensity w hw hw0 hw1).prod ν).prob B =
        ((pareto1.withDensity (fun r => if r ∈ Ilow then w r else 0)
            (measurable_ite_real hIlow_m hw measurable_const)
            (fun r => by split_ifs <;> [exact hw0 r; exact le_rfl])
            (fun r =>
              by split_ifs <;> [exact hw1 r; exact zero_le_one])).prod ν).prob B +
        ((pareto1.withDensity (fun r => if r ∈ Ihi then w r else 0)
            (measurable_ite_real hIhi_m hw measurable_const)
            (fun r => by split_ifs <;> [exact hw0 r; exact le_rfl])
            (fun r =>
              by split_ifs <;> [exact hw1 r; exact zero_le_one])).prod ν).prob B := by
      intro w hw hw0 hw1 ν hν
      let wl := fun r => if r ∈ Ilow then w r else 0
      let wh := fun r => if r ∈ Ihi then w r else 0
      have hwl_m : Measurable wl := measurable_ite_real hIlow_m hw measurable_const
      have hwh_m : Measurable wh := measurable_ite_real hIhi_m hw measurable_const
      have hwl_0 : ∀ r, 0 ≤ wl r :=
        fun r => by simp only [wl]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwl_1 : ∀ r, wl r ≤ 1 :=
        fun r => by simp only [wl]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hwh_0 : ∀ r, 0 ≤ wh r :=
        fun r => by simp only [wh]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwh_1 : ∀ r, wh r ≤ 1 :=
        fun r => by simp only [wh]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hsum_eq : ∀ r : ℝ, wl r + wh r = w r := fun r => by
        simp only [wl, wh, Ilow, Ihi, Set.mem_Iio, Set.mem_Ici]
        rcases lt_or_ge r R with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
      have hprob_le : (pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob Set.univ +
          (pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob Set.univ ≤ 1 :=
        pareto1.withDensity_add_prob_univ_le hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1
          fun r => by rw [hsum_eq r]; exact hw1 r
      have hprob_prod : ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob Set.univ +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob Set.univ ≤ 1 := by
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, hν, mul_one, mul_one];
          exact hprob_le
      have hwd :
        SubProbEq
        ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).add (pareto1.withDensity wh hwh_m hwh_0 hwh_1)
        hprob_le)
          (pareto1.withDensity w hw hw0 hw1) :=
        (pareto1.withDensity_add hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 (fun r =>
          by rw [hsum_eq r]; exact hw1 r) hprob_le).trans
          (pareto1.withDensity_congr _ hw _ _ hw0 hw1 hsum_eq)
      have hp := ((SubProbMeasure.prod_congr hwd.symm (fun _ _ => rfl)).trans
        (SubProbMeasure.add_prod _ _ ν hprob_le hprob_prod)) B hB_m
      exact hp
    have h0 := hsplit_w (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
      (fun r => sub_nonneg.mpr (hη1 r)) (fun r => by linarith [hη0 r]) (nu0 d) (nu0_univ d)
    have h1 := hsplit_w η hη_m hη0 hη1 (nu1 hd) (nu1_univ hd)
    change ((pareto1.withDensity (fun r => 1 - η r) _ _ _).prod (nu0 d)).prob B +
      ((pareto1.withDensity η _ _ _).prod (nu1 hd)).prob B =
      (((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B +
        ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B) +
      (((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B +
        ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B)
    linarith
  -- Common minorant τ = mkPart η₁ Ilow equals mkPart η₂ Ilow!
  let τ := mkPart η₁ hη₁_m hη₁_0 hη₁_1 Ilow hIlow_m
  let σ₁ := mkPart η₁ hη₁_m hη₁_0 hη₁_1 Ihi hIhi_m
  let σ₂ := mkPart η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m
  have hτ_eq : SubProbEq τ (mkPart η₂ hη₂_m hη₂_0 hη₂_1 Ilow hIlow_m) := by
    intro A hA
    let B : Set (ℝ × (Fin d → ℝ)) := scaleVec ⁻¹' (Psi ⁻¹' A)
    have hB_m : MeasurableSet B := measurable_scaleVec (measurable_Psi hA)
    have hc0 : SubProbEq
        (pareto1.withDensity (fun r => if r ∈ Ilow then 1 - η₁ r else 0)
          (measurable_ite_real hIlow_m (measurable_sub_real measurable_const hη₁_m)
            measurable_const)
          (fun r => by split_ifs <;> [exact sub_nonneg.mpr (hη₁_1 r); exact le_rfl])
          (fun r => by split_ifs <;> [linarith [hη₁_0 r]; exact zero_le_one]))
        (pareto1.withDensity (fun r => if r ∈ Ilow then 1 - η₂ r else 0)
          (measurable_ite_real hIlow_m (measurable_sub_real measurable_const hη₂_m)
            measurable_const)
          (fun r => by split_ifs <;> [exact sub_nonneg.mpr (hη₂_1 r); exact le_rfl])
          (fun r => by split_ifs <;> [linarith [hη₂_0 r]; exact zero_le_one])) :=
      pareto1.withDensity_congr _ _ _ _ _ _ fun r => by
        by_cases hr : r ∈ Ilow
        · simp only [hr, ↓reduceIte, hagree r hr]
        · simp [hr]
    have hc1 : SubProbEq
        (pareto1.withDensity (fun r => if r ∈ Ilow then η₁ r else 0)
          (measurable_ite_real hIlow_m hη₁_m measurable_const)
          (fun r => by split_ifs <;> [exact hη₁_0 r; exact le_rfl])
          (fun r => by split_ifs <;> [exact hη₁_1 r; exact zero_le_one]))
        (pareto1.withDensity (fun r => if r ∈ Ilow then η₂ r else 0)
          (measurable_ite_real hIlow_m hη₂_m measurable_const)
          (fun r => by split_ifs <;> [exact hη₂_0 r; exact le_rfl])
          (fun r => by split_ifs <;> [exact hη₂_1 r; exact zero_le_one])) :=
      pareto1.withDensity_congr _ _ _ _ _ _ fun r => by
        by_cases hr : r ∈ Ilow
        · simp only [hr, ↓reduceIte, hagree r hr]
        · simp [hr]
    have hp0 := SubProbMeasure.prod_congr hc0 (fun _ _ => rfl : SubProbEq (nu0 d) (nu0 d)) B hB_m
    have hp1 := SubProbMeasure.prod_congr hc1 (fun _ _ => rfl : SubProbEq (nu1 hd) (nu1 hd)) B hB_m
    change ((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B +
      ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B =
      ((pareto1.withDensity _ _ _ _).prod (nu0 d)).prob B +
        ((pareto1.withDensity _ _ _ _).prod (nu1 hd)).prob B
    linarith
  have hs_part : pareto1.prob Ilow + pareto1.prob Ihi = 1 := by
    have hu : Ilow ∪ Ihi = Set.univ := by
      ext r; simp only [Ilow, Ihi, Set.mem_union, Set.mem_Iio, Set.mem_Ici, Set.mem_univ,
      iff_true]; exact lt_or_ge r R
    have hd' : Disjoint Ilow Ihi := by
      rw [Set.disjoint_left]; intro r h1 h2;
      exact not_le.mpr (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2)
    rw [← pareto1.prob_union hIlow_m hIhi_m hd', hu, pareto1_univ]
  have hs1 : τ.prob Set.univ + σ₁.prob Set.univ ≤ 1 := by
    rw [hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ilow hIlow_m, hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ihi hIhi_m,
      hs_part]
  have hs2 : τ.prob Set.univ + σ₂.prob Set.univ ≤ 1 := by
    rw [hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ilow hIlow_m, hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m,
      hs_part]
  have hs2' : (mkPart η₂ hη₂_m hη₂_0 hη₂_1 Ilow hIlow_m).prob Set.univ + σ₂.prob Set.univ ≤ 1 := by
    rw [hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ilow hIlow_m, hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m,
      hs_part]
  have hQ1 : SubProbEq (qEta hd η₁ hη₁_m hη₁_0 hη₁_1) (τ.add σ₁ hs1) :=
    hdecomp η₁ hη₁_m hη₁_0 hη₁_1 hs1
  have hQ2 : SubProbEq (qEta hd η₂ hη₂_m hη₂_0 hη₂_1) (τ.add σ₂ hs2) :=
    (hdecomp η₂ hη₂_m hη₂_0 hη₂_1 hs2').trans (SubProbEq.add hτ_eq.symm (fun _ _ => rfl))
  have hm1 : σ₁.prob Set.univ ≤ 1 / R := by
    rw [hmk_univ η₁ hη₁_m hη₁_0 hη₁_1 Ihi hIhi_m, pareto1_Ici_of_ge_one hR]
  have hm2 : σ₂.prob Set.univ ≤ 1 / R := by
    rw [hmk_univ η₂ hη₂_m hη₂_0 hη₂_1 Ihi hIhi_m, pareto1_Ici_of_ge_one hR]
  have hbd := SubProbMeasure.expect_iidSubProb_minorant_bound
    (Q_eta_univ hd η₁ hη₁_m hη₁_0 hη₁_1) (Q_eta_univ hd η₂ hη₂_m hη₂_0 hη₂_1)
    hs1 hs2 hQ1 hQ2 hm1 hm2 n hφ
  simpa [div_eq_mul_inv] using hbd

/-! #### 5C.4 Radial Truncation Bounds, `pEta → qEta` Tail Transfer & Convergent/Oscillating
Tail Theorems -/

/-- Low-`r` radial truncation bound: mass from `r < A` in `{∃ j, t * z j < r * w j}` vanishes
uniformly as `t / A → ∞`! -/
lemma low_r_tail_le {d : ℕ} {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {A t R : ℝ} (hA : 0 < A) (ht : 0 < t) (hR : 2 ≤ R)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j)
    (hRA : ∀ j : Fin d, R + 1 ≤ rlog ((t / A) * z j) + 1 / 2) :
    t * ((pareto1.withDensity (fun r => by classical exact if r ∈ Set.Iio A then (1 : ℝ) else 0)
      (measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const)
      (fun _ => by classical split_ifs <;> norm_num)
      (fun _ => by classical split_ifs <;> norm_num)).prod ν).prob
      {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} ≤
    (∑ j : Fin d, 1 / z j) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) := by
  classical
  let ρA := pareto1.withDensity (fun r => if r ∈ Set.Iio A then (1 : ℝ) else 0)
    (measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const)
    (fun _ => by split_ifs <;> norm_num) (fun _ =>
      by split_ifs <;> norm_num)
  have hunion : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} =
      ⋃ j ∈ (Finset.univ : Finset (Fin d)), {p | t * z j < p.1 * p.2 j} := by ext p; simp
  have hle_u := (ρA.prod ν).prob_finset_biUnion_le Finset.univ
    (f := fun j => {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j})
    (fun j _ =>
      measurable_real_iff.mp
      (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
  rw [← hunion] at hle_u
  calc t * (ρA.prod ν).prob {p | ∃ j : Fin d, t * z j < p.1 * p.2 j}
      ≤ t * ∑ j : Fin d, (ρA.prod ν).prob {p | t * z j < p.1 * p.2 j} :=
        mul_le_mul_of_nonneg_left hle_u ht.le
    _ = ∑ j : Fin d, t * (ρA.prod ν).prob {p | t * z j < p.1 * p.2 j} := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin d, (1 / z j) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hproj : (ρA.prod ν).prob {p | t * z j < p.1 * p.2 j} =
            (ρA.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} := by
          have hpm := (SubProbMeasure.prod_map ρA ν measurable_id (measurable_pi_apply j)).symm
          have hc :=
            SubProbMeasure.prod_congr (μ₁ := ρA.map id measurable_id) (μ₂ :=
            ρA) (fun _ _ => rfl) (hmarg j)
          exact (hpm.trans hc) {q : ℝ × ℝ | t * z j < q.1 * q.2}
            (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
        rw [hproj]
        have hcomm := SubProbMeasure.prod_comm ρA logNormal1 {q : ℝ × ℝ | t * z j < q.2 * q.1}
          (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) _)
        change t * (ρA.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} ≤ _
        rw [show (ρA.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} =
            (logNormal1.prod ρA).prob {q : ℝ × ℝ | t * z j < q.2 * q.1} from hcomm]
        change t * logNormal1.expect (fun w => ρA.prob {r : ℝ | t * z j < r * w}) ≤ _
        rw [logNormal1, SubProbMeasure.expect_map]
        have hslice_le : ∀ x : ℝ,
          ((fun w => ρA.prob {r : ℝ | t * z j < r * w}) ∘ fun x => rexp (x - 1 / 2)) x ≤
            (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * z j)) := by
          intro x
          dsimp only [Function.comp_apply]
          have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
          by_cases hx : |x| ≤ R + 1
          · -- For |x| ≤ R + 1, x ≤ R + 1 ≤ rlog ((t / A) * z j) + 1/2, so r < A ⇒ r * w ≤ t * z j!
            have hx_le : x ≤ rlog ((t / A) * z j) + 1 / 2 :=
              le_trans (le_abs_self x) (le_trans hx (hRA j))
            have hw_le : rexp (x - 1 / 2) ≤ (t / A) * z j := by
              rw [← rexp_rlog (mul_pos (div_pos ht hA) (hz j))]
              exact rexp_strictMono.monotone (by linarith)
            have h0 : ρA.prob {r : ℝ | t * z j < r * rexp (x - 1 / 2)} = 0 := by
              change pareto1.expect (fun r => if r ∈ {r : ℝ | t * z j < r * rexp (x - 1 / 2)} then
                (if r ∈ Set.Iio A then (1 : ℝ) else 0) else 0) = 0
              have hz_fn : (fun r : ℝ => if r ∈ {r : ℝ | t * z j < r * rexp (x - 1 / 2)} then
                  (if r ∈ Set.Iio A then (1 : ℝ) else 0) else 0) = fun _ => 0 := by
                ext r; split_ifs with h1 h2
                · exfalso
                  have hlt : t * z j < r * rexp (x - 1 / 2) := h1
                  have hrA : r < A := h2
                  have hmul : r * rexp (x - 1 / 2) ≤ A * ((t / A) * z j) := by
                    by_cases hr0 : 0 ≤ r
                    · exact mul_le_mul hrA.le hw_le hw_pos.le hA.le
                    · push Not at hr0
                      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hr0.le hw_pos.le)
                        (mul_nonneg hA.le (mul_nonneg (div_nonneg ht.le hA.le) (hz j).le))
                  have hAeq : A * ((t / A) * z j) = t * z j := by field_simp [hA.ne']
                  linarith
                · rfl
                · rfl
              rw [hz_fn]; simpa using pareto1.expect_const (c := 0) le_rfl zero_le_one
            rw [h0]
            exact mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R x))
              (le_min zero_le_one (div_nonneg hw_pos.le (mul_pos ht (hz j)).le))
          · push Not at hx
            rw [cutoff1D_eq_zero hx.le, sub_zero, one_mul]
            -- ρA.prob s ≤ pareto1.prob s = min 1 (rexp (x - 1/2) / (t * z j))!
            have hle_p : ρA.prob {r : ℝ | t * z j < r * rexp (x - 1 / 2)} ≤
                pareto1.prob {r : ℝ | t * z j < r * rexp (x - 1 / 2)} := by
              have hs_m : MeasurableSet {r : ℝ | t * z j < r * rexp (x - 1 / 2)} :=
                measurable_real_iff.mp (measurable_mul_real measurable_id measurable_const) (t *
                  z j)
              have h1 := pareto1.withDensity_le
                (w₁ := fun r => if r ∈ Set.Iio A then (1 : ℝ) else 0) (w₂ := fun _ => (1 : ℝ))
                (measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const)
                measurable_const
                (fun _ => by split_ifs <;> norm_num)
                (fun _ => by split_ifs <;> norm_num)
                (fun _ => zero_le_one) (fun _ => le_rfl)
                (fun _ => by split_ifs <;> norm_num) hs_m
              rw [pareto1.withDensity_one _ hs_m] at h1
              exact h1
            refine le_trans hle_p ?_
            have hset : {r : ℝ | t * z j < r * rexp (x - 1 / 2)} =
              Set.Ioi (t * z j / rexp (x - 1 / 2)) := by
              ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
            rw [hset, pareto1_Ioi]
            rcases le_total 1 (t * z j / rexp (x - 1 / 2)) with hle | hge
            · rw [max_eq_right hle]
              have hinv : rexp (x - 1 / 2) / (t * z j) ≤ 1 := by
                rw [div_le_one (mul_pos ht (hz j))]; exact (one_le_div hw_pos).mp hle
              rw [min_eq_right hinv]; field_simp [ht.ne', (hz j).ne', hw_pos.ne']; exact le_rfl
            · rw [max_eq_left hge, div_one]
              have hinv : 1 ≤ rexp (x - 1 / 2) / (t * z j) := by
                rw [one_le_div (mul_pos ht (hz j))]; exact (div_le_one hw_pos).mp hge
              rw [min_eq_left hinv]
        have hmeas_lhs :
          Measurable ((fun w => ρA.prob {r : ℝ | t * z j < r * w}) ∘ fun x => rexp (x - 1 / 2)) :=
          (SubProbMeasure.measurable_prod_slice ρA
            (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) (t *
              z j))).comp
            (measurable_of_continuous_real
              (rexp_continuous.comp (continuous_id.sub continuous_const)))
        have hmeas_rhs :
          Measurable (fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * z j))) :=
          measurable_of_continuous_real ((continuous_const.sub (cutoff1D_continuous R)).mul
            (continuous_const.min
              ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * z j))))
        exact le_trans
          (mul_le_mul_of_nonneg_left (stdNormal.expect_mono hmeas_lhs hmeas_rhs hslice_le) ht.le)
          (stdNormal_tilted_tail_le hR (hz j) ht)
    _ = (∑ j : Fin d, 1 / z j) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) :=
      (Finset.sum_mul _ _ _).symm

/-- High-`r` radial truncation bound: mass from `r ≥ B` (`1 ≤ B`) is at most `t / B`! -/
lemma high_r_tail_le {d : ℕ} (ν : SubProbMeasure (Fin d → ℝ))
    {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) {A : Set (ℝ × (Fin d → ℝ))} (hA : MeasurableSet A) :
    t * ((pareto1.withDensity (fun r => by classical exact if r ∈ Set.Ici B then (1 : ℝ) else 0)
      (measurable_ite_real (measurableSet_Ici_real B) measurable_const measurable_const)
      (fun _ => by classical split_ifs <;> norm_num)
      (fun _ => by classical split_ifs <;> norm_num)).prod ν).prob A ≤ t / B := by
  classical
  let ρB := pareto1.withDensity (fun r => if r ∈ Set.Ici B then (1 : ℝ) else 0)
    (measurable_ite_real (measurableSet_Ici_real B) measurable_const measurable_const)
    (fun _ => by split_ifs <;> norm_num) (fun _ =>
      by split_ifs <;> norm_num)
  have h1 : (ρB.prod ν).prob A ≤ (ρB.prod ν).prob Set.univ :=
    (ρB.prod ν).prob_mono hA MeasurableSet.univ (Set.subset_univ A)
  rw [SubProbMeasure.prod_univ] at h1
  have h2 : ρB.prob Set.univ = 1 / B := by
    rw [pareto1.withDensity_prob_univ, pareto1.expect_indicator, pareto1_Ici_of_ge_one hB]
  have h3 : (ρB.prod ν).prob A ≤ 1 / B := by
    calc (ρB.prod ν).prob A ≤ ρB.prob Set.univ * ν.prob Set.univ := h1
      _ = (1 / B) * ν.prob Set.univ := by rw [h2]
      _ ≤ (1 / B) * 1 := mul_le_mul_of_nonneg_left ν.prob_univ_le_one (by positivity)
      _ = 1 / B := mul_one _
  calc t * (ρB.prod ν).prob A ≤ t * (1 / B) := mul_le_mul_of_nonneg_left h3 ht.le
    _ = t / B := by ring


end QEtaEngine
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
