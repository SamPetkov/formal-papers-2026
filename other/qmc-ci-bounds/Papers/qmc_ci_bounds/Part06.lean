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

public import Papers.qmc_ci_bounds.Part05

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Part 6)

Part 6 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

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

lemma unitCubeMeas_coord_compl (s : ℕ) (b : Fin s) :
    unitCubeMeas s ((fun x : Fin s → ℝ => x b) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
  induction s with
  | zero => exact Fin.elim0 b
  | succ s ih =>
    refine Fin.cases ?_ (fun j => ?_) b
    · change (prodProb unif01 (unitCubeMeas s))
        ((fun p : ℝ × (Fin s → ℝ) => p.1) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
      have hpre : (fun p : ℝ × (Fin s → ℝ) => p.1) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ =
          (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by ext ⟨a, b⟩; simp
      rw [hpre, prodProb_prod _ _ (measurableSet_Icc_real 0 1).compl MeasurableSet.univ,
        unif01_Icc01_compl, zero_mul]
    · change (prodProb unif01 (unitCubeMeas s))
        ((fun p : ℝ × (Fin s → ℝ) => p.2 j) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
      have hpre : (fun p : ℝ × (Fin s → ℝ) => p.2 j) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ =
          Set.univ ×ˢ ((fun y : Fin s → ℝ => y j) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) := by
        ext ⟨a, b⟩; simp
      rw [hpre, prodProb_prod _ _ MeasurableSet.univ
        ((measurable_pi_apply j) (measurableSet_Icc_real 0 1).compl),
        unif01.univ, one_mul]
      exact ih j

lemma unitCubeMeas_unitCube_compl (s : ℕ) : unitCubeMeas s (unitCube s)ᶜ = 0 := by
  have heq : (unitCube s)ᶜ = ⋃ b : Fin s, (fun x : Fin s → ℝ => x b) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := by
    ext x
    simp only [unitCube, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_iUnion, Set.mem_preimage, not_forall]
  rw [heq]
  have hunion : (⋃ b : Fin s, (fun x : Fin s → ℝ => x b) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) =
      ⋃ b ∈ (Finset.univ : Finset (Fin s)), (fun x : Fin s → ℝ => x b) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ :=
        by
    ext x; simp
  rw [hunion]
  apply le_antisymm _ (zero_le)
  calc unitCubeMeas s (⋃ b ∈ (Finset.univ : Finset (Fin s)),
          (fun x : Fin s → ℝ => x b) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ)
      ≤ ∑ b ∈ (Finset.univ : Finset (Fin s)),
          unitCubeMeas s ((fun x : Fin s → ℝ => x b) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) :=
        (unitCubeMeas s).biUnion_finset_le _ _ fun b _ =>
          (measurable_pi_apply b) (measurableSet_Icc_real 0 1).compl
    _ = ∑ _b ∈ (Finset.univ : Finset (Fin s)), (0 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun b _ => unitCubeMeas_coord_compl s b
    _ = 0 := by simp

/-- Exact 1D Lebesgue integral `∫_0^1 t^k dt = 1 / (k + 1)` by algebraic dyadic telescoping. -/
lemma nnIntegral_unif01_pow (k : ℕ) :
    nnIntegral unif01 (fun t => ENNReal.ofReal (if t ∈ Set.Ico (0 : ℝ) 1 then t ^ k else 0)) =
      ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) := by
  let f : ℝ → ℝ := fun t => if t ∈ Set.Ico (0 : ℝ) 1 then t ^ k else 0
  have hf_m : Measurable f :=
    measurable_ite_real (measurableSet_Ico_real 0 1)
      (measurable_of_continuous_borel (continuous_pow k))
  have hf_le1 : ∀ t, ENNReal.ofReal (f t) ≤ ((2 ^ 0 : ℕ) : ℝ≥0∞) := by
    intro t; simp only [pow_zero, Nat.cast_one]
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [f]; split_ifs with ht
    · exact pow_le_one₀ ht.1 ht.2.le
    · exact zero_le_one
  have hmf := ofReal_measurable_level_sets hf_m
  rw [nnIntegral_eq_of_le_pow (K₀ := 0) unif01 hf_le1 hmf.1 hmf.2]
  simp only [pow_zero, Nat.cast_one, one_mul, div_one]
  -- Algebraic telescoping sandwich for `n : ℕ`, `N = 2^n`
  have hbound : ∀ n : ℕ,
      probExpect unif01 (fun t => ENNReal.ofReal (f t)) ≤
        ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) + ENNReal.ofReal (1 / ((2 ^ n : ℕ) : ℝ)) ∧
      ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) ≤
        probExpect unif01 (fun t => ENNReal.ofReal (f t)) +
          ENNReal.ofReal (1 / ((2 ^ n : ℕ) : ℝ)) := by
    intro n
    let N : ℕ := 2 ^ n
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let cell : ℕ → Set ℝ := fun m => Set.Ico ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ))
    have hcell_m : ∀ m, MeasurableSet (cell m) := fun m => measurableSet_Ico_real _ _
    have hcell_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (cell m₁) (cell m₂) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]; intro t h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m₁ + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (m₂ : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hNpos.le
        linarith [h1.2, h2.1]
      · have hle : ((m₂ + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (m₁ : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hNpos.le
        linarith [h2.2, h1.1]
    have hstep_sum : ∀ (c : ℕ → ℝ≥0∞), (∀ m < N, c m ≤ 1) →
        probExpect unif01 (fun t => ∑ m ∈ Finset.range N, if t ∈ cell m then c m else 0) =
        ∑ m ∈ Finset.range N, c m * ENNReal.ofReal (1 / (N : ℝ)) := by
      intro c hc
      have haux : ∀ M ≤ N,
          IsUnitMeasurable (fun t => ∑ m ∈ Finset.range M, if t ∈ cell m then c m else 0) ∧
          probExpect unif01 (fun t => ∑ m ∈ Finset.range M, if t ∈ cell m then c m else 0) =
            ∑ m ∈ Finset.range M, c m * ENNReal.ofReal (1 / (N : ℝ)) := by
        intro M hMN
        induction M with
        | zero =>
          exact ⟨by simpa using IsUnitMeasurable.of_const (α := ℝ) 0 (zero_le),
            by simpa using probExpect_const unif01 0 (zero_le)⟩
        | succ M ih =>
          have ihM := ih (by omega)
          have hterm_m : IsUnitMeasurable (fun t => if t ∈ cell M then c M else 0) := by
            convert IsUnitMeasurable.of_indicator (hcell_m M) (c M) (hc M (by omega))
          have hle1 : ∀ t, (∑ m ∈ Finset.range M, if t ∈ cell m then c m else 0) +
              (if t ∈ cell M then c M else 0) ≤ 1 := by
            intro t
            by_cases htM : t ∈ cell M
            · have hsum0 : ∑ m ∈ Finset.range M, (if t ∈ cell m then c m else 0) = 0 := by
                refine Finset.sum_eq_zero fun m hm => ?_
                have hne : m ≠ M := by rw [Finset.mem_range] at hm; omega
                rw [ite_eq_right fun htm => Set.disjoint_left.mp (hcell_disj m M hne) htm htM]
              rw [hsum0, zero_add, ite_eq_left htM]; exact hc M (by omega)
            · rw [ite_eq_right htM, add_zero]; exact ihM.1.1 t
          have hfun : (fun t => ∑ m ∈ Finset.range (M + 1), if t ∈ cell m then c m else 0) =
              fun t => (∑ m ∈ Finset.range M, if t ∈ cell m then c m else 0) +
                (if t ∈ cell M then c M else 0) := by
            ext t; exact Finset.sum_range_succ _ M
          rw [hfun]
          refine ⟨ihM.1.add_of_le_one hterm_m hle1, ?_⟩
          have hind : probExpect unif01 (fun t => if t ∈ cell M then c M else 0) =
            c M * unif01 (cell M) := by
            convert probExpect_indicator unif01 (hcell_m M) (c M) (hc M (by omega))
          rw [probExpect_add_of_le_one unif01 ihM.1 hterm_m hle1, ihM.2, hind,
            unif01_Ico_dyadic n M (by omega), Finset.sum_range_succ]
          congr 2; rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_one, ENNReal.ofReal_natCast,
            one_div]
      exact (haux N le_rfl).2
    let lo_c : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (((m : ℝ) / (N : ℝ)) ^ k)
    let hi_c : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k)
    have hlo_le1 : ∀ m < N, lo_c m ≤ 1 := fun m hm => by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by positivity)
        (by rw [div_le_one hNpos]; exact_mod_cast hm.le))
    have hhi_le1 : ∀ m < N, hi_c m ≤ 1 := fun m hm => by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by positivity)
        (by rw [div_le_one hNpos]; exact_mod_cast Nat.succ_le_of_lt hm))
    let lo_fn : ℝ → ℝ≥0∞ := fun t => ∑ m ∈ Finset.range N, if t ∈ cell m then lo_c m else 0
    let hi_fn : ℝ → ℝ≥0∞ := fun t => ∑ m ∈ Finset.range N, if t ∈ cell m then hi_c m else 0
    have hlo_m : IsUnitMeasurable lo_fn := by
      have haux : ∀ M ≤ N,
        IsUnitMeasurable (fun t => ∑ m ∈ Finset.range M, if t ∈ cell m then lo_c m else 0) := by
        intro M hMN
        induction M with
        | zero => simpa using IsUnitMeasurable.of_const (α := ℝ) 0 (zero_le)
        | succ M ih =>
          have hfun : (fun t => ∑ m ∈ Finset.range (M + 1), if t ∈ cell m then lo_c m else 0) =
              fun t => (∑ m ∈ Finset.range M, if t ∈ cell m then lo_c m else 0) +
                (if t ∈ cell M then lo_c M else 0) := by ext t; exact Finset.sum_range_succ _ M
          rw [hfun]
          have htm : IsUnitMeasurable (fun t => if t ∈ cell M then lo_c M else 0) := by
            convert IsUnitMeasurable.of_indicator (hcell_m M) (lo_c M) (hlo_le1 M (by omega))
          refine (ih (by omega)).add_of_le_one htm fun t => ?_
          by_cases htM : t ∈ cell M
          · have h0 : ∑ m ∈ Finset.range M, (if t ∈ cell m then lo_c m else 0) = 0 :=
              Finset.sum_eq_zero fun m hm => ite_eq_right fun htm =>
                Set.disjoint_left.mp (hcell_disj m M (by
                  rw [Finset.mem_range] at hm; omega)) htm htM
            rw [h0, zero_add, ite_eq_left htM]; exact hlo_le1 M (by omega)
          · rw [ite_eq_right htM, add_zero]; exact (ih (by omega)).1 t
      exact haux N le_rfl
    have hhi_m : IsUnitMeasurable hi_fn := by
      have haux : ∀ M ≤ N,
        IsUnitMeasurable (fun t => ∑ m ∈ Finset.range M, if t ∈ cell m then hi_c m else 0) := by
        intro M hMN
        induction M with
        | zero => simpa using IsUnitMeasurable.of_const (α := ℝ) 0 (zero_le)
        | succ M ih =>
          have hfun : (fun t => ∑ m ∈ Finset.range (M + 1), if t ∈ cell m then hi_c m else 0) =
              fun t => (∑ m ∈ Finset.range M, if t ∈ cell m then hi_c m else 0) +
                (if t ∈ cell M then hi_c M else 0) := by ext t; exact Finset.sum_range_succ _ M
          rw [hfun]
          have htm : IsUnitMeasurable (fun t => if t ∈ cell M then hi_c M else 0) := by
            convert IsUnitMeasurable.of_indicator (hcell_m M) (hi_c M) (hhi_le1 M (by omega))
          refine (ih (by omega)).add_of_le_one htm fun t => ?_
          by_cases htM : t ∈ cell M
          · have h0 : ∑ m ∈ Finset.range M, (if t ∈ cell m then hi_c m else 0) = 0 :=
              Finset.sum_eq_zero fun m hm => ite_eq_right fun htm =>
                Set.disjoint_left.mp (hcell_disj m M (by
                  rw [Finset.mem_range] at hm; omega)) htm htM
            rw [h0, zero_add, ite_eq_left htM]; exact hhi_le1 M (by omega)
          · rw [ite_eq_right htM, add_zero]; exact (ih (by omega)).1 t
      exact haux N le_rfl
    have hsand : ∀ t, lo_fn t ≤ ENNReal.ofReal (f t) ∧ ENNReal.ofReal (f t) ≤ hi_fn t := by
      intro t
      by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
      · let m0 : ℕ := Nat.floor (t * (N : ℝ))
        have hm0_lt : m0 < N := by
          rw [Nat.floor_lt (mul_nonneg ht.1 hNpos.le)]
          have := mul_lt_mul_of_pos_right ht.2 hNpos
          simpa using this
        have htm0 : t ∈ cell m0 := by
          refine ⟨(div_le_iff₀ hNpos).mpr (Nat.floor_le (mul_nonneg ht.1 hNpos.le)), ?_⟩
          rw [lt_div_iff₀ hNpos, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one (t * (N : ℝ))
        have hlo_eq : lo_fn t = lo_c m0 := by
          dsimp only [lo_fn]
          rw [Finset.sum_eq_single m0]
          · rw [ite_eq_left htm0]
          · intro m _ hne
            rw [ite_eq_right fun htm => Set.disjoint_left.mp (hcell_disj m m0 hne) htm htm0]
          · intro hnot; exact (hnot (Finset.mem_range.mpr hm0_lt)).elim
        have hhi_eq : hi_fn t = hi_c m0 := by
          dsimp only [hi_fn]
          rw [Finset.sum_eq_single m0]
          · rw [ite_eq_left htm0]
          · intro m _ hne
            rw [ite_eq_right fun htm => Set.disjoint_left.mp (hcell_disj m m0 hne) htm htm0]
          · intro hnot; exact (hnot (Finset.mem_range.mpr hm0_lt)).elim
        rw [hlo_eq, hhi_eq]
        dsimp only [lo_c, hi_c, f]
        rw [ite_eq_left ht]
        exact ⟨ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) htm0.1 k),
               ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.1 htm0.2.le k)⟩
      · have hnotcell : ∀ m ∈ Finset.range N, t ∉ cell m := by
          intro m hm htm
          apply ht
          rw [Finset.mem_range] at hm
          exact ⟨le_trans (by positivity) htm.1,
            lt_of_lt_of_le htm.2 ((div_le_one hNpos).mpr (by exact_mod_cast Nat.succ_le_of_lt hm))⟩
        have hlo0 : lo_fn t = 0 := Finset.sum_eq_zero fun m hm => ite_eq_right (hnotcell m hm)
        have hhi0 : hi_fn t = 0 := Finset.sum_eq_zero fun m hm => ite_eq_right (hnotcell m hm)
        rw [hlo0, hhi0]; dsimp only [f]; rw [ite_eq_right ht, ENNReal.ofReal_zero];
          exact ⟨le_rfl, le_rfl⟩
    have hf_um : IsUnitMeasurable (fun t => ENNReal.ofReal (f t)) := by
      have h1 := isUnitMeasurable_div_two_pow hf_le1 hmf.1 hmf.2
      simpa using h1
    have hE_lo : probExpect unif01 lo_fn ≤ probExpect unif01 (fun t => ENNReal.ofReal (f t)) :=
      probExpect_mono unif01 hlo_m hf_um fun t => (hsand t).1
    have hE_hi : probExpect unif01 (fun t => ENNReal.ofReal (f t)) ≤ probExpect unif01 hi_fn :=
      probExpect_mono unif01 hf_um hhi_m fun t => (hsand t).2
    -- Real telescoping sums `L_sum ≤ 1/(k+1) ≤ U_sum` and `U_sum - L_sum ≤ 1/N`
    let L_sum : ℝ := ∑ m ∈ Finset.range N, ((m : ℝ) / (N : ℝ)) ^ k * (1 / (N : ℝ))
    let U_sum : ℝ := ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * (1 / (N : ℝ))
    have hlo_val : probExpect unif01 lo_fn = ENNReal.ofReal L_sum := by
      rw [hstep_sum lo_c hlo_le1]
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]
      refine Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_mul (by positivity)).symm
    have hhi_val : probExpect unif01 hi_fn = ENNReal.ofReal U_sum := by
      rw [hstep_sum hi_c hhi_le1]
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]
      refine Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_mul (by positivity)).symm
    have htel : ∀ m : ℕ,
        ((k + 1 : ℕ) : ℝ) * (((m : ℝ) / (N : ℝ)) ^ k * (1 / (N : ℝ))) ≤
          (((m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (k + 1) - ((m : ℝ) / (N : ℝ)) ^ (k + 1) ∧
        (((m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (k + 1) - ((m : ℝ) / (N : ℝ)) ^ (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k * (1 / (N : ℝ))) := by
      intro m
      let a : ℝ := (m : ℝ) / (N : ℝ)
      let b : ℝ := ((m + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hNpos.le
      have hba : b - a = 1 / (N : ℝ) := by
        dsimp only [a, b]; rw [Nat.cast_add, Nat.cast_one, ← sub_div]; ring
      have hgeom : b ^ (k + 1) - a ^ (k + 1) =
          (∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i)) * (b - a) := by
        have h := geom_sum₂_mul b a (k + 1)
        rw [← h]; congr 1
      rw [hgeom, hba]
      have hlow_s : ((k + 1 : ℕ) : ℝ) * a ^ k ≤ ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) :=
        by
        calc ((k + 1 : ℕ) : ℝ) * a ^ k
            = ∑ _i ∈ Finset.range (k + 1), a ^ k := by simp
          _ ≤ ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              have heq : a ^ k = a ^ i * a ^ (k - i) := by rw [← pow_add]; congr 1; omega
              rw [heq]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 hab i) (pow_nonneg ha0 _)
      have hhi_s : ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) ≤ ((k + 1 : ℕ) : ℝ) * b ^ k := by
        calc ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i)
            ≤ ∑ _i ∈ Finset.range (k + 1), b ^ k := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              have heq : b ^ k = b ^ i * b ^ (k - i) := by rw [← pow_add]; congr 1; omega
              rw [heq]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hab (k -
                i)) (pow_nonneg (ha0.trans hab) i)
          _ = ((k + 1 : ℕ) : ℝ) * b ^ k := by simp
      constructor
      · have := mul_le_mul_of_nonneg_right hlow_s (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        linarith
      · have := mul_le_mul_of_nonneg_right hhi_s (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        linarith
    have hsum_tel : ∑ m ∈ Finset.range N,
        ((((m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (k + 1) - ((m : ℝ) / (N : ℝ)) ^ (k + 1)) = 1 := by
      have h := Finset.sum_range_sub (fun m : ℕ => ((m : ℝ) / (N : ℝ)) ^ (k + 1)) N
      rw [h, div_self hNpos.ne', one_pow, Nat.cast_zero, zero_div, zero_pow (Nat.succ_ne_zero k),
        sub_zero]
    have hL_le : L_sum ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      have h1 : ((k + 1 : ℕ) : ℝ) * L_sum ≤ 1 := by
        rw [Finset.mul_sum]; conv_rhs => rw [← hsum_tel]
        exact Finset.sum_le_sum fun m _ => (htel m).1
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mpr h1
    have hU_ge : 1 / ((k + 1 : ℕ) : ℝ) ≤ U_sum := by
      have h1 : 1 ≤ ((k + 1 : ℕ) : ℝ) * U_sum := by
        rw [Finset.mul_sum]; conv_lhs => rw [← hsum_tel]
        exact Finset.sum_le_sum fun m _ => (htel m).2
      exact (div_le_iff₀' (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mpr h1
    have hU_sub_L : U_sum - L_sum ≤ 1 / (N : ℝ) := by
      have hdiff : U_sum - L_sum = (1 / (N : ℝ)) *
          ∑ m ∈ Finset.range N, ((((m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k - ((m : ℝ) / (N : ℝ)) ^ k) := by
        dsimp only [U_sum, L_sum]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hdiff, Finset.sum_range_sub (fun m : ℕ => ((m : ℝ) / (N : ℝ)) ^ k) N,
        div_self hNpos.ne', one_pow]
      have h0_nn : 0 ≤ ((0 : ℕ) : ℝ) / (N : ℝ) ^ k := by positivity
      have h0k : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / (N : ℝ)) ^ k := by positivity
      nlinarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
    constructor
    · calc probExpect unif01 (fun t => ENNReal.ofReal (f t))
          ≤ ENNReal.ofReal U_sum := hE_hi.trans_eq hhi_val
        _ ≤ ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ) + 1 / (N : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) + ENNReal.ofReal (1 / (N : ℝ)) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
    · calc ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ))
          ≤ ENNReal.ofReal (L_sum + 1 / (N : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal L_sum + ENNReal.ofReal (1 / (N : ℝ)) :=
            ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ probExpect unif01 (fun t => ENNReal.ofReal (f t)) + ENNReal.ofReal (1 / (N : ℝ)) :=
            add_le_add_left (hlo_val ▸ hE_lo) _
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε : ℝ))
    have h2n : 1 / ((2 ^ n : ℕ) : ℝ) ≤ (ε : ℝ) := by
      have h1 : 1 / (ε : ℝ) < ((2 ^ n : ℕ) : ℝ) := lt_of_lt_of_le hn (by
        exact_mod_cast Nat.lt_two_pow_self.le)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ))]
      have h2 := (div_lt_iff₀ (NNReal.coe_pos.mpr hε)).mp h1
      linarith
    exact (hbound n).1.trans (add_le_add_right (by
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h2n) _)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε : ℝ))
    have h2n : 1 / ((2 ^ n : ℕ) : ℝ) ≤ (ε : ℝ) := by
      have h1 : 1 / (ε : ℝ) < ((2 ^ n : ℕ) : ℝ) := lt_of_lt_of_le hn (by
        exact_mod_cast Nat.lt_two_pow_self.le)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ))]
      have h2 := (div_lt_iff₀ (NNReal.coe_pos.mpr hε)).mp h1
      linarith
    exact (hbound n).2.trans (add_le_add_right (by
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h2n) _)

/-- Helper: `nnIntegral` of a bounded continuous function restricted to `[0, 1)` equals its full
`nnIntegral` under `unif01`. -/
lemma nnIntegral_unif01_restrict_Ico {h : ℝ → ℝ} (hh : Measurable h) :
    nnIntegral unif01 (fun t => ENNReal.ofReal (h t)) =
      nnIntegral unif01 (fun t => ENNReal.ofReal (if t ∈ Set.Ico (0 : ℝ) 1 then h t else 0)) := by
  have hm1 := ofReal_measurable_level_sets hh
  have hm2 := ofReal_measurable_level_sets (measurable_ite_real (measurableSet_Ico_real 0 1) hh)
  exact nnIntegral_congr_ae unif01 hm1.1 hm1.2 hm2.1 hm2.2
    (measurableSet_Ico_real 0 1) unif01_Ico01_compl fun t ht => by simp [ht]

/-- Exact 1D Lebesgue integral of any nonnegative bounded-coefficient `expSeries` on `[0, 1]`. -/
lemma nnIntegral_unif01_nonneg_expSeries {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ha_nn : ∀ j, 0 ≤ a j) (ha_le : ∀ j, a j ≤ B) :
    nnIntegral unif01 (fun t => ENNReal.ofReal (expSeries a t)) =
      ENNReal.ofReal (∑' j : ℕ, a j / ((j + 1).factorial : ℝ)) := by
  have hsum_int : Summable (fun j : ℕ => a j / ((j + 1).factorial : ℝ)) := by
    have hs_e : Summable (fun j : ℕ => (1 / ((j + 1).factorial : ℝ)) * (1 : ℝ) ^ (j + 1)) := by
      simpa only [Function.comp_def] using (summable_expReal 1).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (ha_nn j) (Nat.cast_nonneg _)) (fun j =>
      ?_)
      (hs_e.mul_left B)
    rw [one_pow, mul_one]
    have h1 : B * (1 / ((j + 1).factorial : ℝ)) = B / ((j + 1).factorial : ℝ) := by ring
    rw [h1]; exact div_le_div_of_nonneg_right (ha_le j) (Nat.cast_nonneg _)
  let S : ℕ → ℝ → ℝ := fun n t => ∑ j ∈ Finset.range n,
    if t ∈ Set.Ico (0 : ℝ) 1 then (a j / (j.factorial : ℝ)) * t ^ j else 0
  have hSm : ∀ n, Measurable (S n) := by
    intro n
    induction n with
    | zero => simp [S, measurable_const]
    | succ n ih =>
      have hfun : S (n + 1) = fun t => S n t +
          (if t ∈ Set.Ico (0 : ℝ) 1 then (a n / (n.factorial : ℝ)) * t ^ n else 0) := by
        ext t; exact Finset.sum_range_succ _ n
      rw [hfun]
      exact measurable_add_real ih
        (measurable_ite_real (measurableSet_Ico_real 0 1)
          (measurable_of_continuous_borel (continuous_const.mul (continuous_pow n))))
  have hS_sup : ∀ t ∈ Set.Ico (0 : ℝ) 1,
    (⨆ n : ℕ, ENNReal.ofReal (S n t)) = ENNReal.ofReal (expSeries a t) := by
    intro t ht
    have hs := summable_expSeries hB (fun j => by rw [abs_of_nonneg (ha_nn j)]; exact ha_le j) t
    have hnn : ∀ j, 0 ≤ (a j / (j.factorial : ℝ)) * t ^ j := fun j => by
      have := ht.1; have := ha_nn j; positivity
    have hSe : ∀ n, S n t = ∑ j ∈ Finset.range n, (a j / (j.factorial : ℝ)) * t ^ j := fun n => by
      dsimp only [S]; refine Finset.sum_congr rfl fun j _ => ite_eq_left ht
    apply le_antisymm
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      rw [hSe n]
      exact hs.sum_le_tsum (Finset.range n) fun j _ => hnn j
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have htend := hs.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend (ε : ℝ) (NNReal.coe_pos.mpr hε)
      have hd := hN N le_rfl
      rw [Real.dist_eq] at hd
      have hle_r : expSeries a t ≤ S N t + (ε : ℝ) := by
        rw [hSe N]; unfold expSeries; linarith [(abs_lt.mp hd).1]
      calc ENNReal.ofReal (expSeries a t)
          ≤ ENNReal.ofReal (S N t + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hle_r
        _ = ENNReal.ofReal (S N t) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (by rw [hSe N]; exact Finset.sum_nonneg fun j _ => hnn j)
              (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
        _ ≤ (⨆ n, ENNReal.ofReal (S n t)) + (ε : ℝ≥0∞) :=
            add_le_add_left (le_iSup (fun n => ENNReal.ofReal (S n t)) N) _
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (B * expReal 1)
  have h2K₀ : B * expReal 1 ≤ ((2 ^ K₀ : ℕ) : ℝ) := hK₀.trans (by
    exact_mod_cast Nat.lt_two_pow_self.le)
  have hS_le : ∀ n t, ENNReal.ofReal (S n t) ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by
    intro n t
    rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal ?_
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
    · calc S n t
          = ∑ j ∈ Finset.range n, (a j / (j.factorial : ℝ)) * t ^ j :=
            Finset.sum_congr rfl fun j _ => ite_eq_left ht
        _ ≤ ∑ j ∈ Finset.range n, B * ((1 / (j.factorial : ℝ)) * (1 : ℝ) ^ j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have htp : t ^ j ≤ (1 : ℝ) ^ j := pow_le_pow_left₀ ht.1 ht.2.le j
            have h1 : (a j / (j.factorial : ℝ)) * t ^ j =
              a j * ((1 / (j.factorial : ℝ)) * t ^ j) := by ring
            rw [h1]
            exact mul_le_mul (ha_le j) (mul_le_mul_of_nonneg_left htp (by positivity))
              (by have := ht.1; positivity) hB
        _ ≤ B * expReal 1 := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              ((summable_expReal 1).sum_le_tsum (Finset.range n) fun j _ => by positivity) hB
        _ ≤ ((2 ^ K₀ : ℕ) : ℝ) := h2K₀
    · have h0 : S n t = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right ht
      rw [h0]; positivity
  have hexp_m : Measurable (expSeries a) :=
    measurable_of_continuous_borel (continuousOn_univ.mp
      (analyticOnNhd_expSeries hB fun j =>
        by rw [abs_of_nonneg (ha_nn j)]; exact ha_le j).continuousOn)
  have hm_exp := ofReal_measurable_level_sets hexp_m
  have hm_S : ∀ n, (∀ c, MeasurableSet {t | c ≤ ENNReal.ofReal (S n t)}) ∧
      (∀ c, MeasurableSet {t | c < ENNReal.ofReal (S n t)}) :=
        fun n => ofReal_measurable_level_sets (hSm n)
  have hS_mono : ∀ n t, ENNReal.ofReal (S n t) ≤ ENNReal.ofReal (S (n + 1) t) := by
    intro n t
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [S]; rw [Finset.sum_range_succ]
    refine le_add_of_nonneg_right ?_
    split_ifs with ht
    · have := ht.1; have := ha_nn n; positivity
    · exact le_rfl
  have hsup_m1 : ∀ c, MeasurableSet {t | c ≤ ⨆ n, ENNReal.ofReal (S n t)} := fun c => by
    have hdiv :=
      (IsUnitMeasurable.iSup (fun n =>
      isUnitMeasurable_div_two_pow (hS_le n) (hm_S n).1 (hm_S n).2)).2.1
      (c / ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    have hnz := ennreal_two_pow_ne_zero K₀
    have hnt := ennreal_two_pow_ne_top K₀
    have heq :
      {t | c / ((2 ^ K₀ : ℕ) : ℝ≥0∞) ≤ ⨆ n, ENNReal.ofReal (S n t) / ((2 ^ K₀ : ℕ) : ℝ≥0∞)} =
        {t | c ≤ ⨆ n, ENNReal.ofReal (S n t)} := by
      ext t; simp only [Set.mem_ofPred_eq]; rw [← ENNReal.iSup_div]
      constructor
      · intro h; have := mul_le_mul_left h ((2 ^ K₀ : ℕ) : ℝ≥0∞)
        rwa [ENNReal.div_mul_cancel hnz hnt, ENNReal.div_mul_cancel hnz hnt] at this
      · intro h; exact ENNReal.div_le_div_right h _
    rwa [← heq]
  have hsup_m2 : ∀ c, MeasurableSet {t | c < ⨆ n, ENNReal.ofReal (S n t)} := fun c => by
    have heq : {t | c < ⨆ n, ENNReal.ofReal (S n t)} = ⋃ n, {t | c < ENNReal.ofReal (S n t)} := by
      ext t; simp [lt_iSup_iff]
    rw [heq]; exact MeasurableSet.iUnion fun n => (hm_S n).2 c
  have hcongr := nnIntegral_congr_ae unif01 hm_exp.1 hm_exp.2 hsup_m1 hsup_m2
    (measurableSet_Ico_real 0 1) unif01_Ico01_compl fun t ht => (hS_sup t ht).symm
  rw [hcongr,
    nnIntegral_iSup_of_monotone_bounded unif01 hS_le (fun n => (hm_S n).1) (fun n =>
    (hm_S n).2) hS_mono]
  have hSn_val : ∀ n, nnIntegral unif01 (fun t => ENNReal.ofReal (S n t)) =
      ENNReal.ofReal (∑ j ∈ Finset.range n, a j / ((j + 1).factorial : ℝ)) := by
    intro n
    have hsum := nnIntegral_finset_sum_ofReal unif01 (Finset.range n)
      (fun j t => if t ∈ Set.Ico (0 : ℝ) 1 then (a j / (j.factorial : ℝ)) * t ^ j else 0)
      (fun j _ => measurable_ite_real (measurableSet_Ico_real 0 1)
        (measurable_of_continuous_borel (continuous_const.mul (continuous_pow j))))
      (fun j _ t => by
        split_ifs with ht
        · have := ht.1; have := ha_nn j; positivity
        · exact le_rfl)
      (fun j _ => ⟨a j / (j.factorial : ℝ), by have := ha_nn j; positivity, fun t => by
        split_ifs with ht
        · exact mul_le_of_le_one_right (by have := ha_nn j; positivity) (pow_le_one₀ ht.1 ht.2.le)
        · have := ha_nn j; positivity⟩)
    rw [hsum, ENNReal.ofReal_sum_of_nonneg fun j _ => by have := ha_nn j; positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfun :
      (fun t : ℝ =>
      ENNReal.ofReal (if t ∈ Set.Ico (0 : ℝ) 1 then (a j / (j.factorial : ℝ)) * t ^ j else 0)) =
        fun t => ENNReal.ofReal ((a j / (j.factorial : ℝ)) *
          (if t ∈ Set.Ico (0 : ℝ) 1 then t ^ j else 0)) := by
      ext t; split_ifs <;> simp
    have hpow_m : Measurable (fun t : ℝ => if t ∈ Set.Ico (0 : ℝ) 1 then t ^ j else 0) :=
      measurable_ite_real (measurableSet_Ico_real 0 1)
        (measurable_of_continuous_borel (continuous_pow j))
    rw [hfun, nnIntegral_const_mul_ofReal unif01 (by have := ha_nn j; positivity) hpow_m zero_le_one
      (fun t => by
        split_ifs with ht
        · exact pow_nonneg ht.1 j
        · exact le_rfl)
      (fun t => by
        split_ifs with ht
        · exact pow_le_one₀ ht.1 ht.2.le
        · exact zero_le_one),
      nnIntegral_unif01_pow j, ← ENNReal.ofReal_mul (by have := ha_nn j; positivity)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  simp_rw [hSn_val]
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    exact hsum_int.sum_le_tsum (Finset.range n) fun j _ => by have := ha_nn j; positivity
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have htend := hsum_int.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (ε : ℝ) (NNReal.coe_pos.mpr hε)
    have hd := hN N le_rfl
    rw [Real.dist_eq] at hd
    have hle_r : (∑' j : ℕ, a j / ((j + 1).factorial : ℝ)) ≤
        (∑ j ∈ Finset.range N, a j / ((j + 1).factorial : ℝ)) + (ε : ℝ) := by
      linarith [(abs_lt.mp hd).1]
    calc ENNReal.ofReal (∑' j : ℕ, a j / ((j + 1).factorial : ℝ))
        ≤ ENNReal.ofReal ((∑ j ∈ Finset.range N, a j / ((j + 1).factorial : ℝ)) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hle_r
      _ = ENNReal.ofReal (∑ j ∈ Finset.range N, a j / ((j + 1).factorial : ℝ)) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => by have := ha_nn j; positivity)
            (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ n, ENNReal.ofReal (∑ j ∈ Finset.range n, a j / ((j + 1).factorial : ℝ))) +
        (ε : ℝ≥0∞) :=
          add_le_add_left (le_iSup (fun n =>
            ENNReal.ofReal (∑ j ∈ Finset.range n, a j / ((j + 1).factorial : ℝ))) N) _

lemma nnIntegral_unif01_expReal :
    nnIntegral unif01 (fun t => ENNReal.ofReal (expReal t)) = ENNReal.ofReal (expReal 1 - 1) := by
  have h :=
    nnIntegral_unif01_nonneg_expSeries (a :=
    fun _ => 1) zero_le_one (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [show expSeries (fun _ => 1) = expReal from rfl] at h
  rw [h]
  congr 1
  have hs0 := summable_expReal 1
  have h1 : expReal 1 = 1 + ∑' j : ℕ, 1 / ((j + 1).factorial : ℝ) := by
    unfold expReal expSeries
    rw [hs0.tsum_eq_zero_add]
    simp
  linarith

open Classical in
/-- Exact `unitCubeMeas s` integral of `∏ b : Fin s, expReal (x b)`. -/
lemma nnIntegral_unitCube_expProd (s : ℕ) :
    nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (∏ b : Fin s, expReal (x b))) =
      ENNReal.ofReal ((expReal 1 - 1) ^ s) := by
  induction s with
  | zero =>
    simpa using nnIntegral_const_ofReal (unitCubeMeas 0) zero_le_one
  | succ s ih =>
    let consMap : ℝ × (Fin s → ℝ) → (Fin (s + 1) → ℝ) := fun p => Fin.cons p.1 p.2
    have hcons_m : Measurable consMap :=
      measurable_pi_iff.mpr fun i => Fin.cases measurable_fst
        (fun j => (measurable_pi_apply j).comp measurable_snd) i
    have hfun :
      (fun p : ℝ × (Fin s → ℝ) => ENNReal.ofReal (∏ b : Fin (s + 1), expReal (consMap p b))) =
        fun p => ENNReal.ofReal (expReal p.1 * ∏ j : Fin s, expReal (p.2 j)) := by
      ext ⟨t, y⟩; congr 1;
        exact Fin.prod_univ_succ (fun b : Fin (s + 1) => expReal (consMap (t, y) b))
    change nnIntegral ((prodProb unif01 (unitCubeMeas s)).map consMap hcons_m) _ = _
    rw [nnIntegral_map, hfun]
    -- Restrict to `[0, 1] × [0, 1]^s` where factors are bounded by `expReal 1` and `(expReal 1)^s`
    let f1 : ℝ → ℝ := fun t => if t ∈ Set.Icc (0 : ℝ) 1 then expReal t else 0
    let g1 : (Fin s → ℝ) → ℝ := fun y => if y ∈ unitCube s then ∏ j : Fin s, expReal (y j) else 0
    have hexp_m : Measurable expReal :=
      measurable_of_continuous_borel (continuousOn_univ.mp analyticOnNhd_expReal.continuousOn)
    have hf1_m : Measurable f1 := measurable_ite_real (measurableSet_Icc_real 0 1) hexp_m
    have huc_m : MeasurableSet (unitCube s) := measurableSet_unitCube s
    have hexpP_m : Measurable (fun y : Fin s → ℝ => ∏ j : Fin s, expReal (y j)) :=
      measurable_pi_of_continuous (continuousOn_univ.mp (analyticOnNhd_expProd s).continuousOn)
    have hg1_m : Measurable g1 := measurable_ite_real huc_m hexpP_m
    have hbox_m : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ unitCube s) :=
      (measurableSet_Icc_real 0 1).prod huc_m
    have hbox_c : (prodProb unif01 (unitCubeMeas s)) (Set.Icc (0 : ℝ) 1 ×ˢ unitCube s)ᶜ = 0 := by
      rw [(prodProb unif01 (unitCubeMeas s)).compl_eq hbox_m,
        prodProb_prod _ _ (measurableSet_Icc_real 0 1) huc_m,
        show unif01 (Set.Icc (0 : ℝ) 1) = 1 by
          have := unif01.add_compl (measurableSet_Icc_real 0 1);
            rw [unif01_Icc01_compl, add_zero] at this; exact this,
        show unitCubeMeas s (unitCube s) = 1 by
          have := (unitCubeMeas s).add_compl huc_m;
            rw [unitCubeMeas_unitCube_compl s, add_zero] at this; exact this,
        one_mul, tsub_self]
    have hm_orig_f :
      Measurable (fun p : ℝ × (Fin s → ℝ) => expReal p.1 * ∏ j : Fin s, expReal (p.2 j)) :=
      measurable_mul_real (hexp_m.comp measurable_fst) (hexpP_m.comp measurable_snd)
    have hm_res_f : Measurable (fun p : ℝ × (Fin s → ℝ) => f1 p.1 * g1 p.2) :=
      measurable_mul_real (hf1_m.comp measurable_fst) (hg1_m.comp measurable_snd)
    have hm_orig := ofReal_measurable_level_sets hm_orig_f
    have hm_res := ofReal_measurable_level_sets hm_res_f
    rw [nnIntegral_congr_ae (prodProb unif01 (unitCubeMeas s)) hm_orig.1 hm_orig.2 hm_res.1 hm_res.2
      hbox_m hbox_c (fun p hp => by simp only [f1, g1, hp.1, hp.2, ↓reduceIte])]
    have hMf : 0 ≤ expReal 1 := zero_le_one.trans (one_le_expReal zero_le_one)
    rw [nnIntegral_prod_mul unif01 (unitCubeMeas s) hf1_m hg1_m hMf (pow_nonneg hMf s)
      (fun t => by
        dsimp only [f1]; split_ifs with ht
        · exact zero_le_one.trans (one_le_expReal ht.1)
        · exact le_rfl)
      (fun y => by
        dsimp only [g1]; split_ifs with hy
        · exact Finset.prod_nonneg fun j _ =>
            zero_le_one.trans (one_le_expReal (hy j (Set.mem_univ j)).1)
        · exact le_rfl)
      (fun t => by
        dsimp only [f1]; split_ifs with ht
        · exact expReal_mono ht.1 ht.2
        · exact hMf)
      (fun y => by
        dsimp only [g1]; split_ifs with hy
        · calc ∏ j : Fin s, expReal (y j)
              ≤ ∏ _j : Fin s, expReal 1 := Finset.prod_le_prod₀
                (fun j _ => zero_le_one.trans (one_le_expReal (hy j (Set.mem_univ j)).1))
                (fun j _ => expReal_mono (hy j (Set.mem_univ j)).1 (hy j (Set.mem_univ j)).2)
            _ = (expReal 1) ^ s := by simp
        · exact pow_nonneg hMf s)]
    have hmf1 := ofReal_measurable_level_sets hf1_m
    have hme := ofReal_measurable_level_sets hexp_m
    have hmg1 := ofReal_measurable_level_sets hg1_m
    have hmep := ofReal_measurable_level_sets hexpP_m
    rw [nnIntegral_congr_ae unif01 hmf1.1 hmf1.2 hme.1 hme.2 (measurableSet_Icc_real 0 1)
      unif01_Icc01_compl
        (fun t ht => by simp only [f1, ht, ↓reduceIte]),
      nnIntegral_congr_ae (unitCubeMeas s) hmg1.1 hmg1.2 hmep.1 hmep.2 huc_m
        (unitCubeMeas_unitCube_compl s)
        (fun y hy => by simp only [g1, hy, ↓reduceIte]),
      nnIntegral_unif01_expReal, ih, ← ENNReal.ofReal_mul (by
        linarith [one_le_expReal zero_le_one]),
      pow_succ']

/-- Reduction of a single-coordinate `nnIntegral` on `unitCubeMeas s` to 1D `unif01`. -/
lemma nnIntegral_unitCube_coord0 (s : ℕ) (hs : 1 ≤ s) {f : ℝ → ℝ≥0∞}
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {t | c ≤ f t})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {t | c < f t}) :
    nnIntegral (unitCubeMeas s) (fun x => f (x ⟨0, hs⟩)) = nnIntegral unif01 f := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let consMap : ℝ × (Fin s' → ℝ) → (Fin (s' + 1) → ℝ) := fun p => Fin.cons p.1 p.2
  have hcons_m : Measurable consMap :=
    measurable_pi_iff.mpr fun i => Fin.cases measurable_fst
      (fun j => (measurable_pi_apply j).comp measurable_snd) i
  change nnIntegral ((prodProb unif01 (unitCubeMeas s')).map consMap hcons_m)
    (fun x => f (x ⟨0, hs⟩)) = nnIntegral unif01 f
  rw [nnIntegral_map]
  have hfun : (fun p : ℝ × (Fin s' → ℝ) => f (consMap p ⟨0, hs⟩)) = fun p => f p.1 := by
    ext ⟨t, y⟩; rfl
  rw [hfun]
  unfold nnIntegral
  refine iSup_congr fun K => ?_
  congr 1
  unfold probExpect
  refine iSup_congr fun n => ?_
  unfold dyadicL
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  let A : Set ℝ := {t : ℝ | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
    min 1 (f t / ((2 ^ K : ℕ) : ℝ≥0∞))}
  have hAm : MeasurableSet A := (isUnitMeasurable_min_one_div_two_pow K hm1 hm2).2.1 _
  have hpre : {p : ℝ × (Fin s' → ℝ) | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
      min 1 (f p.1 / ((2 ^ K : ℕ) : ℝ≥0∞))} = A ×ˢ Set.univ := by
    ext ⟨t, y⟩; simp [A]
  rw [hpre, prodProb_prod unif01 (unitCubeMeas s') hAm MeasurableSet.univ,
    (unitCubeMeas s').univ, mul_one]

lemma mixedPartialDeriv_zero {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    mixedPartialDeriv (fun _ : Fin s => 0) f = f := by
  unfold mixedPartialDeriv
  suffices ∀ L : List (Fin s), L.foldr (fun b g => (partialDeriv b)^[0] g) f = f from this _
  intro L
  induction L with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons, Function.iterate_zero_apply, ih]

open Classical in
/-- Exact Lebesgue integral of the witness family: `∫_{[0,1]^s} f_{N,θ}(x) dx = (exp(1) - 1)^s +
Δ`. -/
lemma unitCubeIntegral_witnessFn (s : ℕ) (hs : 1 ≤ s) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (N : ℕ) {θ : ℕ → ℝ} (hθ : ∀ k, |θ k| ≤ 1 / 2) :
    unitCubeIntegral s (witnessFn s hs Δ N θ) = (expReal 1 - 1) ^ s + Δ := by
  let b₀ : Fin s := ⟨0, hs⟩
  have hpan := witnessFn_mem_PanSmoothClass s hs hΔ N hθ
  have huc_m : MeasurableSet (unitCube s) := measurableSet_unitCube s
  have hf_ge : ∀ x ∈ unitCube s, (1 / 2 : ℝ) ≤ witnessFn s hs Δ N θ x := by
    intro x hx
    have h0 := hpan.2.2 (fun _ => 0) x hx
    rwa [mixedPartialDeriv_zero] at h0
  obtain ⟨Kf, hKf0, hKf⟩ := hpan.2.1
  have hf_le : ∀ x ∈ unitCube s, witnessFn s hs Δ N θ x ≤ Kf := by
    intro x hx
    have h0 := hKf (fun _ => 0) x hx
    rw [mixedPartialDeriv_zero] at h0
    exact (abs_le.mp h0).2
  -- Negative part vanishes a.e. because `witnessFn ≥ 1/2 > 0` on `unitCube s`
  have hneg0 : nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (-witnessFn s hs Δ N θ x)) =
    0 := by
    have hm1 := ofReal_measurable_level_sets (measurable_neg_real hpan.measurable)
    have hm0 := ofReal_measurable_level_sets (h := fun _ : Fin s → ℝ => (0 : ℝ)) measurable_const
    have hcongr := nnIntegral_congr_ae (unitCubeMeas s) hm1.1 hm1.2 hm0.1 hm0.2
      huc_m (unitCubeMeas_unitCube_compl s) fun x hx => by
        rw [ENNReal.ofReal_of_nonpos (by linarith [hf_ge x hx]), ENNReal.ofReal_zero]
    rw [hcongr]
    simpa using nnIntegral_zero (unitCubeMeas s)
  unfold unitCubeIntegral
  rw [hneg0, ENNReal.toReal_zero, sub_zero]
  -- Split `θ_k = max (θ k) 0 - max (-θ k) 0` into nonnegative entire power series `a₊, a₋`
  let aPos : ℕ → ℝ := fun j => match j with | 0 => 0 | k + 1 => max (θ k) 0
  let aNeg : ℕ → ℝ := fun j => match j with | 0 => 0 | k + 1 => max (-θ k) 0
  have haPos_nn : ∀ j, 0 ≤ aPos j := fun j => by cases j <;> simp [aPos]
  have haNeg_nn : ∀ j, 0 ≤ aNeg j := fun j => by cases j <;> simp [aNeg]
  have haPos_le : ∀ j, aPos j ≤ 1 / 2 := fun j => by
    cases j with
    | zero => simp [aPos]
    | succ k => simp only [aPos, max_le_iff]; exact ⟨(abs_le.mp (hθ k)).2, by norm_num⟩
  have haNeg_le : ∀ j, aNeg j ≤ 1 / 2 := fun j => by
    cases j with
    | zero => simp [aNeg]
    | succ k =>
      simp only [aNeg, max_le_iff]; exact ⟨by linarith [(abs_le.mp (hθ k)).1], by norm_num⟩
  have hsplit_theta : ∀ k, θ k = aPos (k + 1) - aNeg (k + 1) := by
    intro k; simp only [aPos, aNeg]
    rcases le_total 0 (θ k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  let cPos : ℝ := ∑' j : ℕ, aPos j / ((j + 1).factorial : ℝ)
  let cNeg : ℝ := ∑' j : ℕ, aNeg j / ((j + 1).factorial : ℝ)
  have hs_e1 : Summable (fun j : ℕ => (1 / ((j + 1).factorial : ℝ)) * (1 : ℝ) ^ (j + 1)) := by
    simpa only [Function.comp_def] using (summable_expReal 1).comp_injective Nat.succ_injective
  have hcPos_sum : Summable (fun j : ℕ => aPos j / ((j + 1).factorial : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun j => by have := haPos_nn j; positivity) (fun j => ?_)
      (hs_e1.mul_left (1 / 2 : ℝ))
    rw [one_pow, mul_one,
      show (1 / 2 : ℝ) * (1 / ((j + 1).factorial : ℝ)) = (1 / 2) / ((j + 1).factorial : ℝ) by ring]
    exact div_le_div_of_nonneg_right (haPos_le j) (Nat.cast_nonneg _)
  have hcNeg_sum : Summable (fun j : ℕ => aNeg j / ((j + 1).factorial : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun j => by have := haNeg_nn j; positivity) (fun j => ?_)
      (hs_e1.mul_left (1 / 2 : ℝ))
    rw [one_pow, mul_one,
      show (1 / 2 : ℝ) * (1 / ((j + 1).factorial : ℝ)) = (1 / 2) / ((j + 1).factorial : ℝ) by ring]
    exact div_le_div_of_nonneg_right (haNeg_le j) (Nat.cast_nonneg _)
  have hcPos_nn : 0 ≤ cPos := tsum_nonneg fun j => by have := haPos_nn j; positivity
  have hcNeg_nn : 0 ≤ cNeg := tsum_nonneg fun j => by have := haNeg_nn j; positivity
  -- Algebraic identity: `perturbFn θ t + (cPos + expSeries aNeg t) = expSeries aPos t + cNeg`
  have hpert_id : ∀ t : ℝ, perturbFn θ t + (cPos + expSeries aNeg t) = expSeries aPos t + cNeg := by
    intro t
    have hsPos := summable_expSeries (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun j => by rw [abs_of_nonneg (haPos_nn j)]; exact haPos_le j) t
    have hsNeg := summable_expSeries (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun j => by rw [abs_of_nonneg (haNeg_nn j)]; exact haNeg_le j) t
    have hePos : expSeries aPos t = ∑' k : ℕ,
      (aPos (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (k + 1) := by
      unfold expSeries; rw [hsPos.tsum_eq_zero_add]; simp [aPos]
    have heNeg : expSeries aNeg t = ∑' k : ℕ,
      (aNeg (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (k + 1) := by
      unfold expSeries; rw [hsNeg.tsum_eq_zero_add]; simp [aNeg]
    have hcPos_eq : cPos = ∑' k : ℕ, aPos (k + 1) / ((k + 2).factorial : ℝ) := by
      dsimp only [cPos]; rw [hcPos_sum.tsum_eq_zero_add]; simp [aPos]
    have hcNeg_eq : cNeg = ∑' k : ℕ, aNeg (k + 1) / ((k + 2).factorial : ℝ) := by
      dsimp only [cNeg]; rw [hcNeg_sum.tsum_eq_zero_add]; simp [aNeg]
    have hs1 : Summable (fun k : ℕ => (aPos (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (k + 1)) := by
      simpa only [Function.comp_def] using hsPos.comp_injective Nat.succ_injective
    have hs2 : Summable (fun k : ℕ => (aNeg (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (k + 1)) := by
      simpa only [Function.comp_def] using hsNeg.comp_injective Nat.succ_injective
    have hs3 : Summable (fun k : ℕ => aPos (k + 1) / ((k + 2).factorial : ℝ)) := by
      simpa only [Function.comp_def] using hcPos_sum.comp_injective Nat.succ_injective
    have hs4 : Summable (fun k : ℕ => aNeg (k + 1) / ((k + 2).factorial : ℝ)) := by
      simpa only [Function.comp_def] using hcNeg_sum.comp_injective Nat.succ_injective
    have hdiff : (expSeries aPos t - expSeries aNeg t) - (cPos - cNeg) = perturbFn θ t := by
      rw [hePos, heNeg, hcPos_eq, hcNeg_eq, ← hs1.tsum_sub hs2, ← hs3.tsum_sub hs4,
        ← (hs1.sub hs2).tsum_sub (hs3.sub hs4)]
      unfold perturbFn
      refine tsum_congr fun k => ?_
      have hfac2 : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hsplit_theta k, hfac2]; ring
    linarith
  -- Restrict all functions to `unitCube s` so they are nonnegative and globally bounded
  let restrictUC : ((Fin s → ℝ) → ℝ) → ((Fin s → ℝ) → ℝ) :=
    fun g x => if x ∈ unitCube s then g x else 0
  have hres_meas : ∀ {g : (Fin s → ℝ) → ℝ}, Measurable g → Measurable (restrictUC g) :=
    fun hg => measurable_ite_real huc_m hg
  have hres_int : ∀ {g : (Fin s → ℝ) → ℝ}, Measurable g →
      nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (restrictUC g x)) =
      nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (g x)) := by
    intro g hg
    have hm1 := ofReal_measurable_level_sets (hres_meas hg)
    have hm2 := ofReal_measurable_level_sets hg
    exact nnIntegral_congr_ae (unitCubeMeas s) hm1.1 hm1.2 hm2.1 hm2.2
      huc_m (unitCubeMeas_unitCube_compl s) fun x hx => by simp [restrictUC, hx]
  let fW := restrictUC (witnessFn s hs Δ N θ)
  let fExp := restrictUC (fun x : Fin s → ℝ => ∏ b : Fin s, expReal (x b))
  let fSpk := restrictUC (fun x : Fin s → ℝ => Δ * ((N + 1 : ℕ) : ℝ) * (x b₀) ^ N)
  let fPos := restrictUC (fun x : Fin s → ℝ => expSeries aPos (x b₀))
  let fNeg := restrictUC (fun x : Fin s → ℝ => expSeries aNeg (x b₀))
  have hExp_m : Measurable (fun x : Fin s → ℝ => ∏ b : Fin s, expReal (x b)) :=
    measurable_pi_of_continuous (continuousOn_univ.mp (analyticOnNhd_expProd s).continuousOn)
  have hSpk_m : Measurable (fun x : Fin s → ℝ => Δ * ((N + 1 : ℕ) : ℝ) * (x b₀) ^ N) :=
    measurable_pi_of_continuous (continuous_const.mul ((continuous_apply b₀).pow N))
  have hPos1_m : Measurable (expSeries aPos) :=
    measurable_of_continuous_borel (continuousOn_univ.mp
      (analyticOnNhd_expSeries (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun j => by rw [abs_of_nonneg (haPos_nn j)]; exact haPos_le j)).continuousOn)
  have hNeg1_m : Measurable (expSeries aNeg) :=
    measurable_of_continuous_borel (continuousOn_univ.mp
      (analyticOnNhd_expSeries (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun j => by rw [abs_of_nonneg (haNeg_nn j)]; exact haNeg_le j)).continuousOn)
  have hPos_m : Measurable (fun x : Fin s → ℝ => expSeries aPos (x b₀)) :=
    hPos1_m.comp (measurable_pi_apply b₀)
  have hNeg_m : Measurable (fun x : Fin s → ℝ => expSeries aNeg (x b₀)) :=
    hNeg1_m.comp (measurable_pi_apply b₀)
  have heq_point : ∀ x : Fin s → ℝ,
      fW x + (restrictUC (fun _ => cPos) x + fNeg x) =
      (fExp x + fSpk x) + (fPos x + restrictUC (fun _ => cNeg) x) := by
    intro x
    by_cases hx : x ∈ unitCube s
    · simp only [fW, fExp, fSpk, fPos, fNeg, restrictUC, hx, ↓reduceIte]
      unfold witnessFn
      have hp := hpert_id (x b₀)
      linarith
    · simp [fW, fExp, fSpk, fPos, fNeg, restrictUC, hx]
  have hfW_nn : ∀ x, 0 ≤ fW x := fun x => by
    dsimp only [fW, restrictUC]; split_ifs with hx
    · linarith [hf_ge x hx]
    · exact le_rfl
  have hfExp_nn : ∀ x, 0 ≤ fExp x := fun x => by
    dsimp only [fExp, restrictUC]; split_ifs with hx
    · exact Finset.prod_nonneg fun b _ =>
        zero_le_one.trans (one_le_expReal (hx b (Set.mem_univ b)).1)
    · exact le_rfl
  have hfSpk_nn : ∀ x, 0 ≤ fSpk x := fun x => by
    dsimp only [fSpk, restrictUC]; split_ifs with hx
    · have := (hx b₀ (Set.mem_univ b₀)).1; positivity
    · exact le_rfl
  have hfPos_nn : ∀ x, 0 ≤ fPos x := fun x => by
    dsimp only [fPos, restrictUC]; split_ifs with hx
    · exact tsum_nonneg fun j => by have := haPos_nn j; have :=
        (hx b₀ (Set.mem_univ b₀)).1; positivity
    · exact le_rfl
  have hfNeg_nn : ∀ x, 0 ≤ fNeg x := fun x => by
    dsimp only [fNeg, restrictUC]; split_ifs with hx
    · exact tsum_nonneg fun j => by have := haNeg_nn j; have :=
        (hx b₀ (Set.mem_univ b₀)).1; positivity
    · exact le_rfl
  let M : ℝ := Kf + (expReal 1) ^ s + Δ * ((N + 1 : ℕ) : ℝ) + expReal 1 + cPos + cNeg + 1
  have hM0 : 0 ≤ M := by
    have : 1 ≤ expReal 1 := one_le_expReal zero_le_one; positivity
  have he1_nn : 0 ≤ expReal 1 := zero_le_one.trans (one_le_expReal zero_le_one)
  have hfW_le : ∀ x, fW x ≤ M := fun x => by
    dsimp only [fW, restrictUC]; split_ifs with hx
    · have := hf_le x hx; have : 0 ≤ (expReal 1) ^ s := pow_nonneg he1_nn s
      have : 0 ≤ Δ * ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    · exact hM0
  have hfExp_le : ∀ x, fExp x ≤ M := fun x => by
    dsimp only [fExp, restrictUC]; split_ifs with hx
    · have hle : ∏ b : Fin s, expReal (x b) ≤ (expReal 1) ^ s := by
        calc ∏ b : Fin s, expReal (x b)
            ≤ ∏ _b : Fin s, expReal 1 := Finset.prod_le_prod₀
              (fun b _ => zero_le_one.trans (one_le_expReal (hx b (Set.mem_univ b)).1))
              (fun b _ => expReal_mono (hx b (Set.mem_univ b)).1 (hx b (Set.mem_univ b)).2)
          _ = (expReal 1) ^ s := by simp
      have : 0 ≤ Δ * ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    · exact hM0
  have hfSpk_le : ∀ x, fSpk x ≤ M := fun x => by
    dsimp only [fSpk, restrictUC]; split_ifs with hx
    · have hpow : (x b₀) ^ N ≤ 1 :=
        pow_le_one₀ (hx b₀ (Set.mem_univ b₀)).1 (hx b₀ (Set.mem_univ b₀)).2
      have h1 : Δ * ((N + 1 : ℕ) : ℝ) * (x b₀) ^ N ≤ Δ * ((N + 1 : ℕ) : ℝ) := by
        nlinarith [show 0 ≤ Δ * ((N + 1 : ℕ) : ℝ) by positivity]
      have : 0 ≤ (expReal 1) ^ s := pow_nonneg he1_nn s
      linarith
    · exact hM0
  have hfPos_le : ∀ x, fPos x ≤ M := fun x => by
    dsimp only [fPos, restrictUC]; split_ifs with hx
    · have h1 := abs_expSeries_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun j => by rw [abs_of_nonneg (haPos_nn j)]; exact haPos_le j) (x b₀)
      rw [abs_of_nonneg (hx b₀ (Set.mem_univ b₀)).1] at h1
      have h2 := expReal_mono (hx b₀ (Set.mem_univ b₀)).1 (hx b₀ (Set.mem_univ b₀)).2
      have h3 : expSeries aPos (x b₀) ≤ expReal 1 := by linarith [(abs_le.mp h1).2]
      have : 0 ≤ (expReal 1) ^ s := pow_nonneg he1_nn s
      have : 0 ≤ Δ * ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    · exact hM0
  have hfNeg_le : ∀ x, fNeg x ≤ M := fun x => by
    dsimp only [fNeg, restrictUC]; split_ifs with hx
    · have h1 := abs_expSeries_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun j => by rw [abs_of_nonneg (haNeg_nn j)]; exact haNeg_le j) (x b₀)
      rw [abs_of_nonneg (hx b₀ (Set.mem_univ b₀)).1] at h1
      have h2 := expReal_mono (hx b₀ (Set.mem_univ b₀)).1 (hx b₀ (Set.mem_univ b₀)).2
      have h3 : expSeries aNeg (x b₀) ≤ expReal 1 := by linarith [(abs_le.mp h1).2]
      have : 0 ≤ (expReal 1) ^ s := pow_nonneg he1_nn s
      have : 0 ≤ Δ * ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    · exact hM0
  have hrcPos_le : ∀ x, restrictUC (fun _ => cPos) x ≤ M := fun x => by
    dsimp only [restrictUC]; split_ifs
    · have : 0 ≤ (expReal 1) ^ s := pow_nonneg he1_nn s
      have : 0 ≤ Δ * ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    · exact hM0
  have hrcNeg_le : ∀ x, restrictUC (fun _ => cNeg) x ≤ M := fun x => by
    dsimp only [restrictUC]; split_ifs
    · have : 0 ≤ (expReal 1) ^ s := pow_nonneg he1_nn s
      have : 0 ≤ Δ * ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    · exact hM0
  have hrcPos_nn : ∀ x, 0 ≤ restrictUC (fun _ => cPos) x := fun x => by
    dsimp only [restrictUC]; split_ifs
    · exact hcPos_nn
    · exact le_rfl
  have hrcNeg_nn : ∀ x, 0 ≤ restrictUC (fun _ => cNeg) x := fun x => by
    dsimp only [restrictUC]; split_ifs
    · exact hcNeg_nn
    · exact le_rfl
  have hbal :
    nnIntegral (unitCubeMeas s) (fun x =>
    ENNReal.ofReal (fW x + (restrictUC (fun _ => cPos) x + fNeg x))) =
      nnIntegral (unitCubeMeas s) (fun x =>
        ENNReal.ofReal ((fExp x + fSpk x) + (fPos x + restrictUC (fun _ => cNeg) x))) := by
    congr 1; ext x; rw [heq_point x]
  rw [nnIntegral_add_ofReal (unitCubeMeas s) (hres_meas hpan.measurable)
        (measurable_add_real (hres_meas measurable_const) (hres_meas hNeg_m)) (M := 2 * M) (by
          linarith)
        hfW_nn (fun x => add_nonneg (hrcPos_nn x) (hfNeg_nn x))
        (fun x => by linarith [hfW_le x]) (fun x => by linarith [hrcPos_le x, hfNeg_le x]),
      nnIntegral_add_ofReal (unitCubeMeas s) (hres_meas measurable_const) (hres_meas hNeg_m)
        hM0 hrcPos_nn hfNeg_nn hrcPos_le hfNeg_le,
      nnIntegral_add_ofReal (unitCubeMeas s)
        (measurable_add_real (hres_meas hExp_m) (hres_meas hSpk_m))
        (measurable_add_real (hres_meas hPos_m) (hres_meas measurable_const)) (M := 2 * M) (by
          linarith)
        (fun x => add_nonneg (hfExp_nn x) (hfSpk_nn x))
        (fun x => add_nonneg (hfPos_nn x) (hrcNeg_nn x))
        (fun x => by linarith [hfExp_le x, hfSpk_le x])
        (fun x => by linarith [hfPos_le x, hrcNeg_le x]),
      nnIntegral_add_ofReal (unitCubeMeas s) (hres_meas hExp_m) (hres_meas hSpk_m)
        hM0 hfExp_nn hfSpk_nn hfExp_le hfSpk_le,
      nnIntegral_add_ofReal (unitCubeMeas s) (hres_meas hPos_m) (hres_meas measurable_const)
        hM0 hfPos_nn hrcNeg_nn hfPos_le hrcNeg_le] at hbal
  rw [hres_int hpan.measurable, hres_int measurable_const, hres_int hNeg_m,
      hres_int hExp_m, hres_int hSpk_m, hres_int hPos_m, hres_int measurable_const] at hbal
  -- Evaluate each elementary term
  have hI_Exp : nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (∏ b : Fin s, expReal (x b))) =
      ENNReal.ofReal ((expReal 1 - 1) ^ s) := nnIntegral_unitCube_expProd s
  have hI_Spk :
    nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (Δ * ((N + 1 : ℕ) : ℝ) * (x b₀) ^ N)) =
      ENNReal.ofReal Δ := by
    have hm := ofReal_measurable_level_sets (measurable_of_continuous_borel
      (continuous_const.mul (continuous_pow N)) : Measurable fun t : ℝ =>
        Δ * ((N + 1 : ℕ) : ℝ) * t ^ N)
    rw [nnIntegral_unitCube_coord0 s hs hm.1 hm.2,
      nnIntegral_unif01_restrict_Ico
        (measurable_of_continuous_borel (continuous_const.mul (continuous_pow N)) :
          Measurable fun t : ℝ => Δ * ((N + 1 : ℕ) : ℝ) * t ^ N)]
    have hfun :
      (fun t : ℝ =>
      ENNReal.ofReal (if t ∈ Set.Ico (0 : ℝ) 1 then Δ * ((N + 1 : ℕ) : ℝ) * t ^ N else 0)) =
        fun t => ENNReal.ofReal ((Δ * ((N + 1 : ℕ) : ℝ)) *
          (if t ∈ Set.Ico (0 : ℝ) 1 then t ^ N else 0)) := by
      ext t; split_ifs <;> simp
    have hpow_m : Measurable (fun t : ℝ => if t ∈ Set.Ico (0 : ℝ) 1 then t ^ N else 0) :=
      measurable_ite_real (measurableSet_Ico_real 0 1)
        (measurable_of_continuous_borel (continuous_pow N))
    rw [hfun, nnIntegral_const_mul_ofReal unif01 (by positivity) hpow_m zero_le_one
      (fun t => by
        split_ifs with ht
        · exact pow_nonneg ht.1 N
        · exact le_rfl)
      (fun t => by
        split_ifs with ht
        · exact pow_le_one₀ ht.1 ht.2.le
        · exact zero_le_one),
      nnIntegral_unif01_pow N, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hnz : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hI_Pos : nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (expSeries aPos (x b₀))) =
      ENNReal.ofReal cPos := by
    have hm := ofReal_measurable_level_sets hPos1_m
    rw [nnIntegral_unitCube_coord0 s hs hm.1 hm.2]
    exact nnIntegral_unif01_nonneg_expSeries (by norm_num) haPos_nn haPos_le
  have hI_Neg : nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (expSeries aNeg (x b₀))) =
      ENNReal.ofReal cNeg := by
    have hm := ofReal_measurable_level_sets hNeg1_m
    rw [nnIntegral_unitCube_coord0 s hs hm.1 hm.2]
    exact nnIntegral_unif01_nonneg_expSeries (by norm_num) haNeg_nn haNeg_le
  rw [hI_Exp, hI_Spk, hI_Pos, hI_Neg,
      nnIntegral_const_ofReal (unitCubeMeas s) hcPos_nn,
      nnIntegral_const_ofReal (unitCubeMeas s) hcNeg_nn] at hbal
  have hfin : ENNReal.ofReal cPos + ENNReal.ofReal cNeg ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hEq : nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (witnessFn s hs Δ N θ x)) =
      ENNReal.ofReal ((expReal 1 - 1) ^ s) + ENNReal.ofReal Δ :=
    (ENNReal.add_left_inj hfin).mp hbal
  rw [hEq, ← ENNReal.ofReal_add (pow_nonneg (by linarith [one_le_expReal zero_le_one]) s) hΔ,
    ENNReal.toReal_ofReal (add_nonneg (pow_nonneg (by linarith [one_le_expReal zero_le_one]) s) hΔ)]


end SolveAll.QMCConfidenceIntervalsNoEnvelope

end

end Papers.qmc_ci_bounds
