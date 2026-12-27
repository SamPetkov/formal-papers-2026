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

public import Papers.hr_gof.Part03

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 4)

Part 4 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section BorelAndProb
namespace SubProbMeasure
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Product of two sub-probability measures defined via Tonelli's iterated expectation. -/
noncomputable def prod (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') :
    SubProbMeasure (Ω × Ω') where
  prob A := μ.expect (fun x => ν.prob {y | (x, y) ∈ A})
  prob_nonneg A := by
    by_cases hA : MeasurableSet A
    · exact μ.expect_nonneg (measurable_prod_slice ν hA)
    · unfold expect
      by_cases hbdd : BddAbove (Set.range (expectApprox μ (fun x => ν.prob {y | (x, y) ∈ A})))
      · exact le_trans (μ.expectApprox_nonneg _ 0) (le_ciSup hbdd 0)
      · simp [Real.iSup_of_not_bddAbove hbdd]
  prob_univ_le_one := by
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ (Set.univ : Set (Ω × Ω'))}) =
        fun _ => ν.prob Set.univ := by ext x; simp
    rw [heq, μ.expect_const (ν.prob_nonneg Set.univ) ν.prob_univ_le_one]
    nlinarith [ν.prob_nonneg Set.univ, ν.prob_univ_le_one,
      μ.prob_nonneg Set.univ, μ.prob_univ_le_one]
  prob_empty := by
    have heq : (fun x : Ω => ν.prob {y : Ω' | (x, y) ∈ (∅ : Set (Ω × Ω'))}) = fun _ => 0 := by
      ext x; simpa using ν.prob_empty
    rw [heq]; simpa using μ.expect_const (c := 0) le_rfl zero_le_one
  prob_mono A B hA hB hAB := by
    refine μ.expect_mono (measurable_prod_slice ν hA) (measurable_prod_slice ν hB) fun x => ?_
    exact ν.prob_mono ((measurable_const.prodMk measurable_id) hA)
      ((measurable_const.prodMk measurable_id) hB) (fun y hy => hAB hy)
  prob_iUnion f hf hdisj := by
    let g : ℕ → Ω → ℝ := fun N x => ∑ k ∈ Finset.range N, ν.prob {y | (x, y) ∈ f k}
    have hg_meas : ∀ N, Measurable (g N) := fun N =>
      measurable_finset_sum_real _ fun k _ => measurable_prod_slice ν (hf k)
    have hg_mono : ∀ x, Monotone (fun N => g N x) := fun x =>
      monotone_nat_of_le_succ fun N => by
        simp only [g, Finset.sum_range_succ]; linarith [ν.prob_nonneg {y | (x, y) ∈ f N}]
    have hg_le1 : ∀ N x, g N x ≤ 1 := fun N x => by
      simp only [g]
      have hdisj_x : ((Finset.range N : Set ℕ)).PairwiseDisjoint (fun k => {y | (x, y) ∈ f k}) := by
        intro i _ j _ hij; change Disjoint _ _; rw [Set.disjoint_left]; intro y h1 h2
        exact Set.disjoint_left.mp (hdisj hij) h1 h2
      have hsum_eq := ν.prob_finset_biUnion (Finset.range N)
        (fun k _ => show MeasurableSet {y : Ω' | (x, y) ∈ f k} from
          (measurable_const.prodMk measurable_id) (hf k)) hdisj_x
      rw [← hsum_eq]
      exact ν.prob_le_one (MeasurableSet.biUnion (Finset.range N).countable_toSet
        fun k _ => (measurable_const.prodMk measurable_id) (hf k))
    have hg_lim : ∀ x, Tendsto (fun N => g N x) atTop (𝓝 (ν.prob {y | (x, y) ∈ ⋃ n, f n})) :=
      fun x => by
        have hunion : {y : Ω' | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y : Ω' | (x, y) ∈ f n} := by ext y; simp
        rw [hunion]
        have hdisj_x : Pairwise (Disjoint on fun n => {y : Ω' | (x, y) ∈ f n}) := by
          intro i j hij; change Disjoint _ _; rw [Set.disjoint_left]; intro y h1 h2
          exact Set.disjoint_left.mp (hdisj hij) h1 h2
        exact (ν.prob_iUnion _ (fun n =>
          (measurable_const.prodMk measurable_id) (hf n)) hdisj_x).tendsto_sum_nat
    have hmct :=
      μ.expect_mct hg_meas (measurable_prod_slice ν (MeasurableSet.iUnion hf)) hg_mono hg_lim
    have hpart : ∀ N, μ.expect (g N) = ∑ k ∈ Finset.range N,
        μ.expect (fun x => ν.prob {y | (x, y) ∈ f k}) := fun N =>
      μ.expect_finset_sum_fun (Finset.range N) (fun k _ => measurable_prod_slice ν (hf k))
        (fun k _ x => ν.prob_nonneg _) (hg_le1 N)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k =>
      μ.expect_nonneg (measurable_prod_slice ν (hf k)))]
    exact hmct.congr hpart

lemma prod_rect (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {s : Set Ω} {t : Set Ω'} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ.prod ν).prob (s ×ˢ t) = μ.prob s * ν.prob t := by
  classical
  change μ.expect (fun x => ν.prob {y | (x, y) ∈ s ×ˢ t}) = μ.prob s * ν.prob t
  have heq : (fun x => ν.prob {y | (x, y) ∈ s ×ˢ t}) =
      fun x => ν.prob t * (if x ∈ s then (1 : ℝ) else 0) := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, ν.prob_empty]
  rw [heq, μ.expect_const_mul_fun (ν.prob_nonneg t) (ν.prob_le_one ht)
    (measurable_ite_real hs measurable_const measurable_const)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num),
    μ.expect_indicator, mul_comm]

lemma prod_univ (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') :
    (μ.prod ν).prob Set.univ = μ.prob Set.univ * ν.prob Set.univ := by
  rw [← Set.univ_prod_univ]
  exact μ.prod_rect ν MeasurableSet.univ MeasurableSet.univ

/-- Tonelli/Fubini theorem for `expect` on product sub-probability measures. -/
lemma expect_prod (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') {f : Ω × Ω' → ℝ}
    (hf : Measurable f) :
    (μ.prod ν).expect f = μ.expect (fun x => ν.expect (fun y => f (x, y))) := by
  have hmeas_inner : ∀ m, Measurable (fun x => expectApprox ν (fun y => f (x, y)) m) := fun m => by
    unfold expectApprox
    refine measurable_const_mul_real _ (measurable_finset_sum_real (Finset.Icc (1 :
      ℕ) (2 ^ m)) fun k _ => ?_)
    exact measurable_prod_slice ν (measurable_real_iff.mp hf _)
  have hmeas_exp : Measurable (fun x => ν.expect (fun y => f (x, y))) := by
    refine measurable_iSup_monotone_real hmeas_inner
      (fun x => ν.expectApprox_bddAbove (hf.comp (measurable_const.prodMk measurable_id)))
  have hstep : ∀ m : ℕ, expectApprox (μ.prod ν) f m =
      μ.expect (fun x => expectApprox ν (fun y => f (x, y)) m) := by
    intro m
    unfold expectApprox
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsum_inner : (fun x => (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)}) =
        fun x => ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          (1 / (2 : ℝ) ^ m) * ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)} := by
      ext x; rw [Finset.mul_sum]
    rw [hsum_inner, μ.expect_finset_sum_fun (Finset.Icc (1 : ℕ) (2 ^ m))
      (f := fun k x => (1 / (2 : ℝ) ^ m) * ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)})
      (fun k _ =>
        measurable_const_mul_real (1 /
        (2 : ℝ) ^ m) (measurable_prod_slice ν (measurable_real_iff.mp hf _)))
      (fun k _ x => mul_nonneg (by positivity) (ν.prob_nonneg _))
      (fun x => by
        calc ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          (1 / (2 : ℝ) ^ m) * ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)}
            ≤ ∑ _k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 / (2 : ℝ) ^ m) * 1 := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact ν.prob_le_one
                ((measurable_const.prodMk measurable_id) (measurable_real_iff.mp hf _))
          _ = 1 := by
              simp only [mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              field_simp [h2m.ne'])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [μ.expect_const_mul_fun (c := 1 / (2 : ℝ) ^ m)
      (f := fun x => ν.prob {y | (k : ℝ) / (2 : ℝ) ^ m < f (x, y)}) (by positivity)
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by
            norm_num); exact div_le_one_of_le₀ this (by positivity))
      (measurable_prod_slice ν (measurable_real_iff.mp hf _))
      (fun x => ν.prob_nonneg _)
      (fun x =>
        ν.prob_le_one ((measurable_const.prodMk measurable_id) (measurable_real_iff.mp hf _)))]
    rfl
  have ht1 := (μ.prod ν).expectApprox_tendsto hf
  have ht2 := μ.expect_mct hmeas_inner hmeas_exp
    (fun x => ν.expectApprox_mono_nat (hf.comp (measurable_const.prodMk measurable_id)))
    (fun x => ν.expectApprox_tendsto (hf.comp (measurable_const.prodMk measurable_id)))
  exact tendsto_nhds_unique ht1 (ht2.congr fun m => (hstep m).symm)

lemma measurable_expect_slice (ν : SubProbMeasure Ω') {f : Ω × Ω' → ℝ} (hf : Measurable f) :
    Measurable (fun x => ν.expect (fun y => f (x, y))) := by
  refine measurable_iSup_monotone_real
    (fun m => by
      unfold expectApprox
      exact measurable_const_mul_real _ (measurable_finset_sum_real (Finset.Icc (1 :
        ℕ) (2 ^ m)) fun k _ =>
        measurable_prod_slice ν (measurable_real_iff.mp hf _)))
    (fun x => ν.expectApprox_bddAbove (hf.comp (measurable_const.prodMk measurable_id)))

/-- Dirac probability measure at a point `a : Ω`. -/
noncomputable def dirac (a : Ω) : SubProbMeasure Ω where
  prob s := by classical exact if a ∈ s then 1 else 0
  prob_nonneg s := by classical split_ifs <;> norm_num
  prob_univ_le_one := by classical simp
  prob_empty := by classical simp
  prob_mono s t _ _ hst := by
    classical
    by_cases ha : a ∈ s
    · simp [ha, hst ha]
    · split_ifs <;> norm_num
  prob_iUnion f _ hdisj := by
    classical
    by_cases ha : a ∈ ⋃ n, f n
    · obtain ⟨k, hka⟩ := Set.mem_iUnion.mp ha
      rw [ite_eq_left ha]
      have hsingle :
        HasSum (fun n => if a ∈ f n then (1 : ℝ) else 0) (if a ∈ f k then (1 : ℝ) else 0) :=
        hasSum_ite_eq k _ |>.congr_fun fun n => by
          by_cases hnk : n = k
          · subst hnk; simp
          · have hnot : a ∉ f n := Set.disjoint_left.mp (hdisj (Ne.symm hnk)) hka
            simp [hnk, hnot]
      simpa [hka] using hsingle
    · rw [ite_eq_right ha]
      have h0 : (fun n => if a ∈ f n then (1 : ℝ) else 0) = fun _ => 0 := by
        ext n; have hnot : a ∉ f n := fun h => ha (Set.mem_iUnion.mpr ⟨n, h⟩); simp [hnot]
      rw [h0]; exact hasSum_zero

lemma measurable_finCons {n : ℕ} :
    Measurable (fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- `n`-fold i.i.d. product sub-probability measure `μ^{⊗ n}` on `Fin n → Ω`. -/
noncomputable def iidSubProb (μ : SubProbMeasure Ω) : (n : ℕ) → SubProbMeasure (Fin n → Ω)
  | 0 => dirac Fin.elim0
  | n + 1 =>
    (μ.prod (iidSubProb μ n)).map (fun p => Fin.cons (α := fun _ => Ω) p.1 p.2) measurable_finCons

lemma iidSubProb_univ (μ : SubProbMeasure Ω) (n : ℕ) :
    (iidSubProb μ n).prob Set.univ = (μ.prob Set.univ) ^ n := by
  induction n with
  | zero => classical simp [iidSubProb, dirac]
  | succ n ih =>
    change (μ.prod (iidSubProb μ n)).prob Set.univ = (μ.prob Set.univ) ^ (n + 1)
    rw [prod_univ, ih, pow_succ']

lemma iidSubProb_pi_const (μ : SubProbMeasure Ω) (n : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    (iidSubProb μ n).prob {X : Fin n → Ω | ∀ i : Fin n, X i ∈ A} = (μ.prob A) ^ n := by
  induction n with
  | zero =>
    have huniv : {X : Fin 0 → Ω | ∀ i : Fin 0, X i ∈ A} = Set.univ := by ext X; simp
    rw [huniv, pow_zero]
    classical simp [iidSubProb, dirac]
  | succ n ih =>
    have hpre : (fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹'
        {X : Fin (n + 1) → Ω | ∀ i, X i ∈ A} =
        A ×ˢ {Y : Fin n → Ω | ∀ j : Fin n, Y j ∈ A} := by
      ext ⟨x, Y⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
    have hY_meas : MeasurableSet {Y : Fin n → Ω | ∀ j : Fin n, Y j ∈ A} := by
      have : {Y : Fin n → Ω | ∀ j : Fin n, Y j ∈ A} = ⋂ j : Fin n,
        (fun Y : Fin n → Ω => Y j) ⁻¹' A := by
        ext Y; simp
      rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) hA
    change (μ.prod (iidSubProb μ n)).prob
      ((fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹' {X | ∀ i, X i ∈ A}) =
      (μ.prob A) ^ (n + 1)
    rw [hpre, prod_rect μ (iidSubProb μ n) hA hY_meas, ih, pow_succ']

/-- `n`-fold i.i.d. common-minorant telescoping bound: if probability measures `μ, ν` share a
common minorant `τ` with remainder masses `≤ m`, then for every measurable `φ : (Fin n → Ω) → [0,
1]`,
`|E_{μ^{⊗ n}}[φ] - E_{ν^{⊗ n}}[φ]| ≤ n * m`. -/
lemma expect_iidSubProb_minorant_bound {μ ν τ σ₁ σ₂ : SubProbMeasure Ω} {m : ℝ}
    (hμ1 : μ.prob Set.univ = 1) (hν1 : ν.prob Set.univ = 1)
    (hs1 : τ.prob Set.univ + σ₁.prob Set.univ ≤ 1)
    (hs2 : τ.prob Set.univ + σ₂.prob Set.univ ≤ 1)
    (hμ : SubProbEq μ (τ.add σ₁ hs1)) (hν : SubProbEq ν (τ.add σ₂ hs2))
    (hm1 : σ₁.prob Set.univ ≤ m) (hm2 : σ₂.prob Set.univ ≤ m)
    (n : ℕ) {φ : (Fin n → Ω) → ℝ} (hφ : Measurable φ) :
    |(iidSubProb μ n).expect φ - (iidSubProb ν n).expect φ| ≤ (n : ℝ) * m := by
  induction n with
  | zero =>
    simp [iidSubProb]
  | succ n ih =>
    let F : Ω × (Fin n → Ω) → ℝ := fun p => φ (Fin.cons (α := fun _ => Ω) p.1 p.2)
    have hcomp : Measurable F := hφ.comp measurable_finCons
    change |((μ.prod (iidSubProb μ n)).map _ measurable_finCons).expect φ -
      ((ν.prod (iidSubProb ν n)).map _ measurable_finCons).expect φ| ≤ ((n + 1 : ℕ) : ℝ) * m
    rw [expect_map, expect_map]
    change |(μ.prod (iidSubProb μ n)).expect F - (ν.prod (iidSubProb ν n)).expect F| ≤
      ((n + 1 : ℕ) : ℝ) * m
    rw [expect_prod μ (iidSubProb μ n) hcomp, expect_prod ν (iidSubProb ν n) hcomp]
    let gμ : Ω → ℝ := fun x => (iidSubProb μ n).expect (fun Y => F (x, Y))
    let gν : Ω → ℝ := fun x => (iidSubProb ν n).expect (fun Y => F (x, Y))
    have hgμ_m : Measurable gμ := measurable_expect_slice (iidSubProb μ n) hcomp
    have hgν_m : Measurable gν := measurable_expect_slice (iidSubProb ν n) hcomp
    have htri : |μ.expect gμ - ν.expect gν| ≤
      |μ.expect gμ - μ.expect gν| + |μ.expect gν - ν.expect gν| := by
      have : μ.expect gμ - ν.expect gν =
        (μ.expect gμ - μ.expect gν) + (μ.expect gν - ν.expect gν) := by ring
      rw [this]; exact abs_add_le _ _
    have hpart2 : |μ.expect gν - ν.expect gν| ≤ m :=
      expect_minorant_bound hs1 hs2 hμ hν hm1 hm2 hgν_m
    have hpart1 : |μ.expect gμ - μ.expect gν| ≤ (n : ℝ) * m := by
      have hpw : ∀ x : Ω, |gμ x - gν x| ≤ (n : ℝ) * m := fun x =>
        ih (hcomp.comp (measurable_const.prodMk measurable_id))
      have hm_nonneg : 0 ≤ m := le_trans (σ₁.prob_nonneg Set.univ) hm1
      have hnm_nonneg : 0 ≤ (n : ℝ) * m := mul_nonneg (Nat.cast_nonneg n) hm_nonneg
      have hgμ0 : ∀ x, 0 ≤ gμ x := fun x =>
        (iidSubProb μ n).expect_nonneg (hcomp.comp (measurable_const.prodMk measurable_id))
      have hgν0 : ∀ x, 0 ≤ gν x := fun x =>
        (iidSubProb ν n).expect_nonneg (hcomp.comp (measurable_const.prodMk measurable_id))
      have hgμ1 : ∀ x, gμ x ≤ 1 := fun x =>
        le_trans
          ((iidSubProb μ n).expect_le_univ (hcomp.comp (measurable_const.prodMk measurable_id)))
          (by rw [iidSubProb_univ, hμ1, one_pow])
      have hgν1 : ∀ x, gν x ≤ 1 := fun x =>
        le_trans
          ((iidSubProb ν n).expect_le_univ (hcomp.comp (measurable_const.prodMk measurable_id)))
          (by rw [iidSubProb_univ, hν1, one_pow])
      rw [abs_le]
      constructor
      · have hle := μ.expect_add_const_le hgν_m hgμ_m hnm_nonneg
          (fun x => by linarith [(abs_le.mp (hpw x)).1]) hgν0 hgμ0 hgμ1
        rw [hμ1, mul_one] at hle; linarith
      · have hle := μ.expect_add_const_le hgμ_m hgν_m hnm_nonneg
          (fun x => by linarith [(abs_le.mp (hpw x)).2]) hgμ0 hgν0 hgν1
        rw [hμ1, mul_one] at hle; linarith
    push_cast
    linarith

end SubProbMeasure

end BorelAndProb

/-! ### Section 3B: Measure Uniqueness, Carathéodory `probMeasureOfCDF`, `pareto1`, `stdNormal` &
`O(N)` Invariance -/

section MeasuresAndInvariance

open SubProbMeasure

section UniquenessAndProductAlgebra

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']

lemma SubProbEq.refl (μ : SubProbMeasure Ω) : SubProbEq μ μ := fun _ _ => rfl

lemma SubProbEq.symm {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν) : SubProbEq ν μ :=
  fun s hs => (h s hs).symm

lemma SubProbEq.trans {μ ν ρ : SubProbMeasure Ω} (h1 : SubProbEq μ ν) (h2 : SubProbEq ν ρ) :
    SubProbEq μ ρ := fun s hs => (h1 s hs).trans (h2 s hs)

lemma SubProbEq.expect_eq {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν)
    {f : Ω → ℝ} (hf : Measurable f) : μ.expect f = ν.expect f := by
  unfold SubProbMeasure.expect SubProbMeasure.expectApprox
  congr 1; ext m; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact h _ (measurable_real_iff.mp hf _)

lemma SubProbEq.map {μ ν : SubProbMeasure Ω} (h : SubProbEq μ ν)
    {g : Ω → Ω'} (hg : Measurable g) : SubProbEq (μ.map g hg) (ν.map g hg) :=
  fun s hs => h (g ⁻¹' s) (hg hs)

lemma SubProbMeasure.map_comp (μ : SubProbMeasure Ω) {g : Ω → Ω'} {h : Ω' → Ω''}
    (hg : Measurable g) (hh : Measurable h) :
    SubProbEq ((μ.map g hg).map h hh) (μ.map (h ∘ g) (hh.comp hg)) :=
  fun _ _ => rfl

lemma SubProbMeasure.map_id (μ : SubProbMeasure Ω) :
    SubProbEq (μ.map id measurable_id) μ :=
  fun _ _ => rfl

lemma SubProbMeasure.map_congr (μ : SubProbMeasure Ω) {f g : Ω → Ω'}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ x, f x = g x) :
    SubProbEq (μ.map f hf) (μ.map g hg) := by
  intro s _
  have : f = g := funext hfg
  subst this
  rfl

/-- Dynkin's `π-λ` uniqueness theorem for sub-probability measures. -/
lemma SubProbMeasure.ext_of_piSystem {μ ν : SubProbMeasure Ω} {C : Set (Set Ω)}
    (hm : (inferInstance : MeasurableSpace Ω) = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (huniv : μ.prob Set.univ = ν.prob Set.univ)
    (hC : ∀ s ∈ C, μ.prob s = ν.prob s) : SubProbEq μ ν := by
  let P : ∀ s : Set Ω, MeasurableSet s → Prop := fun s _ => μ.prob s = ν.prob s
  intro s hs
  refine MeasurableSpace.induction_on_inter (C := P) hm hpi ?_ ?_ ?_ ?_ s hs
  · exact μ.prob_empty.trans ν.prob_empty.symm
  · intro t ht; exact hC t ht
  · intro t ht ih
    dsimp only [P] at ih ⊢
    rw [μ.prob_compl ht, ν.prob_compl ht, huniv, ih]
  · intro f hdisj hf ih
    dsimp only [P] at ih ⊢
    have h1 := μ.prob_iUnion f hf hdisj
    have h2 := ν.prob_iUnion f hf hdisj
    have heq : (fun n => μ.prob (f n)) = (fun n => ν.prob (f n)) := funext ih
    rw [heq] at h1
    exact h1.unique h2

lemma SubProbMeasure.ext_of_Iic {μ ν : SubProbMeasure ℝ}
    (huniv : μ.prob Set.univ = ν.prob Set.univ)
    (hIic : ∀ c : ℝ, μ.prob (Set.Iic c) = ν.prob (Set.Iic c)) : SubProbEq μ ν := by
  refine SubProbMeasure.ext_of_piSystem borelReal_eq_generateFrom_Iic ?_ huniv ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, by ext x; simp⟩
  · rintro _ ⟨c, rfl⟩
    exact hIic c

lemma SubProbMeasure.ext_of_Ioo {μ ν : SubProbMeasure ℝ}
    (hIoo : ∀ a b : ℝ, μ.prob (Set.Ioo a b) = ν.prob (Set.Ioo a b)) : SubProbEq μ ν := by
  have huniv : μ.prob Set.univ = ν.prob Set.univ := by
    have hu : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioo, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩
    have hmono : Monotone (fun n : ℕ => Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
      intro i j hij x hx
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := μ.prob_tendsto_iUnion_mono (fun n => measurableSet_Ioo_real _ _) hmono
    have h2 := ν.prob_tendsto_iUnion_mono (fun n => measurableSet_Ioo_real _ _) hmono
    rw [← hu] at h1 h2
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hIoo _ _).symm)
  refine SubProbMeasure.ext_of_piSystem borelReal_eq_generateFrom_Ioo ?_ huniv ?_
  · rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ _
    exact ⟨max a₁ a₂, min b₁ b₂, by ext x; simp [and_assoc, and_left_comm]⟩
  · rintro _ ⟨a, b, rfl⟩
    exact hIoo a b

lemma SubProbMeasure.ext_of_prod {μ ν : SubProbMeasure (Ω × Ω')}
    (hrect : ∀ s : Set Ω, MeasurableSet s → ∀ t : Set Ω', MeasurableSet t →
      μ.prob (s ×ˢ t) = ν.prob (s ×ˢ t)) : SubProbEq μ ν := by
  have huniv : μ.prob Set.univ = ν.prob Set.univ := by
    rw [← Set.univ_prod_univ]
    exact hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
  refine SubProbMeasure.ext_of_piSystem generateFrom_prod.symm isPiSystem_prod huniv ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact hrect s hs t ht

/-- Slice of a product sub-probability measure fixing the second set `t`. -/
def SubProbMeasure.sliceLeft (μ : SubProbMeasure (Ω × Ω')) {t : Set Ω'} (ht : MeasurableSet t) :
    SubProbMeasure Ω where
  prob s := μ.prob (s ×ˢ t)
  prob_nonneg s := μ.prob_nonneg _
  prob_univ_le_one := μ.prob_le_one (MeasurableSet.univ.prod ht)
  prob_empty := by simpa using μ.prob_empty
  prob_mono s₁ s₂ hs₁ hs₂ h12 :=
    μ.prob_mono (hs₁.prod ht) (hs₂.prod ht) (Set.prod_mono h12 Subset.rfl)
  prob_iUnion f hf hdisj := by
    have hunion : (⋃ n, f n) ×ˢ t = ⋃ n, (f n ×ˢ t) := by
      ext ⟨x, y⟩; simp
    rw [hunion]
    refine μ.prob_iUnion (fun n => f n ×ˢ t) (fun n => (hf n).prod ht) ?_
    intro i j hij
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact Set.disjoint_left.mp (hdisj hij) hx1 hx2

/-- Slice of a product sub-probability measure fixing the first set `s`. -/
def SubProbMeasure.sliceRight (μ : SubProbMeasure (Ω × Ω')) {s : Set Ω} (hs : MeasurableSet s) :
    SubProbMeasure Ω' where
  prob t := μ.prob (s ×ˢ t)
  prob_nonneg t := μ.prob_nonneg _
  prob_univ_le_one := μ.prob_le_one (hs.prod MeasurableSet.univ)
  prob_empty := by simpa using μ.prob_empty
  prob_mono t₁ t₂ ht₁ ht₂ h12 :=
    μ.prob_mono (hs.prod ht₁) (hs.prod ht₂) (Set.prod_mono Subset.rfl h12)
  prob_iUnion f hf hdisj := by
    have hunion : s ×ˢ (⋃ n, f n) = ⋃ n, (s ×ˢ f n) := by
      ext ⟨x, y⟩; simp
    rw [hunion]
    refine μ.prob_iUnion (fun n => s ×ˢ f n) (fun n => hs.prod (hf n)) ?_
    intro i j hij
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hy1⟩ ⟨_, hy2⟩
    exact Set.disjoint_left.mp (hdisj hij) hy1 hy2

lemma SubProbMeasure.ext_of_Ioo_prod {μ ν : SubProbMeasure (ℝ × ℝ)}
    (hrect : ∀ a b c d : ℝ,
      μ.prob (Set.Ioo a b ×ˢ Set.Ioo c d) = ν.prob (Set.Ioo a b ×ˢ Set.Ioo c d)) :
    SubProbEq μ ν := by
  have h1 : ∀ s : Set ℝ, MeasurableSet s → ∀ c d : ℝ,
      μ.prob (s ×ˢ Set.Ioo c d) = ν.prob (s ×ˢ Set.Ioo c d) := fun s hs c d =>
    SubProbMeasure.ext_of_Ioo (μ := μ.sliceLeft (measurableSet_Ioo_real c d))
      (ν := ν.sliceLeft (measurableSet_Ioo_real c d)) (fun a b => hrect a b c d) s hs
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  exact SubProbMeasure.ext_of_Ioo (μ := μ.sliceRight hs) (ν := ν.sliceRight hs)
    (fun c d => h1 s hs c d) t ht

lemma SubProbMeasure.prod_congr {μ₁ μ₂ : SubProbMeasure Ω} {ν₁ ν₂ : SubProbMeasure Ω'}
    (hμ : SubProbEq μ₁ μ₂) (hν : SubProbEq ν₁ ν₂) :
    SubProbEq (μ₁.prod ν₁) (μ₂.prod ν₂) := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [prod_rect _ _ hs ht, prod_rect _ _ hs ht, hμ s hs, hν t ht]

lemma SubProbMeasure.prod_map (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {f : Ω → Ω₁} {g : Ω' → Ω₂} (hf : Measurable f) (hg : Measurable g) :
    SubProbEq ((μ.map f hf).prod (ν.map g hg))
      ((μ.prod ν).map (Prod.map f g) (hf.prodMap hg)) := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [prod_rect _ _ hs ht]
  change μ.prob (f ⁻¹' s) * ν.prob (g ⁻¹' t) = (μ.prod ν).prob (Prod.map f g ⁻¹' (s ×ˢ t))
  have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by ext ⟨x, y⟩; simp
  rw [hpre, prod_rect _ _ (hf hs) (hg ht)]

lemma SubProbMeasure.prod_comm (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω') :
    SubProbEq ((μ.prod ν).map Prod.swap measurable_swap) (ν.prod μ) := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [prod_rect _ _ hs ht]
  change (μ.prod ν).prob (Prod.swap ⁻¹' (s ×ˢ t)) = ν.prob s * μ.prob t
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext ⟨x, y⟩; simp
  rw [hpre, prod_rect _ _ ht hs, mul_comm]

lemma measurable_prodAssoc :
    Measurable (fun p : (Ω × Ω') × Ω'' => (p.1.1, (p.1.2, p.2))) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

lemma SubProbMeasure.prod_assoc (μ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    (ρ : SubProbMeasure Ω'') :
    SubProbEq (((μ.prod ν).prod ρ).map (fun p => (p.1.1, (p.1.2, p.2))) measurable_prodAssoc)
      (μ.prod (ν.prod ρ)) := by
  refine SubProbMeasure.ext_of_prod fun s hs A hA => ?_
  -- Fix s, compare slices in Ω' × Ω''!
  let L : SubProbMeasure (Ω' × Ω'') :=
    (((μ.prod ν).prod ρ).map (fun p => (p.1.1, (p.1.2, p.2))) measurable_prodAssoc).sliceRight hs
  let R : SubProbMeasure (Ω' × Ω'') := (μ.prod (ν.prod ρ)).sliceRight hs
  exact SubProbMeasure.ext_of_prod (μ := L) (ν := R) (fun t ht u hu => by
    change ((μ.prod ν).prod ρ).prob ((fun p : (Ω × Ω') × Ω'' =>
      (p.1.1, (p.1.2, p.2))) ⁻¹' (s ×ˢ (t ×ˢ u))) =
      (μ.prod (ν.prod ρ)).prob (s ×ˢ (t ×ˢ u))
    have hpre : (fun p : (Ω × Ω') × Ω'' => (p.1.1, (p.1.2, p.2))) ⁻¹' (s ×ˢ (t ×ˢ u)) =
        (s ×ˢ t) ×ˢ u := by ext ⟨⟨x, y⟩, z⟩; simp [and_assoc]
    rw [hpre, prod_rect _ _ (hs.prod ht) hu, prod_rect _ _ hs ht, prod_rect _ _ hs (ht.prod hu),
      prod_rect _ _ ht hu, mul_assoc]) A hA

lemma measurable_finSplit {n : ℕ} :
    Measurable (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) := by
  refine (measurable_pi_apply 0).prodMk ?_
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply j.succ

/-- Uniqueness on `Fin N → Ω` from agreement on all measurable cylinder boxes `{v | ∀ i, v i ∈ s
i}`. -/
lemma SubProbMeasure.ext_of_pi_fin {N : ℕ} {μ ν : SubProbMeasure (Fin N → Ω)}
    (hbox : ∀ s : Fin N → Set Ω, (∀ i, MeasurableSet (s i)) →
      μ.prob {v | ∀ i, v i ∈ s i} = ν.prob {v | ∀ i, v i ∈ s i}) : SubProbEq μ ν := by
  induction N with
  | zero =>
    intro A _
    by_cases hA : (Fin.elim0 : Fin 0 → Ω) ∈ A
    · have h1 : A = {v : Fin 0 → Ω | ∀ i : Fin 0, v i ∈ (Set.univ : Set Ω)} := by
        ext v; have hv : v = Fin.elim0 := funext fun i => i.elim0; subst hv; simp [hA]
      rw [h1]; exact hbox (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    · have h0 : A = ∅ := by
        ext v; have hv : v = Fin.elim0 := funext fun i => i.elim0; subst hv; simp [hA]
      rw [h0, μ.prob_empty, ν.prob_empty]
  | succ n ih =>
    let μ' := μ.map (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) measurable_finSplit
    let ν' := ν.map (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) measurable_finSplit
    have hprod : SubProbEq μ' ν' := by
      refine SubProbMeasure.ext_of_prod fun A hA B hB => ?_
      exact ih (μ := μ'.sliceRight hA) (ν := ν'.sliceRight hA) (fun s hs => by
        change μ.prob ((fun v : Fin (n + 1) → Ω =>
          (v 0, Fin.tail v)) ⁻¹' (A ×ˢ {w | ∀ j, w j ∈ s j})) =
          ν.prob ((fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) ⁻¹' (A ×ˢ {w | ∀ j, w j ∈ s j}))
        let t : Fin (n + 1) → Set Ω := Fin.cons (α := fun _ => Set Ω) A s
        have ht_m : ∀ i, MeasurableSet (t i) := Fin.cases hA hs
        have hpre : (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) ⁻¹' (A ×ˢ {w | ∀ j, w j ∈ s j}) =
            {v | ∀ i, v i ∈ t i} := by
          ext v
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Fin.forall_fin_succ,
            t, Fin.cons_zero, Fin.cons_succ, Fin.tail]
        rw [hpre]
        exact hbox t ht_m) B hB
    intro E hE
    have hinv : (fun v : Fin (n + 1) → Ω => Fin.cons (α := fun _ => Ω) (v 0) (Fin.tail v)) = id :=
      by
      ext v i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    have hpre : E = (fun v : Fin (n + 1) → Ω => (v 0, Fin.tail v)) ⁻¹'
        ((fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹' E) := by
      ext v
      change v ∈ E ↔ Fin.cons (α := fun _ => Ω) (v 0) (Fin.tail v) ∈ E
      rw [congrFun hinv v]; rfl
    rw [hpre]
    exact hprod _ (measurable_finCons hE)

lemma SubProbMeasure.iidSubProb_box (μ : SubProbMeasure Ω) {N : ℕ}
    {s : Fin N → Set Ω} (hs : ∀ i, MeasurableSet (s i)) :
    (iidSubProb μ N).prob {v | ∀ i, v i ∈ s i} = ∏ i : Fin N, μ.prob (s i) := by
  induction N with
  | zero =>
    have huniv : {v : Fin 0 → Ω | ∀ i, v i ∈ s i} = Set.univ := by ext v; simp
    rw [huniv, Finset.univ_eq_empty, Finset.prod_empty]
    classical simp [iidSubProb, dirac]
  | succ n ih =>
    have hpre : (fun p : Ω × (Fin n → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2) ⁻¹'
        {v : Fin (n + 1) → Ω | ∀ i, v i ∈ s i} =
        s 0 ×ˢ {w : Fin n → Ω | ∀ j : Fin n, w j ∈ s j.succ} := by
      ext ⟨x, w⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
    have hB_meas : MeasurableSet {w : Fin n → Ω | ∀ j : Fin n, w j ∈ s j.succ} := by
      have : {w : Fin n → Ω | ∀ j : Fin n, w j ∈ s j.succ} =
          ⋂ j : Fin n, (fun w : Fin n → Ω => w j) ⁻¹' s j.succ := by ext w; simp
      rw [this]; exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (hs j.succ)
    change (μ.prod (iidSubProb μ n)).prob _ = ∏ i : Fin (n + 1), μ.prob (s i)
    rw [hpre, prod_rect _ _ (hs 0) hB_meas, ih (fun j => hs j.succ), Fin.prod_univ_succ]

lemma measurable_perm_fin {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (fun v : Fin N → Ω => fun i : Fin N => v (σ i)) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (σ i)

/-- Coordinate permutation invariance of `iidSubProb μ N`. -/
lemma SubProbMeasure.iidSubProb_perm (μ : SubProbMeasure Ω) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    SubProbEq ((iidSubProb μ N).map (fun v i => v (σ i)) (measurable_perm_fin σ))
      (iidSubProb μ N) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (iidSubProb μ N).prob ((fun v : Fin N → Ω => fun i => v (σ i)) ⁻¹' {v | ∀ i, v i ∈ s i}) =
    (iidSubProb μ N).prob {v | ∀ i, v i ∈ s i}
  have hpre : (fun v : Fin N → Ω => fun i => v (σ i)) ⁻¹' {v | ∀ i, v i ∈ s i} =
      {v | ∀ j, v j ∈ s (σ.symm j)} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [hpre, iidSubProb_box μ (fun j => hs (σ.symm j)), iidSubProb_box μ hs]
  exact Equiv.prod_comp σ.symm (fun i => μ.prob (s i))

/-- Coordinatewise pushforward of `iidSubProb μ N` along a map `g : Ω → Ω'`. -/
lemma SubProbMeasure.iidSubProb_map_all (μ : SubProbMeasure Ω) {N : ℕ}
    {g : Ω → Ω'} (hg : Measurable g) :
    SubProbEq ((iidSubProb μ N).map (fun v i => g (v i))
      (measurable_pi_iff.mpr fun i => hg.comp (measurable_pi_apply i)))
      (iidSubProb (μ.map g hg) N) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (iidSubProb μ N).prob ((fun v : Fin N → Ω => fun i => g (v i)) ⁻¹' {v | ∀ i, v i ∈ s i}) =
    (iidSubProb (μ.map g hg) N).prob {v | ∀ i, v i ∈ s i}
  have hpre : (fun v : Fin N → Ω => fun i => g (v i)) ⁻¹' {v | ∀ i, v i ∈ s i} =
      {v | ∀ i, v i ∈ g ⁻¹' s i} := by ext v; simp
  rw [hpre, iidSubProb_box μ (fun i => hg (hs i)), iidSubProb_box (μ.map g hg) hs]
  rfl

/-- Applying a `μ`-preserving map `g` to coordinate `0` preserves `iidSubProb μ (n + 1)`. -/
lemma SubProbMeasure.iidSubProb_map_zero {μ : SubProbMeasure Ω} {n : ℕ}
    {g : Ω → Ω} (hg : Measurable g) (hinv : SubProbEq (μ.map g hg) μ) :
    SubProbEq ((iidSubProb μ (n + 1)).map
      (fun v => Fin.cons (α := fun _ => Ω) (g (v 0)) (Fin.tail v))
      (measurable_finCons.comp ((hg.comp (measurable_pi_apply 0)).prodMk
        (measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ))))
      (iidSubProb μ (n + 1)) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (iidSubProb μ (n + 1)).prob
    ((fun v : Fin (n + 1) → Ω => Fin.cons (α := fun _ => Ω) (g (v 0)) (Fin.tail v)) ⁻¹'
      {v | ∀ i, v i ∈ s i}) = (iidSubProb μ (n + 1)).prob {v | ∀ i, v i ∈ s i}
  let t : Fin (n + 1) → Set Ω := Fin.cons (α := fun _ => Set Ω) (g ⁻¹' s 0) (fun j => s j.succ)
  have ht_m : ∀ i, MeasurableSet (t i) := Fin.cases (hg (hs 0)) (fun j => hs j.succ)
  have hpre : (fun v : Fin (n + 1) → Ω => Fin.cons (α := fun _ => Ω) (g (v 0)) (Fin.tail v)) ⁻¹'
      {v | ∀ i, v i ∈ s i} = {v | ∀ i, v i ∈ t i} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.tail, t]
  rw [hpre, iidSubProb_box μ ht_m, iidSubProb_box μ hs, Fin.prod_univ_succ, Fin.prod_univ_succ]
  congr 1
  exact hinv (s 0) (hs 0)

/-- Applying a `(μ.prod μ)`-preserving 2D map `T` to a distinct pair of coordinates `(i, j)`. -/
def applyPair {N : ℕ} (T : Ω × Ω → Ω × Ω) (i j : Fin N) (v : Fin N → Ω) : Fin N → Ω :=
  fun k => if k = i then (T (v i, v j)).1 else if k = j then (T (v i, v j)).2 else v k

lemma measurable_applyPair {N : ℕ} {T : Ω × Ω → Ω × Ω} (hT : Measurable T) (i j : Fin N) :
    Measurable (applyPair T i j) := by
  rw [measurable_pi_iff]
  intro k
  change Measurable (fun v : Fin N → Ω =>
    if k = i then (T (v i, v j)).1 else if k = j then (T (v i, v j)).2 else v k)
  by_cases hki : k = i
  · simp_rw [ite_eq_left hki]
    exact measurable_fst.comp (hT.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
  · by_cases hkj : k = j
    · simp_rw [ite_eq_right hki, ite_eq_left hkj]
      exact measurable_snd.comp (hT.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
    · simp_rw [ite_eq_right hki, ite_eq_right hkj]
      exact measurable_pi_apply k

/-- Applying a `(μ.prod μ)`-preserving map `T` to coordinates `(0, 1)` preserves `iidSubProb μ (m
+ 2)`. -/
lemma SubProbMeasure.iidSubProb_map_pair_zero_one {μ : SubProbMeasure Ω} {m : ℕ}
    {T : Ω × Ω → Ω × Ω} (hT : Measurable T)
    (hinv : SubProbEq ((μ.prod μ).map T hT) (μ.prod μ)) :
    SubProbEq ((iidSubProb μ (m + 2)).map (applyPair T 0 1) (measurable_applyPair hT 0 1))
      (iidSubProb μ (m + 2)) := by
  let cons2 : (Ω × Ω) × (Fin m → Ω) → (Fin (m + 2) → Ω) :=
    fun p => Fin.cons (α := fun _ => Ω) p.1.1 (Fin.cons (α := fun _ => Ω) p.1.2 p.2)
  have hcons2_m : Measurable cons2 :=
    measurable_finCons.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_finCons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hiid2 : SubProbEq (((μ.prod μ).prod (iidSubProb μ m)).map cons2 hcons2_m)
      (iidSubProb μ (m + 2)) := by
    let g2 : Ω × (Ω × (Fin m → Ω)) → (Fin (m + 2) → Ω) :=
      fun q => Fin.cons (α := fun _ => Ω) q.1 (Fin.cons (α := fun _ => Ω) q.2.1 q.2.2)
    have hg2_m : Measurable g2 :=
      measurable_finCons.comp (measurable_fst.prodMk (measurable_finCons.comp measurable_snd))
    have hassoc := prod_assoc μ μ (iidSubProb μ m)
    have hstep1 := SubProbEq.map hassoc hg2_m
    have hstep2 : SubProbEq ((μ.prod (μ.prod (iidSubProb μ m))).map g2 hg2_m)
        (iidSubProb μ (m + 2)) := by
      have hpm := (prod_map μ (μ.prod (iidSubProb μ m)) measurable_id measurable_finCons).symm
      have hpm2 :=
        SubProbEq.map hpm (g := fun p : Ω × (Fin (m + 1) → Ω) => Fin.cons (α := fun _ => Ω) p.1 p.2)
        measurable_finCons
      refine (SubProbEq.trans ?_ (SubProbEq.trans hpm2 ?_))
      · exact fun _ _ => rfl
      · exact (prod_congr (map_id μ) (SubProbEq.refl _)).map measurable_finCons
    exact hstep1.trans hstep2
  have hcomm : ∀ p : (Ω × Ω) × (Fin m → Ω),
      (applyPair T 0 1 ∘ cons2) p = (cons2 ∘ Prod.map T id) p := by
    rintro ⟨⟨x, y⟩, w⟩
    ext k
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => ?_) j) k
    · simp [applyPair, cons2]
    · simp [applyPair, cons2]
    · have h1 : (r.succ.succ : Fin (m + 2)) ≠ 0 := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      have h2 : (r.succ.succ : Fin (m + 2)) ≠ 1 := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      simp [applyPair, cons2, h1, h2]
  have h1 : SubProbEq ((iidSubProb μ (m + 2)).map (applyPair T 0 1) (measurable_applyPair hT 0 1))
      ((((μ.prod μ).prod (iidSubProb μ m)).map (Prod.map T id) (hT.prodMap measurable_id)).map
        cons2 hcons2_m) := by
    refine (hiid2.symm.map (measurable_applyPair hT 0 1)).trans ?_
    exact (map_comp _ _ _).trans
      ((map_congr _ _ (hcons2_m.comp (hT.prodMap measurable_id)) hcomm).trans (map_comp _ _ _).symm)
  have h2 :
    SubProbEq (((μ.prod μ).prod (iidSubProb μ m)).map (Prod.map T id) (hT.prodMap measurable_id))
      ((μ.prod μ).prod (iidSubProb μ m)) :=
    (prod_map (μ.prod μ) (iidSubProb μ m) hT measurable_id).symm.trans
      (prod_congr hinv (map_id _))
  exact h1.trans ((h2.map hcons2_m).trans hiid2)

/-- Applying a `(μ.prod μ)`-preserving 2D map `T` to ANY distinct pair `(i, j)` preserves
`iidSubProb μ N`. -/
lemma SubProbMeasure.iidSubProb_map_pair {μ : SubProbMeasure Ω} {N : ℕ}
    {T : Ω × Ω → Ω × Ω} (hT : Measurable T)
    (hinv : SubProbEq ((μ.prod μ).map T hT) (μ.prod μ))
    {i j : Fin N} (hij : i ≠ j) :
    SubProbEq ((iidSubProb μ N).map (applyPair T i j) (measurable_applyPair hT i j))
      (iidSubProb μ N) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    have hi := i.isLt; have hj := j.isLt
    exact hij (Fin.ext (by omega))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  -- Build a permutation σ of Fin (m + 2) with σ 0 = i and σ 1 = j.
  let e₀ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (0 : Fin (m + 2)) i
  let j' : Fin (m + 2) := e₀.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    have : j = e₀ 0 := by simpa [j'] using congrArg e₀ h
    rw [Equiv.swap_apply_left] at this
    exact hij this.symm
  let e₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) j'
  let σ : Equiv.Perm (Fin (m + 2)) := e₁.trans e₀
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hσ0 : σ 0 = i := by
    simp only [σ, Equiv.trans_apply, e₁, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, e₀,
      Equiv.swap_apply_left]
  have hσ1 : σ 1 = j := by
    simp only [σ, Equiv.trans_apply, e₁, Equiv.swap_apply_left, j', Equiv.apply_symm_apply]
  -- Conjugate applyPair T 0 1 by σ!
  let permσ : (Fin (m + 2) → Ω) → (Fin (m + 2) → Ω) := fun v k => v (σ k)
  let permσInv : (Fin (m + 2) → Ω) → (Fin (m + 2) → Ω) := fun v k => v (σ.symm k)
  have hconj : ∀ v : Fin (m + 2) → Ω,
      applyPair T i j v = (permσInv ∘ (applyPair T 0 1 ∘ permσ)) v := by
    intro v; ext k
    simp only [Function.comp_apply, permσInv, permσ, applyPair, hσ0, hσ1]
    by_cases hki : k = i
    · have h0 : σ.symm k = 0 := by rw [hki, ← hσ0, Equiv.symm_apply_apply]
      rw [h0, hki]; simp
    · by_cases hkj : k = j
      · have h1 : σ.symm k = 1 := by rw [hkj, ← hσ1, Equiv.symm_apply_apply]
        rw [h1, hkj, ite_eq_right hij.symm]; simp [h01.symm]
      · have hne0 : σ.symm k ≠ 0 := fun h => hki (by rw [← hσ0, ← h, Equiv.apply_symm_apply])
        have hne1 : σ.symm k ≠ 1 := fun h => hkj (by rw [← hσ1, ← h, Equiv.apply_symm_apply])
        simp [hki, hkj, hne0, hne1]
  have hstep1 := iidSubProb_perm μ σ
  have hstep2 := iidSubProb_map_pair_zero_one (μ := μ) (m := m) hT hinv
  have hstep3 := iidSubProb_perm μ σ.symm
  have hchain : SubProbEq (((((iidSubProb μ (m + 2)).map permσ (measurable_perm_fin σ)).map
      (applyPair T 0 1) (measurable_applyPair hT 0 1)).map permσInv (measurable_perm_fin σ.symm)))
      (iidSubProb μ (m + 2)) :=
    (((hstep1.map (measurable_applyPair hT 0 1)).trans hstep2).map
      (measurable_perm_fin σ.symm)).trans hstep3
  refine SubProbEq.trans ?_ hchain
  have hm_mid : Measurable (applyPair T 0 1 ∘ permσ) :=
    (measurable_applyPair hT 0 1).comp (measurable_perm_fin σ)
  refine (map_congr _ _ ((measurable_perm_fin σ.symm).comp hm_mid) hconj).trans ?_
  exact (map_comp _ hm_mid (measurable_perm_fin σ.symm)).symm.trans
    ((map_comp _ (measurable_perm_fin σ) (measurable_applyPair hT 0 1)).symm.map
      (measurable_perm_fin σ.symm))

end UniquenessAndProductAlgebra

section CaratheodoryCDF

/-! #### Pure-`ℝ` Carathéodory construction `probMeasureOfCDF` for continuous CDFs -/

lemma summable_of_nonneg_bdd_range {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    {B : ℝ} (hB : ∀ N, ∑ k ∈ Finset.range N, f k ≤ B) :
    Summable f ∧ ∑' n, f n ≤ B := by
  have hmono : Monotone (fun N : ℕ => ∑ k ∈ Finset.range N, f k) :=
    monotone_nat_of_le_succ fun N => by rw [Finset.sum_range_succ]; linarith [hf0 N]
  have hbdd : BddAbove (Set.range (fun N : ℕ => ∑ k ∈ Finset.range N, f k)) :=
    ⟨B, by rintro _ ⟨N, rfl⟩; exact hB N⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  have hhas : HasSum f (⨆ N : ℕ, ∑ k ∈ Finset.range N, f k) :=
    (hasSum_iff_tendsto_nat_of_nonneg hf0 _).mpr ht
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq]
  exact ciSup_le hB

lemma hasSum_finset_sum_le {f : ℕ → ℝ} {L : ℝ} (hL : HasSum f L)
    (hf0 : ∀ n, 0 ≤ f n) (S : Finset ℕ) : ∑ n ∈ S, f n ≤ L := by
  let N := S.sup id + 1
  have hsub : S ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hmono : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, f k) :=
    monotone_nat_of_le_succ fun M => by rw [Finset.sum_range_succ]; linarith [hf0 M]
  have hle_L : ∑ k ∈ Finset.range N, f k ≤ L :=
    ge_of_tendsto hL.tendsto_sum_nat (eventually_atTop.mpr ⟨N, fun M hM => hmono hM⟩)
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _) hle_L

/-- Valid countable half-open interval cover sums of a set `s ⊆ ℝ` for CDF `F`. -/
def cdfCoverSums (F : ℝ → ℝ) (s : Set ℝ) : Set ℝ :=
  {r : ℝ | ∃ a b : ℕ → ℝ, s ⊆ ⋃ n, Set.Ioc (a n) (b n) ∧
    HasSum (fun n => max 0 (F (b n) - F (a n))) r}

/-- Outer measure on `ℝ` induced by a continuous CDF `F`. -/
noncomputable def cdfOuter (F : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sInf (cdfCoverSums F s)

lemma cdfCoverSums_one_mem {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) :
    (1 : ℝ) ∈ cdfCoverSums F s := by
  let a : ℕ → ℝ := fun k => if k % 2 = 0 then ((k / 2 : ℕ) : ℝ) else -((k / 2 : ℕ) : ℝ) - 1
  let b : ℕ → ℝ := fun k => a k + 1
  refine ⟨a, b, ?_, ?_⟩
  · intro x _
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    by_cases hx : 0 < x
    · let n := Nat.ceil x - 1
      refine ⟨2 * n, ?_⟩
      have hceil_pos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
      have h1 : (n : ℝ) < x := by
        have hlt : n < Nat.ceil x := by omega
        exact Nat.lt_ceil.mp hlt
      have h2 : x ≤ (n : ℝ) + 1 := by
        have hcast : (n : ℝ) + 1 = (Nat.ceil x : ℝ) := by
          simp only [n]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
        rw [hcast]; exact Nat.le_ceil x
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp only [b, a, hmod, ↓reduceIte, hdiv]
      exact ⟨h1, h2⟩
    · push Not at hx
      let n := Nat.floor (-x)
      refine ⟨2 * n + 1, ?_⟩
      have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [b, a, hmod, ↓reduceIte, hdiv]
      have h1 : (n : ℝ) ≤ -x := Nat.floor_le (by linarith)
      have h2 : -x < (n : ℝ) + 1 := Nat.lt_floor_add_one (-x)
      exact ⟨by linarith, by linarith⟩
  · have hnonneg : ∀ k : ℕ, 0 ≤ max 0 (F (b k) - F (a k)) := fun k => le_max_left _ _
    have hmax_eq : ∀ k : ℕ, max 0 (F (b k) - F (a k)) = F (b k) - F (a k) := fun k =>
      max_eq_right (sub_nonneg.mpr (hmono (by simp only [b]; linarith)))
    have h2N : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), max 0 (F (b k) - F (a k)) =
        F (N : ℝ) - F (-(N : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h2s : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
        rw [h2s, Finset.sum_range_succ, Finset.sum_range_succ, ih, hmax_eq, hmax_eq]
        have h1 : a (2 * N) = (N : ℝ) := by simp [a]
        have h2 : b (2 * N) = (N : ℝ) + 1 := by simp [b, h1]
        have h3 : a (2 * N + 1) = -(N : ℝ) - 1 := by
          have hm : (2 * N + 1) % 2 ≠ 0 := by omega
          have hd : (2 * N + 1) / 2 = N := by omega
          simp [a, hd]
        have h4 : b (2 * N + 1) = -(N : ℝ) := by simp [b, h3]
        rw [h1, h2, h3, h4]
        push_cast; ring
    have hF01 : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1 := fun x =>
      ⟨le_of_tendsto hbot (eventually_atBot.mpr ⟨x, fun y hy => hmono hy⟩),
       ge_of_tendsto htop (eventually_atTop.mpr ⟨x, fun y hy => hmono hy⟩)⟩
    have hmono_part : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k))) :=
      monotone_nat_of_le_succ fun M => by rw [Finset.sum_range_succ]; linarith [hnonneg M]
    have hbdd_part : ∀ M : ℕ, ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k)) ≤ 1 := fun M => by
      have hle : M ≤ 2 * M := by omega
      calc ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k))
          ≤ ∑ k ∈ Finset.range (2 * M), max 0 (F (b k) - F (a k)) := hmono_part hle
        _ = F (M : ℝ) - F (-(M : ℝ)) := h2N M
        _ ≤ 1 := by linarith [(hF01 (M : ℝ)).2, (hF01 (-(M : ℝ))).1]
    have ht_even : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), max 0 (F (b k) - F (a k)))
        atTop (𝓝 1) := by
      simp_rw [h2N]
      have h1 : Tendsto (fun N : ℕ => F (N : ℝ)) atTop (𝓝 1) :=
        htop.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => F (-(N : ℝ))) atTop (𝓝 0) :=
        hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa using h1.sub h2
    have hsup := tendsto_atTop_ciSup hmono_part ⟨1, by rintro _ ⟨M, rfl⟩; exact hbdd_part M⟩
    have hsub := hsup.comp (tendsto_atTop_mono (fun N => by omega : ∀ N : ℕ, N ≤ 2 * N) tendsto_id)
    have heq1 : (⨆ M : ℕ, ∑ k ∈ Finset.range M, max 0 (F (b k) - F (a k))) = 1 :=
      tendsto_nhds_unique hsub ht_even
    rw [heq1] at hsup
    exact (hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).mpr hsup

lemma cdfCoverSums_bddBelow (F : ℝ → ℝ) (s : Set ℝ) : BddBelow (cdfCoverSums F s) :=
  ⟨0, by rintro r ⟨a, b, _, hr⟩; exact hr.nonneg fun n => le_max_left _ _⟩

lemma cdfOuter_nonneg {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) :
    0 ≤ cdfOuter F s :=
  le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop s⟩ (by
    rintro _ ⟨_, _, _, hr⟩; exact hr.nonneg fun _ => le_max_left _ _)

lemma cdfOuter_le_one {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) :
    cdfOuter F s ≤ 1 :=
  csInf_le (cdfCoverSums_bddBelow F s) (cdfCoverSums_one_mem hmono hbot htop s)

lemma cdfOuter_empty {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) :
    cdfOuter F ∅ = 0 := by
  apply le_antisymm _ (cdfOuter_nonneg hmono hbot htop ∅)
  refine csInf_le (cdfCoverSums_bddBelow F ∅) ⟨fun _ => 0, fun _ => 0, Set.empty_subset _, ?_⟩
  simp

lemma cdfOuter_mono {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) {s t : Set ℝ} (hst : s ⊆ t) :
    cdfOuter F s ≤ cdfOuter F t := by
  refine le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop t⟩ ?_
  rintro r ⟨a, b, hcov, hr⟩
  exact csInf_le (cdfCoverSums_bddBelow F s) ⟨a, b, hst.trans hcov, hr⟩

lemma cdfOuter_exists_cover {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s : Set ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b : ℕ → ℝ) (r : ℝ), s ⊆ ⋃ n, Set.Ioc (a n) (b n) ∧
      HasSum (fun n => max 0 (F (b n) - F (a n))) r ∧ r < cdfOuter F s + ε := by
  obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff (cdfCoverSums_bddBelow F s)
    ⟨1, cdfCoverSums_one_mem hmono hbot htop s⟩).mp (by linarith : cdfOuter F s < cdfOuter F s + ε)
  rcases hr_mem with ⟨a, b, hcov, hsum⟩
  exact ⟨a, b, r, hcov, hsum, hr_lt⟩

/-- Countable subadditivity of `cdfOuter F`. -/
lemma cdfOuter_iUnion_le {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {s : ℕ → Set ℝ} {L : ℝ} (hL : HasSum (fun k => cdfOuter F (s k)) L) :
    cdfOuter F (⋃ k, s k) ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcov : ∀ k : ℕ, ∃ (a b : ℕ → ℝ) (r : ℝ), s k ⊆ ⋃ n, Set.Ioc (a n) (b n) ∧
      HasSum (fun n => max 0 (F (b n) - F (a n))) r ∧
      r < cdfOuter F (s k) + ε * (1 / 2 : ℝ) ^ (k + 1) := fun k =>
    cdfOuter_exists_cover hmono hbot htop (s k) (by positivity)
  choose a b r hsub hsum hlt using hcov
  -- Geometric series ∑ ε * (1/2)^(k+1) = ε!
  have hgeom : HasSum (fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 1)) ε := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
      norm_num : (1 / 2 : ℝ) < 1)
    have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [h2] at h1
    have h3 : (fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 1)) = fun k => (ε / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [h3]
    simpa [div_mul_cancel₀] using h1.mul_left (ε / 2)
  have hbound_r : ∀ K : ℕ, ∑ k ∈ Finset.range K, r k ≤ L + ε := fun K => by
    calc ∑ k ∈ Finset.range K, r k
        ≤ ∑ k ∈ Finset.range K, (cdfOuter F (s k) + ε * (1 / 2 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ => (hlt k).le
      _ ≤ L + ε := hasSum_finset_sum_le (hL.add hgeom)
          (fun k => add_nonneg (cdfOuter_nonneg hmono hbot htop _) (by positivity)) (Finset.range K)
  -- Reindex double family (k, n) via Nat.unpair!
  let A : ℕ → ℝ := fun m => a (Nat.unpair m).1 (Nat.unpair m).2
  let B : ℕ → ℝ := fun m => b (Nat.unpair m).1 (Nat.unpair m).2
  let W : ℕ → ℝ := fun m => max 0 (F (B m) - F (A m))
  have hW_bdd : ∀ M : ℕ, ∑ m ∈ Finset.range M, W m ≤ L + ε := by
    intro M
    let S := (Finset.range M).image Nat.unpair
    have hinj : ∀ m₁ ∈ Finset.range M, ∀ m₂ ∈ Finset.range M, Nat.unpair m₁ = Nat.unpair m₂ →
      m₁ = m₂ :=
      fun m₁ _ m₂ _ h => by simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) h
    have hsumS : ∑ m ∈ Finset.range M, W m =
        ∑ p ∈ S, max 0 (F (b p.1 p.2) - F (a p.1 p.2)) := by
      rw [Finset.sum_image (fun x hx y hy h =>
        hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) h)]
    rw [hsumS]
    let K := M + 1
    have hSsub : S ⊆ Finset.range K ×ˢ Finset.range K := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hm' := Finset.mem_range.mp hm
      have h1 : (Nat.unpair m).1 ≤ m := Nat.unpair_left_le m
      have h2 : (Nat.unpair m).2 ≤ m := Nat.unpair_right_le m
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by
        omega)⟩
    calc ∑ p ∈ S, max 0 (F (b p.1 p.2) - F (a p.1 p.2))
        ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range K, max 0 (F (b p.1 p.2) - F (a p.1 p.2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => le_max_left _ _
      _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range K, max 0 (F (b k n) - F (a k n)) :=
          Finset.sum_product _ _ _
      _ ≤ ∑ k ∈ Finset.range K, r k :=
          Finset.sum_le_sum fun k _ => hasSum_finset_sum_le (hsum k) (fun _ => le_max_left _ _) _
      _ ≤ L + ε := hbound_r K
  obtain ⟨hW_sum, hW_le⟩ := summable_of_nonneg_bdd_range (fun m => le_max_left _ _) hW_bdd
  have hcov_all : (⋃ k, s k) ⊆ ⋃ m, Set.Ioc (A m) (B m) := by
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hsub k hxk)
    refine Set.mem_iUnion.mpr ⟨Nat.pair k n, ?_⟩
    simpa [A, B, Nat.unpair_pair] using hxn
  have hmem : (∑' m, W m) ∈ cdfCoverSums F (⋃ k, s k) := ⟨A, B, hcov_all, hW_sum.hasSum⟩
  exact le_trans (csInf_le (cdfCoverSums_bddBelow F _) hmem) hW_le

lemma cdfOuter_union_le {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (s t : Set ℝ) :
    cdfOuter F (s ∪ t) ≤ cdfOuter F s + cdfOuter F t := by
  let f : ℕ → Set ℝ := fun n => match n with | 0 => s | 1 => t | _ => ∅
  have hu : (⋃ n, f n) = s ∪ t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩; cases n with
      | zero => exact Or.inl hn
      | succ n => cases n with | zero => exact Or.inr hn | succ _ => exact hn.elim
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have hsum : HasSum (fun n => cdfOuter F (f n)) (cdfOuter F s + cdfOuter F t) := by
    have hfin : HasSum (fun n => cdfOuter F (f n)) (∑ n ∈ Finset.range 2, cdfOuter F (f n)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have hge : 2 ≤ n := by have := Finset.mem_range.not.mp hn; omega
      cases n with | zero => omega | succ n => cases n with | zero => omega | succ _ =>
        exact cdfOuter_empty hmono hbot htop
    simpa [Finset.sum_range_succ, f] using hfin
  rw [← hu]
  exact cdfOuter_iUnion_le hmono hbot htop hsum

/-- Carathéodory measurability predicate for `cdfOuter F`. -/
def IsCarat (F : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ T : Set ℝ, cdfOuter F T = cdfOuter F (T ∩ A) + cdfOuter F (T \ A)

lemma isCarat_iff {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (A : Set ℝ) :
    IsCarat F A ↔ ∀ T : Set ℝ, cdfOuter F (T ∩ A) + cdfOuter F (T \ A) ≤ cdfOuter F T := by
  constructor
  · intro h T; exact (h T).ge
  · intro h T
    refine le_antisymm ?_ (h T)
    have hu : T = (T ∩ A) ∪ (T \ A) := (Set.inter_union_sdiff T A).symm
    conv_lhs => rw [hu]
    exact cdfOuter_union_le hmono hbot htop _ _

lemma isCarat_empty {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) : IsCarat F ∅ := by
  intro T; simp [cdfOuter_empty hmono hbot htop]

lemma isCarat_compl {F : ℝ → ℝ} {A : Set ℝ} (hA : IsCarat F A) : IsCarat F Aᶜ := by
  intro T
  have h1 : T ∩ Aᶜ = T \ A := by ext x; simp [Set.mem_sdiff]
  have h2 : T \ Aᶜ = T ∩ A := by ext x; simp
  rw [h1, h2, add_comm]
  exact hA T

lemma isCarat_union {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {A B : Set ℝ} (hA : IsCarat F A) (hB : IsCarat F B) : IsCarat F (A ∪ B) := by
  rw [isCarat_iff hmono hbot htop]
  intro T
  have h1 := hA T
  have h2 := hB (T \ A)
  have h3 : (T \ A) \ B = T \ (A ∪ B) := by ext x; simp [not_or, and_assoc]
  have h4 : T ∩ (A ∪ B) = (T ∩ A) ∪ ((T \ A) ∩ B) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto
  have h5 := cdfOuter_union_le hmono hbot htop (T ∩ A) ((T \ A) ∩ B)
  rw [← h4] at h5
  rw [h3] at h2
  linarith

lemma isCarat_diff {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {A B : Set ℝ} (hA : IsCarat F A) (hB : IsCarat F B) : IsCarat F (A \ B) := by
  have heq : A \ B = (Aᶜ ∪ B)ᶜ := by ext x; simp
  rw [heq]
  exact isCarat_compl (isCarat_union hmono hbot htop (isCarat_compl hA) hB)

lemma isCarat_disjoint_add {F : ℝ → ℝ} {A B : Set ℝ}
    (hA : IsCarat F A) (hdisj : Disjoint A B) (T : Set ℝ) :
    cdfOuter F (T ∩ (A ∪ B)) = cdfOuter F (T ∩ A) + cdfOuter F (T ∩ B) := by
  have h := hA (T ∩ (A ∪ B))
  have h1 : (T ∩ (A ∪ B)) ∩ A = T ∩ A := by ext x; simp; tauto
  have h2 : (T ∩ (A ∪ B)) \ A = T ∩ B := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨⟨hxT, hxA | hxB⟩, hnot⟩
      · exact (hnot hxA).elim
      · exact ⟨hxT, hxB⟩
    · rintro ⟨hxT, hxB⟩
      exact ⟨⟨hxT, Or.inr hxB⟩, fun hxA => Set.disjoint_left.mp hdisj hxA hxB⟩
  rw [h1, h2] at h
  exact h

lemma isCarat_finset_biUnion_add {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {f : ℕ →
      Set ℝ} (hf : ∀ n, IsCarat F (f n)) (hdisj : Pairwise (Disjoint on f)) (N : ℕ) (T : Set ℝ) :
    IsCarat F (⋃ k ∈ Finset.range N, f k) ∧
      cdfOuter F (T ∩ ⋃ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, cdfOuter F (T ∩ f k) := by
  induction N with
  | zero =>
    simp [cdfOuter_empty hmono hbot htop, isCarat_empty hmono hbot htop]
  | succ N ih =>
    have hunion : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨k, hk, hxk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, hxk⟩
        · exact Or.inr hxk
      · rintro (⟨k, hk, hxk⟩ | hxN)
        · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
        · exact ⟨N, Nat.lt_succ_self N, hxN⟩
    have hdisjN : Disjoint (⋃ k ∈ Finset.range N, f k) (f N) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_iUnion, Finset.mem_range] at hx1
      obtain ⟨k, hk, hxk⟩ := hx1
      exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt hk)) hxk hx2
    rw [hunion, Finset.sum_range_succ]
    exact ⟨isCarat_union hmono hbot htop ih.1 (hf N),
      by rw [isCarat_disjoint_add ih.1 hdisjN T, ih.2]⟩


end CaratheodoryCDF
end MeasuresAndInvariance
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
