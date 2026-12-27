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

public import Papers.hr_gof.Part12

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Main Theorems)

Part 13 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section DiagonalImpossibility

theorem no_uniform_limsup_power_on_MDA {d : ℕ} (hd : 2 ≤ d)
    {α β : ℝ} (hαβ : α < β)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (hφ_m : ∀ n, Measurable (φ n))
    (hsize : ∀ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      InStrictHuslerReissDomain P →
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P →
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α) :
    ∃ (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) (hP : HasContinuousMargins P),
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
      Continuous G ∧
      InAffineMDA P G ∧
      InStandardizedMDA P G ∧
      (∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z) ∧
      (∀ (j : Fin d) (y : ℝ), 0 < y →
        Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y)))) ∧
      ¬ InHuslerReissDomain P ∧
      ¬ InHuslerReissDomainStd P ∧
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop < β := by
  classical
  by_contra hno
  push Not at hno
  -- Under `hno`, every exact-Pareto MDA non-HR alternative has `β ≤ limsup E_{P^n}[φ n]`.
  let s0 : StateB 0 :=
    { R := 1
      hR1 := by norm_num
      η := fun _ => 1
      hη_m := measurable_const
      hη0 := fun _ => zero_le_one
      hη1 := fun _ => le_rfl
      hconst := fun _ _ => by norm_num }
  have hstep : ∀ {k : ℕ} (s : StateB k), Nonempty (StepBOut hd φ β s) := fun {k} s => by
    have hε_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hε_le1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlim_s : Tendsto s.η atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s.R] with r hr
      exact (s.hconst r hr).symm
    have hMDA := Q_eta_convergent_in_MDA_not_HR hd s.hη_m s.hη0 s.hη1 hε_pos hε_le1 hlim_s
    have hlim_ge : β ≤ limsup (fun n : ℕ =>
        (SubProbMeasure.iidSubProb (qEta hd s.η s.hη_m s.hη0 s.hη1) n).expect (φ n)) atTop :=
      hno (qEta hd s.η s.hη_m s.hη0 s.hη1) _
        (Q_eta_hasContinuousMargins hd s.η s.hη_m s.hη0 s.hη1)
        (Q_eta_standardized_eq hd s.η s.hη_m s.hη0 s.hη1)
        hMDA.1 hMDA.2.1 hMDA.2.2.1 hMDA.2.2.2.1 hMDA.2.2.2.2.1 hMDA.2.2.2.2.2.1 hMDA.2.2.2.2.2.2
    obtain ⟨n, hn_ge, hn_pow⟩ := exists_ge_gt_of_le_limsup
      (iidExpect_mem_Icc (qEta hd s.η s.hη_m s.hη0 s.hη1) φ hφ_m)
      hlim_ge (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)) (k + 1)
    let R' : ℝ := max (s.R + 1) (((k : ℝ) + 2) * (n : ℝ))
    have hR'_step : s.R + 1 ≤ R' := le_max_left _ _
    have hR'_n : ((k : ℝ) + 2) * (n : ℝ) ≤ R' := le_max_right _ _
    have hR'_1 : ((k + 1 : ℕ) : ℝ) + 1 ≤ R' := by
      push_cast; linarith [s.hR1, hR'_step]
    let η' : ℝ → ℝ := fun r => if r ∈ Set.Iio R' then s.η r else 1 / (((k + 1 : ℕ) : ℝ) + 1)
    have hη'_m : Measurable η' :=
      measurable_ite_real (measurableSet_Iio_real R') s.hη_m measurable_const
    have hη'_0 : ∀ r, 0 ≤ η' r := fun r => by
      simp only [η']; split_ifs
      · exact s.hη0 r
      · positivity
    have hη'_1 : ∀ r, η' r ≤ 1 := fun r => by
      simp only [η']; split_ifs
      · exact s.hη1 r
      · rw [div_le_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hη'_const : ∀ r, R' ≤ r → η' r = 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun r hr => by
      simp only [η', Set.mem_Iio, not_lt.mpr hr, ↓reduceIte]
    have hη'_agree : ∀ r < R', η' r = s.η r := fun r hr => by
      simp only [η', Set.mem_Iio, hr, ↓reduceIte]
    have hη'_anti : ∀ r, η' r ≤ s.η r := fun r => by
      by_cases hr : r < R'
      · rw [hη'_agree r hr]
      · push Not at hr
        rw [hη'_const r hr, s.hconst r (by linarith [hR'_step])]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith
    exact ⟨{ n := n
             next := ⟨R', hR'_1, η', hη'_m, hη'_0, hη'_1, hη'_const⟩
             hn := hn_ge
             hR_step := hR'_step
             hR_n := hR'_n
             hagree := hη'_agree
             hanti := hη'_anti
             hpow := hn_pow }⟩
  let stepB : ∀ {k : ℕ} (s : StateB k), StepBOut hd φ β s := fun s => Classical.choice (hstep s)
  let seqB : ∀ k : ℕ, StateB k := Nat.rec s0 (fun _ s => (stepB s).next)
  let nseq : ℕ → ℕ := fun k => (stepB (seqB k)).n
  -- Properties of the monotone sequence `seqB`.
  have hR_mono : ∀ k m : ℕ, k ≤ m → (seqB k).R ≤ (seqB m).R := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih (by linarith [(stepB (seqB m)).hR_step])
  have hη_anti : ∀ k m : ℕ, k ≤ m → ∀ r : ℝ, (seqB m).η r ≤ (seqB k).η r := by
    intro k m hkm r
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ((stepB (seqB m)).hanti r) ih
  have hη_stab : ∀ k m : ℕ, k ≤ m → ∀ r < (seqB (k + 1)).R, (seqB m).η r = (seqB k).η r := by
    intro k m hkm r hr
    induction hkm with
    | refl => rfl
    | @step m hkm' ih =>
      have hr' : r < (seqB (m + 1)).R :=
        lt_of_lt_of_le hr (hR_mono (k + 1) (m + 1) (Nat.succ_le_succ hkm'))
      exact ((stepB (seqB m)).hagree r hr').trans ih
  -- Diagonal limit `η* r = 1 - ⨆ k, (1 - (seqB k).η r)`.
  let g : ℕ → ℝ → ℝ := fun k r => 1 - (seqB k).η r
  have hg_m : ∀ k, Measurable (g k) := fun k => measurable_sub_real measurable_const (seqB k).hη_m
  have hg_0 : ∀ k r, 0 ≤ g k r := fun k r => sub_nonneg.mpr ((seqB k).hη1 r)
  have hg_1 : ∀ k r, g k r ≤ 1 := fun k r => by simp only [g]; linarith [(seqB k).hη0 r]
  have hg_bdd : ∀ r, BddAbove (Set.range fun k => g k r) := fun r =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact hg_1 k r⟩
  let ηstar : ℝ → ℝ := fun r => 1 - ⨆ k : ℕ, g k r
  have hηstar_m : Measurable ηstar :=
    measurable_sub_real measurable_const (measurable_iSup_monotone_real hg_m hg_bdd)
  have hηstar_0 : ∀ r, 0 ≤ ηstar r := fun r => by
    simp only [ηstar]; linarith [ciSup_le fun k => hg_1 k r]
  have hηstar_1 : ∀ r, ηstar r ≤ 1 := fun r => by
    simp only [ηstar]; linarith [le_trans (hg_0 0 r) (le_ciSup (hg_bdd r) 0)]
  -- `ηstar` agrees with `(seqB k).η` on `(-∞, (seqB (k + 1)).R)`.
  have hηstar_agree : ∀ k : ℕ, ∀ r < (seqB (k + 1)).R, ηstar r = (seqB k).η r := fun k r hr => by
    have hsup : (⨆ m : ℕ, g m r) = g k r := by
      apply le_antisymm
      · refine ciSup_le fun m => ?_
        rcases le_total m k with hmk | hkm
        · simp only [g]; linarith [hη_anti m k hmk r]
        · simp only [g, hη_stab k m hkm r hr]; exact le_rfl
      · exact le_ciSup (hg_bdd r) k
    simp only [ηstar, hsup, g]; ring
  -- `ηstar r → 0` as `r → ∞`.
  have hηstar_lim : Tendsto ηstar atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_inv : 1 / ((k : ℝ) + 1) < ε := by
      have hk1 : 1 / ε < (k : ℝ) + 1 := by linarith
      have := (div_lt_iff₀ hε).mp hk1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    filter_upwards [eventually_ge_atTop (seqB k).R] with r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hηstar_0 r)]
    have hle : ηstar r ≤ (seqB k).η r := by
      simp only [ηstar]; have := le_ciSup (hg_bdd r) k; simp only [g] at this; linarith
    rw [(seqB k).hconst r hr] at hle
    exact lt_of_le_of_lt hle hk_inv
  -- Therefore `qEta ηstar ∈ InStrictHuslerReissDomain`, so `limsup ≤ α` by `hsize`.
  have hQstar_null : InStrictHuslerReissDomain (qEta hd ηstar hηstar_m hηstar_0 hηstar_1) :=
    Q_eta_convergent_in_strictHR hd hηstar_m hηstar_0 hηstar_1 hηstar_lim
  have hQstar_limsup_le : limsup (fun n : ℕ =>
      (SubProbMeasure.iidSubProb (qEta hd ηstar hηstar_m hηstar_0 hηstar_1) n).expect (φ n)) atTop
        ≤ α :=
    hsize _ (Q_eta_hasContinuousMargins hd ηstar hηstar_m hηstar_0 hηstar_1)
      hQstar_null (Q_eta_standardized_eq hd ηstar hηstar_m hηstar_0 hηstar_1)
  -- Yet along `nseq k`, the common-minorant bound forces `E_{(qEta ηstar)^{n_k}}[φ_{n_k}] > β -
  -- 2 / (k + 2)`.
  have hQstar_limsup_ge : β ≤ limsup (fun n : ℕ =>
      (SubProbMeasure.iidSubProb (qEta hd ηstar hηstar_m hηstar_0 hηstar_1) n).expect (φ n))
        atTop := by
    refine le_limsup_of_subseq
      (iidExpect_mem_Icc (qEta hd ηstar hηstar_m hηstar_0 hηstar_1) φ hφ_m)
      (fun k => le_trans (Nat.le_succ k) (stepB (seqB k)).hn) fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hR_ge1 : (1 : ℝ) ≤ (seqB (k + 1)).R := by
      have := (seqB (k + 1)).hR1; push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hbd := Q_eta_iid_minorant_bound hd hηstar_m hηstar_0 hηstar_1
      (seqB k).hη_m (seqB k).hη0 (seqB k).hη1 hR_ge1 (hηstar_agree k) (nseq k) (hφ_m (nseq k))
    have hdiv : (nseq k : ℝ) / (seqB (k + 1)).R ≤ 1 / ((k : ℝ) + 2) := by
      have hR_pos : 0 < (seqB (k + 1)).R := lt_of_lt_of_le one_pos hR_ge1
      rw [div_le_div_iff₀ hR_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2), one_mul]
      have := (stepB (seqB k)).hR_n
      linarith
    have hpow_k := (stepB (seqB k)).hpow
    have h2_lt : 2 / ((k : ℝ) + 2) < ε := by
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h1 : 2 / ε < (k : ℝ) + 2 := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith
    have habs := (abs_le.mp hbd).1
    dsimp only [nseq] at habs hdiv
    have h2_eq : 2 / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) := by ring
    linarith
  linarith

/-! #### 6.3 Route A: No Everywhere-Nontrivial `liminf` Power on `H₁` -/

/-- Diagonalization state for Route A. -/
structure StateA where
  /-- Cutoff radius above which `η` vanishes. -/
  R : ℝ
  hR1 : 1 ≤ R
  /-- Mixing weight function `η : ℝ → [0, 1]`. -/
  η : ℝ → ℝ
  hη_m : Measurable η
  hη0 : ∀ r, 0 ≤ η r
  hη1 : ∀ r, η r ≤ 1
  hzero : ∀ r, R ≤ r → η r = 0

/-- Output of one Route A diagonalization step at stage `k`. -/
structure StepAOut {d : ℕ} (hd : 2 ≤ d)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (α : ℝ) (k : ℕ) (s : StateA) where
  /-- Sample size witnessing small rejection probability at stage `k`. -/
  n : ℕ
  /-- Lower radius of the newly inserted perturbation window. -/
  S : ℝ
  /-- Updated diagonalization state after inserting the window `[S, next.R)`. -/
  next : StateA
  hn : k + 1 ≤ n
  hS_prev : s.R + 1 ≤ S
  hS_n : ((k : ℝ) + 1) * (n : ℝ) ≤ S
  hR_eq : next.R = ((k : ℝ) + 2) ^ 2 * S
  hagree : ∀ r < S, next.η r = s.η r
  hmono : ∀ r, s.η r ≤ next.η r
  hwin : ∀ r, S ≤ r → r < next.R → next.η r = 1
  hsize_k : (SubProbMeasure.iidSubProb (qEta hd s.η s.hη_m s.hη0 s.hη1) n).expect (φ n) ≤
    α + 1 / ((k : ℝ) + 1)

theorem no_everywhere_nontrivial_liminf_power {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ}
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (hφ_m : ∀ n, Measurable (φ n))
    (hsize : ∀ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      InStrictHuslerReissDomain P →
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P →
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α) :
    ∃ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
      ¬ InHuslerReissDomain P ∧
      ¬ InHuslerReissDomainStd P ∧
      liminf (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α := by
  classical
  let s0 : StateA :=
    { R := 1
      hR1 := le_rfl
      η := fun _ => 0
      hη_m := measurable_const
      hη0 := fun _ => le_rfl
      hη1 := fun _ => zero_le_one
      hzero := fun _ _ => rfl }
  have hstep : ∀ (k : ℕ) (s : StateA), Nonempty (StepAOut hd φ α k s) := fun k s => by
    have hlim0 : Tendsto s.η atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s.R] with r hr
      exact (s.hzero r hr).symm
    have hnull : InStrictHuslerReissDomain (qEta hd s.η s.hη_m s.hη0 s.hη1) :=
      Q_eta_convergent_in_strictHR hd s.hη_m s.hη0 s.hη1 hlim0
    obtain ⟨n, hn_ge, hn_le⟩ := exists_ge_le_of_limsup_le
      (iidExpect_mem_Icc (qEta hd s.η s.hη_m s.hη0 s.hη1) φ hφ_m)
      (hsize _ (Q_eta_hasContinuousMargins hd s.η s.hη_m s.hη0 s.hη1)
        hnull (Q_eta_standardized_eq hd s.η s.hη_m s.hη0 s.hη1))
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (k + 1)
    let S : ℝ := max (s.R + 1) (((k : ℝ) + 1) * (n : ℝ))
    have hS_prev : s.R + 1 ≤ S := le_max_left _ _
    have hS_n : ((k : ℝ) + 1) * (n : ℝ) ≤ S := le_max_right _ _
    have hS1 : 1 ≤ S := by linarith [s.hR1, hS_prev]
    let R' : ℝ := ((k : ℝ) + 2) ^ 2 * S
    have h4le : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hSR' : S < R' := by dsimp only [R']; nlinarith
    have hR'1 : 1 ≤ R' := le_trans hS1 hSR'.le
    let η' : ℝ → ℝ := fun r => if r ∈ Set.Ico S R' then 1 else s.η r
    have hη'_m : Measurable η' :=
      measurable_ite_real
        (show MeasurableSet (Set.Ico S R') from (measurableSet_Ici_real S).inter
          (measurableSet_Iio_real R'))
        measurable_const s.hη_m
    have hη'_0 : ∀ r, 0 ≤ η' r := fun r => by
      simp only [η']; split_ifs
      · exact zero_le_one
      · exact s.hη0 r
    have hη'_1 : ∀ r, η' r ≤ 1 := fun r => by
      simp only [η']; split_ifs
      · exact le_rfl
      · exact s.hη1 r
    have hη'_zero : ∀ r, R' ≤ r → η' r = 0 := fun r hr => by
      have hnot : r ∉ Set.Ico S R' := fun h => not_lt.mpr hr h.2
      simp only [η', hnot, ↓reduceIte]
      exact s.hzero r (by linarith [hS_prev, hSR'])
    have hη'_agree : ∀ r < S, η' r = s.η r := fun r hr => by
      have hnot : r ∉ Set.Ico S R' := fun h => not_le.mpr hr h.1
      simp only [η', hnot, ↓reduceIte]
    have hη'_mono : ∀ r, s.η r ≤ η' r := fun r => by
      simp only [η']; split_ifs
      · exact s.hη1 r
      · exact le_rfl
    have hη'_win : ∀ r, S ≤ r → r < R' → η' r = 1 := fun r h1 h2 => by
      have hmem : r ∈ Set.Ico S R' := ⟨h1, h2⟩
      simp only [η', hmem, ↓reduceIte]
    exact ⟨{ n := n
             S := S
             next := ⟨R', hR'1, η', hη'_m, hη'_0, hη'_1, hη'_zero⟩
             hn := hn_ge
             hS_prev := hS_prev
             hS_n := hS_n
             hR_eq := rfl
             hagree := hη'_agree
             hmono := hη'_mono
             hwin := hη'_win
             hsize_k := hn_le }⟩
  let stepA : ∀ (k : ℕ) (s : StateA), StepAOut hd φ α k s := fun k s => Classical.choice (hstep k s)
  let seqA : ℕ → StateA := Nat.rec s0 (fun k s => (stepA k s).next)
  let nseq : ℕ → ℕ := fun k => (stepA k (seqA k)).n
  let Sseq : ℕ → ℝ := fun k => (stepA k (seqA k)).S
  let Rseq : ℕ → ℝ := fun k => (seqA (k + 1)).R
  -- Ordering relations: `(seqA k).R < Sseq k < Rseq k = (seqA (k + 1)).R`.
  have hS1 : ∀ k, 1 ≤ Sseq k := fun k => by
    linarith [(seqA k).hR1, (stepA k (seqA k)).hS_prev]
  have hSR : ∀ k, Sseq k < Rseq k := fun k => by
    have hReq : Rseq k = ((k : ℝ) + 2) ^ 2 * Sseq k := (stepA k (seqA k)).hR_eq
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h4 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    have hSpos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
    rw [hReq]; nlinarith
  have hR_mono : ∀ k m : ℕ, k ≤ m → (seqA k).R ≤ (seqA m).R := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih =>
      have h1 : (seqA m).R < Sseq m := by linarith [(stepA m (seqA m)).hS_prev]
      have h2 : Sseq m < (seqA (m + 1)).R := hSR m
      linarith
  have hS_mono : ∀ k m : ℕ, k ≤ m → Sseq k ≤ Sseq m := fun k m hkm => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · have h1 : Sseq k < (seqA (k + 1)).R := hSR k
      have h2 : (seqA (k + 1)).R ≤ (seqA m).R := hR_mono (k + 1) m hlt
      have h3 : (seqA m).R < Sseq m := by linarith [(stepA m (seqA m)).hS_prev]
      linarith
  have hη_mono : ∀ k m : ℕ, k ≤ m → ∀ r : ℝ, (seqA k).η r ≤ (seqA m).η r := by
    intro k m hkm r
    induction hkm with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih ((stepA m (seqA m)).hmono r)
  have hη_stab : ∀ k m : ℕ, k ≤ m → ∀ r < Sseq k, (seqA m).η r = (seqA k).η r := by
    intro k m hkm r hr
    induction hkm with
    | refl => rfl
    | @step m hkm' ih =>
      have hr' : r < Sseq m := lt_of_lt_of_le hr (hS_mono k m hkm')
      exact ((stepA m (seqA m)).hagree r hr').trans ih
  -- Diagonal limit `η* r = ⨆ k, (seqA k).η r`.
  have hbdd : ∀ r : ℝ, BddAbove (Set.range fun k => (seqA k).η r) := fun r =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (seqA k).hη1 r⟩
  let ηstar : ℝ → ℝ := fun r => ⨆ k : ℕ, (seqA k).η r
  have hηstar_m : Measurable ηstar := measurable_iSup_monotone_real (fun k => (seqA k).hη_m) hbdd
  have hηstar_0 : ∀ r, 0 ≤ ηstar r := fun r =>
    le_trans ((seqA 0).hη0 r) (le_ciSup (hbdd r) 0)
  have hηstar_1 : ∀ r, ηstar r ≤ 1 := fun r =>
    ciSup_le fun k => (seqA k).hη1 r
  have hηstar_agree : ∀ k : ℕ, ∀ r < Sseq k, ηstar r = (seqA k).η r := fun k r hr => by
    apply le_antisymm
    · refine ciSup_le fun m => ?_
      rcases le_total m k with hmk | hkm
      · exact hη_mono m k hmk r
      · rw [hη_stab k m hkm r hr]
    · exact le_ciSup (hbdd r) k
  have hηstar_win : ∀ k : ℕ, ∀ r : ℝ, Sseq k ≤ r → r < Rseq k → ηstar r = 1 := fun k r h1 h2 =>
    le_antisymm (hηstar_1 r)
      (le_trans ((stepA k (seqA k)).hwin r h1 h2).ge (le_ciSup (hbdd r) (k + 1)))
  -- Oscillating subsequence `m k = ⌊(k + 2) * Sseq k⌋` satisfies `m k → ∞`, `Sseq k / m k → 0`,
  -- `m k / Rseq k → 0`.
  let m : ℕ → ℕ := fun k => Nat.floor (((k : ℝ) + 2) * Sseq k)
  have hm_ge : ∀ k : ℕ, ((k : ℝ) + 1) * Sseq k ≤ (m k : ℝ) := fun k => by
    have hnn : 0 ≤ ((k : ℝ) + 2) * Sseq k := mul_nonneg (by positivity) (by linarith [hS1 k])
    have hlt := Nat.lt_floor_add_one (((k : ℝ) + 2) * Sseq k)
    have hS1k := hS1 k
    change ((k : ℝ) + 1) * Sseq k ≤ (Nat.floor (((k : ℝ) + 2) * Sseq k) : ℝ)
    linarith
  have hm_le : ∀ k : ℕ, (m k : ℝ) ≤ ((k : ℝ) + 2) * Sseq k := fun k =>
    Nat.floor_le (mul_nonneg (by positivity) (by linarith [hS1 k]))
  have hm_tendsto : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk => ?_⟩
    have h1 : (b : ℝ) ≤ (m k : ℝ) := by
      have hkb : (b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hS1k := hS1 k
      have hk1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * Sseq k := by nlinarith
      linarith [hm_ge k]
    exact Nat.cast_le.mp h1
  have hSm_tendsto : Tendsto (fun k : ℕ => Sseq k / (m k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg (by linarith [hS1 k]) (Nat.cast_nonneg _))
      (fun k => ?_) (by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact h)
    have hSk_pos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hSk_pos) (hm_ge k)
    rw [div_le_div_iff₀ hmk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_mul]
    linarith [hm_ge k]
  have hmR_tendsto : Tendsto (fun k : ℕ => (m k : ℝ) / Rseq k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (by linarith [hS1 k, hSR k]))
      (fun k => ?_) h0
    have hSk_pos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
    have hRk_eq : Rseq k = ((k : ℝ) + 2) ^ 2 * Sseq k := (stepA k (seqA k)).hR_eq
    have hRk_pos : 0 < Rseq k := lt_trans hSk_pos (hSR k)
    rw [div_le_div_iff₀ hRk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2), one_mul, hRk_eq]
    have hmul := mul_le_mul_of_nonneg_right (hm_le k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
    nlinarith
  have hnot_HR := Q_eta_oscillating_not_HR hd hηstar_m hηstar_0 hηstar_1
    hS1 (fun k => le_trans (hS1 k) (hSR k).le) hm_tendsto hSm_tendsto hmR_tendsto hηstar_win
  have hliminf_le : liminf (fun n : ℕ =>
      (SubProbMeasure.iidSubProb (qEta hd ηstar hηstar_m hηstar_0 hηstar_1) n).expect (φ n)) atTop
        ≤ α := by
    refine liminf_le_of_subseq
      (iidExpect_mem_Icc (qEta hd ηstar hηstar_m hηstar_0 hηstar_1) φ hφ_m)
      (fun k => le_trans (Nat.le_succ k) (stepA k (seqA k)).hn) fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hbd := Q_eta_iid_minorant_bound hd hηstar_m hηstar_0 hηstar_1
      (seqA k).hη_m (seqA k).hη0 (seqA k).hη1 (hS1 k) (hηstar_agree k) (nseq k) (hφ_m (nseq k))
    have hdiv : (nseq k : ℝ) / Sseq k ≤ 1 / ((k : ℝ) + 1) := by
      have hSk_pos : 0 < Sseq k := lt_of_lt_of_le one_pos (hS1 k)
      rw [div_le_div_iff₀ hSk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_mul]
      linarith [(stepA k (seqA k)).hS_n]
    have h2_lt : 2 / ((k : ℝ) + 1) < ε := by
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h1 : 2 / ε < (k : ℝ) + 1 := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    have habs := (abs_le.mp hbd).2
    have hsz := (stepA k (seqA k)).hsize_k
    dsimp only [nseq] at habs hdiv
    have h2_eq : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    linarith
  exact ⟨qEta hd ηstar hηstar_m hηstar_0 hηstar_1,
    Q_eta_hasContinuousMargins hd ηstar hηstar_m hηstar_0 hηstar_1,
    Q_eta_standardized_eq hd ηstar hηstar_m hηstar_0 hηstar_1,
    hnot_HR.1, hnot_HR.2, hliminf_le⟩

end DiagonalImpossibility

end SolveAll.HuslerReissDomainGoodnessOfFit

namespace SolveAll

open Filter Topology SolveAll.HuslerReissDomainGoodnessOfFit

/-- Statement of the main impossibility theorem for goodness-of-fit testing of the Hüsler–Reiss
domain of attraction. -/
abbrev HuslerReissDomainGoodnessOfFitStatement (d : ℕ) (α : ℝ)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) : Prop :=
    (∀ β : ℝ, α < β →
      ∃ (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) (hP : HasContinuousMargins P),
        SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
        (∀ n : ℕ,
          (SubProbMeasure.iidSubProb (P.map (standardizedVec P) (measurable_standardizedVec hP))
          n).expect (φ n) =
          (SubProbMeasure.iidSubProb P n).expect (φ n)) ∧
        Continuous G ∧
        InAffineMDA P G ∧
        InStandardizedMDA P G ∧
        (∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z) ∧
        (∀ (j : Fin d) (y : ℝ), 0 < y →
          Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y)))) ∧
        ¬ InHuslerReissDomain P ∧
        ¬ InHuslerReissDomainStd P ∧
        limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop < β) ∧
    (∃ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P ∧
      (∀ n : ℕ,
        (SubProbMeasure.iidSubProb (P.map (standardizedVec P) (measurable_standardizedVec hP))
        n).expect (φ n) =
        (SubProbMeasure.iidSubProb P n).expect (φ n)) ∧
      ¬ InHuslerReissDomain P ∧
      ¬ InHuslerReissDomainStd P ∧
      liminf (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α)

/-- **Main Impossibility Theorem (Disproof of
`solveall:goodness-of-fit-test-for-the-husler-reiss-domain-of-attraction`):**
For every dimension `d ≥ 2`, every significance level `α ∈ (0, 1)`, and every sequence of measurable
`[0, 1]`-valued tests `φ n : (Fin n → Fin d → ℝ) → ℝ` with pointwise asymptotic size control
`limsup_{n → ∞} E_{P^{⊗ n}}[φ n] ≤ α` on `InStrictHuslerReissDomain`:
1. No uniform `limsup` power even on `H₁^MDA` (for every `β > α`, there exists an alternative `P` in
   both affine and standardized max-domains of attraction outside the Hüsler–Reiss domain with
   `limsup < β`);
2. No everywhere-nontrivial `liminf` power on `H₁` (there exists an alternative `P` outside both
   affine and standardized Hüsler–Reiss domains with `liminf ≤ α`). -/
theorem HuslerReissDomainGoodnessOfFit
    (d : ℕ) (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ)
    (hφ_m : ∀ n, Measurable (φ n))
    (hφ_01 : ∀ n X, 0 ≤ φ n X ∧ φ n X ≤ 1)
    (hsize : ∀ (P : SubProbMeasure (Fin d → ℝ)) (hP : HasContinuousMargins P),
      InStrictHuslerReissDomain P →
      SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP)) P →
      limsup (fun n : ℕ => (SubProbMeasure.iidSubProb P n).expect (φ n)) atTop ≤ α) :
    HuslerReissDomainGoodnessOfFitStatement d α φ := by
  have _ : 0 < α ∧ α < 1 ∧ (∀ n X, 0 ≤ φ n X ∧ φ n X ≤ 1) := ⟨hα0, hα1, hφ_01⟩
  refine ⟨fun β hαβ => ?_, ?_⟩
  · obtain ⟨P, G, hP, hstd, hGcont, hAff, hStdMDA, hMS, hFr, hNotAff, hNotStd, hlt⟩ :=
      no_uniform_limsup_power_on_MDA hd hαβ φ hφ_m hsize
    exact ⟨P, G, hP, hstd, fun n => (hstd.iidSubProb n).expect_eq (hφ_m n),
      hGcont, hAff, hStdMDA, hMS, hFr, hNotAff, hNotStd, hlt⟩
  · obtain ⟨P, hP, hstd, hNotAff, hNotStd, hle⟩ :=
      no_everywhere_nontrivial_liminf_power hd φ hφ_m hsize
    exact ⟨P, hP, hstd, fun n => (hstd.iidSubProb n).expect_eq (hφ_m n),
      hNotAff, hNotStd, hle⟩

end SolveAll




end

end Papers.hr_gof
