module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Graph-Structured Multiple Risk Control via Iterative Score Thresholding",
Hexagon 2612.01051v1 (30 November 2026), https://hexagonmath.org/2612.01051v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/multirisk-dag-lean/tree/057c9e5bc11d43a2172bc567cdeacb096b2f16a1
-/

public import Papers.multirisk_dag.Part06

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 7)

Part 7 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section PopulationAndNearOptimality

/-- Helper: continuity of standard objective `Robj lam = E_{P₀}[Vobj * 1{∀ j, S_j ≤ lam_j}]`
    under atomless score marginals (gives Borel measurability of `ω ↦ Robj (lamHat ω)`!). -/
lemma standardObj_continuous_of_atomless {m : ℕ} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S : α → Fin m → ℝ) (Vobj : α → ℝ) {VmaxObj : ℝ}
    (hS : ∀ j, Measurable (fun z => S z j)) (hVobj : Measurable Vobj)
    (hVobj0 : ∀ z, 0 ≤ Vobj z) (hVobjMax : ∀ z, Vobj z ≤ VmaxObj) (hVmax0 : 0 ≤ VmaxObj)
    (hatom : ∀ j s, P₀.prob {z | S z j = s} = 0) :
    let Robj : (Fin m → ℝ) → ℝ := fun lam =>
      P₀.E (fun z => iteZero (∀ j : Fin m, S z j ≤ lam j) (Vobj z))
    ∀ x : Fin m → ℝ, ∀ ε > 0, ∃ δ > 0,
      ∀ y : Fin m → ℝ, (∀ j : Fin m, |y j - x j| < δ) → |Robj y - Robj x| < ε := by
  intro Robj x ε hε
  have hmeas_int : ∀ (j : Fin m) (a b : ℝ), MeasurableSet {z : α | a < S z j ∧ S z j ≤ b} :=
    fun j a b =>
    (measurableSet_lt_real measurable_const (hS j)).inter
      (measurableSet_le_real (hS j) measurable_const)
  have hbm_obj : ∀ lam : Fin m → ℝ,
      IsBoundedMeasurable (fun z => iteZero (∀ j : Fin m, S z j ≤ lam j) (Vobj z)) := by
    intro lam
    have hset : MeasurableSet {z : α | ∀ j : Fin m, S z j ≤ lam j} := by
      have : {z : α | ∀ j : Fin m, S z j ≤ lam j} = ⋂ j : Fin m, {z : α | S z j ≤ lam j} := by
        ext z; simp
      rw [this]; exact MeasurableSet.iInter fun j => measurableSet_le_real (hS j) measurable_const
    refine ⟨?_, max 0 VmaxObj, fun z => ?_⟩
    · unfold iteZero
      let : DecidablePred (fun z => ∀ j : Fin m, S z j ≤ lam j) :=
        fun z => Classical.propDecidable _
      exact measurable_ite_real hset hVobj measurable_const
    · dsimp only; unfold iteZero
      by_cases h : ∀ j : Fin m, S z j ≤ lam j
      · rw [ite_eq_left h, abs_of_nonneg (hVobj0 z)]; exact le_trans (hVobjMax z) (le_max_right _ _)
      · rw [ite_eq_right h, abs_zero]; exact le_max_left _ _
  -- For each j, P₀.prob {z | x j - 1/(k+1) < S z j ∧ S z j ≤ x j + 1/(k+1)} → 0 as k → ∞
  have hlim_j : ∀ j : Fin m,
      Tendsto (fun k : ℕ =>
        P₀.prob {z : α | x j - 1 / ((k : ℝ) + 1) < S z j ∧ S z j ≤ x j + 1 / ((k : ℝ) + 1)})
        atTop (nhds 0) := by
    intro j
    have hEq0 : P₀.prob {z : α | S z j = x j} = 0 := hatom j (x j)
    rw [← hEq0]
    unfold ProbSpace.prob
    have hmeas_eq : MeasurableSet {z : α | S z j = x j} := by
      have : {z : α | S z j = x j} = {z | S z j ≤ x j} ∩ {z | x j ≤ S z j} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; exact le_antisymm_iff
      rw [this]
      exact (measurableSet_le_real (hS j) measurable_const).inter
        (measurableSet_le_real measurable_const (hS j))
    refine P₀.E_anti_converge (B := 1)
      (fun k => (IsBoundedMeasurable.indSet (hmeas_int j _ _)).1)
      (IsBoundedMeasurable.indSet hmeas_eq).1
      (fun k z => by unfold indSet; split_ifs <;> norm_num)
      (fun k z => by
        unfold indSet
        simp only [Set.mem_ofPred_eq]
        have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        by_cases h1 : x j - 1 / (((k + 1 : ℕ) : ℝ) + 1) < S z j ∧
          S z j ≤ x j + 1 / (((k + 1 : ℕ) : ℝ) + 1)
        · have h2 : x j - 1 / ((k : ℝ) + 1) < S z j ∧ S z j ≤ x j + 1 / ((k : ℝ) + 1) :=
            ⟨by linarith [h1.1], by linarith [h1.2]⟩
          rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1]; split_ifs <;> norm_num)
      (fun z => ?_)
    by_cases heq : S z j = x j
    · have hconst :
        (fun k : ℕ =>
        indSet {z : α | x j - 1 / ((k : ℝ) + 1) < S z j ∧ S z j ≤ x j + 1 / ((k : ℝ) + 1)} z) =
          fun _ => indSet {z : α | S z j = x j} z := by
        ext k; unfold indSet
        simp only [Set.mem_ofPred_eq]
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hmem : x j - 1 / ((k : ℝ) + 1) < S z j ∧ S z j ≤ x j + 1 / ((k : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        rw [ite_eq_left hmem, ite_eq_left heq]
      rw [hconst]; exact tendsto_const_nhds
    · have hgap : 0 < |S z j - x j| := abs_pos.mpr (sub_ne_zero.mpr heq)
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hgap
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
      have hkle : 1 / ((k : ℝ) + 1) < |S z j - x j| :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
          exact_mod_cast Nat.add_le_add_right hk 1)) hK
      have hnot : ¬(x j - 1 / ((k : ℝ) + 1) < S z j ∧ S z j ≤ x j + 1 / ((k : ℝ) + 1)) := by
        rintro ⟨h1, h2⟩
        have habs : |S z j - x j| ≤ 1 / ((k : ℝ) + 1) := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      unfold indSet; simp only [Set.mem_ofPred_eq]; rw [ite_eq_right hnot, ite_eq_right heq]
  have hsum_lim : Tendsto (fun k : ℕ =>
      VmaxObj * ∑ j : Fin m,
        P₀.prob {z : α | x j - 1 / ((k : ℝ) + 1) < S z j ∧ S z j ≤ x j + 1 / ((k : ℝ) + 1)})
      atTop (nhds 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => hlim_j j
    simpa using tendsto_const_nhds.mul h1
  have hev := (tendsto_order.mp hsum_lim).2 ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1 / ((K : ℝ) + 1), by positivity, fun y hy => ?_⟩
  -- Pointwise |iteZero (∀ j, S ≤ y) Vobj - iteZero (∀ j, S ≤ x) Vobj| ≤ VmaxObj * ∑ j, 1{S z j ∈
  -- (x j - δ, x j + δ]}
  set δ := 1 / ((K : ℝ) + 1)
  have hdiff_le : ∀ z, |iteZero (∀ j : Fin m, S z j ≤ y j) (Vobj z) -
        iteZero (∀ j : Fin m, S z j ≤ x j) (Vobj z)| ≤
      VmaxObj * ∑ j : Fin m, indSet {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} z := by
    intro z
    by_cases hiff : (∀ j : Fin m, S z j ≤ y j) ↔ (∀ j : Fin m, S z j ≤ x j)
    · rw [iteZero_congr hiff, sub_self, abs_zero]
      exact mul_nonneg hVmax0 (Finset.sum_nonneg fun j _ =>
        by unfold indSet; split_ifs <;> norm_num)
    · -- Some coordinate j₀ separates y and x, so S z j₀ ∈ (x j₀ - δ, x j₀ + δ]
      have hex : ∃ j₀ : Fin m, x j₀ - δ < S z j₀ ∧ S z j₀ ≤ x j₀ + δ := by
        by_cases hyz : ∀ j : Fin m, S z j ≤ y j
        · have hnotx : ¬∀ j : Fin m, S z j ≤ x j := fun hx => hiff ⟨fun _ => hx, fun _ => hyz⟩
          push Not at hnotx; obtain ⟨j₀, hj₀⟩ := hnotx
          have hclose := abs_lt.mp (hy j₀)
          exact ⟨j₀, by linarith, by linarith [hyz j₀]⟩
        · have hxz : ∀ j : Fin m, S z j ≤ x j := by
            by_contra hnx; exact hiff ⟨fun hy' => absurd hy' hyz, fun hx' => absurd hx' hnx⟩
          push Not at hyz; obtain ⟨j₀, hj₀⟩ := hyz
          have hclose := abs_lt.mp (hy j₀)
          exact ⟨j₀, by linarith, by linarith [hxz j₀]⟩
      obtain ⟨j₀, hj₀⟩ := hex
      have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin m,
        indSet {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} z := by
        have h1 : indSet {z : α | x j₀ - δ < S z j₀ ∧ S z j₀ ≤ x j₀ + δ} z = 1 := by
          unfold indSet; simp only [Set.mem_ofPred_eq]; rw [ite_eq_left hj₀]
        rw [← h1]
        exact Finset.single_le_sum (f :=
          fun j => indSet {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} z)
          (fun j _ => by unfold indSet; split_ifs <;> norm_num) (Finset.mem_univ j₀)
      have habs_le : |iteZero (∀ j : Fin m, S z j ≤ y j) (Vobj z) -
          iteZero (∀ j : Fin m, S z j ≤ x j) (Vobj z)| ≤ VmaxObj := by
        unfold iteZero
        by_cases h1 : ∀ j, S z j ≤ y j <;> by_cases h2 : ∀ j, S z j ≤ x j
        · simp [h1, h2, hVmax0]
        · rw [ite_eq_left h1, ite_eq_right h2, sub_zero, abs_of_nonneg (hVobj0 z)]; exact hVobjMax z
        · rw [ite_eq_right h1, ite_eq_left h2, zero_sub, abs_neg, abs_of_nonneg (hVobj0 z)];
            exact hVobjMax z
        · simp [h1, h2, hVmax0]
      calc |iteZero (∀ j : Fin m, S z j ≤ y j) (Vobj z) -
        iteZero (∀ j : Fin m, S z j ≤ x j) (Vobj z)|
          ≤ VmaxObj * 1 := by linarith
        _ ≤ VmaxObj * ∑ j : Fin m, indSet {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} z :=
            mul_le_mul_of_nonneg_left hsum_ge1 hVmax0
  have hbm_rhs : IsBoundedMeasurable (fun z => VmaxObj * ∑ j : Fin m,
      indSet {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} z) :=
    (IsBoundedMeasurable.finset_sum Finset.univ fun j _ =>
      IsBoundedMeasurable.indSet (hmeas_int j _ _)).smul VmaxObj
  have hE_rhs : P₀.E (fun z => VmaxObj * ∑ j : Fin m,
      indSet {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} z) =
      VmaxObj * ∑ j : Fin m, P₀.prob {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} := by
    rw [P₀.E_smul VmaxObj (IsBoundedMeasurable.finset_sum Finset.univ fun j _ =>
      IsBoundedMeasurable.indSet (hmeas_int j _ _)),
      P₀.E_finset_sum Finset.univ fun j _ => IsBoundedMeasurable.indSet (hmeas_int j _ _)]
    rfl
  have hpos_bound : Robj y - Robj x ≤ VmaxObj * ∑ j : Fin m,
    P₀.prob {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} := by
    dsimp only [Robj]
    rw [← P₀.E_sub (hbm_obj y) (hbm_obj x), ← hE_rhs]
    exact P₀.E_mono ((hbm_obj y).sub (hbm_obj x)) hbm_rhs fun z =>
      le_trans (le_abs_self _) (hdiff_le z)
  have hneg_bound : Robj x - Robj y ≤ VmaxObj * ∑ j : Fin m,
    P₀.prob {z : α | x j - δ < S z j ∧ S z j ≤ x j + δ} := by
    dsimp only [Robj]
    rw [← P₀.E_sub (hbm_obj x) (hbm_obj y), ← hE_rhs]
    exact P₀.E_mono ((hbm_obj x).sub (hbm_obj y)) hbm_rhs fun z =>
      le_trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _) (hdiff_le z)
  have hlt_eps := hK K le_rfl
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Helper (Regime 1): Deterministic mass-propagation bounds for `upperWitnessReg1` and
`lowerWitnessReg1`. -/
lemma regime1_mass_bounds {m : ℕ} {α : Type*} [MeasurableSpace α]
    (G : DAG m) (Φ : RecMonotoneGate G) (P₀ : ProbSpace α)
    (S V : α → Fin m → ℝ) (lamMin lamMax Vmin Vmax β : Fin m → ℝ) {R N τ : ℝ}
    (hNpos : 0 < N) (hτ : 0 ≤ τ)
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hdom : ∀ j, lamMin j ≤ lamMax j) (hSmax : ∀ z j, S z j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ z j, Vmin j ≤ V z j)
    (hVmax : ∀ z j, V z j ≤ Vmax j) (hVmax0 : ∀ j, 0 ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hR : ∀ j, Vmax j / Vmin j ≤ R) (hR0 : 0 ≤ R)
    (hatom : ∀ j s, P₀.prob {z | S z j = s} = 0) :
    let A := Φ.toSampleMonotone S
    let lamStar := popOptLam G P₀ S V A lamMin lamMax β
    let ε : Fin m → ℝ := fun j => Vmax j * τ
    let lamBar := upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N
    let lamUnder := lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε
    (∀ j k', lamStar j ≤ lamBar j k') ∧
    (∀ j, lamUnder j ≤ lamStar j) ∧
    (∀ j k', P₀.prob {z | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j k'} ≤
      R * (τ + ((k' : ℝ) + 1 + (G.depth j : ℝ)) / N) *
        (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j) ∧
    (∀ j, P₀.prob {z | A.act j z lamUnder ∧ lamUnder j < S z j ∧ S z j ≤ lamStar j} ≤
      R * τ * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j) := by
  intro A lamStar ε lamBar lamUnder
  have hV0 : ∀ z j, 0 ≤ V z j := fun z j => le_trans (le_of_lt (hVmin_pos j)) (hVmin z j)
  have hε0 : ∀ j, 0 ≤ ε j := fun j => mul_nonneg (hVmax0 j) hτ
  have hAmeas : ∀ j lam, MeasurableSet {z : α | A.act j z lam} := fun j lam => by
    change MeasurableSet {z : α | evalRecBool G Φ j
      (fun u => @decide (S z u ≤ (fun _ : α => lam) z u) (Classical.propDecidable _)) = true}
    exact measurableSet_recReach G Φ hS (lam := fun _ => lam) (fun _ => measurable_const) j
  have hopt :=
    pop_greedy_optimal G P₀ S V A lamMin lamMax Vmax β hdom hS hV hAmeas hSmax hV0 hVmax hβ
  have hStar_le_Bar : ∀ j k', lamStar j ≤ lamBar j k' := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro k'
      have hBarIcc : lamMin j ≤ lamBar j k' ∧ lamBar j k' ≤ lamMax j := by
        dsimp only [lamBar]; rw [upperWitnessReg1_eq]
        exact popThreshold_mem_Icc P₀ S V A hdom _ j _
      rcases eq_or_lt_of_le hBarIcc.2 with hmax | hlt
      · rw [hmax]; exact (hopt.1 j).2
      · have hpop_bar :
          popRisk P₀ S V A (Function.update (fun u => lamBar u (k' + 1)) j (lamBar j k')) j ≤
            β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j := by
          have hlt' : popThreshold P₀ S V A lamMin lamMax (fun u => lamBar u (k' + 1)) j
              (β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j) < lamMax j := by
            dsimp only [lamBar] at hlt; rwa [upperWitnessReg1_eq] at hlt
          have := popRisk_popThreshold_le_of_lt_lamMax P₀ S V A hS hV hAmeas hV0 hVmax _ j _ hlt'
          dsimp only [lamBar]; rwa [upperWitnessReg1_eq]
        have hle_beta : popRisk P₀ S V A (Function.update lamStar j (lamBar j k')) j ≤ β j := by
          have h1 := popRisk_mono_anc_anti_self P₀ S V A hS hV hAmeas hV0 hVmax
            (lam₁ := Function.update lamStar j (lamBar j k'))
            (lam₂ := Function.update (fun u => lamBar u (k' + 1)) j (lamBar j k')) (j := j)
            (fun u hu => by
              rw [Function.update_of_ne (ne_of_lt (G.anc_lt hu)),
                Function.update_of_ne (ne_of_lt (G.anc_lt hu))]
              exact ih u (G.anc_lt hu) (k' + 1))
            (by rw [Function.update_self, Function.update_self])
          have hsub : 0 ≤ ((k' : ℝ) + 1) * (Vmax j / N) + ε j :=
            add_nonneg (mul_nonneg (by positivity) (div_nonneg (hVmax0 j) (le_of_lt hNpos))) (hε0 j)
          linarith
        dsimp only [lamStar]; rw [popOptLam_eq]
        exact popThreshold_le_of_le P₀ S V A lamStar j (β j) (lamBar j k') hBarIcc.1 hBarIcc.2
          hle_beta
  have hUnder_le_Star : ∀ j, lamUnder j ≤ lamStar j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      dsimp only [lamUnder]; rw [lowerWitnessReg1_eq]
      refine popThreshold_le_of_le P₀ S V A lamUnder j (β j +
        ε j) (lamStar j) (hopt.1 j).1 (hopt.1 j).2 ?_
      have h1 := popRisk_mono_anc_anti_self P₀ S V A hS hV hAmeas hV0 hVmax
        (lam₁ := Function.update lamUnder j (lamStar j)) (lam₂ := lamStar) (j := j)
        (fun u hu =>
          by rw [Function.update_of_ne (ne_of_lt (G.anc_lt hu))]; exact ih u (G.anc_lt hu))
        (by rw [Function.update_self])
      linarith [hopt.2.1 j, hε0 j]
  have hQmeas : ∀ (j : Fin m) (lam₁ : Fin m → ℝ) (a b : ℝ),
      MeasurableSet {z : α | A.act j z lam₁ ∧ a < S z j ∧ S z j ≤ b} := fun j lam₁ a b =>
    (hAmeas j lam₁).inter ((measurableSet_lt_real measurable_const (hS j)).inter
      (measurableSet_le_real (hS j) measurable_const))
  have hQpos : ∀ j k', P₀.prob {z | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j k'} ≤
      R * (τ + ((k' : ℝ) + 1 + (G.depth j : ℝ)) / N) *
        (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro k'
      rcases eq_or_lt_of_le (hStar_le_Bar j k') with heq | hlt
      · have hemp : {z : α | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j k'} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false];
            rintro ⟨_, h1, h2⟩; linarith
        rw [hemp]; unfold ProbSpace.prob
        have hind0 : indSet (∅ : Set α) = fun _ => (0 : ℝ) := by ext; simp [indSet]
        rw [hind0, P₀.E_const]
        exact mul_nonneg (mul_nonneg hR0 (by positivity)) (pow_nonneg (by positivity) _)
      · have hgt_min : lamMin j < lamBar j k' := lt_of_le_of_lt (hopt.1 j).1 hlt
        have hpop_bar_ge : β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j ≤
            popRisk P₀ S V A (Function.update (fun u => lamBar u (k' + 1)) j (lamBar j k')) j := by
          have hgt' : lamMin j < popThreshold P₀ S V A lamMin lamMax (fun u => lamBar u (k' + 1)) j
              (β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j) := by
            dsimp only [lamBar] at hgt_min; rwa [upperWitnessReg1_eq] at hgt_min
          have := popRisk_popThreshold_ge_of_atomless P₀ S V A hdom hS hV hAmeas hV0 hVmax hatom
            (fun u => lamBar u (k' + 1)) j _ hgt'
          dsimp only [lamBar]; rwa [upperWitnessReg1_eq]
        set Qset := {z : α | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j k'}
        set Jset := {z : α | A.act j z (fun u => lamBar u (k' + 1)) ∧ ¬A.act j z lamStar}
        have hJmeas : MeasurableSet Jset := (hAmeas j _).inter (hAmeas j lamStar).compl
        have hpt : ∀ z, Vmin j * indSet Qset z ≤
            lossOf (A.act j z lamStar) (S z j) (lamStar j) (V z j) -
            lossOf (A.act j z (fun u => lamBar u (k' + 1))) (S z j) (lamBar j k') (V z j) +
            Vmax j * indSet Jset z := by
          intro z; unfold indSet lossOf
          by_cases hR1 : A.act j z lamStar
          · have hR2 : A.act j z (fun u => lamBar u (k' + 1)) :=
              A.mono j z _ _ (fun u _ => hStar_le_Bar u (k' + 1)) hR1
            by_cases h1 : lamStar j < S z j
            · by_cases h2 : lamBar j k' < S z j
              · have hnot : ¬(S z j ≤ lamBar j k') := not_le_of_gt h2
                simp [Qset, Jset, hR1, hR2, h1, h2, hnot]
              · have hle : S z j ≤ lamBar j k' := not_lt.mp h2
                simp [Qset, Jset, hR1, hR2, h1, h2, hle, hVmin z j]
            · have hnot2 : ¬(lamBar j k' < S z j) := fun h2 => h1 (lt_trans hlt h2)
              simp [Qset, Jset, hR1, hR2, h1, hnot2]
          · by_cases hR2 : A.act j z (fun u => lamBar u (k' + 1))
            · simp only [Qset, Jset, hR1, false_and, ↓reduceIte, mul_zero, zero_sub, hR2,
                not_false_eq_true, and_self, mul_one, Set.mem_ofPred_eq]
              split_ifs <;> linarith [hVmax z j, hVmax0 j]
            · simp [Qset, Jset, hR1, hR2]
        have hbm_L1 :
          IsBoundedMeasurable (fun z => lossOf (A.act j z lamStar) (S z j) (lamStar j) (V z j)) :=
          by
          refine ⟨?_, max 0 (Vmax j), fun z => by
            rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))];
              exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)⟩
          unfold lossOf
          let : DecidablePred (fun z => A.act j z lamStar ∧ lamStar j < S z j) :=
            fun z => Classical.propDecidable _
          exact measurable_ite_real
            ((hAmeas j lamStar).inter (measurableSet_lt_real measurable_const (hS j)))
            (hV j) measurable_const
        have hbm_L2 :
          IsBoundedMeasurable (fun z =>
          lossOf (A.act j z (fun u => lamBar u (k' + 1))) (S z j) (lamBar j k') (V z j)) := by
          refine ⟨?_, max 0 (Vmax j), fun z => by
            rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))];
              exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)⟩
          unfold lossOf
          let : DecidablePred (fun z =>
            A.act j z (fun u => lamBar u (k' + 1)) ∧ lamBar j k' < S z j) :=
            fun z => Classical.propDecidable _
          exact measurable_ite_real
            ((hAmeas j _).inter (measurableSet_lt_real measurable_const (hS j)))
            (hV j) measurable_const
        have hE_ineq :=
          P₀.E_mono ((IsBoundedMeasurable.indSet (hQmeas j lamStar _ _)).smul (Vmin j))
          ((hbm_L1.sub hbm_L2).add ((IsBoundedMeasurable.indSet hJmeas).smul (Vmax j))) hpt
        rw [P₀.E_smul _ (IsBoundedMeasurable.indSet (hQmeas j lamStar _ _)),
          P₀.E_add (hbm_L1.sub hbm_L2) ((IsBoundedMeasurable.indSet hJmeas).smul (Vmax j)),
          P₀.E_sub hbm_L1 hbm_L2, P₀.E_smul _ (IsBoundedMeasurable.indSet hJmeas)] at hE_ineq
        have hJsub : Jset ⊆ ⋃ u ∈ G.anc j,
            {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧ S z u ≤ lamBar u (k' + 1)} := by
          intro z ⟨hR2, hR1⟩
          obtain ⟨u, hu, hRu, h1, h2⟩ := backward_walk_diff G Φ (S := fun _ : Unit => S z) (i := ())
            (fun w _ => hStar_le_Bar w (k' + 1)) hR2 hR1
          exact Set.mem_biUnion hu ⟨hRu, h1, h2⟩
        have hJprob : P₀.prob Jset ≤ ∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧ S z u ≤ lamBar u (k' + 1)} :=
          le_trans (P₀.prob_mono hJmeas (Finset.measurableSet_biUnion (G.anc j) fun u _ =>
            hQmeas u lamStar _ _) hJsub)
            (P₀.prob_biUnion_finset_le (G.anc j) fun u _ => hQmeas u lamStar _ _)
        have hpop1 : P₀.E (fun z => lossOf (A.act j z lamStar) (S z j) (lamStar j) (V z j)) ≤
          β j := hopt.2.1 j
        rw [popRisk_update_eq] at hpop_bar_ge
        have hVQ : Vmin j * P₀.prob Qset ≤
            ((k' : ℝ) + 1) * (Vmax j / N) + Vmax j * τ +
            Vmax j * ∑ u ∈ G.anc j,
              P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧
                S z u ≤ lamBar u (k' + 1)} := by
          unfold ProbSpace.prob at hJprob ⊢
          have hmul := mul_le_mul_of_nonneg_left hJprob (hVmax0 j)
          dsimp only [ε] at hpop_bar_ge
          linarith
        have hQ_div : P₀.prob Qset ≤
            R * (τ + ((k' : ℝ) + 1) / N) +
            R * ∑ u ∈ G.anc j,
              P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧
                S z u ≤ lamBar u (k' + 1)} := by
          have hdiv := (le_div_iff₀' (hVmin_pos j)).mpr hVQ
          have hstep : (((k' : ℝ) + 1) * (Vmax j / N) + Vmax j * τ +
              Vmax j * ∑ u ∈ G.anc j,
                P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧
                S z u ≤ lamBar u (k' + 1)}) / Vmin j =
              (Vmax j / Vmin j) * (τ + ((k' : ℝ) + 1) / N) +
              (Vmax j / Vmin j) * ∑ u ∈ G.anc j,
                P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧
                S z u ≤ lamBar u (k' + 1)} := by
            ring
          rw [hstep] at hdiv
          have hsum0 : 0 ≤ ∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧ S z u ≤ lamBar u (k' + 1)} :=
            Finset.sum_nonneg fun u _ => P₀.prob_nonneg (hQmeas u lamStar _ _)
          have h1 :=
            mul_le_mul_of_nonneg_right (hR j) (show 0 ≤ τ + ((k' : ℝ) + 1) / N by positivity)
          have h2 := mul_le_mul_of_nonneg_right (hR j) hsum0
          linarith
        set Wj : ℝ := (G.ancLayerWidth j : ℝ)
        set x : ℝ := 1 + R * Wj
        set B : ℝ := τ + ((k' : ℝ) + 1 + (G.depth j : ℝ)) / N
        have hB0 : 0 ≤ B := by dsimp only [B]; positivity
        have hx0 : 0 ≤ x := by dsimp only [x, Wj]; positivity
        have hsum_anc_le : (∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧ S z u ≤ lamBar u (k' + 1)}) ≤
            B * (x ^ G.depth j - 1) := by
          have hterm : ∀ u ∈ G.anc j,
              P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧ S z u ≤ lamBar u (k' + 1)} ≤
              R * B * x ^ G.depth u := by
            intro u hu
            have hiu := ih u (G.anc_lt hu) (k' + 1)
            have hdu : (G.depth u : ℝ) + 1 ≤ (G.depth j : ℝ) := by
              exact_mod_cast G.depth_lt_of_anc hu
            have hB_ge : τ + (((k' + 1 : ℕ) : ℝ) + 1 + (G.depth u : ℝ)) / N ≤ B := by
              dsimp only [B]; push_cast
              have := div_le_div_of_nonneg_right (show (k' : ℝ) + 1 + 1 + (G.depth u : ℝ) ≤
                (k' : ℝ) + 1 + (G.depth j : ℝ) by linarith) (le_of_lt hNpos)
              linarith
            have hWu : (G.ancLayerWidth u : ℝ) ≤ Wj := by
              dsimp only [Wj]; exact_mod_cast G.anc_layer_width_mono hu
            have hpow_le : (1 + R * (G.ancLayerWidth u : ℝ)) ^ G.depth u ≤ x ^ G.depth u :=
              pow_le_pow_left₀ (by positivity) (by dsimp only [x]; nlinarith) _
            exact le_trans hiu (mul_le_mul (mul_le_mul_of_nonneg_left hB_ge hR0) hpow_le
              (pow_nonneg (by positivity) _) (mul_nonneg hR0 hB0))
          calc (∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamStar ∧ lamStar u < S z u ∧ S z u ≤ lamBar u (k' + 1)})
              ≤ ∑ u ∈ G.anc j, R * B * x ^ G.depth u := Finset.sum_le_sum hterm
            _ = ∑ r ∈ Finset.range (G.depth j),
                  ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r), R * B * x ^ G.depth u :=
                (Finset.sum_fiberwise_of_maps_to (s := G.anc j) (t := Finset.range (G.depth j))
                  (g := G.depth) (f := fun u => R * B * x ^ G.depth u)
                  (fun u hu => Finset.mem_range.mpr (by have := G.depth_lt_of_anc hu; omega))).symm
            _ ≤ ∑ r ∈ Finset.range (G.depth j), Wj * (R * B * x ^ r) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hcongr : ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r),
                  R * B * x ^ G.depth u =
                    (((G.anc j).filter (fun u => G.depth u = r)).card : ℝ) * (R * B * x ^ r) := by
                  have heq : ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r),
                    R * B * x ^ G.depth u =
                      ∑ _u ∈ (G.anc j).filter (fun u => G.depth u = r), R * B * x ^ r :=
                    Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
                  rw [heq]; simp [nsmul_eq_mul]
                rw [hcongr]
                have hcard : (((G.anc j).filter (fun u => G.depth u = r)).card : ℝ) ≤ Wj := by
                  dsimp only [Wj]; exact_mod_cast G.anc_layer_card_le j (Finset.mem_range.mp hr)
                exact mul_le_mul_of_nonneg_right hcard
                  (mul_nonneg (mul_nonneg hR0 hB0) (pow_nonneg hx0 r))
            _ = B * ((x - 1) * ∑ r ∈ Finset.range (G.depth j), x ^ r) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                dsimp only [x]; ring
            _ = B * (x ^ G.depth j - 1) := by rw [geom_telescope]
        have hfirst : τ + ((k' : ℝ) + 1) / N ≤ B := by
          dsimp only [B]
          have := div_le_div_of_nonneg_right
            (show (k' : ℝ) + 1 ≤
              (k' : ℝ) + 1 + (G.depth j : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (G.depth j)])
            (le_of_lt hNpos)
          linarith
        have h1 := mul_le_mul_of_nonneg_left hfirst hR0
        have h2 := mul_le_mul_of_nonneg_left hsum_anc_le hR0
        have hring : R * B + R * (B * (x ^ G.depth j - 1)) = R * B * x ^ G.depth j := by ring
        linarith
  have hQneg : ∀ j, P₀.prob {z | A.act j z lamUnder ∧ lamUnder j < S z j ∧ S z j ≤ lamStar j} ≤
      R * τ * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rcases eq_or_lt_of_le (hUnder_le_Star j) with heq | hlt
      · have hemp : {z : α | A.act j z lamUnder ∧ lamUnder j < S z j ∧ S z j ≤ lamStar j} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false];
            rintro ⟨_, h1, h2⟩; linarith
        rw [hemp]; unfold ProbSpace.prob
        have hind0 : indSet (∅ : Set α) = fun _ => (0 : ℝ) := by ext; simp [indSet]
        rw [hind0, P₀.E_const]
        exact mul_nonneg (mul_nonneg hR0 hτ) (pow_nonneg (by positivity) _)
      · have hUnderIcc : lamMin j ≤ lamUnder j ∧ lamUnder j ≤ lamMax j := by
          dsimp only [lamUnder]; rw [lowerWitnessReg1_eq];
            exact popThreshold_mem_Icc P₀ S V A hdom _ j _
        have hlt_max : lamUnder j < lamMax j := lt_of_lt_of_le hlt (hopt.1 j).2
        have hgt_min : lamMin j < lamStar j := lt_of_le_of_lt hUnderIcc.1 hlt
        have hpop_under_le : popRisk P₀ S V A lamUnder j ≤ β j + ε j := by
          have hupd : Function.update lamUnder j (lamUnder j) = lamUnder :=
            Function.update_eq_self j lamUnder
          rw [← hupd]
          conv_lhs => arg 5; arg 3; dsimp only [lamUnder]; rw [lowerWitnessReg1_eq]
          exact popRisk_popThreshold_le_of_lt_lamMax P₀ S V A hS hV hAmeas hV0 hVmax lamUnder j _
            (by dsimp only [lamUnder] at hlt_max; rwa [lowerWitnessReg1_eq] at hlt_max)
        have hpop_star_ge : β j ≤ popRisk P₀ S V A lamStar j := by
          have hupd : Function.update lamStar j (lamStar j) = lamStar :=
            Function.update_eq_self j lamStar
          rw [← hupd]
          conv_rhs => arg 5; arg 3; dsimp only [lamStar]; rw [popOptLam_eq]
          exact popRisk_popThreshold_ge_of_atomless P₀ S V A hdom hS hV hAmeas hV0 hVmax hatom
            lamStar j (β j) (by dsimp only [lamStar] at hgt_min; rwa [popOptLam_eq] at hgt_min)
        set Qset := {z : α | A.act j z lamUnder ∧ lamUnder j < S z j ∧ S z j ≤ lamStar j}
        set Jset := {z : α | A.act j z lamStar ∧ ¬A.act j z lamUnder}
        have hJmeas : MeasurableSet Jset := (hAmeas j lamStar).inter (hAmeas j lamUnder).compl
        have hpt : ∀ z, Vmin j * indSet Qset z ≤
            lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j) -
            lossOf (A.act j z lamStar) (S z j) (lamStar j) (V z j) +
            Vmax j * indSet Jset z := by
          intro z; unfold indSet lossOf
          by_cases hR1 : A.act j z lamUnder
          · have hR2 : A.act j z lamStar := A.mono j z _ _ (fun u _ => hUnder_le_Star u) hR1
            by_cases h1 : lamUnder j < S z j
            · by_cases h2 : lamStar j < S z j
              · simp [Qset, Jset, hR1, hR2, h1, h2, not_le_of_gt h2]
              · simp [Qset, Jset, hR1, hR2, h1, h2, not_lt.mp h2, hVmin z j]
            · have hnot2 : ¬(lamStar j < S z j) := fun h2 => h1 (lt_trans hlt h2)
              simp [Qset, Jset, hR1, hR2, h1, hnot2]
          · by_cases hR2 : A.act j z lamStar
            · simp only [Qset, Jset, hR1, false_and, ↓reduceIte, mul_zero, zero_sub, hR2,
                not_false_eq_true, and_self, mul_one, Set.mem_ofPred_eq]
              split_ifs <;> linarith [hVmax z j, hVmax0 j]
            · simp [Qset, Jset, hR1, hR2]
        have hbm_L1 :
          IsBoundedMeasurable (fun z =>
          lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j)) := by
          refine ⟨?_, max 0 (Vmax j), fun z => by
            rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))];
              exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)⟩
          unfold lossOf
          let : DecidablePred (fun z => A.act j z lamUnder ∧ lamUnder j < S z j) :=
            fun z => Classical.propDecidable _
          exact measurable_ite_real
            ((hAmeas j lamUnder).inter (measurableSet_lt_real measurable_const (hS j)))
            (hV j) measurable_const
        have hbm_L2 :
          IsBoundedMeasurable (fun z => lossOf (A.act j z lamStar) (S z j) (lamStar j) (V z j)) :=
          by
          refine ⟨?_, max 0 (Vmax j), fun z => by
            rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))];
              exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)⟩
          unfold lossOf
          let : DecidablePred (fun z => A.act j z lamStar ∧ lamStar j < S z j) :=
            fun z => Classical.propDecidable _
          exact measurable_ite_real
            ((hAmeas j lamStar).inter (measurableSet_lt_real measurable_const (hS j)))
            (hV j) measurable_const
        have hE_ineq :=
          P₀.E_mono ((IsBoundedMeasurable.indSet (hQmeas j lamUnder _ _)).smul (Vmin j))
          ((hbm_L1.sub hbm_L2).add ((IsBoundedMeasurable.indSet hJmeas).smul (Vmax j))) hpt
        rw [P₀.E_smul _ (IsBoundedMeasurable.indSet (hQmeas j lamUnder _ _)),
          P₀.E_add (hbm_L1.sub hbm_L2) ((IsBoundedMeasurable.indSet hJmeas).smul (Vmax j)),
          P₀.E_sub hbm_L1 hbm_L2, P₀.E_smul _ (IsBoundedMeasurable.indSet hJmeas)] at hE_ineq
        have hJsub : Jset ⊆ ⋃ u ∈ G.anc j,
            {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u} := by
          intro z ⟨hR2, hR1⟩
          obtain ⟨u, hu, hRu, h1, h2⟩ := backward_walk_diff G Φ (S := fun _ : Unit => S z) (i := ())
            (fun w _ => hUnder_le_Star w) hR2 hR1
          exact Set.mem_biUnion hu ⟨hRu, h1, h2⟩
        have hJprob : P₀.prob Jset ≤ ∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u} :=
          le_trans (P₀.prob_mono hJmeas (Finset.measurableSet_biUnion (G.anc j) fun u _ =>
            hQmeas u lamUnder _ _) hJsub)
            (P₀.prob_biUnion_finset_le (G.anc j) fun u _ => hQmeas u lamUnder _ _)
        have hVQ : Vmin j * P₀.prob Qset ≤
            Vmax j * τ + Vmax j * ∑ u ∈ G.anc j,
              P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u} := by
          unfold ProbSpace.prob at hJprob ⊢
          unfold popRisk at hpop_under_le hpop_star_ge
          have hmul := mul_le_mul_of_nonneg_left hJprob (hVmax0 j)
          dsimp only [ε] at hpop_under_le
          linarith
        have hQ_div : P₀.prob Qset ≤
            R * τ + R * ∑ u ∈ G.anc j,
              P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u} := by
          have hdiv := (le_div_iff₀' (hVmin_pos j)).mpr hVQ
          have hstep : (Vmax j * τ + Vmax j * ∑ u ∈ G.anc j,
              P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u}) /
                Vmin j =
              (Vmax j / Vmin j) * τ + (Vmax j / Vmin j) * ∑ u ∈ G.anc j,
                P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u} := by
                  ring
          rw [hstep] at hdiv
          have hsum0 : 0 ≤ ∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u} :=
            Finset.sum_nonneg fun u _ => P₀.prob_nonneg (hQmeas u lamUnder _ _)
          have h1 := mul_le_mul_of_nonneg_right (hR j) hτ
          have h2 := mul_le_mul_of_nonneg_right (hR j) hsum0
          linarith
        set Wj : ℝ := (G.ancLayerWidth j : ℝ)
        set x : ℝ := 1 + R * Wj
        have hx0 : 0 ≤ x := by dsimp only [x, Wj]; positivity
        have hsum_anc_le : (∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u}) ≤
            τ * (x ^ G.depth j - 1) := by
          have hterm : ∀ u ∈ G.anc j,
              P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u} ≤
              R * τ * x ^ G.depth u := by
            intro u hu
            have hWu : (G.ancLayerWidth u : ℝ) ≤ Wj := by
              dsimp only [Wj]; exact_mod_cast G.anc_layer_width_mono hu
            have hpow_le : (1 + R * (G.ancLayerWidth u : ℝ)) ^ G.depth u ≤ x ^ G.depth u :=
              pow_le_pow_left₀ (by positivity) (by dsimp only [x]; nlinarith) _
            exact le_trans (ih u (G.anc_lt hu))
              (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hR0 hτ))
          calc (∑ u ∈ G.anc j,
            P₀.prob {z : α | A.act u z lamUnder ∧ lamUnder u < S z u ∧ S z u ≤ lamStar u})
              ≤ ∑ u ∈ G.anc j, R * τ * x ^ G.depth u := Finset.sum_le_sum hterm
            _ = ∑ r ∈ Finset.range (G.depth j),
                  ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r), R * τ * x ^ G.depth u :=
                (Finset.sum_fiberwise_of_maps_to (s := G.anc j) (t := Finset.range (G.depth j))
                  (g := G.depth) (f := fun u => R * τ * x ^ G.depth u)
                  (fun u hu => Finset.mem_range.mpr (by have := G.depth_lt_of_anc hu; omega))).symm
            _ ≤ ∑ r ∈ Finset.range (G.depth j), Wj * (R * τ * x ^ r) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hcongr : ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r),
                  R * τ * x ^ G.depth u =
                    (((G.anc j).filter (fun u => G.depth u = r)).card : ℝ) * (R * τ * x ^ r) := by
                  have heq : ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r),
                    R * τ * x ^ G.depth u =
                      ∑ _u ∈ (G.anc j).filter (fun u => G.depth u = r), R * τ * x ^ r :=
                    Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
                  rw [heq]; simp [nsmul_eq_mul]
                rw [hcongr]
                have hcard : (((G.anc j).filter (fun u => G.depth u = r)).card : ℝ) ≤ Wj := by
                  dsimp only [Wj]; exact_mod_cast G.anc_layer_card_le j (Finset.mem_range.mp hr)
                exact mul_le_mul_of_nonneg_right hcard
                  (mul_nonneg (mul_nonneg hR0 hτ) (pow_nonneg hx0 r))
            _ = τ * ((x - 1) * ∑ r ∈ Finset.range (G.depth j), x ^ r) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                dsimp only [x]; ring
            _ = τ * (x ^ G.depth j - 1) := by rw [geom_telescope]
        have h2 := mul_le_mul_of_nonneg_left hsum_anc_le hR0
        have hring : R * τ + R * (τ * (x ^ G.depth j - 1)) = R * τ * x ^ G.depth j := by ring
        linarith
  exact ⟨hStar_le_Bar, hUnder_le_Star, hQpos, hQneg⟩

/-- Helper (Regime 1): Standard objective difference bounded by `VmaxObj * ∑ j, P₀(Q_j)` via
minimal failing node. -/
lemma standardObj_diff_le_sum_Q {m : ℕ} {α : Type*} [MeasurableSpace α]
    (G : DAG m) (Φ : RecMonotoneGate G) (P₀ : ProbSpace α)
    (S : α → Fin m → ℝ) (Vobj : α → ℝ) {VmaxObj : ℝ}
    (hS : ∀ j, Measurable (fun z => S z j)) (hVobj : Measurable Vobj)
    (hVobj0 : ∀ z, 0 ≤ Vobj z) (hVobjMax : ∀ z, Vobj z ≤ VmaxObj) (hVmaxObj0 : 0 ≤ VmaxObj)
    (lam₁ lam₂ : Fin m → ℝ) (hle : ∀ j, lam₁ j ≤ lam₂ j) :
    let A := Φ.toSampleMonotone S
    P₀.E (fun z => iteZero (∀ j : Fin m, S z j ≤ lam₂ j) (Vobj z)) -
      P₀.E (fun z => iteZero (∀ j : Fin m, S z j ≤ lam₁ j) (Vobj z)) ≤
      VmaxObj * ∑ j : Fin m, P₀.prob {z | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} := by
  intro A
  have hAmeas : ∀ j lam, MeasurableSet {z : α | A.act j z lam} := fun j lam => by
    change MeasurableSet {z : α | evalRecBool G Φ j
      (fun u => @decide (S z u ≤ (fun _ : α => lam) z u) (Classical.propDecidable _)) = true}
    exact measurableSet_recReach G Φ hS (lam := fun _ => lam) (fun _ => measurable_const) j
  have hbm : ∀ lam : Fin m →
    ℝ, IsBoundedMeasurable (fun z => iteZero (∀ j : Fin m, S z j ≤ lam j) (Vobj z)) := by
    intro lam
    have hset : MeasurableSet {z : α | ∀ j : Fin m, S z j ≤ lam j} := by
      have : {z : α | ∀ j : Fin m, S z j ≤ lam j} = ⋂ j : Fin m, {z : α | S z j ≤ lam j} := by
        ext; simp
      rw [this]; exact MeasurableSet.iInter fun j => measurableSet_le_real (hS j) measurable_const
    refine ⟨?_, max 0 VmaxObj, fun z => ?_⟩
    · unfold iteZero
      let : DecidablePred (fun z => ∀ j : Fin m, S z j ≤ lam j) :=
        fun z => Classical.propDecidable _
      exact measurable_ite_real hset hVobj measurable_const
    · dsimp only; unfold iteZero; by_cases h : ∀ j, S z j ≤ lam j
      · rw [ite_eq_left h, abs_of_nonneg (hVobj0 z)]; exact le_trans (hVobjMax z) (le_max_right _ _)
      · rw [ite_eq_right h, abs_zero]; exact le_max_left _ _
  have hmeasQ : ∀ j : Fin m,
    MeasurableSet {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} :=
    fun j => (hAmeas j lam₁).inter ((measurableSet_lt_real measurable_const (hS j)).inter
      (measurableSet_le_real (hS j) measurable_const))
  have hpt : ∀ z, iteZero (∀ j : Fin m, S z j ≤ lam₂ j) (Vobj z) -
        iteZero (∀ j : Fin m, S z j ≤ lam₁ j) (Vobj z) ≤
      VmaxObj * ∑ j : Fin m, indSet {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} z :=
        by
    intro z
    by_cases h2 : ∀ j : Fin m, S z j ≤ lam₂ j
    · by_cases h1 : ∀ j : Fin m, S z j ≤ lam₁ j
      · unfold iteZero; rw [ite_eq_left h2, ite_eq_left h1, sub_self]
        exact mul_nonneg hVmaxObj0 (Finset.sum_nonneg fun j _ =>
          by unfold indSet; split_ifs <;> norm_num)
      · push Not at h1
        set failSet := Finset.univ.filter (fun j : Fin m => lam₁ j < S z j)
        have hfail : failSet.Nonempty := by
          obtain ⟨j, hj⟩ := h1; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        set jStar := failSet.min' hfail
        have hjStar_gt : lam₁ jStar < S z jStar :=
          (Finset.mem_filter.mp (Finset.min'_mem failSet hfail)).2
        have hjStar_anc_pass : ∀ u ∈ G.anc jStar, S z u ≤ lam₁ u := by
          intro u hu; by_contra hgt; push Not at hgt
          have := Finset.min'_le failSet u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt⟩)
          exact not_lt_of_ge this (G.anc_lt hu)
        have hjStar_act : A.act jStar z lam₁ := by
          change evalRecBool G Φ jStar (fun u =>
            @decide (S z u ≤ lam₁ u) (Classical.propDecidable _)) = true
          rw [← evalRecBool_all_true G Φ jStar]
          exact evalRecBool_local_anc G Φ jStar fun u hu => by simp [hjStar_anc_pass u hu]
        have hmem :
          z ∈ {z : α | A.act jStar z lam₁ ∧ lam₁ jStar < S z jStar ∧ S z jStar ≤ lam₂ jStar} :=
          ⟨hjStar_act, hjStar_gt, h2 jStar⟩
        have hsum_ge1 : (1 : ℝ) ≤ ∑ j : Fin m,
          indSet {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} z := by
          have h1' :
            indSet {z : α | A.act jStar z lam₁ ∧ lam₁ jStar < S z jStar ∧
            S z jStar ≤ lam₂ jStar} z = 1 := by
            unfold indSet; rw [ite_eq_left hmem]
          rw [← h1']
          exact Finset.single_le_sum
            (f := fun j => indSet {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} z)
            (fun j _ =>
              by unfold indSet; split_ifs <;> norm_num) (Finset.mem_univ jStar)
        have hlhs : iteZero (∀ j : Fin m, S z j ≤ lam₂ j) (Vobj z) -
            iteZero (∀ j : Fin m, S z j ≤ lam₁ j) (Vobj z) ≤ VmaxObj := by
          unfold iteZero
          have hnot1 : ¬∀ j : Fin m, S z j ≤ lam₁ j :=
            fun hall => not_le_of_gt hjStar_gt (hall jStar)
          rw [ite_eq_left h2, ite_eq_right hnot1, sub_zero]
          exact hVobjMax z
        calc iteZero (∀ j : Fin m, S z j ≤ lam₂ j) (Vobj z) -
          iteZero (∀ j : Fin m, S z j ≤ lam₁ j) (Vobj z)
            ≤ VmaxObj * 1 := by linarith
          _ ≤ VmaxObj * ∑ j : Fin m,
            indSet {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} z :=
              mul_le_mul_of_nonneg_left hsum_ge1 hVmaxObj0
    · have hnot1 : ¬∀ j : Fin m, S z j ≤ lam₁ j := fun h1 => h2 fun j => le_trans (h1 j) (hle j)
      unfold iteZero; rw [ite_eq_right h2, ite_eq_right hnot1, sub_self]
      exact mul_nonneg hVmaxObj0 (Finset.sum_nonneg fun j _ =>
        by unfold indSet; split_ifs <;> norm_num)
  have hbm_rhs : IsBoundedMeasurable (fun z => VmaxObj * ∑ j : Fin m,
      indSet {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} z) :=
    (IsBoundedMeasurable.finset_sum Finset.univ fun j _ =>
      IsBoundedMeasurable.indSet (hmeasQ j)).smul VmaxObj
  rw [← P₀.E_sub (hbm lam₂) (hbm lam₁)]
  calc P₀.E (fun z => iteZero (∀ j : Fin m, S z j ≤ lam₂ j) (Vobj z) -
        iteZero (∀ j : Fin m, S z j ≤ lam₁ j) (Vobj z))
      ≤ P₀.E (fun z =>
        VmaxObj * ∑ j : Fin m,
        indSet {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} z) :=
        P₀.E_mono ((hbm lam₂).sub (hbm lam₁)) hbm_rhs hpt
    _ = VmaxObj * ∑ j : Fin m,
      P₀.prob {z : α | A.act j z lam₁ ∧ lam₁ j < S z j ∧ S z j ≤ lam₂ j} := by
        rw [P₀.E_smul VmaxObj (IsBoundedMeasurable.finset_sum Finset.univ fun j _ =>
          IsBoundedMeasurable.indSet (hmeasQ j)),
          P₀.E_finset_sum Finset.univ fun j _ => IsBoundedMeasurable.indSet (hmeasQ j)]
        rfl

/-- **Theorem C2 (`near_optimality_regime1`)**: Smoothness-free parametric near-optimality for
    `MultiLevel-DAG-MultiRisk` on ALL Class II recursive monotone reachability DAGs under
    `Vmin > 0` and atomless score marginals (NO Lipschitz, NO reverse-Hölder, NO budget condition!).
    Proves BOTH:
    (1) High-probability two-sided excess-risk bound (for any `0 < δ < 1`), AND
    (2) Expectation one-sided excess-risk bound for ALL `n ≥ 1`,
    with explicit dependence on `m`, `R`, `W`, `D`, and `n`! -/
theorem near_optimality_regime1 {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m n : ℕ} (G : DAG m) (Φ : RecMonotoneGate G)
    (P : ProbSpace Ω) (P₀ : ProbSpace α) (Z : Ω → Fin n → α)
    (hm : 0 < m) (hn : 0 < n) (hIID : IsIID P P₀ Z)
    (S V : α → Fin m → ℝ) (Vobj : α → ℝ)
    (lamMin lamMax Vmin Vmax β : Fin m → ℝ) {R VmaxObj : ℝ}
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hVobj : Measurable Vobj)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ z j, S z j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ z j, Vmin j ≤ V z j)
    (hVmax : ∀ z j, V z j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hR : ∀ j, Vmax j / Vmin j ≤ R) (hR0 : 0 ≤ R)
    (hVobj0 : ∀ z, 0 ≤ Vobj z) (hVobjMax : ∀ z, Vobj z ≤ VmaxObj) (hVmaxObj0 : 0 ≤ VmaxObj)
    (hatom : ∀ j s, P₀.prob {z | S z j = s} = 0) :
    let A := Φ.toSampleMonotone S
    let lamStar := popOptLam G P₀ S V A lamMin lamMax β
    let Robj : (Fin m → ℝ) → ℝ :=
      fun lam => P₀.E (fun z => iteZero (∀ j : Fin m, S z j ≤ lam j) (Vobj z))
    let lamHat : Ω → Fin m → ℝ := fun ω u =>
      multiLevelAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
        (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1
    let M : ℝ := ((Finset.univ : Finset (MultiLevelIdx G)).card : ℝ)
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      P.prob {ω | VmaxObj * ((m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
          (Real.sqrt (2 * logReal ((M + (m : ℝ)) / δ) / (n : ℝ)) +
            ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1))) < |Robj (lamHat ω) - Robj lamStar|} ≤ δ) ∧
    (P.E (fun ω => Robj (lamHat ω)) - Robj lamStar ≤
      VmaxObj * ((m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
        (Real.sqrt (2 * logReal (M * (n : ℝ)) / (n : ℝ)) +
          ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) + 1 / (n : ℝ))) := by
  intro A lamStar Robj lamHat M
  have hV0 : ∀ z j, 0 ≤ V z j := fun z j => le_trans (le_of_lt (hVmin_pos j)) (hVmin z j)
  have hVmax0 : ∀ j, 0 ≤ Vmax j := fun j => by
    have hΩ : Nonempty Ω := by
      by_contra hemp
      have h10 : (fun _ : Ω => (1 : ℝ)) = (fun _ : Ω => (0 : ℝ)) := funext fun ω => absurd ⟨ω⟩ hemp
      have h1 := P.E_const 1; have h0 := P.E_const 0; rw [h10] at h1; linarith
    obtain ⟨ω₀⟩ := hΩ
    exact le_trans (hV0 (Z ω₀ ⟨0, hn⟩) j) (hVmax (Z ω₀ ⟨0, hn⟩) j)
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hAmeas : ∀ j lam, MeasurableSet {z : α | A.act j z lam} := fun j lam => by
    change MeasurableSet {z : α | evalRecBool G Φ j
      (fun u => @decide (S z u ≤ (fun _ : α => lam) z u) (Classical.propDecidable _)) = true}
    exact measurableSet_recReach G Φ hS (lam := fun _ => lam) (fun _ => measurable_const) j
  have hlamHat_meas : ∀ u : Fin m, Measurable (fun ω => lamHat ω u) := by
    intro u
    refine signedEvenAlg_measurable G Finset.univ ((n : ℝ) + 1) S V A.toSampleBimonotone Z hdom
      (fun r j => (hS j).comp (hIID.meas r)) (fun r j => (hV j).comp (hIID.meas r))
      (fun k r lamP _ hlam => ?_) u 1
    let lamP' : Ω → Fin m → ℝ := fun ω w => if w ∈ G.anc k then lamP ω w else 0
    have hlam' : ∀ w, Measurable (fun ω => lamP' ω w) := fun w => by
      by_cases hw : w ∈ G.anc k
      · simpa [lamP', hw] using (hlam w hw).1
      · simp [lamP', hw, measurable_const]
    have hset : {ω | A.toSampleBimonotone.act k (Z ω r) (lamP ω) (lamP ω)} =
        {ω | evalRecBool G Φ k (fun w =>
          @decide (S (Z ω r) w ≤ lamP' ω w) (Classical.propDecidable _)) = true} := by
      ext ω
      change recReach G Φ (fun _ : Unit => S (Z ω r)) () (lamP ω) k ↔
        recReach G Φ (fun _ : Unit => S (Z ω r)) () (lamP' ω) k
      exact recReach_local_anc G Φ fun w hw => by simp [lamP', hw]
    change MeasurableSet {ω | A.toSampleBimonotone.act k (Z ω r) (lamP ω) (lamP ω)}
    rw [hset]
    exact measurableSet_recReach G Φ (fun w => (hS w).comp (hIID.meas r)) hlam' k
  have hRobj_meas : Measurable (fun ω => Robj (lamHat ω)) :=
    measurable_continuous_pi_comp hlamHat_meas
      (standardObj_continuous_of_atomless P₀ S Vobj hS hVobj hVobj0 hVobjMax hVmaxObj0 hatom)
  have hbm_obj : ∀ lam : Fin m →
    ℝ, IsBoundedMeasurable (fun z => iteZero (∀ j : Fin m, S z j ≤ lam j) (Vobj z)) := by
    intro lam
    have hset : MeasurableSet {z : α | ∀ j : Fin m, S z j ≤ lam j} := by
      have : {z : α | ∀ j : Fin m, S z j ≤ lam j} = ⋂ j : Fin m, {z : α | S z j ≤ lam j} := by
        ext; simp
      rw [this]; exact MeasurableSet.iInter fun j => measurableSet_le_real (hS j) measurable_const
    refine ⟨?_, max 0 VmaxObj, fun z => ?_⟩
    · unfold iteZero
      let : DecidablePred (fun z => ∀ j : Fin m, S z j ≤ lam j) :=
        fun z => Classical.propDecidable _
      exact measurable_ite_real hset hVobj measurable_const
    · dsimp only; unfold iteZero; by_cases h : ∀ j, S z j ≤ lam j
      · rw [ite_eq_left h, abs_of_nonneg (hVobj0 z)]; exact le_trans (hVobjMax z) (le_max_right _ _)
      · rw [ite_eq_right h, abs_zero]; exact le_max_left _ _
  have hRobj_mono : ∀ lam₁ lam₂ : Fin m → ℝ, (∀ j, lam₁ j ≤ lam₂ j) → Robj lam₁ ≤ Robj lam₂ := by
    intro lam₁ lam₂ hle; dsimp only [Robj]
    exact P₀.E_mono (hbm_obj lam₁) (hbm_obj lam₂) fun z => by
      unfold iteZero
      by_cases h1 : ∀ j, S z j ≤ lam₁ j
      · have h2 : ∀ j, S z j ≤ lam₂ j := fun j => le_trans (h1 j) (hle j)
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1]; split_ifs
        · exact hVobj0 z
        · exact le_rfl
  have hM_ge_m : (m : ℝ) ≤ M := by
    dsimp only [M]
    have hcard : m ≤ (Finset.univ : Finset (MultiLevelIdx G)).card := by
      rw [Finset.card_univ, Fintype.card_sigma]
      calc m = ∑ _j : Fin m, 1 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ j : Fin m, Fintype.card (Fin (G.height j + 1)) :=
            Finset.sum_le_sum fun j _ => by simp
    exact_mod_cast hcard
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow_mono : ∀ j : Fin m, (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j ≤
      (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth := by
    intro j
    have hWj : (G.ancLayerWidth j : ℝ) ≤ (G.globalWidth : ℝ) := by
      exact_mod_cast G.ancLayerWidth_le_globalWidth j
    calc (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j
        ≤ (1 + R * (G.globalWidth : ℝ)) ^ G.depth j := pow_le_pow_left₀ (by positivity) (by
          nlinarith) _
      _ ≤ (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth :=
          pow_le_pow_right₀ (by
            nlinarith [Nat.cast_nonneg (α := ℝ) G.globalWidth]) (G.depth_le_graphDepth j)
  constructor
  · -- Part 1: High-probability two-sided bound with M' = M + m
    intro δ hδ0 hδ1
    set M' := M + (m : ℝ)
    have hMpos : 0 < M := by linarith
    have hM'pos : 0 < M' := by dsimp only [M']; linarith
    have hδM : δ ≤ M' := by dsimp only [M']; linarith
    set τ := Real.sqrt (2 * logReal (M' / δ) / (n : ℝ))
    have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
    set ε : Fin m → ℝ := fun j => Vmax j * τ
    set lamBar := upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε ((n : ℝ) + 1)
    set lamUnder := lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε
    obtain ⟨hStar_le_Bar, hUnder_le_Star, hQpos, hQneg⟩ :=
      regime1_mass_bounds G Φ P₀ S V lamMin lamMax Vmin Vmax β hNpos hτ0 hS hV hdom hSmax
        hVmin_pos hVmin hVmax hVmax0 hβ hR hR0 hatom
    set BadUp : Set Ω := ⋃ p : MultiLevelIdx G,
      {ω | Vmax p.1 * τ < (∑ r : Fin n,
        (lossOf (A.act p.1 (Z ω r) (fun u =>
          lamBar u (p.2.val + 1))) (S (Z ω r) p.1) (lamBar p.1 p.2.val) (V (Z ω r) p.1) -
          P₀.E (fun z =>
            lossOf (A.act p.1 z (fun u =>
            lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1)))) / (n : ℝ)}
    set BadLo : Set Ω := ⋃ j : Fin m,
      {ω | 0 < Vmax j ∧ Vmax j * τ ≤ (∑ r : Fin n,
        (P₀.E (fun z => lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j)) -
          lossOf (A.act j (Z ω r) lamUnder) (S (Z ω r) j) (lamUnder j) (V (Z ω r) j))) / (n : ℝ)}
    have hBadUp_le : P.prob BadUp ≤ (M / M') * δ := by
      have hδ1_pos : 0 < (M / M') * δ := mul_pos (div_pos hMpos hM'pos) hδ0
      have hratio : M / ((M / M') * δ) = M' / δ := by
        field_simp [ne_of_gt hMpos, ne_of_gt hM'pos, ne_of_gt hδ0]
      have hle_M : ((M / M') * δ) ≤ M := by
        have h1 : (M / M') * δ ≤ (M / M') * M' :=
          mul_le_mul_of_nonneg_left hδM (div_nonneg (le_of_lt hMpos) (le_of_lt hM'pos))
        rwa [div_mul_cancel₀ _ (ne_of_gt hM'pos)] at h1
      have h := scalar_hoeffding_union_upper (s := (Finset.univ : Finset (MultiLevelIdx G)))
        (X := fun p z =>
          lossOf (A.act p.1 z (fun u =>
          lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1))
        (V := fun p => Vmax p.1) (δ := (M / M') * δ) (M' := M)
        hn hIID hδ1_pos hle_M le_rfl
        (fun p _ => ⟨by
          unfold lossOf
          let : DecidablePred (fun z =>
            A.act p.1 z (fun u => lamBar u (p.2.val + 1)) ∧ lamBar p.1 p.2.val < S z p.1) :=
            fun _ => Classical.propDecidable _
          exact measurable_ite_real
            ((hAmeas p.1 _).inter (measurableSet_lt_real measurable_const (hS p.1))) (hV p.1)
            measurable_const,
          max 0 (Vmax p.1), fun z => by
            rw [abs_of_nonneg (lossOf_nonneg (hV0 z p.1))]
            exact le_trans (lossOf_le (hV0 z p.1) (hVmax z p.1)) (le_max_right _ _)⟩)
        (fun p _ z => lossOf_nonneg (hV0 z p.1))
        (fun p _ z => lossOf_le (hV0 z p.1) (hVmax z p.1))
        (fun p _ => hVmax0 p.1)
      rw [hratio] at h
      simpa [BadUp, τ] using h
    have hBadLo_le : P.prob BadLo ≤ ((m : ℝ) / M') * δ := by
      have hδ2_pos : 0 < ((m : ℝ) / M') * δ := mul_pos (div_pos (by linarith) hM'pos) hδ0
      have hratio : (m : ℝ) / (((m : ℝ) / M') * δ) = M' / δ := by
        field_simp [show (m : ℝ) ≠ 0 by linarith, ne_of_gt hM'pos, ne_of_gt hδ0]
      have hle_m : ((m : ℝ) / M') * δ ≤ (m : ℝ) := by
        have h1 : ((m : ℝ) / M') * δ ≤ ((m : ℝ) / M') * M' :=
          mul_le_mul_of_nonneg_left hδM (div_nonneg (by linarith) (le_of_lt hM'pos))
        rwa [div_mul_cancel₀ _ (ne_of_gt hM'pos)] at h1
      have h := scalar_hoeffding_union_lower_pos (s := (Finset.univ : Finset (Fin m)))
        (X := fun j z => lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j))
        (V := Vmax) (δ := ((m : ℝ) / M') * δ) (M' := (m : ℝ))
        hn hIID hδ2_pos hle_m (by simp)
        (fun j _ => ⟨by
          unfold lossOf
          let : DecidablePred (fun z => A.act j z lamUnder ∧ lamUnder j < S z j) :=
            fun _ => Classical.propDecidable _
          exact measurable_ite_real
            ((hAmeas j _).inter (measurableSet_lt_real measurable_const (hS j))) (hV j)
            measurable_const,
          max 0 (Vmax j), fun z => by
            rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))]
            exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)⟩)
        (fun j _ z => lossOf_nonneg (hV0 z j))
        (fun j _ z => lossOf_le (hV0 z j) (hVmax z j))
        (fun j _ => hVmax0 j)
      rw [hratio] at h
      simpa [BadLo, τ] using h
    set B0 := VmaxObj * ((m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
        (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)))
    have hUpDiff : Robj (fun j => lamBar j 0) - Robj lamStar ≤ B0 := by
      have h1 := standardObj_diff_le_sum_Q G Φ P₀ S Vobj hS hVobj hVobj0 hVobjMax hVmaxObj0
        lamStar (fun j => lamBar j 0) (fun j => hStar_le_Bar j 0)
      have hsum :
        (∑ j : Fin m, P₀.prob {z | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j 0}) ≤
          (m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
            (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) := by
        calc (∑ j : Fin m, P₀.prob {z | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j 0})
            ≤ ∑ _j : Fin m, R * (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) *
                (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hdj : (G.depth j : ℝ) ≤ (G.graphDepth : ℝ) := by
                exact_mod_cast G.depth_le_graphDepth j
              have hfac : τ + (((0 : ℕ) : ℝ) + 1 + (G.depth j : ℝ)) / ((n : ℝ) + 1) ≤
                  τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1) := by
                have := div_le_div_of_nonneg_right (show (((0 : ℕ) : ℝ) + 1 + (G.depth j : ℝ)) ≤
                  (G.graphDepth : ℝ) + 1 by simp; linarith) (le_of_lt hNpos)
                linarith
              exact le_trans (hQpos j 0)
                (mul_le_mul (mul_le_mul_of_nonneg_left hfac hR0) (hpow_mono j) (pow_nonneg (by
                positivity) _) (by positivity))
          _ = (m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
                (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsum hVmaxObj0)
    have hLoDiff : Robj lamStar - Robj lamUnder ≤ B0 := by
      have h1 := standardObj_diff_le_sum_Q G Φ P₀ S Vobj hS hVobj hVobj0 hVobjMax hVmaxObj0
        lamUnder lamStar hUnder_le_Star
      have hsum :
        (∑ j : Fin m, P₀.prob {z | A.act j z lamUnder ∧ lamUnder j < S z j ∧ S z j ≤ lamStar j}) ≤
          (m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
            (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) := by
        calc (∑ j : Fin m,
          P₀.prob {z | A.act j z lamUnder ∧ lamUnder j < S z j ∧ S z j ≤ lamStar j})
            ≤ ∑ _j : Fin m, R * (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) *
                (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hfac : τ ≤ τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1) :=
                le_add_of_nonneg_right (by positivity)
              exact le_trans (hQneg j)
                (mul_le_mul (mul_le_mul_of_nonneg_left hfac hR0) (hpow_mono j) (pow_nonneg (by
                positivity) _) (mul_nonneg hR0 (add_nonneg hτ0 (by positivity))))
          _ = (m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
                (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsum hVmaxObj0)
    set TargetBad := {ω : Ω | B0 < |Robj (lamHat ω) - Robj lamStar|}
    have hTarget_sub : TargetBad ⊆ BadUp ∪ BadLo := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨hnotUp, hnotLo⟩
      have hUp : ∀ j : Fin m, lamHat ω j ≤ lamBar j 0 := fun j => by
        have hdom_u := witness_domination_upper G P₀ S V A hn hdom hV0 lamBar
          (fun u k' _ => by
            dsimp only [lamBar]; rw [upperWitnessReg1_eq]
            exact popThreshold_mem_Icc P₀ S V A hdom _ u _)
          (fun u k' _ hlt => by
            have hlt' : popThreshold P₀ S V A lamMin lamMax (fun w => lamBar w (k' + 1)) u
                (β u - ((k' : ℝ) + 1) * (Vmax u / ((n : ℝ) + 1)) - ε u) < lamMax u := by
              dsimp only [lamBar] at hlt; rwa [upperWitnessReg1_eq] at hlt
            have := popRisk_popThreshold_le_of_lt_lamMax P₀ S V A hS hV hAmeas hV0 hVmax _ u _ hlt'
            dsimp only [lamBar]; rwa [upperWitnessReg1_eq])
          (Z ω) (fun p => by
            dsimp only
            have hnp : ¬(Vmax p.1 * τ < _) := fun hlt => hnotUp (Set.mem_iUnion.mpr ⟨p, hlt⟩)
            rw [popRisk_update_eq]; exact not_lt.mp hnp)
          ⟨j, ⟨0, Nat.succ_pos _⟩⟩
        simpa [lamHat] using hdom_u
      have hLo : ∀ j : Fin m, lamUnder j ≤ lamHat ω j := fun j =>
        witness_domination_lower G P₀ S V A hn hdom hS hV hAmeas hV0 hVmax hβ (fun u =>
          mul_nonneg (hVmax0 u) hτ0)
          hatom lamUnder (fun u => lowerWitnessReg1_eq G P₀ S V A lamMin lamMax β ε u) (Z ω)
          (fun u hVu => by
            have hnu : ¬(0 < Vmax u ∧ Vmax u * τ ≤ _) := fun h => hnotLo (Set.mem_iUnion.mpr ⟨u, h⟩)
            exact not_le.mp fun hle => hnu ⟨hVu, hle⟩) j 1 le_rfl
      have hR_le := hRobj_mono _ _ hUp
      have hR_ge := hRobj_mono _ _ hLo
      have habs : |Robj (lamHat ω) - Robj lamStar| ≤ B0 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact not_lt_of_ge habs hω
    have hTarget_meas : MeasurableSet TargetBad :=
      measurableSet_lt_real measurable_const
        (measurable_continuous_comp (measurable_sub_real hRobj_meas measurable_const)
          continuous_abs)
    have hBadUp_meas : MeasurableSet BadUp :=
      MeasurableSet.iUnion fun p => by
        have hsum : Measurable (fun ω => (∑ r : Fin n,
            (lossOf (A.act p.1 (Z ω r) (fun u =>
              lamBar u (p.2.val + 1))) (S (Z ω r) p.1) (lamBar p.1 p.2.val) (V (Z ω r) p.1) -
              P₀.E (fun z =>
                lossOf (A.act p.1 z (fun u =>
                lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1)))) / (n : ℝ)) :=
                  by
          have h1 : Measurable (fun ω => ∑ r : Fin n,
              (lossOf (A.act p.1 (Z ω r) (fun u =>
                lamBar u (p.2.val + 1))) (S (Z ω r) p.1) (lamBar p.1 p.2.val) (V (Z ω r) p.1) -
                P₀.E (fun z =>
                  lossOf (A.act p.1 z (fun u =>
                  lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1)))) :=
            measurable_finset_sum_real Finset.univ fun r _ => by
              refine measurable_sub_real ?_ measurable_const
              unfold lossOf
              have hm :
                MeasurableSet {z : α | A.act p.1 z (fun u => lamBar u (p.2.val + 1)) ∧
                lamBar p.1 p.2.val < S z p.1} :=
                (hAmeas p.1 _).inter (measurableSet_lt_real measurable_const (hS p.1))
              let : DecidablePred (fun z =>
                A.act p.1 z (fun u => lamBar u (p.2.val + 1)) ∧ lamBar p.1 p.2.val < S z p.1) :=
                fun _ => Classical.propDecidable _
              exact (measurable_ite_real hm (hV p.1) measurable_const).comp (hIID.meas r)
          simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real ((n : ℝ)⁻¹) h1
        exact measurableSet_lt_real measurable_const hsum
    have hBadLo_meas : MeasurableSet BadLo :=
      MeasurableSet.iUnion fun j => by
        by_cases hVj : 0 < Vmax j
        · have heq : {ω | 0 < Vmax j ∧ Vmax j * τ ≤ (∑ r : Fin n,
              (P₀.E (fun z => lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j)) -
                lossOf (A.act j (Z ω r) lamUnder) (S (Z ω r) j) (lamUnder j) (V (Z ω r) j))) /
                  (n : ℝ)} =
              {ω | Vmax j * τ ≤ (∑ r : Fin n,
                (P₀.E (fun z => lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j)) -
                  lossOf (A.act j (Z ω r) lamUnder) (S (Z ω r) j) (lamUnder j) (V (Z ω r) j))) /
                    (n : ℝ)} := by
            ext ω; simp [hVj]
          rw [heq]
          have hsum : Measurable (fun ω => (∑ r : Fin n,
              (P₀.E (fun z => lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j)) -
                lossOf (A.act j (Z ω r) lamUnder) (S (Z ω r) j) (lamUnder j) (V (Z ω r) j))) /
                  (n : ℝ)) := by
            have h1 : Measurable (fun ω => ∑ r : Fin n,
                (P₀.E (fun z => lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j)) -
                  lossOf (A.act j (Z ω r) lamUnder) (S (Z ω r) j) (lamUnder j) (V (Z ω r) j))) :=
              measurable_finset_sum_real Finset.univ fun r _ => by
                refine measurable_sub_real measurable_const ?_
                unfold lossOf
                have hm : MeasurableSet {z : α | A.act j z lamUnder ∧ lamUnder j < S z j} :=
                  (hAmeas j _).inter (measurableSet_lt_real measurable_const (hS j))
                let : DecidablePred (fun z => A.act j z lamUnder ∧ lamUnder j < S z j) :=
                  fun _ => Classical.propDecidable _
                exact (measurable_ite_real hm (hV j) measurable_const).comp (hIID.meas r)
            simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real ((n : ℝ)⁻¹) h1
          exact measurableSet_le_real measurable_const hsum
        · have heq : {ω | 0 < Vmax j ∧ Vmax j * τ ≤ (∑ r : Fin n,
              (P₀.E (fun z => lossOf (A.act j z lamUnder) (S z j) (lamUnder j) (V z j)) -
                lossOf (A.act j (Z ω r) lamUnder) (S (Z ω r) j) (lamUnder j) (V (Z ω r) j))) /
                  (n : ℝ)} = ∅ := by
            ext ω; simp [hVj]
          rw [heq]; exact MeasurableSet.empty
    calc P.prob TargetBad
        ≤ P.prob (BadUp ∪ BadLo) :=
          P.prob_mono hTarget_meas (hBadUp_meas.union hBadLo_meas) hTarget_sub
      _ ≤ P.prob BadUp + P.prob BadLo := P.prob_union_le hBadUp_meas hBadLo_meas
      _ ≤ (M / M') * δ + ((m : ℝ) / M') * δ := add_le_add hBadUp_le hBadLo_le
      _ = δ := by dsimp only [M']; field_simp [show M + (m : ℝ) ≠ 0 by linarith]
  · -- Part 2: Expectation one-sided bound for ALL n ≥ 1 (with δ = 1 / n)
    have hRobj_bound : ∀ lam : Fin m → ℝ, 0 ≤ Robj lam ∧ Robj lam ≤ VmaxObj := fun lam =>
      ⟨P₀.E_nonneg (hbm_obj lam) fun z => by
          unfold iteZero
          split_ifs
          · exact hVobj0 z
          · exact le_rfl,
       by rw [← P₀.E_const VmaxObj]
          exact P₀.E_mono (hbm_obj lam) (IsBoundedMeasurable.const VmaxObj) fun z => by
            unfold iteZero
            split_ifs
            · exact hVobjMax z
            · exact hVmaxObj0⟩
    have hbm_hat : IsBoundedMeasurable (fun ω => Robj (lamHat ω)) :=
      ⟨hRobj_meas, max 0 VmaxObj, fun ω => by
        rw [abs_of_nonneg (hRobj_bound (lamHat ω)).1]
        exact le_trans (hRobj_bound (lamHat ω)).2 (le_max_right _ _)⟩
    set δ : ℝ := 1 / (n : ℝ)
    have hδ0 : 0 < δ := by dsimp only [δ]; positivity
    have hδM : δ ≤ M := by
      have h1 : δ ≤ 1 := by dsimp only [δ]; exact div_le_one_of_le₀ (by exact_mod_cast hn) (by
        positivity)
      linarith
    have hMn : M / δ = M * (n : ℝ) := by dsimp only [δ]; field_simp [ne_of_gt hnR]
    set τ := Real.sqrt (2 * logReal (M * (n : ℝ)) / (n : ℝ))
    have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
    set ε : Fin m → ℝ := fun j => Vmax j * τ
    set lamBar := upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε ((n : ℝ) + 1)
    obtain ⟨hStar_le_Bar, _, hQpos, _⟩ :=
      regime1_mass_bounds G Φ P₀ S V lamMin lamMax Vmin Vmax β hNpos hτ0 hS hV hdom hSmax
        hVmin_pos hVmin hVmax hVmax0 hβ hR hR0 hatom
    set B0 := VmaxObj * ((m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
        (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)))
    have hle_B0 : Robj (fun j => lamBar j 0) - Robj lamStar ≤ B0 := by
      have h1 := standardObj_diff_le_sum_Q G Φ P₀ S Vobj hS hVobj hVobj0 hVobjMax hVmaxObj0
        lamStar (fun j => lamBar j 0) (fun j => hStar_le_Bar j 0)
      have hsum :
        (∑ j : Fin m, P₀.prob {z | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j 0}) ≤
          (m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
            (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) := by
        calc (∑ j : Fin m, P₀.prob {z | A.act j z lamStar ∧ lamStar j < S z j ∧ S z j ≤ lamBar j 0})
            ≤ ∑ _j : Fin m, R * (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) *
                (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hdj : (G.depth j : ℝ) ≤ (G.graphDepth : ℝ) := by
                exact_mod_cast G.depth_le_graphDepth j
              have hfac : τ + (((0 : ℕ) : ℝ) + 1 + (G.depth j : ℝ)) / ((n : ℝ) + 1) ≤
                  τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1) := by
                have := div_le_div_of_nonneg_right (show (((0 : ℕ) : ℝ) + 1 + (G.depth j : ℝ)) ≤
                  (G.graphDepth : ℝ) + 1 by simp; linarith) (le_of_lt hNpos)
                linarith
              exact le_trans (hQpos j 0)
                (mul_le_mul (mul_le_mul_of_nonneg_left hfac hR0) (hpow_mono j) (pow_nonneg (by
                positivity) _) (by positivity))
          _ = (m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
                (τ + ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsum hVmaxObj0)
    set BadUp : Set Ω := ⋃ p : MultiLevelIdx G,
      {ω | Vmax p.1 * τ < (∑ r : Fin n,
        (lossOf (A.act p.1 (Z ω r) (fun u =>
          lamBar u (p.2.val + 1))) (S (Z ω r) p.1) (lamBar p.1 p.2.val) (V (Z ω r) p.1) -
          P₀.E (fun z =>
            lossOf (A.act p.1 z (fun u =>
            lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1)))) / (n : ℝ)}
    have hBadUp_meas : MeasurableSet BadUp :=
      MeasurableSet.iUnion fun p => by
        have hsum : Measurable (fun ω => (∑ r : Fin n,
            (lossOf (A.act p.1 (Z ω r) (fun u =>
              lamBar u (p.2.val + 1))) (S (Z ω r) p.1) (lamBar p.1 p.2.val) (V (Z ω r) p.1) -
              P₀.E (fun z =>
                lossOf (A.act p.1 z (fun u =>
                lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1)))) / (n : ℝ)) :=
                  by
          have h1 : Measurable (fun ω => ∑ r : Fin n,
              (lossOf (A.act p.1 (Z ω r) (fun u =>
                lamBar u (p.2.val + 1))) (S (Z ω r) p.1) (lamBar p.1 p.2.val) (V (Z ω r) p.1) -
                P₀.E (fun z =>
                  lossOf (A.act p.1 z (fun u =>
                  lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1)))) :=
            measurable_finset_sum_real Finset.univ fun r _ => by
              refine measurable_sub_real ?_ measurable_const
              unfold lossOf
              have hm :
                MeasurableSet {z : α | A.act p.1 z (fun u => lamBar u (p.2.val + 1)) ∧
                lamBar p.1 p.2.val < S z p.1} :=
                (hAmeas p.1 _).inter (measurableSet_lt_real measurable_const (hS p.1))
              let : DecidablePred (fun z =>
                A.act p.1 z (fun u => lamBar u (p.2.val + 1)) ∧ lamBar p.1 p.2.val < S z p.1) :=
                fun _ => Classical.propDecidable _
              exact (measurable_ite_real hm (hV p.1) measurable_const).comp (hIID.meas r)
          simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real ((n : ℝ)⁻¹) h1
        exact measurableSet_lt_real measurable_const hsum
    have hBadUp_le : P.prob BadUp ≤ 1 / (n : ℝ) := by
      have h := scalar_hoeffding_union_upper (s := (Finset.univ : Finset (MultiLevelIdx G)))
        (X := fun p z =>
          lossOf (A.act p.1 z (fun u =>
          lamBar u (p.2.val + 1))) (S z p.1) (lamBar p.1 p.2.val) (V z p.1))
        (V := fun p => Vmax p.1) (δ := δ) (M' := M) hn hIID hδ0 hδM le_rfl
        (fun p _ => ⟨by
          unfold lossOf
          let : DecidablePred (fun z =>
            A.act p.1 z (fun u => lamBar u (p.2.val + 1)) ∧ lamBar p.1 p.2.val < S z p.1) :=
            fun _ => Classical.propDecidable _
          exact measurable_ite_real
            ((hAmeas p.1 _).inter (measurableSet_lt_real measurable_const (hS p.1))) (hV p.1)
            measurable_const,
          max 0 (Vmax p.1), fun z => by
            rw [abs_of_nonneg (lossOf_nonneg (hV0 z p.1))]
            exact le_trans (lossOf_le (hV0 z p.1) (hVmax z p.1)) (le_max_right _ _)⟩)
        (fun p _ z => lossOf_nonneg (hV0 z p.1))
        (fun p _ z => lossOf_le (hV0 z p.1) (hVmax z p.1))
        (fun p _ => hVmax0 p.1)
      rw [hMn] at h
      simpa [BadUp, τ, δ] using h
    have hpt_exp : ∀ ω, Robj (lamHat ω) - Robj lamStar ≤ B0 + VmaxObj * indSet BadUp ω := by
      intro ω
      by_cases hbad : ω ∈ BadUp
      · unfold indSet; rw [ite_eq_left hbad, mul_one]
        have hB0_nonneg : 0 ≤ B0 := by dsimp only [B0]; positivity
        linarith [(hRobj_bound (lamHat ω)).2, (hRobj_bound lamStar).1]
      · unfold indSet; rw [ite_eq_right hbad, mul_zero, add_zero]
        have hUp : ∀ j : Fin m, lamHat ω j ≤ lamBar j 0 := fun j => by
          have hdom_u := witness_domination_upper G P₀ S V A hn hdom hV0 lamBar
            (fun u k' _ => by
              dsimp only [lamBar]; rw [upperWitnessReg1_eq]
              exact popThreshold_mem_Icc P₀ S V A hdom _ u _)
            (fun u k' _ hlt => by
              have hlt' : popThreshold P₀ S V A lamMin lamMax (fun w => lamBar w (k' + 1)) u
                  (β u - ((k' : ℝ) + 1) * (Vmax u / ((n : ℝ) + 1)) - ε u) < lamMax u := by
                dsimp only [lamBar] at hlt; rwa [upperWitnessReg1_eq] at hlt
              have := popRisk_popThreshold_le_of_lt_lamMax P₀ S V A hS hV hAmeas hV0 hVmax _ u _
                hlt'
              dsimp only [lamBar]; rwa [upperWitnessReg1_eq])
            (Z ω) (fun p => by
              dsimp only
              have hnp : ¬(Vmax p.1 * τ < _) := fun hlt => hbad (Set.mem_iUnion.mpr ⟨p, hlt⟩)
              rw [popRisk_update_eq]; exact not_lt.mp hnp)
            ⟨j, ⟨0, Nat.succ_pos _⟩⟩
          simpa [lamHat] using hdom_u
        linarith [hRobj_mono _ _ hUp]
    have hE_le := P.E_mono (hbm_hat.sub (IsBoundedMeasurable.const (Robj lamStar)))
      ((IsBoundedMeasurable.const B0).add ((IsBoundedMeasurable.indSet hBadUp_meas).smul VmaxObj))
        hpt_exp
    rw [P.E_sub hbm_hat (IsBoundedMeasurable.const _), P.E_const,
      P.E_add (IsBoundedMeasurable.const B0)
        ((IsBoundedMeasurable.indSet hBadUp_meas).smul VmaxObj),
      P.E_const, P.E_smul VmaxObj (IsBoundedMeasurable.indSet hBadUp_meas)] at hE_le
    have hmul := mul_le_mul_of_nonneg_left hBadUp_le hVmaxObj0
    unfold ProbSpace.prob at hmul
    dsimp only [B0] at hE_le
    linarith

/-!
### Section 7.4: Theorem C3 — Regime 2: Depth-Dependent Near-Optimality (`Vmin = 0`, `K`-Lipschitz
+ Reverse `ν`-Hölder)
-/

/-- Recursive deterministic perturbation `η_j^{(k')}` for Regime 2 (`k' ∈ ℕ`, representing level
`k' + 1`). -/
noncomputable def etaReg2 {m : ℕ} (G : DAG m) (Vmax c K ε : Fin m → ℝ) (N ν : ℝ)
    (j : Fin m) (k' : ℕ) : ℝ :=
  let sumAnc : ℝ := ∑ u ∈ (G.anc j).attach, K u.val * etaReg2 G Vmax c K ε N ν u.val (k' + 1)
  rpowReal ((((k' : ℝ) + 1) * (Vmax j / N) + ε j + Vmax j * sumAnc) / c j) (1 / ν)
termination_by j.val
decreasing_by exact G.anc_lt u.property

lemma etaReg2_eq {m : ℕ} (G : DAG m) (Vmax c K ε : Fin m → ℝ) (N ν : ℝ) (j : Fin m) (k' : ℕ) :
    etaReg2 G Vmax c K ε N ν j k' =
      rpowReal ((((k' : ℝ) + 1) * (Vmax j / N) + ε j +
        Vmax j * ∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) / c j) (1 / ν) := by
  conv_lhs => rw [etaReg2]
  dsimp only
  rw [Finset.sum_attach (G.anc j) (fun u => K u * etaReg2 G Vmax c K ε N ν u (k' + 1))]

/-- Recursive depth-dependent constant `C_d` satisfying `C_0 = M_*^{1/ν}`, `C_{d+1} = (M_* *
C_d)^{1/ν}`
    (equals `M_*^{∑_{s=1}^{d+1} ν^{-s}}`). -/
noncomputable def reg2Const (Mstar ν : ℝ) : ℕ → ℝ
  | 0 => rpowReal Mstar (1 / ν)
  | d + 1 => rpowReal (Mstar * reg2Const Mstar ν d) (1 / ν)

lemma reg2Const_ge_one {Mstar ν : ℝ} (hM : 1 ≤ Mstar) (hν : 1 ≤ ν) (d : ℕ) :
    1 ≤ reg2Const Mstar ν d := by
  have hν0 : 0 < 1 / ν := one_div_pos.mpr (by linarith)
  induction d with
  | zero =>
    unfold reg2Const
    calc (1 : ℝ) = rpowReal 1 (1 / ν) := (rpowReal_one (1 / ν)).symm
      _ ≤ rpowReal Mstar (1 / ν) := rpowReal_le_rpowReal zero_le_one hM hν0
  | succ d ih =>
    unfold reg2Const
    have hmul : 1 ≤ Mstar * reg2Const Mstar ν d := by nlinarith
    calc (1 : ℝ) = rpowReal 1 (1 / ν) := (rpowReal_one (1 / ν)).symm
      _ ≤ rpowReal (Mstar * reg2Const Mstar ν d) (1 / ν) :=
        rpowReal_le_rpowReal zero_le_one hmul hν0

lemma reg2Const_mono {Mstar ν : ℝ} (hM : 1 ≤ Mstar) (hν : 1 ≤ ν) :
    Monotone (reg2Const Mstar ν) := by
  have hν0 : 0 < 1 / ν := one_div_pos.mpr (by linarith)
  refine monotone_nat_of_le_succ fun d => ?_
  induction d with
  | zero =>
    unfold reg2Const
    exact rpowReal_le_rpowReal (by linarith) (by nlinarith [reg2Const_ge_one hM hν 0]) hν0
  | succ d ih =>
    change rpowReal (Mstar * reg2Const Mstar ν d) (1 / ν) ≤
      rpowReal (Mstar * reg2Const Mstar ν (d + 1)) (1 / ν)
    have hnonneg : 0 ≤ Mstar * reg2Const Mstar ν d := mul_nonneg (by linarith) (by
      linarith [reg2Const_ge_one hM hν d])
    exact rpowReal_le_rpowReal hnonneg (mul_le_mul_of_nonneg_left ih (by linarith)) hν0


end PopulationAndNearOptimality
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
