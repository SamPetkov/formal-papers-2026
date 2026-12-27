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

public import Papers.multirisk_dag.Part05

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 6)

Part 6 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section ExchangeabilityWrapper

/-- **Theorem Exch-B2 (`multiLevel_expected_risk_ge`)**: Exchangeability lift of `MultiLevel`
    tie-free `O(1/n)` tightness lower bound on ALL Class II recursive monotone DAGs! -/
theorem multiLevel_expected_risk_ge {Ω α : Type*} [MeasurableSpace Ω] {m n : ℕ} (G : DAG m)
    (Φ : RecMonotoneGate G) (P : ProbSpace Ω) (Z : Ω → Fin (n + 1) → α)
    (hExch : IsExchangeable P Z) (S V : α → Fin m → ℝ) (lamMin lamMax Vmin Vmax β : Fin m →
      ℝ) {R : ℝ}
    (hSmeas : ∀ i j, Measurable (fun ω => S (Z ω i) j))
    (hVmeas : ∀ i j, Measurable (fun ω => V (Z ω i) j))
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmin : ∀ ω i j, lamMin j < S (Z ω i) j) (hSmax : ∀ ω i j, S (Z ω i) j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ ω i j, Vmin j ≤ V (Z ω i) j)
    (hVmax : ∀ ω i j, V (Z ω i) j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hinj : ∀ ω j, Function.Injective (fun i => S (Z ω i) j))
    (hbud : ∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1)
    (hR : ∀ u, Vmax u / Vmin u ≤ R) (hR0 : 0 ≤ R) (j : Fin m) :
    let A := Φ.toSampleMonotone S
    β j - Vmax j * (3 * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) ≤
      P.E (fun ω =>
        let lamHat := fun u => multiLevelAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1
        lossOf (A.act j (Z ω (Fin.last n)) lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
          (V (Z ω (Fin.last n)) j)) := by
  intro A
  have hV0 : ∀ ω i j, 0 ≤ V (Z ω i) j :=
    fun ω i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin ω i j)
  have hAmeas : ∀ (k : Fin m) (r : Fin (n + 1)) (lamP lamM : Ω → Fin m → ℝ),
      (∀ u ∈ G.anc k, Measurable (fun ω => lamP ω u) ∧ Measurable (fun ω => lamM ω u)) →
      MeasurableSet {ω | A.toSampleBimonotone.act k (Z ω r) (lamP ω) (lamM ω)} := by
    intro k r lamP _ hlam
    let lamP' : Ω → Fin m → ℝ := fun ω u => if u ∈ G.anc k then lamP ω u else 0
    have hlam' : ∀ u, Measurable (fun ω => lamP' ω u) := fun u => by
      by_cases hu : u ∈ G.anc k
      · simpa [lamP', hu] using (hlam u hu).1
      · simp [lamP', hu, measurable_const]
    have hset : {ω | A.toSampleBimonotone.act k (Z ω r) (lamP ω) (lamP ω)} =
        {ω | evalRecBool G Φ k (fun u =>
          @decide (S (Z ω r) u ≤ lamP' ω u) (Classical.propDecidable _)) = true} := by
      ext ω
      change recReach G Φ (fun _ : Unit => S (Z ω r)) () (lamP ω) k ↔
        recReach G Φ (fun _ : Unit => S (Z ω r)) () (lamP' ω) k
      exact recReach_local_anc G Φ fun u hu => by simp [lamP', hu]
    change MeasurableSet {ω | A.toSampleBimonotone.act k (Z ω r) (lamP ω) (lamP ω)}
    rw [hset]
    exact measurableSet_recReach G Φ (fun u => hSmeas r u) hlam' k
  let F : (Fin (n + 1) → α) → Fin (n + 1) → ℝ := fun z i =>
    let lamHat := fun u => signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
      (fun r => S (z r)) (fun r =>
        V (z r)) (A.toSampleBimonotone.onTuple z) lamMin lamMax Vmax β u 1
    lossOf (A.act j (z i) lamHat) (S (z i) j) (lamHat j) (V (z i) j)
  have hlast_eq : ∀ ω,
      (let lamHat := fun u => multiLevelAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1;
        lossOf (A.act j (Z ω (Fin.last n)) lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
          (V (Z ω (Fin.last n)) j)) = F (Z ω) (Fin.last n) := by
    intro ω
    have hfun : (fun u => signedEvenAlg G Finset.univ ((n : ℝ) + 1)
        (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
        (A.toSampleBimonotone.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1) =
        fun u => signedEvenAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
          (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.toSampleBimonotone.onTuple (Z ω))
          lamMin lamMax Vmax β u 1 :=
      funext fun u =>
        signedEvenAlg_erase_last_eq_cal G S V A.toSampleBimonotone (Z ω) lamMin lamMax Vmax β u 1
    change lossOf (A.act j (Z ω (Fin.last n)) _) (S (Z ω (Fin.last n)) j) _
      (V (Z ω (Fin.last n)) j) =
      lossOf (A.act j (Z ω (Fin.last n)) _) (S (Z ω (Fin.last n)) j) _ (V (Z ω (Fin.last n)) j)
    have hEq_act : (A.onTuple (fun r : Fin n => Z ω r.castSucc)).toBimonotone =
        A.toSampleBimonotone.onTuple (fun r : Fin n => Z ω r.castSucc) := rfl
    have hpt := congrFun hfun j
    simp only [multiLevelAlg, hEq_act, hfun, hpt]
  have hswap : ∀ z i, F (fun r => z (Equiv.swap i (Fin.last n) r)) (Fin.last n) = F z i := by
    intro z i; set σ := Equiv.swap i (Fin.last n)
    have hmap : (Finset.univ.erase (Fin.last n)).map σ.toEmbedding = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩ heq; exact hr (σ.injective (by simpa [σ] using heq))
      · intro hne; refine ⟨σ x, fun heq => hne (by simpa [σ] using congrArg σ heq), by simp [σ]⟩
    have halg : (fun u => signedEvenAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
        (fun r => S (z (σ r))) (fun r =>
          V (z (σ r))) (A.toSampleBimonotone.onTuple (fun r => z (σ r)))
        lamMin lamMax Vmax β u 1) =
        fun u => signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
          (fun r => S (z r)) (fun r =>
            V (z r)) (A.toSampleBimonotone.onTuple z) lamMin lamMax Vmax β u 1 :=
      funext fun u => signedEvenAlg_perm_inv G σ hmap ((n : ℝ) + 1) S V A.toSampleBimonotone
        (fun _ _ => rfl) lamMin lamMax Vmax β u 1
    dsimp only [F]
    have hlast : σ (Fin.last n) = i := by simp [σ]
    have halg_j := congrFun halg j
    simp only [halg, halg_j, hlast]
  have hbm : ∀ i, IsBoundedMeasurable (fun ω => F (Z ω) i) := by
    intro i
    have hlam_meas : ∀ u, Measurable (fun ω =>
        signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
          (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.toSampleBimonotone.onTuple (Z ω))
          lamMin lamMax Vmax β u 1) :=
      fun u => signedEvenAlg_measurable G (Finset.univ.erase i) ((n : ℝ) + 1) S V
        A.toSampleBimonotone Z hdom hSmeas hVmeas hAmeas u 1
    have hact_m := hAmeas j i _ _ fun u _ => ⟨hlam_meas u, hlam_meas u⟩
    refine ⟨?_, max 0 (Vmax j), fun ω => ?_⟩
    · dsimp only [F, lossOf]
      let : DecidablePred (fun ω =>
          A.act j (Z ω i)
            (fun u => signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
              (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.toSampleBimonotone.onTuple (Z ω))
              lamMin lamMax Vmax β u 1) ∧
          signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
            (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.toSampleBimonotone.onTuple (Z ω))
            lamMin lamMax Vmax β j 1 < S (Z ω i) j) := fun ω => Classical.propDecidable _
      exact measurable_ite_real (hact_m.inter (measurableSet_lt_real (hlam_meas j) (hSmeas i j)))
        (hVmeas i j) measurable_const
    · rw [abs_of_nonneg (lossOf_nonneg (hV0 ω i j))]
      exact le_trans (lossOf_le (hV0 ω i j) (hVmax ω i j)) (le_max_right _ _)
  have havg_bm : IsBoundedMeasurable (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) := by
    have hsum := IsBoundedMeasurable.finset_sum Finset.univ fun i _ => hbm i
    have heq : (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) =
        fun ω => (((n : ℝ) + 1)⁻¹) * ∑ i : Fin (n + 1), F (Z ω) i := by ext ω; ring
    rw [heq]; exact hsum.smul _
  rw [funext hlast_eq, exchangeable_expect_eq_loo_avg hExch F hswap hbm]
  rw [← P.E_const (β j -
    Vmax j * (3 * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1))]
  exact P.E_mono (IsBoundedMeasurable.const _) havg_bm fun ω =>
    le_of_lt (multiLevel_loo_risk_gt G Φ hdom (hSmin ω) (hSmax ω) hVmin_pos (hVmin ω) (hVmax ω)
      hβ (hinj ω) hbud hR hR0 j)

end ExchangeabilityWrapper

/-!
## Section 7: Theorem C (Population Optimality & Two-Regime Deterministic Near-Optimality)
-/

section PopulationAndNearOptimality

/-- Auxiliary definition `instBorelRealPop`. -/
scoped instance instBorelRealPop : MeasurableSpace ℝ := borelReal

/-- Population constraint risk `R_j^*(lam) = E_{P₀}[V_j * 1{A_j(lam) ∧ S_j > lam_j}]`. -/
noncomputable def popRisk {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lam : Fin m → ℝ) (j : Fin m) : ℝ :=
  P₀.E (fun z => lossOf (A.act j z lam) (S z j) (lam j) (V z j))

/-- Population threshold inverse `inf {t ∈ [lamMin j, lamMax j] | R_j^*(lamAnc[j ← t]) ≤ τ}`
    (defaulting to `lamMax j` if infeasible; handles arbitrary/negative `τ ∈ ℝ`). -/
noncomputable def popThreshold {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax : Fin m → ℝ) (lamAnc : Fin m → ℝ) (j : Fin m) (τ : ℝ) : ℝ :=
  open Classical in
  let Sset :=
    {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧ popRisk P₀ S V A (Function.update lamAnc j t) j ≤ τ}
  if Sset.Nonempty then sInf Sset else lamMax j

/-- Population risk depends on `lam` only through `anc j` and `j`. -/
lemma popRisk_update_eq {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lam : Fin m → ℝ) (j : Fin m) (t : ℝ) :
    popRisk P₀ S V A (Function.update lam j t) j =
      P₀.E (fun z => lossOf (A.act j z lam) (S z j) t (V z j)) := by
  unfold popRisk
  congr 1; ext z
  simp only [Function.update_self]
  refine lossOf_congr (A.local_anc j z _ _ fun u hu => ?_) _ _ _
  exact Function.update_of_ne (ne_of_lt (G.anc_lt hu)) t lam

lemma popRisk_mono_anc_anti_self {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {Vmax : Fin m → ℝ}
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j)
    {lam₁ lam₂ : Fin m → ℝ} {j : Fin m}
    (hanc : ∀ u ∈ G.anc j, lam₁ u ≤ lam₂ u) (hself : lam₂ j ≤ lam₁ j) :
    popRisk P₀ S V A lam₁ j ≤ popRisk P₀ S V A lam₂ j := by
  unfold popRisk
  have hbm : ∀ lam : Fin m →
    ℝ, IsBoundedMeasurable (fun z => lossOf (A.act j z lam) (S z j) (lam j) (V z j)) := by
    intro lam
    refine ⟨?_, max 0 (Vmax j), fun z => ?_⟩
    · unfold lossOf
      let : DecidablePred (fun z => A.act j z lam ∧ lam j < S z j) :=
        fun z => Classical.propDecidable _
      exact measurable_ite_real
        ((hAmeas j lam).inter (measurableSet_lt_real measurable_const (hS j)))
        (hV j) measurable_const
    · rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))]
      exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)
  exact P₀.E_mono (hbm lam₁) (hbm lam₂) fun z =>
    lossOf_mono (hV0 z j) (A.mono j z lam₁ lam₂ hanc) hself

lemma popThreshold_mem_Icc {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {lamMin lamMax : Fin m → ℝ} (hdom : ∀ j, lamMin j ≤ lamMax j)
    (lamAnc : Fin m → ℝ) (j : Fin m) (τ : ℝ) :
    lamMin j ≤ popThreshold P₀ S V A lamMin lamMax lamAnc j τ ∧
    popThreshold P₀ S V A lamMin lamMax lamAnc j τ ≤ lamMax j := by
  classical
  unfold popThreshold
  dsimp only
  split_ifs with hne
  · refine ⟨le_csInf hne fun t ht => ht.1, ?_⟩
    obtain ⟨t₀, ht₀⟩ := hne
    exact le_trans (csInf_le ⟨lamMin j, fun t ht => ht.1⟩ ht₀) ht₀.2.1
  · exact ⟨hdom j, le_rfl⟩

lemma popThreshold_le_of_le {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {lamMin lamMax : Fin m → ℝ} (lamAnc : Fin m → ℝ) (j : Fin m) (τ t : ℝ)
    (hlo : lamMin j ≤ t) (hhi : t ≤ lamMax j)
    (hle : popRisk P₀ S V A (Function.update lamAnc j t) j ≤ τ) :
    popThreshold P₀ S V A lamMin lamMax lamAnc j τ ≤ t := by
  classical
  unfold popThreshold
  dsimp only
  have hmem : t ∈ {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
      popRisk P₀ S V A (Function.update lamAnc j t) j ≤ τ} := ⟨hlo, hhi, hle⟩
  rw [ite_eq_left ⟨t, hmem⟩]
  exact csInf_le ⟨lamMin j, fun x hx => hx.1⟩ hmem

/-- **Lemma L6.1 (`popRisk_right_continuous`)**: For EVERY probability space `P₀` (even with
arbitrary
    atoms/ties), `t ↦ popRisk (update lamAnc j t) j` is right-continuous via bounded monotone
    convergence. -/
lemma popRisk_right_continuous {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {Vmax : Fin m → ℝ}
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j)
    (lamAnc : Fin m → ℝ) (j : Fin m) {t₀ : ℝ} {s : ℕ → ℝ}
    (hge : ∀ k, t₀ ≤ s k) (hanti : ∀ k, s (k + 1) ≤ s k)
    (hlim : Tendsto s atTop (nhds t₀)) :
    Tendsto (fun k => popRisk P₀ S V A (Function.update lamAnc j (s k)) j) atTop
      (nhds (popRisk P₀ S V A (Function.update lamAnc j t₀) j)) := by
  simp_rw [popRisk_update_eq]
  refine P₀.E_mono_converge (B :=
    max 0 (Vmax j)) (fun k => ?_) ?_ (fun k z => ?_) (fun k z => ?_) (fun z => ?_)
  · unfold lossOf
    let : DecidablePred (fun z => A.act j z lamAnc ∧ s k < S z j) :=
      fun z => Classical.propDecidable _
    exact measurable_ite_real
      ((hAmeas j lamAnc).inter (measurableSet_lt_real measurable_const (hS j)))
      (hV j) measurable_const
  · unfold lossOf
    let : DecidablePred (fun z => A.act j z lamAnc ∧ t₀ < S z j) :=
      fun z => Classical.propDecidable _
    exact measurable_ite_real
      ((hAmeas j lamAnc).inter (measurableSet_lt_real measurable_const (hS j)))
      (hV j) measurable_const
  · rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))]
    exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)
  · exact lossOf_mono (hV0 z j) id (hanti k)
  · by_cases hgt : t₀ < S z j
    · have hev : ∀ᶠ k in atTop, s k < S z j := (tendsto_order.mp hlim).2 (S z j) hgt
      refine tendsto_atTop_of_eventually_const (i₀ := ?_) ?_
      · exact Classical.choose (Filter.eventually_atTop.mp hev)
      · intro k hk
        have hsk : s k < S z j := Classical.choose_spec (Filter.eventually_atTop.mp hev) k hk
        unfold lossOf; by_cases ha : A.act j z lamAnc <;> simp [ha, hsk, hgt]
    · have hle : S z j ≤ t₀ := not_lt.mp hgt
      have hconst : (fun k => lossOf (A.act j z lamAnc) (S z j) (s k) (V z j)) =
          fun _ => lossOf (A.act j z lamAnc) (S z j) t₀ (V z j) := by
        ext k; unfold lossOf
        have hnot : ¬(s k < S z j) := not_lt_of_ge (le_trans hle (hge k))
        simp [hgt, hnot]
      rw [hconst]
      exact tendsto_const_nhds

/-- Attainment of `popThreshold`: if `popThreshold < lamMax j`, then `popRisk ≤ τ` at
`popThreshold`. -/
lemma popRisk_popThreshold_le_of_lt_lamMax {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {lamMin lamMax Vmax : Fin m → ℝ}
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j)
    (lamAnc : Fin m → ℝ) (j : Fin m) (τ : ℝ)
    (hlt : popThreshold P₀ S V A lamMin lamMax lamAnc j τ < lamMax j) :
    popRisk P₀ S V A (Function.update lamAnc j (popThreshold P₀ S V A lamMin lamMax lamAnc j τ)) j
      ≤ τ := by
  classical
  set Sset := {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
    popRisk P₀ S V A (Function.update lamAnc j t) j ≤ τ}
  have hne : Sset.Nonempty := by
    by_contra hemp
    unfold popThreshold at hlt
    rw [ite_eq_right hemp] at hlt
    exact lt_irrefl _ hlt
  have hbdd : BddBelow Sset := ⟨lamMin j, fun t ht => ht.1⟩
  have hstar_eq : popThreshold P₀ S V A lamMin lamMax lamAnc j τ = sInf Sset := by
    unfold popThreshold; rw [ite_eq_left hne]
  set t₀ := sInf Sset
  rw [hstar_eq]
  -- Pick sequence a k ∈ Sset with t₀ ≤ a k < t₀ + 1 / (k + 1), then take running min s k
  have hex : ∀ k : ℕ, ∃ a ∈ Sset, a < t₀ + 1 / ((k : ℝ) + 1) := fun k => by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact exists_lt_of_csInf_lt hne (by dsimp only [t₀]; linarith)
  choose a ha_mem ha_lt using hex
  let s : ℕ → ℝ := fun k => Nat.rec (a 0) (fun r prev => min prev (a (r + 1))) k
  have hs_mem : ∀ k, s k ∈ Sset := by
    intro k; induction k with
    | zero => exact ha_mem 0
    | succ k ih =>
      change min (s k) (a (k + 1)) ∈ Sset
      rcases le_total (s k) (a (k + 1)) with hle | hle
      · rw [min_eq_left hle]; exact ih
      · rw [min_eq_right hle]; exact ha_mem (k + 1)
  have hs_ge : ∀ k, t₀ ≤ s k := fun k => csInf_le hbdd (hs_mem k)
  have hs_le_a : ∀ k, s k ≤ a k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have hs_anti : ∀ k, s (k + 1) ≤ s k := fun k => min_le_left _ _
  have hs_lim : Tendsto s atTop (nhds t₀) := by
    have hadd : Tendsto (fun k : ℕ => t₀ + 1 / ((k : ℝ) + 1)) atTop (nhds (t₀ + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hadd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      hs_ge (fun k => le_of_lt (lt_of_le_of_lt (hs_le_a k) (ha_lt k)))
  have hrc := popRisk_right_continuous P₀ S V A hS hV hAmeas hV0 hVmax lamAnc j hs_ge hs_anti hs_lim
  exact le_of_tendsto hrc (Eventually.of_forall fun k => (hs_mem k).2.2)

lemma popRisk_popThreshold_le {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {lamMin lamMax Vmax : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j)
    (lamAnc : Fin m → ℝ) (j : Fin m) (τ : ℝ)
    (hmax : popRisk P₀ S V A (Function.update lamAnc j (lamMax j)) j ≤ τ) :
    popRisk P₀ S V A (Function.update lamAnc j (popThreshold P₀ S V A lamMin lamMax lamAnc j τ)) j
      ≤ τ := by
  rcases eq_or_lt_of_le (popThreshold_mem_Icc P₀ S V A hdom lamAnc j τ).2 with heq | hlt
  · rw [heq]; exact hmax
  · exact popRisk_popThreshold_le_of_lt_lamMax P₀ S V A hS hV hAmeas hV0 hVmax lamAnc j τ hlt

/-- **Lemma L6.2 (`popRisk_popThreshold_ge_of_atomless`)**: Under atomless score marginals
    `∀ j s, P₀.prob {z | S z j = s} = 0`, if `lamMin j < popThreshold ...`, then
    `τ ≤ popRisk (update lamAnc j (popThreshold ...)) j` (works for ANY `τ ∈ ℝ`, even `τ < 0`!). -/
lemma popRisk_popThreshold_ge_of_atomless {m : ℕ} {G : DAG m} {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {lamMin lamMax Vmax : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j)
    (hatom : ∀ j s, P₀.prob {z | S z j = s} = 0)
    (lamAnc : Fin m → ℝ) (j : Fin m) (τ : ℝ)
    (hgt : lamMin j < popThreshold P₀ S V A lamMin lamMax lamAnc j τ) :
    τ ≤ popRisk P₀ S V A
      (Function.update lamAnc j (popThreshold P₀ S V A lamMin lamMax lamAnc j τ)) j := by
  set tStar := popThreshold P₀ S V A lamMin lamMax lamAnc j τ
  have hIcc : lamMin j ≤ tStar ∧ tStar ≤ lamMax j := popThreshold_mem_Icc P₀ S V A hdom lamAnc j τ
  let t : ℕ → ℝ := fun k => tStar - (tStar - lamMin j) / ((k : ℝ) + 1)
  have ht_lo : ∀ k, lamMin j ≤ t k := by
    intro k; dsimp only [t]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (tStar - lamMin j) / ((k : ℝ) + 1) ≤ tStar - lamMin j :=
      div_le_self (by linarith) hk1
    linarith
  have ht_lt : ∀ k, t k < tStar := by
    intro k; dsimp only [t]
    have hpos : 0 < (tStar - lamMin j) / ((k : ℝ) + 1) := div_pos (by linarith) (by positivity)
    linarith
  have ht_mono : ∀ k, t k ≤ t (k + 1) := by
    intro k; dsimp only [t]
    have hle : (tStar - lamMin j) / (((k + 1 : ℕ) : ℝ) + 1) ≤ (tStar - lamMin j) / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by push_cast; linarith)
    linarith
  have ht_lim : Tendsto t atTop (nhds tStar) := by
    have h0 :
      Tendsto (fun k : ℕ =>
      (tStar - lamMin j) * (1 / ((k : ℝ) + 1))) atTop (nhds ((tStar - lamMin j) * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h0
    have heq : t = fun k : ℕ => tStar - (tStar - lamMin j) * (1 / ((k : ℝ) + 1)) := by
      ext k; dsimp only [t]; ring
    rw [heq]
    have hsub := tendsto_const_nhds (x := tStar).sub h0
    rwa [sub_zero] at hsub
  -- For every k, τ < popRisk (update lamAnc j (t k)) j since t k < tStar
  have hgt_k : ∀ k, τ < popRisk P₀ S V A (Function.update lamAnc j (t k)) j := by
    intro k
    by_contra hle; push Not at hle
    exact not_le_of_gt (ht_lt k)
      (popThreshold_le_of_le P₀ S V A lamAnc j τ (t k) (ht_lo k)
        (le_trans (le_of_lt (ht_lt k)) hIcc.2) hle)
  -- Decreasing sequence of losses converges to g z := iteZero (A.act j z lamAnc ∧ tStar ≤ S z j)
  -- (V z j)
  let g : α → ℝ := fun z => iteZero (A.act j z lamAnc ∧ tStar ≤ S z j) (V z j)
  have hg_meas : Measurable g := by
    unfold g iteZero
    let : DecidablePred (fun z => A.act j z lamAnc ∧ tStar ≤ S z j) :=
      fun z => Classical.propDecidable _
    exact measurable_ite_real
      ((hAmeas j lamAnc).inter (measurableSet_le_real measurable_const (hS j)))
      (hV j) measurable_const
  have hconv :
    Tendsto (fun k => popRisk P₀ S V A (Function.update lamAnc j (t k)) j) atTop (nhds (P₀.E g)) :=
    by
    simp_rw [popRisk_update_eq]
    refine P₀.E_anti_converge (B :=
      max 0 (Vmax j)) (fun k => ?_) hg_meas (fun k z => ?_) (fun k z => ?_) (fun z => ?_)
    · unfold lossOf
      let : DecidablePred (fun z => A.act j z lamAnc ∧ t k < S z j) :=
        fun z => Classical.propDecidable _
      exact measurable_ite_real
        ((hAmeas j lamAnc).inter (measurableSet_lt_real measurable_const (hS j)))
        (hV j) measurable_const
    · rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))]
      exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)
    · exact lossOf_mono (hV0 z j) id (ht_mono k)
    · by_cases hge : tStar ≤ S z j
      · have hconst : (fun k => lossOf (A.act j z lamAnc) (S z j) (t k) (V z j)) = fun _ => g z :=
          by
          ext k; unfold lossOf g iteZero
          have htk : t k < S z j := lt_of_lt_of_le (ht_lt k) hge
          by_cases ha : A.act j z lamAnc <;> simp [ha, htk, hge]
        rw [hconst]; exact tendsto_const_nhds
      · have hlt_s : S z j < tStar := not_le.mp hge
        have hev : ∀ᶠ k in atTop, S z j < t k := (tendsto_order.mp ht_lim).1 (S z j) hlt_s
        refine tendsto_atTop_of_eventually_const (i₀ :=
          Classical.choose (Filter.eventually_atTop.mp hev)) ?_
        intro k hk
        have htk : S z j < t k := Classical.choose_spec (Filter.eventually_atTop.mp hev) k hk
        unfold lossOf g iteZero
        simp [not_lt_of_gt htk, hge]
  have hτ_le_Eg : τ ≤ P₀.E g :=
    ge_of_tendsto hconv (Eventually.of_forall fun k => le_of_lt (hgt_k k))
  -- Show P₀.E g = popRisk (update lamAnc j tStar) j because g - lossOf is nonzero only when S z j
  -- = tStar
  have hbm_g : IsBoundedMeasurable g := ⟨hg_meas, max 0 (Vmax j), fun z => by
    dsimp only [g]; unfold iteZero
    by_cases h : A.act j z lamAnc ∧ tStar ≤ S z j
    · rw [ite_eq_left h, abs_of_nonneg (hV0 z j)]; exact le_trans (hVmax z j) (le_max_right _ _)
    · rw [ite_eq_right h, abs_zero]; exact le_max_left _ _⟩
  have hbm_l : IsBoundedMeasurable (fun z => lossOf (A.act j z lamAnc) (S z j) tStar (V z j)) := by
    refine ⟨?_, max 0 (Vmax j), fun z => ?_⟩
    · unfold lossOf
      let : DecidablePred (fun z => A.act j z lamAnc ∧ tStar < S z j) :=
        fun z => Classical.propDecidable _
      exact measurable_ite_real
        ((hAmeas j lamAnc).inter (measurableSet_lt_real measurable_const (hS j)))
        (hV j) measurable_const
    · rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))]
      exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)
  have hdiff_zero : P₀.E (fun z => g z - lossOf (A.act j z lamAnc) (S z j) tStar (V z j)) = 0 := by
    refine P₀.E_eq_zero_of_prob_ne_zero (B := max 0 (Vmax j)) (hbm_g.sub hbm_l)
      (fun z => ?_) (fun z => ?_) ?_
    · dsimp only [g]; unfold iteZero lossOf
      by_cases ha : A.act j z lamAnc <;> by_cases h1 : tStar < S z j
      · simp [ha, h1, le_of_lt h1]
      · by_cases h2 : tStar ≤ S z j <;> simp [ha, h1, h2, hV0 z j]
      · simp [ha]
      · simp [ha]
    · dsimp only [g]; unfold iteZero lossOf
      by_cases ha : A.act j z lamAnc
      · by_cases h1 : tStar < S z j
        · simp [ha, h1, le_of_lt h1]
        · by_cases h2 : tStar ≤ S z j
          · rw [ite_eq_left ⟨ha, h2⟩, ite_eq_right (by tauto), sub_zero];
              exact le_trans (hVmax z j) (le_max_right _ _)
          · simp [ha, h1, h2]
      · simp [ha]
    · have hmeas_ne :
        MeasurableSet {z | g z - lossOf (A.act j z lamAnc) (S z j) tStar (V z j) ≠ 0} := by
        have hsub_m := (hbm_g.sub hbm_l).1
        have : {z | g z - lossOf (A.act j z lamAnc) (S z j) tStar (V z j) ≠ 0} =
            {z | g z - lossOf (A.act j z lamAnc) (S z j) tStar (V z j) < 0} ∪
            {z | 0 < g z - lossOf (A.act j z lamAnc) (S z j) tStar (V z j)} := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact ne_iff_lt_or_gt
        rw [this]
        exact (hsub_m (measurableSet_Iio_real 0)).union (hsub_m (measurableSet_Ioi_real 0))
      have hmeas_eq : MeasurableSet {z | S z j = tStar} := by
        have : {z | S z j = tStar} = {z | S z j ≤ tStar} ∩ {z | tStar ≤ S z j} := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; exact le_antisymm_iff
        rw [this]
        exact (measurableSet_le_real (hS j) measurable_const).inter
          (measurableSet_le_real measurable_const (hS j))
      have hsub :
        {z | g z - lossOf (A.act j z lamAnc) (S z j) tStar (V z j) ≠ 0} ⊆ {z | S z j = tStar} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        by_contra hne
        apply hz
        dsimp only [g]; unfold iteZero lossOf
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · simp [not_le_of_gt hlt, not_lt_of_gt hlt]
        · by_cases ha : A.act j z lamAnc <;> simp [ha, hgt', le_of_lt hgt']
      have hle0 := P₀.prob_mono hmeas_ne hmeas_eq hsub
      rw [hatom j tStar] at hle0
      exact le_antisymm hle0 (P₀.prob_nonneg hmeas_ne)
  rw [P₀.E_sub hbm_g hbm_l] at hdiff_zero
  rw [popRisk_update_eq]
  linarith

/-- Population greedy topological recursion `λ_j^*` (Theorem C1). -/
noncomputable def popOptLam {m : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax β : Fin m → ℝ) (j : Fin m) : ℝ :=
  let lamPrev : Fin m → ℝ := fun u =>
    if u < j then popOptLam G P₀ S V A lamMin lamMax β u else lamMin u
  popThreshold P₀ S V A lamMin lamMax lamPrev j (β j)
termination_by j.val
decreasing_by assumption

lemma popOptLam_eq {m : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax β : Fin m → ℝ) (j : Fin m) :
    popOptLam G P₀ S V A lamMin lamMax β j =
      popThreshold P₀ S V A lamMin lamMax (popOptLam G P₀ S V A lamMin lamMax β) j (β j) := by
  conv_lhs => rw [popOptLam]
  unfold popThreshold
  have hEq : ∀ t, popRisk P₀ S V A (Function.update
        (fun u => if u < j then popOptLam G P₀ S V A lamMin lamMax β u else lamMin u) j t) j =
      popRisk P₀ S V A (Function.update (popOptLam G P₀ S V A lamMin lamMax β) j t) j := by
    intro t
    rw [popRisk_update_eq, popRisk_update_eq]
    congr 1; ext z
    exact lossOf_congr (A.local_anc j z _ _ fun u hu => by simp [G.anc_lt hu]) _ _ _
  have hset : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
      popRisk P₀ S V A (Function.update
        (fun u => if u < j then popOptLam G P₀ S V A lamMin lamMax β u else lamMin u) j t) j ≤
          β j} =
      {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update (popOptLam G P₀ S V A lamMin lamMax β) j t) j ≤ β j} := by
    ext t; simp only [Set.mem_ofPred_eq, hEq]
  dsimp only
  by_cases hne : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
      popRisk P₀ S V A (Function.update (popOptLam G P₀ S V A lamMin lamMax β) j t) j ≤
        β j}.Nonempty
  · have hne1 : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (fun u => if u < j then popOptLam G P₀ S V A lamMin lamMax β u else lamMin u) j t) j ≤
            β j}.Nonempty := by
      rwa [hset]
    rw [ite_eq_left hne1, ite_eq_left hne, hset]
  · have hne1 : ¬{t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (fun u => if u < j then popOptLam G P₀ S V A lamMin lamMax β u else lamMin u) j t) j ≤
            β j}.Nonempty := by
      rwa [hset]
    rw [ite_eq_right hne1, ite_eq_right hne]

/-- **Theorem C1 (`pop_greedy_optimal`)**: For EVERY monotone parent-gated DAG (Classes I-III) and
    EVERY probability distribution `P₀` (with arbitrary atoms/ties), the topological recursion `λ^*`
    is feasible, is the unique coordinatewise minimum feasible vector, and simultaneously minimizes
    EVERY coordinatewise non-decreasing objective `Robj` over the feasible set! -/
theorem pop_greedy_optimal {m : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax Vmax β : Fin m → ℝ)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hSmax : ∀ z j, S z j ≤ lamMax j)
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) :
    let lamStar := popOptLam G P₀ S V A lamMin lamMax β
    (∀ j, lamMin j ≤ lamStar j ∧ lamStar j ≤ lamMax j) ∧
    (∀ j, popRisk P₀ S V A lamStar j ≤ β j) ∧
    (∀ lam : Fin m → ℝ,
      (∀ j, lamMin j ≤ lam j ∧ lam j ≤ lamMax j) →
      (∀ j, popRisk P₀ S V A lam j ≤ β j) →
      ∀ j, lamStar j ≤ lam j) ∧
    (∀ (Robj : (Fin m → ℝ) → ℝ),
      (∀ lam₁ lam₂, (∀ j, lam₁ j ≤ lam₂ j) → Robj lam₁ ≤ Robj lam₂) →
      ∀ lam : Fin m → ℝ,
        (∀ j, lamMin j ≤ lam j ∧ lam j ≤ lamMax j) →
        (∀ j, popRisk P₀ S V A lam j ≤ β j) →
        Robj lamStar ≤ Robj lam) := by
  intro lamStar
  have hIcc : ∀ j, lamMin j ≤ lamStar j ∧ lamStar j ≤ lamMax j := fun j => by
    dsimp only [lamStar]; rw [popOptLam_eq]
    exact popThreshold_mem_Icc P₀ S V A hdom _ j _
  have hfeas : ∀ j, popRisk P₀ S V A lamStar j ≤ β j := by
    intro j
    have hupd : Function.update lamStar j (lamStar j) = lamStar := Function.update_eq_self j lamStar
    rw [← hupd]
    conv_lhs => arg 5; arg 3; dsimp only [lamStar]; rw [popOptLam_eq]
    refine popRisk_popThreshold_le P₀ S V A hdom hS hV hAmeas hV0 hVmax lamStar j (β j) ?_
    rw [popRisk_update_eq]
    have h0 : (fun z => lossOf (A.act j z lamStar) (S z j) (lamMax j) (V z j)) = fun _ => 0 := by
      ext z; unfold lossOf; simp [not_lt_of_ge (hSmax z j)]
    rw [h0, P₀.E_const]
    exact hβ j
  have hmin : ∀ lam : Fin m → ℝ,
      (∀ j, lamMin j ≤ lam j ∧ lam j ≤ lamMax j) →
      (∀ j, popRisk P₀ S V A lam j ≤ β j) →
      ∀ j, lamStar j ≤ lam j := by
    intro lam hlamIcc hlamFeas j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      dsimp only [lamStar]; rw [popOptLam_eq]
      refine popThreshold_le_of_le P₀ S V A lamStar j (β j) (lam j) (hlamIcc j).1 (hlamIcc j).2 ?_
      have hle := popRisk_mono_anc_anti_self P₀ S V A hS hV hAmeas hV0 hVmax
        (lam₁ := Function.update lamStar j (lam j)) (lam₂ := lam) (j := j)
        (fun u hu =>
          by rw [Function.update_of_ne (ne_of_lt (G.anc_lt hu))]; exact ih u (G.anc_lt hu))
        (by rw [Function.update_self])
      exact le_trans hle (hlamFeas j)
  exact ⟨hIcc, hfeas, hmin, fun Robj hmono lam h1 h2 => hmono lamStar lam (hmin lam h1 h2)⟩

/-!
### Section 7.2: Deterministic-Witness Domination Lemmas (ZERO VC / ZERO Grid Covering!)
-/

/-- Active `(j, k)` index set for `MultiLevel`: `Σ j : Fin m, Fin (G.height j + 1)`
    (exact cardinality `∑ j, (G.height j + 1) ≤ m * (G.graphDepth + 1)`). -/
abbrev MultiLevelIdx {m : ℕ} (G : DAG m) : Type := Σ j : Fin m, Fin (G.height j + 1)

lemma card_multiLevelIdx_le {m : ℕ} (G : DAG m) :
    (Finset.univ : Finset (MultiLevelIdx G)).card ≤ m * (G.graphDepth + 1) := by
  rw [Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact G.tableSize_mono_le

/-- **Lemma L6.4(1) (`witness_domination_upper`)**: For ANY deterministic upper witness table
    `lamBar : Fin m → ℕ → ℝ` (indexed by `k' ∈ [0, height j]`, representing level `k = k' + 1`)
    satisfying `lamBar j k' < lamMax j → popRisk (lamBar (k'+1)) (lamBar j k') ≤ β j - (k'+1)δ_j -
    ε_j`,
    on the `M`-event upper Hoeffding good event `E_+` we have `multiLevelAlg ... j (k'+1) ≤ lamBar
    j k'`! -/
lemma witness_domination_upper {m n : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {lamMin lamMax Vmax β ε : Fin m → ℝ}
    (hn : 0 < n) (hdom : ∀ j, lamMin j ≤ lamMax j) (hV0 : ∀ z j, 0 ≤ V z j)
    (lamBar : Fin m → ℕ → ℝ)
    (hBarIcc : ∀ j k', k' ≤ G.height j → lamMin j ≤ lamBar j k' ∧ lamBar j k' ≤ lamMax j)
    (hBarPop : ∀ j k', k' ≤ G.height j → lamBar j k' < lamMax j →
      popRisk P₀ S V A (Function.update (fun u => lamBar u (k' + 1)) j (lamBar j k')) j ≤
        β j - ((k' : ℝ) + 1) * (Vmax j / ((n : ℝ) + 1)) - ε j)
    (z : Fin n → α)
    (hGood : ∀ (p : MultiLevelIdx G),
      let j := p.1
      let k' := p.2.val
      (∑ r : Fin n,
        (lossOf (A.act j (z r) (fun u => lamBar u (k' + 1))) (S (z r) j) (lamBar j k') (V (z r) j) -
        popRisk P₀ S V A (Function.update (fun u => lamBar u (k' + 1)) j (lamBar j k')) j)) /
          (n : ℝ) ≤ ε j) :
    ∀ (p : MultiLevelIdx G),
      multiLevelAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r)) (A.onTuple z)
        lamMin lamMax Vmax β p.1 ((p.2.val : ℤ) + 1) ≤ lamBar p.1 p.2.val := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  suffices ∀ j : Fin m, ∀ k' : ℕ, (hk : k' ≤ G.height j) →
      multiLevelAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r)) (A.onTuple z)
        lamMin lamMax Vmax β j ((k' : ℤ) + 1) ≤ lamBar j k' by
    intro p; exact this p.1 p.2.val (Nat.lt_succ_iff.mp p.2.isLt)
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro k' hk
    rcases eq_or_lt_of_le (hBarIcc j k' hk).2 with hmax | hlt
    · rw [hmax]; unfold multiLevelAlg; rw [signedEvenAlg_eq]
      exact (genInv_mem_Icc _ _ _ _ (hdom j) _).2
    · unfold multiLevelAlg; rw [signedEvenAlg_eq]
      refine genInv_le_of_eval_le (hBarIcc j k' hk).1 (hBarIcc j k' hk).2 ?_
      rw [evalRisk_lossOf_eq, zero_add]
      have hanc_le : ∀ u ∈ G.anc j,
          signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
            (A.onTuple z).toBimonotone lamMin lamMax Vmax β u (((k' : ℤ) + 1) + 1) ≤
              lamBar u (k' + 1) := by
        intro u hu
        have hku : k' + 1 ≤ G.height u := by have := G.height_gt_of_anc hu; omega
        have hEq : (((k' + 1 : ℕ) : ℤ) + 1) = ((k' : ℤ) + 1) + 1 := by push_cast; ring
        rw [← hEq]
        exact ih u (G.anc_lt hu) (k' + 1) hku
      have hsum_mono : (∑ r : Fin n, lossOf (A.act j (z r)
            (fun u =>
              signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
              (A.onTuple z).toBimonotone lamMin lamMax Vmax β u (((k' : ℤ) + 1) + 1)))
            (S (z r) j) (lamBar j k') (V (z r) j)) ≤
          ∑ r : Fin n, lossOf (A.act j (z r) (fun u => lamBar u (k' + 1)))
            (S (z r) j) (lamBar j k') (V (z r) j) :=
        Finset.sum_le_sum fun r _ =>
          lossOf_mono (hV0 (z r) j) (A.mono j (z r) _ _ hanc_le) le_rfl
      have hsum_nonneg : 0 ≤ ∑ r : Fin n, lossOf (A.act j (z r) (fun u => lamBar u (k' + 1)))
          (S (z r) j) (lamBar j k') (V (z r) j) :=
        Finset.sum_nonneg fun r _ => lossOf_nonneg (hV0 (z r) j)
      have hdiv_le : (∑ r : Fin n, lossOf (A.act j (z r) (fun u => lamBar u (k' + 1)))
            (S (z r) j) (lamBar j k') (V (z r) j)) / ((n : ℝ) + 1) ≤
          (∑ r : Fin n, lossOf (A.act j (z r) (fun u => lamBar u (k' + 1)))
            (S (z r) j) (lamBar j k') (V (z r) j)) / (n : ℝ) :=
        div_le_div_of_nonneg_left hsum_nonneg hnR (by linarith)
      have hgood_p := hGood ⟨j, ⟨k', Nat.lt_succ_of_le hk⟩⟩
      dsimp only at hgood_p
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hnR)] at hgood_p
      have hpop := hBarPop j k' hk hlt
      have hcast : (((k' : ℤ) + 1 : ℤ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hstep1 := div_le_div_of_nonneg_right hsum_mono (le_of_lt hNpos)
      change (∑ r : Fin n, lossOf (A.act j (z r)
          (fun u => signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
            (A.onTuple z).toBimonotone lamMin lamMax Vmax β u (((k' : ℤ) + 1) + 1)))
          (S (z r) j) (lamBar j k') (V (z r) j)) / ((n : ℝ) + 1) ≤ _
      linarith

/-- **Lemma L6.4(1b) (`witness_domination_upper_onePass`)**: Analogous `m`-event upper witness
    domination for `OnePass-DAG-MultiRisk` (with `k = 1`, zero `+1` shift). -/
lemma witness_domination_upper_onePass {m n : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ)
    {lamMin lamMax Vmax β ε : Fin m → ℝ}
    (hn : 0 < n) (hdom : ∀ j, lamMin j ≤ lamMax j) (hV0 : ∀ z j, 0 ≤ V z j)
    (lamBar : Fin m → ℝ)
    (hBarIcc : ∀ j, lamMin j ≤ lamBar j ∧ lamBar j ≤ lamMax j)
    (hBarPop : ∀ j, lamBar j < lamMax j →
      P₀.E (fun z => lossOf (∀ u ∈ G.anc j, S z u ≤ lamBar u) (S z j) (lamBar j) (V z j)) ≤
        β j - Vmax j / ((n : ℝ) + 1) - ε j)
    (z : Fin n → α)
    (hGood : ∀ j : Fin m,
      (∑ r : Fin n,
        (lossOf (∀ u ∈ G.anc j, S (z r) u ≤ lamBar u) (S (z r) j) (lamBar j) (V (z r) j) -
        P₀.E (fun w => lossOf (∀ u ∈ G.anc j, S w u ≤ lamBar u) (S w j) (lamBar j) (V w j)))) /
          (n : ℝ) ≤ ε j) :
    ∀ j : Fin m,
      onePassAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
        lamMin lamMax Vmax β j ≤ lamBar j := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases eq_or_lt_of_le (hBarIcc j).2 with hmax | hlt
    · rw [hmax, onePassAlg_eq]; exact (genInv_mem_Icc _ _ _ _ (hdom j) _).2
    · rw [onePassAlg_eq]
      refine genInv_le_of_eval_le (hBarIcc j).1 (hBarIcc j).2 ?_
      rw [evalRisk_lossOf_eq]
      have hsum_mono : (∑ r : Fin n, lossOf (reachAND G (fun r => S (z r)) r
            (onePassAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
              lamMin lamMax Vmax β) j) (S (z r) j) (lamBar j) (V (z r) j)) ≤
          ∑ r : Fin n,
            lossOf (∀ u ∈ G.anc j, S (z r) u ≤ lamBar u) (S (z r) j) (lamBar j) (V (z r) j) :=
        Finset.sum_le_sum fun r _ =>
          lossOf_mono (hV0 (z r) j) (reachAND_mono G fun u hu => ih u (G.anc_lt hu)) le_rfl
      have hsum_nonneg : 0 ≤ ∑ r : Fin n, lossOf (∀ u ∈ G.anc j, S (z r) u ≤ lamBar u)
          (S (z r) j) (lamBar j) (V (z r) j) :=
        Finset.sum_nonneg fun r _ => lossOf_nonneg (hV0 (z r) j)
      have hdiv_le :=
        div_le_div_of_nonneg_left hsum_nonneg hnR (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
      have hgood_j := hGood j
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hnR)] at hgood_j
      have hpop := hBarPop j hlt
      have hstep1 := div_le_div_of_nonneg_right hsum_mono (le_of_lt hNpos)
      linarith

/-- Strict-complement lower Hoeffding union bound: bad event is `0 < V a ∧ V a * τ ≤ diff`,
    so on its complement every `a ∈ s` with `0 < V a` satisfies STRICT `diff < V a * τ`! -/
lemma scalar_hoeffding_union_lower_pos {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : ProbSpace Ω} {P₀ : ProbSpace α} {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n → α}
    (hZ : IsIID P P₀ Z) (s : Finset ι) {X : ι → α → ℝ} {V : ι → ℝ} {δ M' : ℝ}
    (hδ0 : 0 < δ) (hδM : δ ≤ M') (hM : (s.card : ℝ) ≤ M')
    (hX : ∀ a ∈ s, IsBoundedMeasurable (X a))
    (hX0 : ∀ a ∈ s, ∀ z, 0 ≤ X a z) (hXV : ∀ a ∈ s, ∀ z, X a z ≤ V a)
    (_hV0 : ∀ a ∈ s, 0 ≤ V a) :
    P.prob (⋃ a ∈ s, {ω | 0 < V a ∧ V a * Real.sqrt (2 * logReal (M' / δ) / (n : ℝ)) ≤
        (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)}) ≤ δ := by
  have hMpos : 0 < M' := lt_of_lt_of_le hδ0 hδM
  set τ := Real.sqrt (2 * logReal (M' / δ) / (n : ℝ))
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hlog0 : 0 ≤ logReal (M' / δ) := logReal_nonneg ((one_le_div hδ0).mpr hδM)
  have hmeas_a : ∀ a ∈ s, MeasurableSet
      {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} := by
    intro a ha
    by_cases hVa : 0 < V a
    · have hsum : Measurable (fun ω => (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)) := by
        have h1 : Measurable (fun ω => ∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) :=
          measurable_finset_sum_real Finset.univ fun r _ =>
            measurable_sub_real measurable_const ((hX a ha).1.comp (hZ.meas r))
        simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real ((n : ℝ)⁻¹) h1
      have heq : {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} =
          {ω | V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} := by
        ext ω; simp [hVa]
      rw [heq]; exact measurableSet_le_real measurable_const hsum
    · have heq : {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} =
        ∅ := by
        ext ω; simp [hVa]
      rw [heq]; exact MeasurableSet.empty
  have hunion := P.prob_biUnion_finset_le s hmeas_a
  have heach : ∀ a ∈ s,
      P.prob {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} ≤
        δ / M' := by
    intro a ha
    by_cases hVapos : 0 < V a
    · have heq : {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} =
          {ω | V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} := by
        ext ω; simp [hVapos]
      rw [heq]
      have htail := hoeffding_lower hn hZ (hX a ha) (hX0 a ha) (hXV a ha) hVapos
        (mul_nonneg (le_of_lt hVapos) hτ0)
      have hsq : τ ^ 2 = 2 * logReal (M' / δ) / (n : ℝ) :=
        Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
      have hexp_eq : expReal (-(n : ℝ) * (V a * τ) ^ 2 / (2 * (V a) ^ 2)) = δ / M' := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        have hVne : V a ≠ 0 := ne_of_gt hVapos
        have harg : -(n : ℝ) * (V a * τ) ^ 2 / (2 * (V a) ^ 2) = -logReal (M' / δ) := by
          rw [mul_pow, hsq]; field_simp [hnR, hVne]
        rw [harg, expReal_neg, expReal_logReal (div_pos hMpos hδ0), inv_div]
      rwa [hexp_eq] at htail
    · have hempty : {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} =
        ∅ := by
        ext ω; simp [hVapos]
      rw [hempty]; unfold ProbSpace.prob
      have hind0 : indSet (∅ : Set Ω) = fun _ => (0 : ℝ) := by ext ω; simp [indSet]
      rw [hind0, P.E_const]
      exact div_nonneg (le_of_lt hδ0) (le_of_lt hMpos)
  calc P.prob (⋃ a ∈ s,
    {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)})
      ≤ ∑ a ∈ s,
        P.prob {ω | 0 < V a ∧ V a * τ ≤ (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)} :=
        hunion
    _ ≤ ∑ _a ∈ s, (δ / M') := Finset.sum_le_sum heach
    _ = (s.card : ℝ) * (δ / M') := by simp [nsmul_eq_mul]
    _ ≤ M' * (δ / M') := mul_le_mul_of_nonneg_right hM (div_nonneg (le_of_lt hδ0) (le_of_lt hMpos))
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hMpos)

/-- **Lemma L6.4(2) (`witness_domination_lower`)**: Only `m` events! Under atomless score marginals,
    if `lamUnder j := popThreshold ... (β j + ε j)`, then on the `m`-event lower Hoeffding good
    event `E_-`
    (strict `< ε j` whenever `0 < Vmax j`), `lamUnder j ≤ multiLevelAlg ... j k` for ALL `j` and
    `k ≥ 1`. -/
lemma witness_domination_lower {m n : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    {lamMin lamMax Vmax β ε : Fin m → ℝ}
    (hn : 0 < n) (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) (hε0 : ∀ j, 0 ≤ ε j)
    (hatom : ∀ j s, P₀.prob {z | S z j = s} = 0)
    (lamUnder : Fin m → ℝ)
    (hUnderEq : ∀ j, lamUnder j = popThreshold P₀ S V A lamMin lamMax lamUnder j (β j + ε j))
    (z : Fin n → α)
    (hGood : ∀ j : Fin m, 0 < Vmax j →
      (∑ r : Fin n, (popRisk P₀ S V A lamUnder j -
        lossOf (A.act j (z r) lamUnder) (S (z r) j) (lamUnder j) (V (z r) j))) / (n : ℝ) < ε j) :
    ∀ (j : Fin m) (k : ℤ), 1 ≤ k →
      lamUnder j ≤ multiLevelAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
        (A.onTuple z) lamMin lamMax Vmax β j k := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro k hk
    have hUnderIcc : lamMin j ≤ lamUnder j ∧ lamUnder j ≤ lamMax j := by
      rw [hUnderEq j]; exact popThreshold_mem_Icc P₀ S V A hdom _ j _
    rcases eq_or_lt_of_le hUnderIcc.1 with hmin | hgt
    · rw [← hmin]; unfold multiLevelAlg; rw [signedEvenAlg_eq]
      exact (genInv_mem_Icc _ _ _ _ (hdom j) _).1
    -- First note lamMin j < lamUnder j forces 0 < Vmax j (else popRisk ≡ 0 ≤ β j + ε j at lamMin
    -- j)
    · have hVmax0 : 0 ≤ Vmax j := le_trans (hV0 (z ⟨0, hn⟩) j) (hVmax (z ⟨0, hn⟩) j)
      have hVmax_pos : 0 < Vmax j := by
        rcases eq_or_lt_of_le hVmax0 with h0 | hpos
        · exfalso
          have hpop0 : popRisk P₀ S V A (Function.update lamUnder j (lamMin j)) j = 0 := by
            rw [popRisk_update_eq]
            have hzero : (fun w => lossOf (A.act j w lamUnder) (S w j) (lamMin j) (V w j)) =
              fun _ => 0 := by
              ext w
              have hVw : V w j = 0 := le_antisymm (by linarith [hVmax w j]) (hV0 w j)
              unfold lossOf; simp [hVw]
            rw [hzero, P₀.E_const]
          have hle_min : lamUnder j ≤ lamMin j := by
            rw [hUnderEq j]
            exact popThreshold_le_of_le P₀ S V A lamUnder j (β j + ε j) (lamMin j) le_rfl (hdom j)
              (by rw [hpop0]; linarith [hβ j, hε0 j])
          linarith
        · exact hpos
      have hpop_ge : β j + ε j ≤ popRisk P₀ S V A lamUnder j := by
        have hupd : Function.update lamUnder j (lamUnder j) = lamUnder :=
          Function.update_eq_self j lamUnder
        rw [← hupd]
        conv_rhs => arg 5; arg 3; rw [hUnderEq j]
        exact popRisk_popThreshold_ge_of_atomless P₀ S V A hdom hS hV hAmeas hV0 hVmax hatom
          lamUnder j (β j + ε j) (by rwa [← hUnderEq j])
      have hpop_le_Vmax : popRisk P₀ S V A lamUnder j ≤ Vmax j := by
        unfold popRisk; rw [← P₀.E_const (Vmax j)]
        have hbm :
          IsBoundedMeasurable (fun w =>
          lossOf (A.act j w lamUnder) (S w j) (lamUnder j) (V w j)) := by
          refine ⟨?_, max 0 (Vmax j), fun w => ?_⟩
          · unfold lossOf
            let : DecidablePred (fun w => A.act j w lamUnder ∧ lamUnder j < S w j) :=
              fun w => Classical.propDecidable _
            exact measurable_ite_real
              ((hAmeas j lamUnder).inter (measurableSet_lt_real measurable_const (hS j)))
              (hV j) measurable_const
          · rw [abs_of_nonneg (lossOf_nonneg (hV0 w j))]
            exact le_trans (lossOf_le (hV0 w j) (hVmax w j)) (le_max_right _ _)
        exact P₀.E_mono hbm (IsBoundedMeasurable.const _) fun w => lossOf_le (hV0 w j) (hVmax w j)
      by_contra hlt_hat
      push Not at hlt_hat
      set lamHat_jk :=
        multiLevelAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
        (A.onTuple z) lamMin lamMax Vmax β j k
      have hlt_max : lamHat_jk < lamMax j := lt_of_lt_of_le hlt_hat hUnderIcc.2
      have heval_hat : evalRisk Finset.univ (fun r : Fin n => S (z r) j)
          (fun r => iteZero (A.act j (z r)
            (fun u =>
              signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
              (A.onTuple z).toBimonotone lamMin lamMax Vmax β u (k + 1)))
            (V (z r) j / ((n : ℝ) + 1))) 0 lamHat_jk ≤
          β j - (k : ℝ) * (Vmax j / ((n : ℝ) + 1)) := by
        have hlt' : genInv Finset.univ (fun r : Fin n => S (z r) j)
            (fun r => iteZero (A.act j (z r)
              (fun u =>
                signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
                (A.onTuple z).toBimonotone lamMin lamMax Vmax β u (k + 1)))
              (V (z r) j / ((n : ℝ) + 1)))
            0 (lamMin j) (lamMax j) (β j - (k : ℝ) * (Vmax j / ((n : ℝ) + 1))) < lamMax j := by
          dsimp only [lamHat_jk, multiLevelAlg] at hlt_max
          rwa [signedEvenAlg_eq] at hlt_max
        have := eval_genInv_le_of_lt_lamMax hlt'
        dsimp only [lamHat_jk, multiLevelAlg]
        rwa [signedEvenAlg_eq]
      rw [evalRisk_lossOf_eq, zero_add] at heval_hat
      have hsum_ge :
        (∑ r : Fin n, lossOf (A.act j (z r) lamUnder) (S (z r) j) (lamUnder j) (V (z r) j)) ≤
          ∑ r : Fin n, lossOf (A.act j (z r)
            (fun u =>
              signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
              (A.onTuple z).toBimonotone lamMin lamMax Vmax β u (k + 1)))
            (S (z r) j) lamHat_jk (V (z r) j) :=
        Finset.sum_le_sum fun r _ =>
          lossOf_mono (hV0 (z r) j) (A.mono j (z r) _ _ fun u hu => ih u (G.anc_lt hu) (k + 1) (by
            omega))
            (le_of_lt hlt_hat)
      have hgood_j := hGood j hVmax_pos
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hnR)] at hgood_j
      have hsum_gt : (n : ℝ) * (popRisk P₀ S V A lamUnder j - ε j) <
          ∑ r : Fin n, lossOf (A.act j (z r) lamUnder) (S (z r) j) (lamUnder j) (V (z r) j) := by
        have h1 : popRisk P₀ S V A lamUnder j - ε j <
            (∑ r : Fin n, lossOf (A.act j (z r) lamUnder) (S (z r) j) (lamUnder j) (V (z r) j)) /
              (n : ℝ) := by
          linarith
        exact (lt_div_iff₀' hnR).mp h1
      have hdiv_gt : (n : ℝ) * (popRisk P₀ S V A lamUnder j - ε j) / ((n : ℝ) + 1) <
          (∑ r : Fin n, lossOf (A.act j (z r) lamUnder) (S (z r) j) (lamUnder j) (V (z r) j)) /
            ((n : ℝ) + 1) :=
        div_lt_div_of_pos_right hsum_gt hNpos
      have hdiv_ge := div_le_div_of_nonneg_right hsum_ge (le_of_lt hNpos)
      have hfrac_id : (n : ℝ) * (popRisk P₀ S V A lamUnder j - ε j) / ((n : ℝ) + 1) =
          (popRisk P₀ S V A lamUnder j - ε j) -
            (popRisk P₀ S V A lamUnder j - ε j) / ((n : ℝ) + 1) := by
        field_simp [ne_of_gt hNpos]; ring
      have hsub_le_Vmax : (popRisk P₀ S V A lamUnder j - ε j) / ((n : ℝ) + 1) ≤
        Vmax j / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith [hε0 j]) (le_of_lt hNpos)
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_mul : Vmax j / ((n : ℝ) + 1) ≤ (k : ℝ) * (Vmax j / ((n : ℝ) + 1)) := by
        have hδ0 : 0 ≤ Vmax j / ((n : ℝ) + 1) := div_nonneg hVmax0 (le_of_lt hNpos)
        nlinarith
      linarith

/-- **Lemma L6.5 (`standard_obj_as_rec_gate`)**: On any Class II recursive monotone DAG (`phi j 1
= true`),
    the standard MultiRisk objective event `∀ j, S_j ≤ lam_j` is pointwise equivalent to
    `∀ j, recReach j ∧ S_j ≤ lam_j` (a recursive monotone sink gate!). -/
lemma standard_obj_as_rec_gate {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    (S : ι → Fin m → ℝ) (i : ι) (lam : Fin m → ℝ) :
    (∀ j : Fin m, S i j ≤ lam j) ↔ (∀ j : Fin m, recReach G Φ S i lam j ∧ S i j ≤ lam j) := by
  constructor
  · intro hall j
    refine ⟨?_, hall j⟩
    unfold recReach
    have heq : (fun u => @decide (S i u ≤ lam u) (Classical.propDecidable _)) = fun _ => true := by
      ext u; simp [hall u]
    rw [heq]
    exact evalRecBool_all_true G Φ j
  · intro hall j; exact (hall j).2

/-!
### Section 7.3: Theorem C2 — Regime 1: Smoothness-Free Parametric Near-Optimality (`Vmin > 0`,
Atomless `S_j`)
-/

/-- Recursive deterministic upper witnesses `lamBar j k'` for Regime 1 (`k' ∈ ℕ`, representing
level `k'+1`). -/
noncomputable def upperWitnessReg1 {m : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax Vmax β ε : Fin m → ℝ) (N : ℝ) (j : Fin m) (k' : ℕ) : ℝ :=
  let lamAnc : Fin m → ℝ := fun u =>
    if u < j then upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' + 1) else lamMin u
  popThreshold P₀ S V A lamMin lamMax lamAnc j (β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j)
termination_by j.val
decreasing_by assumption

lemma upperWitnessReg1_eq {m : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax Vmax β ε : Fin m → ℝ) (N : ℝ) (j : Fin m) (k' : ℕ) :
    upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N j k' =
      popThreshold P₀ S V A lamMin lamMax
        (fun u => upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' + 1)) j
        (β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j) := by
  conv_lhs => rw [upperWitnessReg1]
  unfold popThreshold
  have hEq : ∀ t, popRisk P₀ S V A (Function.update
        (fun u =>
          if u < j then upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' +
          1) else lamMin u) j t) j =
      popRisk P₀ S V A (Function.update
        (fun u => upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' + 1)) j t) j := by
    intro t; rw [popRisk_update_eq, popRisk_update_eq]
    congr 1; ext z
    exact lossOf_congr (A.local_anc j z _ _ fun u hu => by simp [G.anc_lt hu]) _ _ _
  have hset : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
      popRisk P₀ S V A (Function.update
        (fun u =>
          if u < j then upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' +
          1) else lamMin u) j t) j ≤
        β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j} =
      {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (fun u => upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' + 1)) j t) j ≤
          β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j} := by
    ext t; simp only [Set.mem_ofPred_eq, hEq]
  dsimp only
  by_cases hne : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
      popRisk P₀ S V A (Function.update
        (fun u => upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' + 1)) j t) j ≤
        β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j}.Nonempty
  · have hne1 : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (fun u =>
            if u < j then upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' +
            1) else lamMin u) j t) j ≤
          β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j}.Nonempty := by rwa [hset]
    rw [ite_eq_left hne1, ite_eq_left hne, hset]
  · have hne1 : ¬{t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (fun u =>
            if u < j then upperWitnessReg1 G P₀ S V A lamMin lamMax Vmax β ε N u (k' +
            1) else lamMin u) j t) j ≤
          β j - ((k' : ℝ) + 1) * (Vmax j / N) - ε j}.Nonempty := by rwa [hset]
    rw [ite_eq_right hne1, ite_eq_right hne]

/-- Recursive deterministic lower witness `lamUnder j` for Regime 1 two-sided bound. -/
noncomputable def lowerWitnessReg1 {m : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax β ε : Fin m → ℝ) (j : Fin m) : ℝ :=
  let lamAnc : Fin m → ℝ := fun u =>
    if u < j then lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε u else lamMin u
  popThreshold P₀ S V A lamMin lamMax lamAnc j (β j + ε j)
termination_by j.val
decreasing_by assumption

lemma lowerWitnessReg1_eq {m : ℕ} (G : DAG m) {α : Type*} [MeasurableSpace α]
    (P₀ : ProbSpace α) (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax β ε : Fin m → ℝ) (j : Fin m) :
    lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε j =
      popThreshold P₀ S V A lamMin lamMax
        (lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε) j (β j + ε j) := by
  conv_lhs => rw [lowerWitnessReg1]
  unfold popThreshold
  have hEq : ∀ t, popRisk P₀ S V A (Function.update
        (fun u =>
          if u < j then lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε u else lamMin u) j t) j =
      popRisk P₀ S V A (Function.update
        (lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε) j t) j := by
    intro t; rw [popRisk_update_eq, popRisk_update_eq]
    congr 1; ext z
    exact lossOf_congr (A.local_anc j z _ _ fun u hu => by simp [G.anc_lt hu]) _ _ _
  have hset : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
      popRisk P₀ S V A (Function.update
        (fun u =>
          if u < j then lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε u else lamMin u) j t) j ≤
          β j + ε j} =
      {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε) j t) j ≤ β j + ε j} := by
    ext t; simp only [Set.mem_ofPred_eq, hEq]
  dsimp only
  by_cases hne : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
      popRisk P₀ S V A (Function.update
        (lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε) j t) j ≤ β j + ε j}.Nonempty
  · have hne1 : {t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (fun u =>
            if u < j then lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε u else lamMin u) j t) j ≤
            β j + ε j}.Nonempty := by
      rwa [hset]
    rw [ite_eq_left hne1, ite_eq_left hne, hset]
  · have hne1 : ¬{t : ℝ | lamMin j ≤ t ∧ t ≤ lamMax j ∧
        popRisk P₀ S V A (Function.update
          (fun u =>
            if u < j then lowerWitnessReg1 G P₀ S V A lamMin lamMax β ε u else lamMin u) j t) j ≤
            β j + ε j}.Nonempty := by
      rwa [hset]
    rw [ite_eq_right hne1, ite_eq_right hne]


end PopulationAndNearOptimality
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
