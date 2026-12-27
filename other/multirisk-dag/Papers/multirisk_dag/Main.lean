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

public import Papers.multirisk_dag.Part09

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Main Theorems)

Part 10 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
/-!
## Section 9: Master Theorem `SolveAll.GraphStructuredMultipleRiskControl`

Bundles the complete formal resolution of **Graph-Structured Multiple Risk Control**
(`solveall:multirisk-graph-structured-multiple-risk-control`):
1. **Theorem A (`OnePass-DAG-MultiRisk`)**: Exact distribution-free finite-sample exchangeable risk
   control (`onePass_expected_risk_le`), tie-free `O(1/n)` tightness (`onePass_expected_risk_ge`),
   exact structural IFF characterization (`onePass_iff_conjunctive`), and Depth-1
   constant-source-weight
   refinement (`onePass_depth1_const_source_weight`).
2. **Theorem D (`Signed-DAG-MultiRisk`)**: Exact distribution-free finite-sample exchangeable risk
   control for ALL bimonotone / signed / arbitrary Boolean DAGs (Classes I–IV,
   `signed_expected_risk_le`),
   with NNF bimonotone decomposition (`nnf_bimonotone_split`).
3. **Theorem B (`MultiLevel-DAG-MultiRisk`)**: Exact distribution-free finite-sample exchangeable
risk
   control (`multiLevel_expected_risk_le`) with repaired shift `δ_j = Vmax_j / (n + 1)` and
   `≤ m(D + 1)` thresholds, plus tie-free `O(1/n)` tightness on ALL Class II recursive monotone DAGs
   (`multiLevel_expected_risk_ge`).
4. **Theorem C (Population Optimality & Two-Regime Near-Optimality)**: Exact greedy population
   optimality (`pop_greedy_optimal`), smoothness-free Regime 1 high-probability two-sided &
   expectation near-optimality under `Vmin > 0` and atomless marginals (`near_optimality_regime1`),
   and depth-dependent Regime 2 near-optimality with exponent `1/(2ν^{D+1})` exponentially
   improving sequential `1/(2ν^m)` (`near_optimality_regime2`).
5. **Props E1–E6 (Source-Paper Bug Refutations & Structural Separations)**: Exact refutations of
   Joshi et al. (`arXiv:2512.24587v1`) Lemma 5.9 (`joshi_lemma59_refutation`,
   `joshi_buggy_delta_strict_Vmin_fail`) and Condition 5.13 (`joshi_cond513_unsatisfiable`),
   exact separations showing `OnePass` fails on OR V-graphs (`onePass_fails_or_vgraph`),
   Direct-Parent chains (`onePass_fails_direct_parent`), and Depth-2 constant-weight OR DAGs
   (`onePass_fails_depth2_const_V`), the infinite parametric `Ω(1)` tightness-collapse family for
   Direct-Parent DAGs (`direct_parent_tightness_collapse_family`), and greedy suboptimality under
   fail-triggered edges (`fail_triggered_greedy_suboptimal`).
-/

/-- Master statement bundling Theorems A, D, B, C, and Propositions E1-E6. -/
abbrev GraphStructuredMultipleRiskControlStatement : Prop :=
    -- (A1) OnePass exact finite-sample exchangeable risk control on all AND-DAGs
    (∀ {Ω α : Type} [MeasurableSpace Ω] {m n : ℕ} (G :
      SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (P : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace Ω)
      (Z : Ω → Fin (n + 1) → α) (_ : SolveAll.GraphStructuredMultipleRiskControl.IsExchangeable P Z)
      (S V : α → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ),
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        S (Z ω i) j)) →
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        V (Z ω i) j)) →
      (∀ j, lamMin j ≤ lamMax j) →
      (∀ ω i j, S (Z ω i) j ≤ lamMax j) →
      (∀ ω i j, 0 ≤ V (Z ω i) j) →
      (∀ ω i j, V (Z ω i) j ≤ Vmax j) →
      (∀ j, 0 ≤ β j) →
      ∀ j : Fin m,
        P.E (fun ω =>
          SolveAll.GraphStructuredMultipleRiskControl.lossAND G
            (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n)
            (SolveAll.GraphStructuredMultipleRiskControl.onePassAlg G Finset.univ ((n : ℝ) + 1)
              (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
              lamMin lamMax Vmax β) j) ≤ β j) ∧
    -- (A2) OnePass tie-free O(1/n) tightness lower bound on AND-DAGs
    (∀ {Ω α : Type} [MeasurableSpace Ω] {m n : ℕ} (G :
      SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (P : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace Ω)
      (Z : Ω → Fin (n + 1) → α) (_ : SolveAll.GraphStructuredMultipleRiskControl.IsExchangeable P Z)
      (S V : α → Fin m → ℝ) (lamMin lamMax Vmin Vmax β : Fin m → ℝ) (R : ℝ),
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        S (Z ω i) j)) →
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        V (Z ω i) j)) →
      (∀ j, lamMin j ≤ lamMax j) →
      (∀ ω i j, lamMin j < S (Z ω i) j) →
      (∀ ω i j, S (Z ω i) j ≤ lamMax j) →
      (∀ j, 0 < Vmin j) →
      (∀ ω i j, Vmin j ≤ V (Z ω i) j) →
      (∀ ω i j, V (Z ω i) j ≤ Vmax j) →
      (∀ j, 0 ≤ β j) →
      (∀ ω j, Function.Injective (fun i => S (Z ω i) j)) →
      (∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1) →
      (∀ u, Vmax u / Vmin u ≤ R) →
      0 ≤ R →
      ∀ j : Fin m,
        β j - 2 * Vmax j * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j / ((n : ℝ) + 1) ≤
          P.E (fun ω =>
            SolveAll.GraphStructuredMultipleRiskControl.lossAND G
              (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n)
              (SolveAll.GraphStructuredMultipleRiskControl.onePassAlg G Finset.univ ((n : ℝ) + 1)
                (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
                lamMin lamMax Vmax β) j)) ∧
    -- (A3) Exact IFF characterization of OnePass over recursive monotone Boolean gates
    (∀ {m : ℕ} (G : SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (Φ : SolveAll.GraphStructuredMultipleRiskControl.RecMonotoneGate G),
      (∀ (n : ℕ) (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ),
        (∀ j, lamMin j ≤ lamMax j) → (∀ i j, S i j ≤ lamMax j) →
        (∀ i j, 0 ≤ V i j) → (∀ i j, V i j ≤ Vmax j) → (∀ j, 0 ≤ β j) →
        ∀ j : Fin m,
          (∑ i : Fin (n + 1),
            SolveAll.GraphStructuredMultipleRiskControl.lossOf
              (SolveAll.GraphStructuredMultipleRiskControl.recReach G Φ S i
                (SolveAll.GraphStructuredMultipleRiskControl.onePassRecAlg G Φ
                  (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β) j)
              (S i j)
              (SolveAll.GraphStructuredMultipleRiskControl.onePassRecAlg G Φ (Finset.univ.erase i)
                ((n : ℝ) + 1) S V lamMin lamMax Vmax β j)
              (V i j)) / ((n : ℝ) + 1) ≤ β j) ↔
      (∀ j : Fin m, SolveAll.GraphStructuredMultipleRiskControl.IsConjunctiveNode G Φ j)) ∧
    -- (D) Signed-DAG-MultiRisk exact finite-sample exchangeable risk control on all bimonotone DAGs
    (∀ {Ω α : Type} [MeasurableSpace Ω] {m n : ℕ} (G :
      SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (P : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace Ω)
      (Z : Ω → Fin (n + 1) → α) (_ : SolveAll.GraphStructuredMultipleRiskControl.IsExchangeable P Z)
      (S V : α → Fin m → ℝ)
      (A : SolveAll.GraphStructuredMultipleRiskControl.SampleBimonotoneActivation G α)
      (lamMin lamMax Vmax β : Fin m → ℝ),
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        S (Z ω i) j)) →
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        V (Z ω i) j)) →
      (∀ (j : Fin m) (r : Fin (n + 1)) (lamP lamM : Ω → Fin m → ℝ),
        (∀ u ∈ G.anc j,
          @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
            lamP ω u) ∧
          @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
            lamM ω u)) →
        MeasurableSet {ω | A.act j (Z ω r) (lamP ω) (lamM ω)}) →
      (∀ j, lamMin j ≤ lamMax j) →
      (∀ ω i j, S (Z ω i) j ≤ lamMax j) →
      (∀ ω i j, 0 ≤ V (Z ω i) j) →
      (∀ ω i j, V (Z ω i) j ≤ Vmax j) →
      (∀ j, 0 ≤ β j) →
      ∀ j : Fin m,
        P.E (fun ω =>
          let lamHat :=
            fun u => SolveAll.GraphStructuredMultipleRiskControl.signedEvenAlg G Finset.univ ((n :
            ℝ) + 1)
            (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
            (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1
          SolveAll.GraphStructuredMultipleRiskControl.lossOf
            (A.act j (Z ω (Fin.last n)) lamHat lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
            (V (Z ω (Fin.last n)) j)) ≤ β j) ∧
    -- (B1) MultiLevel-DAG-MultiRisk exact finite-sample exchangeable risk control on all monotone
    -- DAGs
    (∀ {Ω α : Type} [MeasurableSpace Ω] {m n : ℕ} (G :
      SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (P : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace Ω)
      (Z : Ω → Fin (n + 1) → α) (_ : SolveAll.GraphStructuredMultipleRiskControl.IsExchangeable P Z)
      (S V : α → Fin m → ℝ)
      (A : SolveAll.GraphStructuredMultipleRiskControl.SampleMonotoneActivation G α)
      (lamMin lamMax Vmax β : Fin m → ℝ),
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        S (Z ω i) j)) →
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        V (Z ω i) j)) →
      (∀ (j : Fin m) (r : Fin (n + 1)) (lam : Ω → Fin m → ℝ),
        (∀ u ∈ G.anc j,
          @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
          lam ω u)) →
        MeasurableSet {ω | A.act j (Z ω r) (lam ω)}) →
      (∀ j, lamMin j ≤ lamMax j) →
      (∀ ω i j, S (Z ω i) j ≤ lamMax j) →
      (∀ ω i j, 0 ≤ V (Z ω i) j) →
      (∀ ω i j, V (Z ω i) j ≤ Vmax j) →
      (∀ j, 0 ≤ β j) →
      ∀ j : Fin m,
        P.E (fun ω =>
          let lamHat :=
            fun u => SolveAll.GraphStructuredMultipleRiskControl.multiLevelAlg G Finset.univ ((n :
            ℝ) + 1)
            (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
            (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1
          SolveAll.GraphStructuredMultipleRiskControl.lossOf
            (A.act j (Z ω (Fin.last n)) lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
            (V (Z ω (Fin.last n)) j)) ≤ β j) ∧
    -- (B2) MultiLevel-DAG-MultiRisk tie-free O(1/n) tightness lower bound on all Class II
    -- recursive monotone DAGs
    (∀ {Ω α : Type} [MeasurableSpace Ω] {m n : ℕ} (G :
      SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (Φ : SolveAll.GraphStructuredMultipleRiskControl.RecMonotoneGate G)
      (P : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace Ω)
      (Z : Ω → Fin (n + 1) → α) (_ : SolveAll.GraphStructuredMultipleRiskControl.IsExchangeable P Z)
      (S V : α → Fin m → ℝ) (lamMin lamMax Vmin Vmax β : Fin m → ℝ) (R : ℝ),
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        S (Z ω i) j)) →
      (∀ i j,
        @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
        V (Z ω i) j)) →
      (∀ j, lamMin j ≤ lamMax j) →
      (∀ ω i j, lamMin j < S (Z ω i) j) →
      (∀ ω i j, S (Z ω i) j ≤ lamMax j) →
      (∀ j, 0 < Vmin j) →
      (∀ ω i j, Vmin j ≤ V (Z ω i) j) →
      (∀ ω i j, V (Z ω i) j ≤ Vmax j) →
      (∀ j, 0 ≤ β j) →
      (∀ ω j, Function.Injective (fun i => S (Z ω i) j)) →
      (∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1) →
      (∀ u, Vmax u / Vmin u ≤ R) →
      0 ≤ R →
      ∀ j : Fin m,
        let A := Φ.toSampleMonotone S
        β j - Vmax j * (3 * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) ≤
          P.E (fun ω =>
            let lamHat :=
              fun u => SolveAll.GraphStructuredMultipleRiskControl.multiLevelAlg G Finset.univ
              ((n : ℝ) + 1)
              (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
              (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1
            SolveAll.GraphStructuredMultipleRiskControl.lossOf
              (A.act j (Z ω (Fin.last n)) lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
              (V (Z ω (Fin.last n)) j))) ∧
    -- (C1) Exact population greedy optimality on all monotone parent-gated DAGs
    (∀ {m : ℕ} (G : SolveAll.GraphStructuredMultipleRiskControl.DAG m) {α :
      Type} [MeasurableSpace α]
      (P₀ : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace α)
      (S V : α → Fin m → ℝ)
      (A : SolveAll.GraphStructuredMultipleRiskControl.SampleMonotoneActivation G α)
      (lamMin lamMax Vmax β : Fin m → ℝ),
      (∀ j, lamMin j ≤ lamMax j) →
      (∀ j, @Measurable α ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun z =>
        S z j)) →
      (∀ j, @Measurable α ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun z =>
        V z j)) →
      (∀ j lam, MeasurableSet {z | A.act j z lam}) →
      (∀ z j, S z j ≤ lamMax j) →
      (∀ z j, 0 ≤ V z j) →
      (∀ z j, V z j ≤ Vmax j) →
      (∀ j, 0 ≤ β j) →
      let lamStar :=
        SolveAll.GraphStructuredMultipleRiskControl.popOptLam G P₀ S V A lamMin lamMax β
      (∀ j, lamMin j ≤ lamStar j ∧ lamStar j ≤ lamMax j) ∧
      (∀ j, SolveAll.GraphStructuredMultipleRiskControl.popRisk P₀ S V A lamStar j ≤ β j) ∧
      (∀ lam : Fin m → ℝ,
        (∀ j, lamMin j ≤ lam j ∧ lam j ≤ lamMax j) →
        (∀ j, SolveAll.GraphStructuredMultipleRiskControl.popRisk P₀ S V A lam j ≤ β j) →
        ∀ j, lamStar j ≤ lam j) ∧
      (∀ (Robj : (Fin m → ℝ) → ℝ),
        (∀ lam₁ lam₂, (∀ j, lam₁ j ≤ lam₂ j) → Robj lam₁ ≤ Robj lam₂) →
        ∀ lam : Fin m → ℝ,
          (∀ j, lamMin j ≤ lam j ∧ lam j ≤ lamMax j) →
          (∀ j, SolveAll.GraphStructuredMultipleRiskControl.popRisk P₀ S V A lam j ≤ β j) →
          Robj lamStar ≤ Robj lam)) ∧
    -- (C2) Smoothness-free Regime 1 near-optimality (high-probability two-sided + expectation)
    (∀ {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
      {m n : ℕ} (G : SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (Φ : SolveAll.GraphStructuredMultipleRiskControl.RecMonotoneGate G)
      (P : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace Ω)
      (P₀ : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace α)
      (Z : Ω → Fin n → α),
      0 < m → 0 < n → SolveAll.GraphStructuredMultipleRiskControl.IsIID P P₀ Z →
      ∀ (S V : α → Fin m → ℝ) (Vobj : α → ℝ) (lamMin lamMax Vmin Vmax β : Fin m →
        ℝ) (R VmaxObj : ℝ),
        (∀ j, @Measurable α ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun z =>
          S z j)) →
        (∀ j, @Measurable α ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun z =>
          V z j)) →
        @Measurable α ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal Vobj →
        (∀ j, lamMin j ≤ lamMax j) → (∀ z j, S z j ≤ lamMax j) →
        (∀ j, 0 < Vmin j) → (∀ z j, Vmin j ≤ V z j) →
        (∀ z j, V z j ≤ Vmax j) → (∀ j, 0 ≤ β j) →
        (∀ j, Vmax j / Vmin j ≤ R) → 0 ≤ R →
        (∀ z, 0 ≤ Vobj z) → (∀ z, Vobj z ≤ VmaxObj) → 0 ≤ VmaxObj →
        (∀ j s, P₀.prob {z | S z j = s} = 0) →
        let A := Φ.toSampleMonotone S
        let lamStar :=
          SolveAll.GraphStructuredMultipleRiskControl.popOptLam G P₀ S V A lamMin lamMax β
        let Robj : (Fin m → ℝ) → ℝ :=
          fun lam =>
          P₀.E (fun z =>
          SolveAll.GraphStructuredMultipleRiskControl.iteZero (∀ j : Fin m, S z j ≤ lam j) (Vobj z))
        let lamHat : Ω → Fin m → ℝ := fun ω u =>
          SolveAll.GraphStructuredMultipleRiskControl.multiLevelAlg G Finset.univ ((n : ℝ) +
            1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
            (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1
        let M : ℝ :=
          ((Finset.univ :
          Finset (SolveAll.GraphStructuredMultipleRiskControl.MultiLevelIdx G)).card : ℝ)
        (∀ δ : ℝ, 0 < δ → δ < 1 →
          P.prob {ω | VmaxObj * ((m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
              (Real.sqrt (2 *
                SolveAll.GraphStructuredMultipleRiskControl.logReal ((M + (m : ℝ)) / δ) / (n : ℝ)) +
                ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1))) < |Robj (lamHat ω) - Robj lamStar|} ≤
                  δ) ∧
        (P.E (fun ω => Robj (lamHat ω)) - Robj lamStar ≤
          VmaxObj * ((m : ℝ) * R * (1 + R * (G.globalWidth : ℝ)) ^ G.graphDepth *
            (Real.sqrt (2 *
              SolveAll.GraphStructuredMultipleRiskControl.logReal (M * (n : ℝ)) / (n : ℝ)) +
              ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)) + 1 / (n : ℝ)))) ∧
    -- (C3) Depth-dependent Regime 2 near-optimality (exponent 1/(2ν^{D+1}))
    (∀ {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
      {m n : ℕ} (G : SolveAll.GraphStructuredMultipleRiskControl.DAG m)
      (A : SolveAll.GraphStructuredMultipleRiskControl.SampleMonotoneActivation G α)
      (P : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace Ω)
      (P₀ : SolveAll.GraphStructuredMultipleRiskControl.ProbSpace α)
      (Z : Ω → Fin n → α),
      0 < m → 0 < n → SolveAll.GraphStructuredMultipleRiskControl.IsIID P P₀ Z →
      ∀ (S V : α → Fin m → ℝ) (Robj : (Fin m → ℝ) → ℝ)
        (lamMin lamMax Vmax β c K : Fin m → ℝ) (VmaxObj ν Mstar : ℝ),
        (∀ j, @Measurable α ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun z =>
          S z j)) →
        (∀ j, @Measurable α ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun z =>
          V z j)) →
        (∀ j lam, MeasurableSet {z | A.act j z lam}) →
        (∀ (k : Fin m) (r : Fin n) (lam : Ω → Fin m → ℝ),
          (∀ u ∈ G.anc k,
            @Measurable Ω ℝ _ SolveAll.GraphStructuredMultipleRiskControl.borelReal (fun ω =>
            lam ω u)) →
          MeasurableSet {ω | A.act k (Z ω r) (lam ω)}) →
        (∀ j, lamMin j ≤ lamMax j) → (∀ z j, S z j ≤ lamMax j) →
        (∀ z j, 0 ≤ V z j) → (∀ z j, V z j ≤ Vmax j) → (∀ j, 0 ≤ β j) →
        (∀ j, 0 < c j) → (∀ j, 0 ≤ K j) → 1 ≤ ν → 0 ≤ VmaxObj →
        (∀ lam, 0 ≤ Robj lam ∧ Robj lam ≤ VmaxObj) →
        (∀ lam₁ lam₂, (∀ j, lam₁ j ≤ lam₂ j) → Robj lam₁ ≤ Robj lam₂) →
        (∀ (j : Fin m) (lam lam' : Fin m → ℝ), (∀ u ∈ G.anc j, lam u ≤ lam' u) →
          P₀.prob {z | A.act j z lam' ∧ ¬A.act j z lam} ≤ ∑ u ∈ G.anc j, K u * (lam' u - lam u)) →
        (∀ lam lam' : Fin m → ℝ, (∀ u, lam u ≤ lam' u) →
          Robj lam' - Robj lam ≤ VmaxObj * ∑ u : Fin m, K u * (lam' u - lam u)) →
        (∀ (j : Fin m) (t : ℝ),
          let lamStar :=
            SolveAll.GraphStructuredMultipleRiskControl.popOptLam G P₀ S V A lamMin lamMax β
          lamStar j ≤ t → t ≤ lamMax j →
          c j * SolveAll.GraphStructuredMultipleRiskControl.rpowReal (t - lamStar j) ν ≤
            SolveAll.GraphStructuredMultipleRiskControl.popRisk P₀ S V A lamStar j -
            SolveAll.GraphStructuredMultipleRiskControl.popRisk P₀ S V A
              (Function.update lamStar j t) j) →
        1 ≤ Mstar →
        (∀ j, Vmax j / c j + (Vmax j / c j) * ∑ u ∈ G.anc j, K u ≤ Mstar) →
        let lamStar :=
          SolveAll.GraphStructuredMultipleRiskControl.popOptLam G P₀ S V A lamMin lamMax β
        let lamHat : Ω → Fin m → ℝ := fun ω u =>
          SolveAll.GraphStructuredMultipleRiskControl.multiLevelAlg G Finset.univ ((n : ℝ) +
            1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
            (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1
        let M : ℝ :=
          ((Finset.univ :
          Finset (SolveAll.GraphStructuredMultipleRiskControl.MultiLevelIdx G)).card : ℝ)
        let r_n : ℝ :=
          Real.sqrt (2 *
          SolveAll.GraphStructuredMultipleRiskControl.logReal (M * (n : ℝ)) / (n : ℝ)) +
          ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)
        P.E (fun ω => Robj (lamHat ω)) - Robj lamStar ≤
          VmaxObj *
            ((∑ j : Fin m, K j) *
            SolveAll.GraphStructuredMultipleRiskControl.reg2Const Mstar ν G.graphDepth *
            max r_n (SolveAll.GraphStructuredMultipleRiskControl.rpowReal r_n (1 /
              ν ^ (G.graphDepth + 1))) + 1 / (n : ℝ))) ∧
    -- (E) All source-paper refutations & structural boundary separations
    (∀ m₀ : ℕ, 2 ≤ m₀ →
      let N : ℕ := 20 * m₀
      let S := SolveAll.GraphStructuredMultipleRiskControl.e5Score m₀
      let V : Fin N → Fin 3 → ℝ := fun _ _ => 1
      let lamMin : Fin 3 → ℝ := fun _ => 0
      let lamMax : Fin 3 → ℝ := fun _ => 10
      let Vmax : Fin 3 → ℝ := fun _ => 1
      let β : Fin 3 → ℝ := ![(8 * (m₀ : ℝ) + 2) / (20 * (m₀ : ℝ)),
                             (3 * (m₀ : ℝ) + 1) / (20 * (m₀ : ℝ)), 3 / 10]
      let A := SolveAll.GraphStructuredMultipleRiskControl.dpChain3Act S
      (∀ j : Fin 3, Function.Injective (fun i => S i j)) ∧
      (∀ i : Fin N, ∀ j : Fin 3, 0 < S i j ∧ S i j < 10) ∧
      (β 0 + β 1 + β 2 < 1) ∧
      ((∑ i : Fin N,
          let lamHat := fun u => SolveAll.GraphStructuredMultipleRiskControl.multiLevelAlg
            SolveAll.GraphStructuredMultipleRiskControl.chain3DAG (Finset.univ.erase i) (N :
              ℝ) S V A lamMin lamMax Vmax β u 1
          SolveAll.GraphStructuredMultipleRiskControl.lossOf (A.act 2 i lamHat) (S i 2) (lamHat 2)
            (V i 2)) / (N : ℝ) = 0)) ∧
    -- (E2) Unsatisfiability of Joshi et al. Condition 5.13 on every DAG with an edge
    (∀ {m : ℕ} (G : SolveAll.GraphStructuredMultipleRiskControl.DAG m),
      (∃ j₁ : Fin m, (G.anc j₁).Nonempty) →
      ∀ (S V lamMin β : Fin m → ℝ), (∀ j, 0 ≤ β j) →
      ¬(∀ j : Fin m, β j < SolveAll.GraphStructuredMultipleRiskControl.lossOf
        (∀ u ∈ G.anc j, S u ≤ lamMin u) (S j) (lamMin j) (V j)))

/-- Master resolution theorem for Graph-Structured Multiple Risk Control. -/
theorem SolveAll.GraphStructuredMultipleRiskControl :
    GraphStructuredMultipleRiskControlStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω α _ m n G P Z hExch S V lamMin lamMax Vmax β hS hV hdom hSmax hV0 hVmax hβ j
    exact SolveAll.GraphStructuredMultipleRiskControl.onePass_expected_risk_le G P Z hExch S V
      lamMin lamMax Vmax β hS hV hdom hSmax hV0 hVmax hβ j
  · intro Ω α _ m n G P Z hExch S V lamMin lamMax Vmin Vmax β R hS hV hdom hSmin hSmax
      hVmin_pos hVmin hVmax hβ hinj hbud hR hR0 j
    exact SolveAll.GraphStructuredMultipleRiskControl.onePass_expected_risk_ge G P Z hExch S V
      lamMin lamMax Vmin Vmax β hS hV hdom hSmin hSmax hVmin_pos hVmin hVmax hβ hinj hbud hR hR0 j
  · intro m G Φ
    exact SolveAll.GraphStructuredMultipleRiskControl.onePass_iff_conjunctive G Φ
  · intro Ω α _ m n G P Z hExch S V A lamMin lamMax Vmax β hS hV hA hdom hSmax hV0 hVmax hβ j
    exact SolveAll.GraphStructuredMultipleRiskControl.signed_expected_risk_le G P Z hExch S V A
      lamMin lamMax Vmax β hS hV hA hdom hSmax hV0 hVmax hβ j
  · intro Ω α _ m n G P Z hExch S V A lamMin lamMax Vmax β hS hV hA hdom hSmax hV0 hVmax hβ j
    exact SolveAll.GraphStructuredMultipleRiskControl.multiLevel_expected_risk_le G P Z hExch S V A
      lamMin lamMax Vmax β hS hV hA hdom hSmax hV0 hVmax hβ j
  · intro Ω α _ m n G Φ P Z hExch S V lamMin lamMax Vmin Vmax β R hS hV hdom hSmin hSmax
      hVmin_pos hVmin hVmax hβ hinj hbud hR hR0 j
    exact SolveAll.GraphStructuredMultipleRiskControl.multiLevel_expected_risk_ge G Φ P Z hExch S V
      lamMin lamMax Vmin Vmax β hS hV hdom hSmin hSmax hVmin_pos hVmin hVmax hβ hinj hbud hR hR0 j
  · intro m G α _ P₀ S V A lamMin lamMax Vmax β hdom hS hV hA hSmax hV0 hVmax hβ
    exact SolveAll.GraphStructuredMultipleRiskControl.pop_greedy_optimal G P₀ S V A
      lamMin lamMax Vmax β hdom hS hV hA hSmax hV0 hVmax hβ
  · intro Ω α _ _ m n G Φ P P₀ Z hm hn hIID S V Vobj lamMin lamMax Vmin Vmax β R VmaxObj
      hS hV hVobj hdom hSmax hVmin_pos hVmin hVmax hβ hR hR0 hVobj0 hVobjMax hVmaxObj0 hatom
    exact SolveAll.GraphStructuredMultipleRiskControl.near_optimality_regime1 G Φ P P₀ Z hm hn hIID
      S V Vobj lamMin lamMax Vmin Vmax β hS hV hVobj hdom hSmax hVmin_pos hVmin hVmax hβ hR hR0
      hVobj0 hVobjMax hVmaxObj0 hatom
  · intro Ω α _ _ m n G A P P₀ Z hm hn hIID S V Robj lamMin lamMax Vmax β c K VmaxObj ν Mstar
      hS hV hA hArand hdom hSmax hV0 hVmax hβ hc hK0 hν hVmaxObj0 hRobjB hRobjM hLipA hLipO hHol
        hM1 hMdom
    exact SolveAll.GraphStructuredMultipleRiskControl.near_optimality_regime2 G A P P₀ Z hm hn hIID
      S V Robj lamMin lamMax Vmax β c K hS hV hA hArand hdom hSmax hV0 hVmax hβ hc hK0 hν
      hVmaxObj0 hRobjB hRobjM hLipA hLipO hHol hM1 hMdom
  · exact SolveAll.GraphStructuredMultipleRiskControl.direct_parent_tightness_collapse_family
  · intro m G hedge S V lamMin β hβ
    exact SolveAll.GraphStructuredMultipleRiskControl.joshi_cond513_unsatisfiable G hedge S V
      lamMin β hβ

end

end Papers.multirisk_dag
