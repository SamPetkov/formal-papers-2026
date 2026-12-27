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

public import Papers.multirisk_dag.Part02
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 3)

Part 3 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section OnePassSection

/-- Exact pass-through collapse lemma for `OnePass-DAG-MultiRisk` (L3.2):
    `(a) lamHat_j(z_{-i}) ≤ Γ_j(z)` always;
    `(b) if i passes all ancestors of j and j itself, then lamHat_j(z_{-i}) = Γ_j(z)`. -/
lemma onePass_collapse {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (i : Fin (n + 1)) :
    let lamHat := onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β
    let Γ := gammaOnePass G S V lamMin lamMax Vmax β
    ∀ j : Fin m,
      lamHat j ≤ Γ j ∧
      ((∀ u ∈ G.anc j, S i u ≤ lamHat u) → S i j ≤ lamHat j → lamHat j = Γ j) := by
  intro lamHat Γ j
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hanc_le : ∀ u ∈ G.anc j, lamHat u ≤ Γ u := fun u hu => (ih u (G.anc_lt hu)).1
    have hPartA : lamHat j ≤ Γ j := by
      dsimp only [lamHat, Γ]
      rw [onePassAlg_eq, gammaOnePass_eq]
      refine genInv_mono (hdom j) fun lam _ _ => ?_
      rw [evalRisk_lossOf_eq, evalRisk_lossOf_eq]
      have hsum_le :
        (∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r lamHat j) (S r j) lam (V r j)) ≤
          ∑ r : Fin (n + 1), lossOf (reachAND G S r Γ j) (S r j) lam (V r j) := by
        have h1 :
          (∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r lamHat j) (S r j) lam (V r j)) ≤
            ∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r Γ j) (S r j) lam (V r j) :=
          Finset.sum_le_sum fun r _ => lossOf_mono (hV0 r j) (reachAND_mono G hanc_le) le_rfl
        have h2 : (∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r Γ j) (S r j) lam (V r j)) +
            lossOf (reachAND G S i Γ j) (S i j) lam (V i j) =
            ∑ r : Fin (n + 1), lossOf (reachAND G S r Γ j) (S r j) lam (V r j) :=
          Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)
        have h3 : 0 ≤ lossOf (reachAND G S i Γ j) (S i j) lam (V i j) := lossOf_nonneg (hV0 i j)
        linarith
      have hdiv_le := div_le_div_of_nonneg_right hsum_le (le_of_lt hNpos)
      linarith
    refine ⟨hPartA, fun hpass_anc hpass_j => ?_⟩
    apply le_antisymm hPartA
    have hanc_eq : ∀ u ∈ G.anc j, lamHat u = Γ u := by
      intro u hu
      refine (ih u (G.anc_lt hu)).2 (fun w hw => hpass_anc w (G.anc_trans hw hu)) (hpass_anc u hu)
    have hreach_iff : ∀ r, reachAND G S r lamHat j ↔ reachAND G S r Γ j := by
      intro r; unfold reachAND
      exact forall₂_congr fun u hu => by rw [hanc_eq u hu]
    have hIcc : lamMin j ≤ lamHat j ∧ lamHat j ≤ lamMax j := by
      dsimp only [lamHat]; rw [onePassAlg_eq]
      exact genInv_mem_Icc _ _ _ _ (hdom j) _
    rcases eq_or_lt_of_le hIcc.2 with hmax | hlt
    · rw [hmax]
      dsimp only [Γ]; rw [gammaOnePass_eq]
      exact (genInv_mem_Icc _ _ _ _ (hdom j) _).2
    · have heval_hat : evalRisk (Finset.univ.erase i) (fun r => S r j)
          (fun r => iteZero (reachAND G S r lamHat j) (V r j / ((n : ℝ) + 1)))
          (Vmax j / ((n : ℝ) + 1)) (lamHat j) ≤ β j := by
        have hlt' : genInv (Finset.univ.erase i) (fun r => S r j)
            (fun r => iteZero (reachAND G S r lamHat j) (V r j / ((n : ℝ) + 1)))
            (Vmax j / ((n : ℝ) + 1)) (lamMin j) (lamMax j) (β j) < lamMax j := by
          rwa [← onePassAlg_eq]
        have := eval_genInv_le_of_lt_lamMax hlt'
        rwa [← onePassAlg_eq] at this
      have hloss_i : lossOf (reachAND G S i Γ j) (S i j) (lamHat j) (V i j) = 0 := by
        unfold lossOf
        have hnot : ¬(lamHat j < S i j) := not_lt_of_ge hpass_j
        simp [hnot]
      have heval_G : evalRisk Finset.univ (fun r => S r j)
          (fun r => iteZero (reachAND G S r Γ j) (V r j / ((n : ℝ) + 1)))
          0 (lamHat j) ≤ β j - Vmax j / ((n : ℝ) + 1) := by
        rw [evalRisk_lossOf_eq] at heval_hat ⊢
        have hsum_eq : (∑ r : Fin (n + 1), lossOf (reachAND G S r Γ j) (S r j) (lamHat j) (V r j)) =
            ∑ r ∈ Finset.univ.erase i,
              lossOf (reachAND G S r lamHat j) (S r j) (lamHat j) (V r j) := by
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), hloss_i, add_zero]
          refine Finset.sum_congr rfl fun r _ => lossOf_congr (hreach_iff r).symm _ _ _
        rw [hsum_eq]
        linarith
      dsimp only [Γ]; rw [gammaOnePass_eq]
      exact genInv_le_of_eval_le hIcc.1 hIcc.2 heval_G

/-- Pointwise domination lemma for `OnePass` (L3.3). -/
lemma onePass_pointwise_dom {m n : ℕ} (G : DAG m)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (i : Fin (n + 1)) (j : Fin m) :
    let lamHat := onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β
    let Γ := gammaOnePass G S V lamMin lamMax Vmax β
    let Γtilde := gammaTildeOnePass G S V lamMin lamMax Vmax β j
    lossAND G S V i lamHat j ≤ lossOf (reachAND G S i Γ j) (S i j) Γtilde (V i j) := by
  intro lamHat Γ Γtilde
  unfold lossAND lossOf
  by_cases htrig : reachAND G S i lamHat j ∧ lamHat j < S i j
  · have hcoll := onePass_collapse G S V lamMin lamMax Vmax β hdom hV0 i
    have hanc_eq : ∀ u ∈ G.anc j, lamHat u = Γ u := fun u hu =>
      (hcoll u).2 (fun w hw => htrig.1 w (G.anc_trans hw hu)) (htrig.1 u hu)
    have hreach_iff : ∀ r, reachAND G S r lamHat j ↔ reachAND G S r Γ j := by
      intro r; unfold reachAND
      exact forall₂_congr fun u hu => by rw [hanc_eq u hu]
    have hreach_i : reachAND G S i Γ j := (hreach_iff i).mp htrig.1
    have hΓtilde_le : Γtilde ≤ lamHat j := by
      dsimp only [Γtilde, lamHat]
      unfold gammaTildeOnePass
      rw [onePassAlg_eq]
      refine genInv_mono (hdom j) fun lam _ _ => ?_
      rw [evalRisk_lossOf_eq, evalRisk_lossOf_eq]
      have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsplit : (∑ r : Fin (n + 1), lossOf (reachAND G S r Γ j) (S r j) lam (V r j)) =
          (∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r lamHat j) (S r j) lam (V r j)) +
          lossOf (reachAND G S i Γ j) (S i j) lam (V i j) := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr rfl fun r _ => lossOf_congr (hreach_iff r).symm _ _ _
      rw [hsplit, add_div]
      have hi_le : lossOf (reachAND G S i Γ j) (S i j) lam (V i j) / ((n : ℝ) + 1) ≤
          Vmax j / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (lossOf_le (hV0 i j) (hVmax i j)) (le_of_lt hNpos)
      linarith
    have hlt_tilde : Γtilde < S i j := lt_of_le_of_lt hΓtilde_le htrig.2
    simp [htrig, hreach_i, hlt_tilde]
  · simp only [htrig, ↓reduceIte]
    split_ifs
    · exact hV0 i j
    · exact le_rfl

/-- **Theorem A1 (`onePass_loo_risk_le`)**: Exact deterministic leave-one-out risk control for
    `OnePass-DAG-MultiRisk` on ALL conjunctive AND-reachability DAGs (O(m) thresholds, zero
    shrinkage,
    arbitrary ties, arbitrary `V ≥ 0`). -/
theorem onePass_loo_risk_le {m n : ℕ} (G : DAG m)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) (j : Fin m) :
    (∑ i : Fin (n + 1),
      lossAND G S V i (onePassAlg G (Finset.univ.erase i) ((n : ℝ) +
        1) S V lamMin lamMax Vmax β) j) /
      ((n : ℝ) + 1) ≤ β j := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set Γ := gammaOnePass G S V lamMin lamMax Vmax β
  set Γtilde := gammaTildeOnePass G S V lamMin lamMax Vmax β j
  calc (∑ i : Fin (n + 1),
        lossAND G S V i (onePassAlg G (Finset.univ.erase i) ((n : ℝ) +
          1) S V lamMin lamMax Vmax β) j) /
        ((n : ℝ) + 1)
      ≤ (∑ i : Fin (n + 1), lossOf (reachAND G S i Γ j) (S i j) Γtilde (V i j)) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ => onePass_pointwise_dom G hdom hV0 hVmax i j)
          (le_of_lt hNpos)
    _ = evalRisk Finset.univ (fun r => S r j)
          (fun r => iteZero (reachAND G S r Γ j) (V r j / ((n : ℝ) + 1))) 0 Γtilde := by
        rw [evalRisk_lossOf_eq, zero_add]
    _ ≤ β j := by
        dsimp only [Γtilde]; unfold gammaTildeOnePass
        refine eval_genInv_le (hdom j) ?_
        rw [evalRisk_lossOf_eq, zero_add]
        have hzero : ∀ r : Fin (n + 1),
          lossOf (reachAND G S r Γ j) (S r j) (lamMax j) (V r j) = 0 := by
          intro r; unfold lossOf
          have hnot : ¬(lamMax j < S r j) := not_lt_of_ge (hSmax r j)
          simp [hnot]
        simp [hzero, hβ j]

/-- Closed 2-level bracket `Λ_j(z) ≤ lamHat_j(z_{-i}) ≤ Γ_j(z)` for `OnePass` (L3.4). -/
lemma onePass_lower_bracket {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (i : Fin (n + 1)) (j : Fin m) :
    lambdaLowerOnePass G S V lamMin lamMax β j ≤
      onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β j ∧
    onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β j ≤
      gammaOnePass G S V lamMin lamMax Vmax β j := by
  refine ⟨?_, (onePass_collapse G S V lamMin lamMax Vmax β hdom hV0 i j).1⟩
  set lamHat := onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β
  set Λ := lambdaLowerOnePass G S V lamMin lamMax β
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hanc_le : ∀ u ∈ G.anc j, Λ u ≤ lamHat u := fun u hu => ih u (G.anc_lt hu)
    dsimp only [Λ, lamHat]
    rw [lambdaLowerOnePass_eq, onePassAlg_eq]
    refine genInv_mono (hdom j) fun lam _ _ => ?_
    rw [evalRisk_lossOf_eq, evalRisk_lossOf_eq]
    have hsplit : (∑ r : Fin (n + 1), lossOf (reachAND G S r Λ j) (S r j) lam (V r j)) =
        (∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r Λ j) (S r j) lam (V r j)) +
        lossOf (reachAND G S i Λ j) (S i j) lam (V i j) :=
      (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)).symm
    have hsum_le : (∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r Λ j) (S r j) lam (V r j)) ≤
        ∑ r ∈ Finset.univ.erase i, lossOf (reachAND G S r lamHat j) (S r j) lam (V r j) :=
      Finset.sum_le_sum fun r _ => lossOf_mono (hV0 r j) (reachAND_mono G hanc_le) le_rfl
    have hi_le : lossOf (reachAND G S i Λ j) (S i j) lam (V i j) ≤ Vmax j :=
      lossOf_le (hV0 i j) (hVmax i j)
    rw [hsplit, add_div]
    have h1 := div_le_div_of_nonneg_right hsum_le (le_of_lt hNpos)
    have h2 := div_le_div_of_nonneg_right hi_le (le_of_lt hNpos)
    linarith

/-- Non-vacuity under repaired budget condition (LB1)-(LB4) for `OnePass` (L3.5):
    `lamMin j < Λ_j(z) ≤ Γ_j(z)`. -/
lemma onePass_nonvacuity {m n : ℕ} (G : DAG m)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmin Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmin : ∀ i j, lamMin j < S i j) (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ i j, Vmin j ≤ V i j)
    (hVmax : ∀ i j, V i j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hbud : ∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1) (j : Fin m) :
    lamMin j < lambdaLowerOnePass G S V lamMin lamMax β j ∧
    lambdaLowerOnePass G S V lamMin lamMax β j ≤
      gammaOnePass G S V lamMin lamMax Vmax β j := by
  classical
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin i j)
  have hbr := onePass_lower_bracket G S V lamMin lamMax Vmax β hdom hV0 hVmax ⟨0, Nat.succ_pos n⟩ j
  refine ⟨?_, le_trans hbr.1 hbr.2⟩
  set Λ := lambdaLowerOnePass G S V lamMin lamMax β
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- Bound failure count at each node u using eval_genInv_le ≤ β u
  have hfail_u : ∀ u : Fin m,
      ((Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ u ∧ Λ u < S i u)).card : ℝ) /
        ((n : ℝ) + 1) ≤ β u / Vmin u := by
    intro u
    have heval : evalRisk Finset.univ (fun r => S r u)
        (fun r => iteZero (reachAND G S r Λ u) (V r u / ((n : ℝ) + 1))) 0 (Λ u) ≤ β u := by
      dsimp only [Λ]; rw [lambdaLowerOnePass_eq]
      refine eval_genInv_le (hdom u) ?_
      rw [evalRisk_lossOf_eq, zero_add]
      have hz : ∀ r, lossOf (reachAND G S r Λ u) (S r u) (lamMax u) (V r u) = 0 := by
        intro r; unfold lossOf; simp [not_lt_of_ge (hSmax r u)]
      have hsum0 : (∑ r : Fin (n + 1), lossOf (reachAND G S r Λ u) (S r u) (lamMax u) (V r u)) =
        0 := by
        simp [hz]
      change (∑ r : Fin (n + 1), lossOf (reachAND G S r Λ u) (S r u) (lamMax u) (V r u)) /
        ((n : ℝ) + 1) ≤ β u
      rw [hsum0, zero_div]; exact hβ u
    rw [evalRisk_lossOf_eq, zero_add] at heval
    have hlo : Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u)).card : ℝ) ≤
        ∑ i : Fin (n + 1), lossOf (reachAND G S i Λ u) (S i u) (Λ u) (V i u) := by
      have hconst : ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u), Vmin u =
          Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u)).card : ℝ) := by
        simp [nsmul_eq_mul, mul_comm]
      rw [← hconst]
      calc ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ u ∧ Λ u < S i u),
        Vmin u
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ u ∧ Λ u < S i u),
              lossOf (reachAND G S i Λ u) (S i u) (Λ u) (V i u) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hcond := (Finset.mem_filter.mp hi).2
            unfold lossOf; simp [hcond, hVmin i u]
        _ ≤ ∑ i : Fin (n + 1), lossOf (reachAND G S i Λ u) (S i u) (Λ u) (V i u) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => lossOf_nonneg (hV0 i u)
    have hdiv := div_le_div_of_nonneg_right hlo (le_of_lt hNpos)
    rw [mul_div_assoc] at hdiv
    rw [le_div_iff₀ (hVmin_pos u)]
    linarith
  -- Every i with ¬reachAND j has a topologically smallest failing ancestor u ∈ anc j
  have hcover : Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j) ⊆
      (G.anc j).biUnion (fun u =>
        Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ u ∧ Λ u < S i u)) := by
    intro i hi
    have hnot : ¬(∀ u ∈ G.anc j, S i u ≤ Λ u) := (Finset.mem_filter.mp hi).2
    push Not at hnot
    set bad := (G.anc j).filter (fun u => Λ u < S i u)
    have hbad_ne : bad.Nonempty := by
      obtain ⟨u, hu, hlt⟩ := hnot
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
    set uStar := bad.min' hbad_ne
    have huStar_mem : uStar ∈ bad := Finset.min'_mem bad hbad_ne
    have huStar_anc : uStar ∈ G.anc j := (Finset.mem_filter.mp huStar_mem).1
    have huStar_gt : Λ uStar < S i uStar := (Finset.mem_filter.mp huStar_mem).2
    have huStar_reach : reachAND G S i Λ uStar := by
      intro w hw
      by_contra hgt
      push Not at hgt
      have hw_bad : w ∈ bad := Finset.mem_filter.mpr ⟨G.anc_trans hw huStar_anc, hgt⟩
      have hle := Finset.min'_le bad w hw_bad
      exact not_lt_of_ge hle (G.anc_lt hw)
    exact Finset.mem_biUnion.mpr ⟨uStar, huStar_anc,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, huStar_reach, huStar_gt⟩⟩
  have hcard_not : ((Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j)).card : ℝ) /
      ((n : ℝ) + 1) ≤ ∑ u ∈ G.anc j, β u / Vmin u := by
    have h1 : (Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j)).card ≤
        ∑ u ∈ G.anc j, (Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u)).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have h1R : ((Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j)).card : ℝ) ≤
        ∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u)).card : ℝ) := by exact_mod_cast h1
    calc ((Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j)).card : ℝ) /
      ((n : ℝ) + 1)
        ≤ (∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
            reachAND G S i Λ u ∧ Λ u < S i u)).card : ℝ)) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right h1R (le_of_lt hNpos)
      _ = ∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
            reachAND G S i Λ u ∧ Λ u < S i u)).card : ℝ) / ((n : ℝ) + 1) := finset_sum_div _ _ _
      _ ≤ ∑ u ∈ G.anc j, β u / Vmin u := Finset.sum_le_sum fun u _ => hfail_u u
  -- Therefore evalRisk at lamMin j strictly exceeds β j
  have hcard_sum : (Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j)).card +
      (Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j)).card = n + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hreach_frac : β j / Vmin j <
      ((Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j)).card : ℝ) /
        ((n : ℝ) + 1) := by
    have hsumR : ((Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j)).card : ℝ) /
      ((n : ℝ) + 1) +
        ((Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j)).card : ℝ) /
          ((n : ℝ) + 1) = 1 := by
      rw [← add_div]
      have hcast : ((Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin (n + 1) => ¬reachAND G S i Λ j)).card : ℝ) =
            (n : ℝ) + 1 := by
        exact_mod_cast hcard_sum
      rw [hcast, div_self (ne_of_gt hNpos)]
    linarith [hbud j]
  have heval_min_gt : β j < evalRisk Finset.univ (fun r => S r j)
      (fun r => iteZero (reachAND G S r Λ j) (V r j / ((n : ℝ) + 1))) 0 (lamMin j) := by
    rw [evalRisk_lossOf_eq, zero_add]
    have hlo : Vmin j *
      ((Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j)).card : ℝ) ≤
        ∑ i : Fin (n + 1), lossOf (reachAND G S i Λ j) (S i j) (lamMin j) (V i j) := by
      have hconst : ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j), Vmin j =
          Vmin j * ((Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j)).card : ℝ) := by
        simp [nsmul_eq_mul, mul_comm]
      rw [← hconst]
      calc ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j), Vmin j
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => reachAND G S i Λ j),
              lossOf (reachAND G S i Λ j) (S i j) (lamMin j) (V i j) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hcond := (Finset.mem_filter.mp hi).2
            unfold lossOf; simp [hcond, hSmin i j, hVmin i j]
        _ ≤ ∑ i : Fin (n + 1), lossOf (reachAND G S i Λ j) (S i j) (lamMin j) (V i j) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => lossOf_nonneg (hV0 i j)
    have hdiv := div_le_div_of_nonneg_right hlo (le_of_lt hNpos)
    rw [mul_div_assoc] at hdiv
    have hmul : β j < Vmin j * (((Finset.univ.filter (fun i : Fin (n + 1) =>
        reachAND G S i Λ j)).card : ℝ) / ((n : ℝ) + 1)) :=
      (div_lt_iff₀' (hVmin_pos j)).mp hreach_frac
    linarith
  have hIcc : lamMin j ≤ Λ j ∧ Λ j ≤ lamMax j := by
    dsimp only [Λ]; rw [lambdaLowerOnePass_eq]
    exact genInv_mem_Icc _ _ _ _ (hdom j) _
  have hlt_dom : lamMin j < lamMax j :=
    lt_of_lt_of_le (hSmin ⟨0, Nat.succ_pos n⟩ j) (hSmax ⟨0, Nat.succ_pos n⟩ j)
  rcases eq_or_lt_of_le hIcc.1 with heq | hgt
  · exfalso
    have hlt_max : Λ j < lamMax j := by linarith
    have hle_beta : evalRisk Finset.univ (fun r => S r j)
        (fun r => iteZero (reachAND G S r Λ j) (V r j / ((n : ℝ) + 1))) 0 (Λ j) ≤ β j := by
      have hlt' : genInv Finset.univ (fun r => S r j)
          (fun r => iteZero (reachAND G S r Λ j) (V r j / ((n : ℝ) + 1)))
          0 (lamMin j) (lamMax j) (β j) < lamMax j := by
        rwa [← lambdaLowerOnePass_eq]
      have := eval_genInv_le_of_lt_lamMax hlt'
      rwa [← lambdaLowerOnePass_eq] at this
    rw [← heq] at hle_beta
    linarith
  · exact hgt

/-- Recursive DAG jump-set tightness constant `h_j^{1pass}` for `OnePass` (L3.6). -/
noncomputable def hOnePass {m : ℕ} (G : DAG m) (Vmin Vmax : Fin m → ℝ) (j : Fin m) : ℝ :=
  Vmax j * ∑ u ∈ (G.anc j).attach, (2 * Vmax u.val + hOnePass G Vmin Vmax u.val) / Vmin u.val
termination_by j.val
decreasing_by exact G.anc_lt u.property

lemma hOnePass_eq {m : ℕ} (G : DAG m) (Vmin Vmax : Fin m → ℝ) (j : Fin m) :
    hOnePass G Vmin Vmax j =
      Vmax j * ∑ u ∈ G.anc j, (2 * Vmax u + hOnePass G Vmin Vmax u) / Vmin u := by
  conv_lhs => rw [hOnePass]
  congr 1
  exact Finset.sum_attach (G.anc j) (fun u => (2 * Vmax u + hOnePass G Vmin Vmax u) / Vmin u)

/-- Telescoping geometric sum identity `(x - 1) * ∑_{r < d} x^r = x^d - 1`. -/
lemma geom_telescope (x : ℝ) (d : ℕ) :
    (x - 1) * ∑ r ∈ Finset.range d, x ^ r = x ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- General depth-width closed-form bound for ancestor recursions of the form
    `h j = Vmax j * ∑_{u ∈ anc j} (c * Vmax u + h u) / Vmin u`. -/
lemma anc_recursion_closed_form {m : ℕ} (G : DAG m) {Vmin Vmax h : Fin m → ℝ} {c R : ℝ}
    (hc : 0 ≤ c) (hVmin : ∀ j, 0 < Vmin j) (hVmax : ∀ j, 0 ≤ Vmax j)
    (hR : ∀ u, Vmax u / Vmin u ≤ R) (hR0 : 0 ≤ R)
    (hrec : ∀ j, h j = Vmax j * ∑ u ∈ G.anc j, (c * Vmax u + h u) / Vmin u) (j : Fin m) :
    h j ≤ c * Vmax j * ((1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [hrec j]
    by_cases hd0 : G.depth j = 0
    · have hemp : G.anc j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have := G.depth_lt_of_anc hu
        omega
      simp [hemp, hd0]
    · set Wj : ℝ := (G.ancLayerWidth j : ℝ)
      set x : ℝ := 1 + R * Wj
      have hx1 : 1 ≤ x := by
        dsimp only [x, Wj]; nlinarith [Nat.cast_nonneg (α := ℝ) (G.ancLayerWidth j)]
      have hx0 : 0 ≤ x := by linarith
      have hterm : ∀ u ∈ G.anc j, (c * Vmax u + h u) / Vmin u ≤ c * R * x ^ G.depth u := by
        intro u hu
        have hiu := ih u (G.anc_lt hu)
        have hWu : (G.ancLayerWidth u : ℝ) ≤ Wj := by
          dsimp only [Wj]; exact_mod_cast G.anc_layer_width_mono hu
        have hpow_le : (1 + R * (G.ancLayerWidth u : ℝ)) ^ G.depth u ≤ x ^ G.depth u := by
          refine pow_le_pow_left₀ (by positivity) (by dsimp only [x]; nlinarith) _
        have hhu_le : h u ≤ c * Vmax u * (x ^ G.depth u - 1) :=
          le_trans hiu
            (mul_le_mul_of_nonneg_left (sub_le_sub_right hpow_le 1) (mul_nonneg hc (hVmax u)))
        have hnum : c * Vmax u + h u ≤ c * Vmax u * x ^ G.depth u := by linarith
        calc (c * Vmax u + h u) / Vmin u
            ≤ (c * Vmax u * x ^ G.depth u) / Vmin u :=
              div_le_div_of_nonneg_right hnum (le_of_lt (hVmin u))
          _ = c * (Vmax u / Vmin u) * x ^ G.depth u := by ring
          _ ≤ c * R * x ^ G.depth u := by
              have h1 : c * (Vmax u / Vmin u) ≤ c * R := mul_le_mul_of_nonneg_left (hR u) hc
              exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0 _)
      -- Group anc j by depth layer r ∈ range (depth j)
      have hgroup : (∑ u ∈ G.anc j, (c * Vmax u + h u) / Vmin u) ≤
          ∑ r ∈ Finset.range (G.depth j), (Wj * (c * R * x ^ r)) := by
        calc (∑ u ∈ G.anc j, (c * Vmax u + h u) / Vmin u)
            ≤ ∑ u ∈ G.anc j, c * R * x ^ G.depth u := Finset.sum_le_sum hterm
          _ = ∑ r ∈ Finset.range (G.depth j),
                ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r), c * R * x ^ G.depth u := by
              exact (Finset.sum_fiberwise_of_maps_to (s := G.anc j) (t := Finset.range (G.depth j))
                (g := G.depth) (f := fun u => c * R * x ^ G.depth u)
                (fun u hu => Finset.mem_range.mpr (by have := G.depth_lt_of_anc hu; omega))).symm
          _ ≤ ∑ r ∈ Finset.range (G.depth j), (Wj * (c * R * x ^ r)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hcongr : ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r), c * R * x ^ G.depth u =
                  (((G.anc j).filter (fun u => G.depth u = r)).card : ℝ) * (c * R * x ^ r) := by
                have heq : ∑ u ∈ (G.anc j).filter (fun u => G.depth u = r), c * R * x ^ G.depth u =
                    ∑ _u ∈ (G.anc j).filter (fun u => G.depth u = r), c * R * x ^ r :=
                  Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
                rw [heq]; simp [nsmul_eq_mul]
              rw [hcongr]
              have hcard : (((G.anc j).filter (fun u => G.depth u = r)).card : ℝ) ≤ Wj := by
                dsimp only [Wj]; exact_mod_cast G.anc_layer_card_le j (Finset.mem_range.mp hr)
              exact mul_le_mul_of_nonneg_right hcard
                (mul_nonneg (mul_nonneg hc hR0) (pow_nonneg hx0 r))
      have htele : (∑ r ∈ Finset.range (G.depth j), (Wj * (c * R * x ^ r))) =
          c * (x ^ G.depth j - 1) := by
        have hfac : (∑ r ∈ Finset.range (G.depth j), (Wj * (c * R * x ^ r))) =
            c * ((x - 1) * ∑ r ∈ Finset.range (G.depth j), x ^ r) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [x]; ring
        rw [hfac, geom_telescope]
      rw [htele] at hgroup
      calc Vmax j * ∑ u ∈ G.anc j, (c * Vmax u + h u) / Vmin u
          ≤ Vmax j * (c * (x ^ G.depth j - 1)) := mul_le_mul_of_nonneg_left hgroup (hVmax j)
        _ = c * Vmax j * (x ^ G.depth j - 1) := by ring

/-- Jump-set bound for `OnePass` tightness (L3.6). -/
lemma onePass_jump_bound {m n : ℕ} (G : DAG m)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmin Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmin : ∀ i j, lamMin j < S i j) (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ i j, Vmin j ≤ V i j)
    (hVmax : ∀ i j, V i j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hinj : ∀ j, Function.Injective (fun i => S i j))
    (hbud : ∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1) (j : Fin m) :
    open Classical in
    let Λ := lambdaLowerOnePass G S V lamMin lamMax β
    let Γ := gammaOnePass G S V lamMin lamMax Vmax β
    Vmax j * ((Finset.univ.filter (fun i : Fin (n + 1) =>
      reachAND G S i Γ j ∧ ¬reachAND G S i Λ j)).card : ℝ) ≤ hOnePass G Vmin Vmax j := by
  classical
  intro Λ Γ
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin i j)
  have hVmax0 : ∀ u, 0 ≤ Vmax u :=
    fun u => le_trans (hV0 ⟨0, Nat.succ_pos n⟩ u) (hVmax ⟨0, Nat.succ_pos n⟩ u)
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnv := fun u => onePass_nonvacuity G hdom hSmin hSmax hVmin_pos hVmin hVmax hβ hbud u
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [hOnePass_eq]
    -- Cover jump set J_j(Λ, Γ) by ⋃_{u ∈ anc j} {i | reachAND Λ u ∧ Λ u < S i u ≤ Γ u}
    have hcover : Finset.univ.filter (fun i : Fin (n + 1) =>
        reachAND G S i Γ j ∧ ¬reachAND G S i Λ j) ⊆
        (G.anc j).biUnion (fun u => Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u ∧ S i u ≤ Γ u)) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hΓ, hnotΛ⟩
      unfold reachAND at hnotΛ; push Not at hnotΛ
      set bad := (G.anc j).filter (fun u => Λ u < S i u)
      have hbad_ne : bad.Nonempty := by
        obtain ⟨u, hu, hlt⟩ := hnotΛ; exact ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      set uStar := bad.min' hbad_ne
      have huStar_mem := Finset.min'_mem bad hbad_ne
      have huStar_anc : uStar ∈ G.anc j := (Finset.mem_filter.mp huStar_mem).1
      have huStar_gt : Λ uStar < S i uStar := (Finset.mem_filter.mp huStar_mem).2
      have huStar_reach : reachAND G S i Λ uStar := by
        intro w hw; by_contra hgt; push Not at hgt
        have := Finset.min'_le bad w (Finset.mem_filter.mpr ⟨G.anc_trans hw huStar_anc, hgt⟩)
        exact not_lt_of_ge this (G.anc_lt hw)
      exact Finset.mem_biUnion.mpr ⟨uStar, huStar_anc,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, huStar_reach, huStar_gt, hΓ uStar huStar_anc⟩⟩
    have hcard_le : ((Finset.univ.filter (fun i : Fin (n + 1) =>
        reachAND G S i Γ j ∧ ¬reachAND G S i Λ j)).card : ℝ) ≤
        ∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u ∧ S i u ≤ Γ u)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have heach_u : ∀ u ∈ G.anc j,
        ((Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u ∧ S i u ≤ Γ u)).card : ℝ) ≤
        (2 * Vmax u + hOnePass G Vmin Vmax u) / Vmin u := by
      intro u hu
      -- eval_Λ(Λ u) ≤ β u
      have hup : evalRisk Finset.univ (fun r => S r u)
          (fun r => iteZero (reachAND G S r Λ u) (V r u / ((n : ℝ) + 1))) 0 (Λ u) ≤ β u := by
        dsimp only [Λ]; rw [lambdaLowerOnePass_eq]
        refine eval_genInv_le (hdom u) ?_
        rw [evalRisk_lossOf_eq, zero_add]
        have hz : ∀ r, lossOf (reachAND G S r Λ u) (S r u) (lamMax u) (V r u) = 0 := by
          intro r; unfold lossOf; simp [not_lt_of_ge (hSmax r u)]
        have hsum0 : (∑ r : Fin (n + 1), lossOf (reachAND G S r Λ u) (S r u) (lamMax u) (V r u)) =
          0 := by
          simp [hz]
        change (∑ r : Fin (n + 1), lossOf (reachAND G S r Λ u) (S r u) (lamMax u) (V r u)) /
          ((n : ℝ) + 1) ≤ β u
        rw [hsum0, zero_div]; exact hβ u
      -- eval_Γ(Γ u) > β u - 2 * Vmax u / (n + 1)
      have hlo_gt : β u - 2 * Vmax u / ((n : ℝ) + 1) <
          evalRisk Finset.univ (fun r => S r u)
            (fun r => iteZero (reachAND G S r Γ u) (V r u / ((n : ℝ) + 1))) 0 (Γ u) := by
        have hgt_min : lamMin u < Γ u := lt_of_lt_of_le (hnv u).1 (hnv u).2
        have hstep := eval_genInv_ge_of_tie_free (I := Finset.univ) (s := fun r => S r u)
          (w := fun r => iteZero (reachAND G S r Γ u) (V r u / ((n : ℝ) + 1)))
          (c := 0) (lamMin := lamMin u) (lamMax := lamMax u)
          (τ := β u - Vmax u / ((n : ℝ) + 1)) (Wmax := Vmax u / ((n : ℝ) + 1))
          (hdom u) (fun r₁ _ r₂ _ h => hinj u h)
          (fun r _ => iteZero_le_of_le (div_nonneg (hVmax0 u) (le_of_lt hNpos))
            (fun _ => div_le_div_of_nonneg_right (hVmax r u) (le_of_lt hNpos)))
          (div_nonneg (hVmax0 u) (le_of_lt hNpos))
          (by rwa [← gammaOnePass_eq])
        rw [← gammaOnePass_eq] at hstep
        have h2 : β u - 2 * Vmax u / ((n : ℝ) + 1) =
          β u - Vmax u / ((n : ℝ) + 1) - Vmax u / ((n : ℝ) + 1) := by ring
        linarith
      -- Pointwise inequality for each i: Vmin u * 1{I_u} ≤ L_u(Λ) - L_u(Γ) + Vmax u * 1{J_u}
      have hpt : ∀ i : Fin (n + 1),
          (if reachAND G S i Λ u ∧ Λ u < S i u ∧ S i u ≤ Γ u then Vmin u else 0) ≤
          lossOf (reachAND G S i Λ u) (S i u) (Λ u) (V i u) -
          lossOf (reachAND G S i Γ u) (S i u) (Γ u) (V i u) +
          (if reachAND G S i Γ u ∧ ¬reachAND G S i Λ u then Vmax u else 0) := by
        intro i
        have hΛΓ : Λ u ≤ Γ u := (hnv u).2
        have hreach_mono : reachAND G S i Λ u → reachAND G S i Γ u :=
          reachAND_mono G fun w _ => (hnv w).2
        unfold lossOf
        by_cases hRΛ : reachAND G S i Λ u
        · have hRΓ : reachAND G S i Γ u := hreach_mono hRΛ
          by_cases h1 : Λ u < S i u
          · by_cases h2 : Γ u < S i u
            · have hnot : ¬(S i u ≤ Γ u) := not_le_of_gt h2
              simp [hRΛ, hRΓ, h1, h2, hnot]
            · have hle : S i u ≤ Γ u := not_lt.mp h2
              simp [hRΛ, hRΓ, h1, h2, hle, hVmin i u]
          · have hnot2 : ¬(Γ u < S i u) := fun h2 => h1 (lt_of_le_of_lt hΛΓ h2)
            simp [hRΛ, hRΓ, h1, hnot2]
        · by_cases hRΓ : reachAND G S i Γ u
          · simp only [hRΛ, false_and, ↓reduceIte, zero_sub, hRΓ, not_false_eq_true, and_self]
            split_ifs
            · linarith [hVmax i u]
            · linarith [hVmax0 u]
          · simp [hRΛ, hRΓ]
      have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_pt
      have hsum_I : ∑ i : Fin (n + 1),
          (if reachAND G S i Λ u ∧ Λ u < S i u ∧ S i u ≤ Γ u then Vmin u else 0) =
          Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
            reachAND G S i Λ u ∧ Λ u < S i u ∧ S i u ≤ Γ u)).card : ℝ) := by
        rw [← Finset.sum_filter]; simp [nsmul_eq_mul, mul_comm]
      have hsum_J : ∑ i : Fin (n + 1),
          (if reachAND G S i Γ u ∧ ¬reachAND G S i Λ u then Vmax u else 0) =
          Vmax u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
            reachAND G S i Γ u ∧ ¬reachAND G S i Λ u)).card : ℝ) := by
        rw [← Finset.sum_filter]; simp [nsmul_eq_mul, mul_comm]
      rw [hsum_I, hsum_J] at hsum_pt
      rw [evalRisk_lossOf_eq, zero_add] at hup hlo_gt
      have hdiff_eval : (∑ i : Fin (n + 1), lossOf (reachAND G S i Λ u) (S i u) (Λ u) (V i u)) -
          (∑ i : Fin (n + 1), lossOf (reachAND G S i Γ u) (S i u) (Γ u) (V i u)) < 2 * Vmax u := by
        have h1 : (∑ i : Fin (n + 1), lossOf (reachAND G S i Λ u) (S i u) (Λ u) (V i u)) /
          ((n : ℝ) + 1) -
            (∑ i : Fin (n + 1), lossOf (reachAND G S i Γ u) (S i u) (Γ u) (V i u)) / ((n : ℝ) + 1) <
            2 * Vmax u / ((n : ℝ) + 1) := by linarith
        rw [← sub_div] at h1
        exact (div_lt_div_iff_of_pos_right hNpos).mp h1
      have hih_u := ih u (G.anc_lt hu)
      have hmul_le : Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
          reachAND G S i Λ u ∧ Λ u < S i u ∧ S i u ≤ Γ u)).card : ℝ) ≤
          2 * Vmax u + hOnePass G Vmin Vmax u := by linarith
      exact (le_div_iff₀' (hVmin_pos u)).mpr hmul_le
    exact mul_le_mul_of_nonneg_left (le_trans hcard_le (Finset.sum_le_sum heach_u)) (hVmax0 j)

/-- **Theorem A2 (`onePass_loo_risk_gt`)**: Exact tie-free `O(1/n)` tightness lower bound for
    `OnePass-DAG-MultiRisk` on AND-DAGs with explicit depth-width bound `2 Vmax_j (1 + R
    W_anc(j))^{d(j)} / (n+1)`. -/
theorem onePass_loo_risk_gt {m n : ℕ} (G : DAG m)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmin Vmax β : Fin m → ℝ} {R : ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmin : ∀ i j, lamMin j < S i j) (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ i j, Vmin j ≤ V i j)
    (hVmax : ∀ i j, V i j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hinj : ∀ j, Function.Injective (fun i => S i j))
    (hbud : ∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1)
    (hR : ∀ u, Vmax u / Vmin u ≤ R) (hR0 : 0 ≤ R) (j : Fin m) :
    β j - 2 * Vmax j * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j / ((n : ℝ) + 1) <
      (∑ i : Fin (n + 1),
        lossAND G S V i (onePassAlg G (Finset.univ.erase i) ((n : ℝ) +
          1) S V lamMin lamMax Vmax β) j) /
        ((n : ℝ) + 1) := by
  classical
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin i j)
  have hVmax0 : ∀ u, 0 ≤ Vmax u :=
    fun u => le_trans (hV0 ⟨0, Nat.succ_pos n⟩ u) (hVmax ⟨0, Nat.succ_pos n⟩ u)
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set Λ := lambdaLowerOnePass G S V lamMin lamMax β
  set Γ := gammaOnePass G S V lamMin lamMax Vmax β
  have hpt : ∀ i : Fin (n + 1),
      lossOf (reachAND G S i Γ j) (S i j) (Γ j) (V i j) -
        (if reachAND G S i Γ j ∧ ¬reachAND G S i Λ j then Vmax j else 0) ≤
      lossAND G S V i (onePassAlg G (Finset.univ.erase i) ((n : ℝ) +
        1) S V lamMin lamMax Vmax β) j := by
    intro i
    have hbr := onePass_lower_bracket G S V lamMin lamMax Vmax β hdom hV0 hVmax i
    have h1 : lossOf (reachAND G S i Λ j) (S i j) (Γ j) (V i j) ≤
        lossAND G S V i (onePassAlg G (Finset.univ.erase i) ((n : ℝ) +
          1) S V lamMin lamMax Vmax β) j :=
      lossOf_mono (hV0 i j) (reachAND_mono G fun u _ => (hbr u).1) (hbr j).2
    have h2 : lossOf (reachAND G S i Γ j) (S i j) (Γ j) (V i j) -
        (if reachAND G S i Γ j ∧ ¬reachAND G S i Λ j then Vmax j else 0) ≤
        lossOf (reachAND G S i Λ j) (S i j) (Γ j) (V i j) := by
      unfold lossOf
      by_cases hRΛ : reachAND G S i Λ j
      · have hRΓ : reachAND G S i Γ j :=
          reachAND_mono G (fun u _ => le_trans (hbr u).1 (hbr u).2) hRΛ
        simp [hRΛ, hRΓ]
      · by_cases hRΓ : reachAND G S i Γ j
        · simp only [hRΛ, hRΓ, not_false_eq_true, and_self, ↓reduceIte, false_and]
          split_ifs <;> linarith [hVmax i j, hVmax0 j]
        · simp [hRΛ, hRΓ]
    linarith
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
  rw [Finset.sum_sub_distrib] at hsum_ge
  have hsum_J : ∑ i : Fin (n + 1),
    (if reachAND G S i Γ j ∧ ¬reachAND G S i Λ j then Vmax j else 0) =
      Vmax j * ((Finset.univ.filter (fun i : Fin (n + 1) =>
        reachAND G S i Γ j ∧ ¬reachAND G S i Λ j)).card : ℝ) := by
    rw [← Finset.sum_filter]; simp [nsmul_eq_mul, mul_comm]
  rw [hsum_J] at hsum_ge
  have hnv := onePass_nonvacuity G hdom hSmin hSmax hVmin_pos hVmin hVmax hβ hbud j
  have hlo_gt : β j - 2 * Vmax j / ((n : ℝ) + 1) <
      (∑ i : Fin (n + 1), lossOf (reachAND G S i Γ j) (S i j) (Γ j) (V i j)) / ((n : ℝ) + 1) := by
    have hstep := eval_genInv_ge_of_tie_free (I := Finset.univ) (s := fun r => S r j)
      (w := fun r => iteZero (reachAND G S r Γ j) (V r j / ((n : ℝ) + 1)))
      (c := 0) (lamMin := lamMin j) (lamMax := lamMax j)
      (τ := β j - Vmax j / ((n : ℝ) + 1)) (Wmax := Vmax j / ((n : ℝ) + 1))
      (hdom j) (fun r₁ _ r₂ _ h => hinj j h)
      (fun r _ => iteZero_le_of_le (div_nonneg (hVmax0 j) (le_of_lt hNpos))
        (fun _ => div_le_div_of_nonneg_right (hVmax r j) (le_of_lt hNpos)))
      (div_nonneg (hVmax0 j) (le_of_lt hNpos))
      (by rw [← gammaOnePass_eq]; exact lt_of_lt_of_le hnv.1 hnv.2)
    rw [← gammaOnePass_eq, evalRisk_lossOf_eq, zero_add] at hstep
    have h2 : β j - 2 * Vmax j / ((n : ℝ) + 1) =
      β j - Vmax j / ((n : ℝ) + 1) - Vmax j / ((n : ℝ) + 1) := by ring
    linarith
  have hJ_le := onePass_jump_bound G hdom hSmin hSmax hVmin_pos hVmin hVmax hβ hinj hbud j
  have hh_closed := anc_recursion_closed_form G (c := 2) (by norm_num) hVmin_pos hVmax0 hR hR0
    (hOnePass_eq G Vmin Vmax) j
  have hdiv_ge := div_le_div_of_nonneg_right hsum_ge (le_of_lt hNpos)
  rw [sub_div] at hdiv_ge
  have hJ_div : Vmax j * ((Finset.univ.filter (fun i : Fin (n + 1) =>
      reachAND G S i Γ j ∧ ¬reachAND G S i Λ j)).card : ℝ) / ((n : ℝ) + 1) ≤
      2 * Vmax j * ((1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (le_trans hJ_le hh_closed) (le_of_lt hNpos)
  have hring : 2 * Vmax j / ((n : ℝ) + 1) +
      2 * Vmax j * ((1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) =
      2 * Vmax j * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j / ((n : ℝ) + 1) := by ring
  linarith

/-!
### Class II Recursive Monotone Gates, Theorem A3 (Exact IFF), & Theorem A4 (Depth-1 Refinement)
-/

/-- Recursive monotone Boolean gate family on a DAG `G`: each non-source node `j` combines
    parent reachability-and-pass bits `R_u ∧ (S_u ≤ lam_u)` via a monotone parent-local gate
    `phi j` satisfying `phi j (fun _ => true) = true`. -/
structure RecMonotoneGate {m : ℕ} (G : DAG m) where
  /-- Field `phi` of `RecMonotoneGate`. -/
  phi : Fin m → (Fin m → Bool) → Bool
  local_pa : ∀ j x y, (∀ u ∈ G.pa j, x u = y u) → phi j x = phi j y
  mono : ∀ j x y, (∀ u ∈ G.pa j, x u = true → y u = true) → phi j x = true → phi j y = true
  all_true : ∀ j, phi j (fun _ => true) = true

/-- Expanded ancestor Boolean reachability function `Ψ_j(x)` for a `RecMonotoneGate`. -/
def evalRecBool {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) (j : Fin m) (x : Fin m → Bool) : Bool :=
  if G.pa j = ∅ then true
  else Φ.phi j (fun u => if u < j then evalRecBool G Φ u x && x u else false)
termination_by j.val
decreasing_by assumption

lemma evalRecBool_eq {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) (j : Fin m) (x : Fin m → Bool) :
    evalRecBool G Φ j x =
      if G.pa j = ∅ then true
      else Φ.phi j (fun u => evalRecBool G Φ u x && x u) := by
  conv_lhs => rw [evalRecBool]
  split_ifs with hemp
  · rfl
  · refine Φ.local_pa j _ _ fun u hu => ?_
    simp [G.topo j u hu]

lemma evalRecBool_local_anc {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) (j : Fin m)
    {x y : Fin m → Bool} (h : ∀ u ∈ G.anc j, x u = y u) :
    evalRecBool G Φ j x = evalRecBool G Φ j y := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [evalRecBool_eq, evalRecBool_eq]
    split_ifs with hemp
    · rfl
    · refine Φ.local_pa j _ _ fun u hu => ?_
      have hrec : evalRecBool G Φ u x = evalRecBool G Φ u y :=
        ih u (G.topo j u hu) (fun w hw => h w (G.anc_trans hw (G.pa_subset_anc j hu)))
      rw [hrec, h u (G.pa_subset_anc j hu)]

lemma evalRecBool_mono {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) (j : Fin m)
    {x y : Fin m → Bool} (h : ∀ u ∈ G.anc j, x u = true → y u = true) :
    evalRecBool G Φ j x = true → evalRecBool G Φ j y = true := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [evalRecBool_eq, evalRecBool_eq]
    split_ifs with hemp
    · intro h1; exact h1
    · refine Φ.mono j _ _ fun u hu hux => ?_
      simp only [Bool.and_eq_true] at hux ⊢
      exact ⟨ih u (G.topo j u hu) (fun w hw => h w (G.anc_trans hw (G.pa_subset_anc j hu))) hux.1,
        h u (G.pa_subset_anc j hu) hux.2⟩

lemma evalRecBool_all_true {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) (j : Fin m) :
    evalRecBool G Φ j (fun _ => true) = true := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [evalRecBool_eq]
    split_ifs with hemp
    · rfl
    · conv_rhs => rw [← Φ.all_true j]
      refine Φ.local_pa j _ _ fun u hu => ?_
      simp [ih u (G.topo j u hu)]

/-- Recursive monotone reachability predicate `R_j(i, lam)` induced by `Φ`. -/
noncomputable def recReach {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    (S : ι → Fin m → ℝ) (i : ι) (lam : Fin m → ℝ) (j : Fin m) : Prop :=
  evalRecBool G Φ j (fun u => @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true

lemma recReach_mono {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    {S : ι → Fin m → ℝ} {i : ι} {lam₁ lam₂ : Fin m → ℝ} {j : Fin m}
    (hle : ∀ u ∈ G.anc j, lam₁ u ≤ lam₂ u) :
    recReach G Φ S i lam₁ j → recReach G Φ S i lam₂ j := by
  unfold recReach
  refine evalRecBool_mono G Φ j fun u hu hx => ?_
  simp only [decide_eq_true_eq] at hx ⊢
  exact le_trans hx (hle u hu)

lemma recReach_local_anc {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    {S : ι → Fin m → ℝ} {i : ι} {lam₁ lam₂ : Fin m → ℝ} {j : Fin m}
    (heq : ∀ u ∈ G.anc j, lam₁ u = lam₂ u) :
    recReach G Φ S i lam₁ j ↔ recReach G Φ S i lam₂ j := by
  unfold recReach
  rw [evalRecBool_local_anc G Φ j (fun u hu => by rw [heq u hu])]

/-- Generic `OnePass` algorithm evaluated on any `RecMonotoneGate` `Φ` (for Theorem A3 & A4). -/
noncomputable def onePassRecAlg {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    (I : Finset ι) (N : ℝ) (S V : ι → Fin m → ℝ)
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) : ℝ :=
  let lamPrev : Fin m → ℝ := fun u =>
    if u < j then onePassRecAlg G Φ I N S V lamMin lamMax Vmax β u else lamMin u
  genInv I (fun r => S r j)
    (fun r => iteZero (recReach G Φ S r lamPrev j) (V r j / N))
    (Vmax j / N) (lamMin j) (lamMax j) (β j)
termination_by j.val
decreasing_by assumption

lemma onePassRecAlg_eq {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    (I : Finset ι) (N : ℝ) (S V : ι → Fin m → ℝ)
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) :
    onePassRecAlg G Φ I N S V lamMin lamMax Vmax β j =
      genInv I (fun r => S r j)
        (fun r => iteZero (recReach G Φ S r (onePassRecAlg G Φ I N S V lamMin lamMax Vmax β) j)
          (V r j / N))
        (Vmax j / N) (lamMin j) (lamMax j) (β j) := by
  conv_lhs => rw [onePassRecAlg]
  refine congrArg (fun w => genInv I (fun r => S r j) w
    (Vmax j / N) (lamMin j) (lamMax j) (β j)) (funext fun r => ?_)
  exact iteZero_congr (recReach_local_anc G Φ fun u hu => by simp [G.anc_lt hu]) _

/-- Expanded ancestor Boolean function `Ψ_j` is conjunctive: equals `⋀_{u ∈ Q} x_u` for some `Q ⊆
anc j`. -/
def IsConjunctiveNode {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) (j : Fin m) : Prop :=
  ∃ Q : Finset (Fin m), Q ⊆ G.anc j ∧
    ∀ x : Fin m → Bool, evalRecBool G Φ j x = true ↔ ∀ u ∈ Q, x u = true

/-- Helper: if `w < u` and `evalRecBool u x = false` with `w ∉ {u}`, flipping `x u` leaves
    `evalRecBool v x` invariant for every `v`. -/
lemma evalRecBool_flip_inactive {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G)
    {x x' : Fin m → Bool} {u : Fin m}
    (hdiff : ∀ t : Fin m, t ≠ u → x' t = x t)
    (hinact : evalRecBool G Φ u x = false) (v : Fin m) :
    evalRecBool G Φ v x' = evalRecBool G Φ v x := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rw [evalRecBool_eq, evalRecBool_eq]
    split_ifs with hemp
    · rfl
    · refine Φ.local_pa v _ _ fun t ht => ?_
      have hrec : evalRecBool G Φ t x' = evalRecBool G Φ t x := ih t (G.topo v t ht)
      by_cases htu : t = u
      · subst htu; rw [hrec, hinact]; rfl
      · rw [hrec, hdiff t htu]

/-- Helper for Theorem A3 (3-point exact rational OR V-graph witness `W3a` on `Fin 3`):
    verifies `OnePass` fails with LOO risk `1 > 2/3` on `0 → 2 ← 1` with `OR`. -/
lemma or_vgraph_3pt_violation :
    let s0 : Fin 3 → ℝ := ![1, 2, 3]
    let s1 : Fin 3 → ℝ := ![2, 1, 1]
    let s2 : Fin 3 → ℝ := ![2, 1, 2]
    let v0 : Fin 3 → ℝ := ![0, 1, 1]
    let v1 : Fin 3 → ℝ := ![1, 1, 1]
    let v2 : Fin 3 → ℝ := ![1, 1, 1]
    let l0 : Fin 3 → ℝ := fun i =>
      genInv (Finset.univ.erase i) s0 (fun r => v0 r / 3) (1 / 3) 0 3 (2 / 3)
    let l1 : Fin 3 → ℝ := fun i =>
      genInv (Finset.univ.erase i) s1 (fun r => v1 r / 3) (1 / 3) 0 3 (2 / 3)
    let l2 : Fin 3 → ℝ := fun i =>
      genInv (Finset.univ.erase i) s2
        (fun r => iteZero (s0 r ≤ l0 i ∨ s1 r ≤ l1 i) (v2 r / 3)) (1 / 3) 0 3 (2 / 3)
    (2 / 3 : ℝ) < (∑ i : Fin 3, lossOf (s0 i ≤ l0 i ∨ s1 i ≤ l1 i) (s2 i) (l2 i) (v2 i)) / 3 := by
  intro s0 s1 s2 v0 v1 v2 l0 l1 l2
  have hl0_0 : l0 0 = 2 := by
    apply le_antisymm
    · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      simp [evalRisk, Fin.sum_univ_three, s0, v0]; norm_num
    · by_contra hlt; push Not at hlt
      have hIcc := genInv_mem_Icc (Finset.univ.erase (0 : Fin 3)) s0 (fun r => v0 r / 3) (1 / 3)
        (by norm_num : (0 : ℝ) ≤ 3) (2 / 3)
      have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (2 : ℝ) < 3))
      have h1 : (2 : ℝ) < 3 := by norm_num
      have hlt3 : l0 0 < 3 := lt_trans hlt h1
      simp only [evalRisk, Fin.sum_univ_three, Finset.sum_erase_eq_sub, Finset.mem_univ] at hev
      dsimp only [l0] at hlt hlt3
      have ha : s0 1 = 2 := rfl; have hb : s0 2 = 3 := rfl
      have h0 : s0 0 = 1 := rfl
      have hv1 : v0 1 = 1 := rfl; have hv2 : v0 2 = 1 := rfl; have hv0 : v0 0 = 0 := rfl
      rw [h0, ha, hb, hv0, hv1, hv2, ite_eq_left hlt, ite_eq_left hlt3] at hev
      split_ifs at hev <;> linarith
  have hl0_1 : l0 1 = 0 := by
    apply le_antisymm
    · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      simp [evalRisk, Fin.sum_univ_three, s0, v0]; norm_num
    · exact (genInv_mem_Icc _ _ _ _ (by norm_num : (0 : ℝ) ≤ 3) _).1
  have hl0_2 : l0 2 = 0 := by
    apply le_antisymm
    · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      simp [evalRisk, Fin.sum_univ_three, s0, v0]; norm_num
    · exact (genInv_mem_Icc _ _ _ _ (by norm_num : (0 : ℝ) ≤ 3) _).1
  have hl1_eq : ∀ i : Fin 3, l1 i = 1 := by
    intro i
    apply le_antisymm
    · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      fin_cases i <;> simp [evalRisk, Fin.sum_univ_three, s1, v1] <;> norm_num
    · by_contra hlt; push Not at hlt
      have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (1 : ℝ) < 3))
      have hall : ∀ r : Fin 3, l1 i < s1 r := fun r => by
        fin_cases r
        · exact lt_trans hlt (by norm_num [s1])
        · exact lt_of_lt_of_eq hlt (by norm_num [s1])
        · exact lt_of_lt_of_eq hlt (by norm_num [s1])
      have hsum : (∑ r ∈ Finset.univ.erase i, if l1 i < s1 r then v1 r / 3 else 0) = 2 / 3 := by
        have h1 : (∑ r ∈ Finset.univ.erase i, if l1 i < s1 r then v1 r / 3 else 0) =
            ∑ _r ∈ Finset.univ.erase i, (1 / 3 : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [ite_eq_left (hall r)]
          fin_cases r <;> norm_num [v1]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        norm_num
      unfold evalRisk at hev
      dsimp only [l1] at hsum
      rw [hsum] at hev
      linarith
  have hl2_0 : l2 0 ≤ 1 := by
    refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
    simp [evalRisk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three,
      iteZero, s0, s1, s2, v2, hl0_0, hl1_eq 0]; norm_num
  have hl2_1 : l2 1 ≤ 0 := by
    refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
    simp [evalRisk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three,
      iteZero, s0, s1, s2, v2, hl0_1, hl1_eq 1]; norm_num
  have hl2_2 : l2 2 ≤ 0 := by
    refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
    simp [evalRisk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three,
      iteZero, s0, s1, s2, v2, hl0_2, hl1_eq 2]; norm_num
  have hL0 : lossOf (s0 0 ≤ l0 0 ∨ s1 0 ≤ l1 0) (s2 0) (l2 0) (v2 0) = 1 := by
    unfold lossOf
    have hact : s0 0 ≤ l0 0 ∨ s1 0 ≤ l1 0 := Or.inl (by rw [hl0_0]; simp [s0])
    have hgt : l2 0 < s2 0 := lt_of_le_of_lt hl2_0 (by simp [s2])
    simp [hact, hgt, v2]
  have hL1 : lossOf (s0 1 ≤ l0 1 ∨ s1 1 ≤ l1 1) (s2 1) (l2 1) (v2 1) = 1 := by
    unfold lossOf
    have hact : s0 1 ≤ l0 1 ∨ s1 1 ≤ l1 1 := Or.inr (by rw [hl1_eq 1]; simp [s1])
    have hgt : l2 1 < s2 1 := lt_of_le_of_lt hl2_1 (by simp [s2])
    simp [hact, hgt, v2]
  have hL2 : lossOf (s0 2 ≤ l0 2 ∨ s1 2 ≤ l1 2) (s2 2) (l2 2) (v2 2) = 1 := by
    unfold lossOf
    have hact : s0 2 ≤ l0 2 ∨ s1 2 ≤ l1 2 := Or.inr (by rw [hl1_eq 2]; simp [s1])
    have hgt : l2 2 < s2 2 := lt_of_le_of_lt hl2_2 (by simp [s2])
    simp [hact, hgt, v2]
  rw [Fin.sum_univ_three, hL0, hL1, hL2]
  norm_num


end OnePassSection
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
