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

public import Papers.multirisk_dag.Part08

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 9)

Part 9 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section RefutationsAndSeparations

/-- **Prop E3b (`onePass_fails_direct_parent`)**: Exact 5-point separation on a Direct-Parent chain
    `0 → 1 → 2` with constant weights `V ≡ 1` and exact rational thresholds:
    `OnePass` yields LOO risk `≥ 2/5 > 1/5 = β_2` (FAIL!), whereas `MultiLevel` controls `≤ 1/5`. -/
theorem onePass_fails_direct_parent :
    let S : Fin 5 → Fin 3 → ℝ := ![![3, 1, 5], ![3, 4, 4], ![1, 1, 4], ![2, 2, 6], ![3, 4, 2]]
    let V : Fin 5 → Fin 3 → ℝ := fun _ _ => 1
    let lamMin : Fin 3 → ℝ := fun _ => 0
    let lamMax : Fin 3 → ℝ := fun _ => 10
    let Vmax : Fin 3 → ℝ := fun _ => 1
    let β : Fin 3 → ℝ := ![7 / 10, 2 / 5, 1 / 5]
    let A := dpChain3Act S
    let l0 : Fin 5 → ℝ := fun i =>
      genInv (Finset.univ.erase i) (fun r => S r 0) (fun r => V r 0 / 5) (1 / 5) 0 10 (β 0)
    let l1 : Fin 5 → ℝ := fun i =>
      genInv (Finset.univ.erase i) (fun r => S r 1)
        (fun r => iteZero (S r 0 ≤ l0 i) (V r 1 / 5)) (1 / 5) 0 10 (β 1)
    let l2 : Fin 5 → ℝ := fun i =>
      genInv (Finset.univ.erase i) (fun r => S r 2)
        (fun r => iteZero (S r 1 ≤ l1 i) (V r 2 / 5)) (1 / 5) 0 10 (β 2)
    (β 2 < (∑ i : Fin 5, lossOf (S i 1 ≤ l1 i) (S i 2) (l2 i) (V i 2)) / 5) ∧
    ((∑ i : Fin 5,
        let lamHat :=
          fun u => multiLevelAlg chain3DAG (Finset.univ.erase i) 5 S V A lamMin lamMax Vmax β u 1
        lossOf (A.act 2 i lamHat) (S i 2) (lamHat 2) (V i 2)) / 5 ≤ β 2) := by
  intro S V lamMin lamMax Vmax β A l0 l1 l2
  have hset0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by ext r; fin_cases r <;> simp
  have hset3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by ext r; fin_cases r <;> simp
  constructor
  · have hl0_0 : l0 0 = 2 := by
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset0];
          simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          S, V, β]; norm_num
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (2 : ℝ) < 10))
        have hlo :=
          evalRisk_ge_of_subset (Finset.univ.erase (0 : Fin 5)) ({1, 3, 4} : Finset (Fin 5))
          (fun r => S r 0) (fun r => V r 0 / 5) (1 / 5) (l0 0)
          (by rw [hset0]; intro r hr; simp at hr ⊢; tauto)
          (fun _ _ => by norm_num [V])
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact lt_of_lt_of_le hlt (by simp [S]; norm_num)
            · exact lt_of_lt_of_le hlt (by simp [-Matrix.cons_val, Matrix.cons_val_three, S])
            · exact lt_of_lt_of_le hlt (by
                simp [-Matrix.cons_val, Matrix.cons_val_four, S]; norm_num))
        have hsum : (1 / 5 : ℝ) + ∑ r ∈ ({1, 3, 4} : Finset (Fin 5)), V r 0 / 5 = 4 / 5 := by
          simp [V]; norm_num
        have hβ0 : β 0 = 7 / 10 := by simp [β]
        dsimp only [l0] at hlo
        linarith
    have hl1_0 : l1 0 = 1 := by
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset0];
          simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          hl0_0, iteZero, S, V, β]; norm_num
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (1 : ℝ) < 10))
        have hlo := evalRisk_ge_of_subset (Finset.univ.erase (0 : Fin 5)) ({2, 3} : Finset (Fin 5))
          (fun r => S r 1) (fun r => iteZero (S r 0 ≤ l0 0) (V r 1 / 5)) (1 / 5) (l1 0)
          (by rw [hset0]; intro r hr; simp at hr ⊢; tauto)
          (fun _ _ => by unfold iteZero; split_ifs <;> norm_num [V])
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact lt_of_lt_of_le hlt (by simp [-Matrix.cons_val, Matrix.cons_val_two, S])
            · exact lt_of_lt_of_le hlt (by
                simp [-Matrix.cons_val, Matrix.cons_val_three, S]))
        have hsum : (1 / 5 : ℝ) + ∑ r ∈ ({2, 3} : Finset (Fin 5)),
          iteZero (S r 0 ≤ l0 0) (V r 1 / 5) = 3 / 5 := by
          rw [hl0_0];
            simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, iteZero, S, V];
            norm_num
        have hβ1 : β 1 = 2 / 5 := by simp [β]
        dsimp only [l1] at hlo
        linarith
    have hl2_0 : l2 0 ≤ 4 := by
      refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      unfold evalRisk; rw [hset0]
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        hl1_0, iteZero, S, V, β]
    have hL0 : lossOf (S 0 1 ≤ l1 0) (S 0 2) (l2 0) (V 0 2) = 1 := by
      unfold lossOf
      have ha : S 0 1 ≤ l1 0 := by rw [hl1_0]; simp [S]
      have hb : l2 0 < S 0 2 := lt_of_le_of_lt hl2_0 (by simp [S]; norm_num)
      rw [ite_eq_left ⟨ha, hb⟩]
    have hl0_3 : l0 3 = 3 := by
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset3]
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_four, S, V, β]; norm_num
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (3 : ℝ) < 10))
        have hlo :=
          evalRisk_ge_of_subset (Finset.univ.erase (3 : Fin 5)) ({0, 1, 4} : Finset (Fin 5))
          (fun r => S r 0) (fun r => V r 0 / 5) (1 / 5) (l0 3)
          (by rw [hset3]; intro r hr; simp at hr ⊢; tauto)
          (fun _ _ => by norm_num [V])
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact lt_of_lt_of_le hlt (by simp [S])
            · exact lt_of_lt_of_le hlt (by simp [S])
            · exact lt_of_lt_of_le hlt (by simp [-Matrix.cons_val, Matrix.cons_val_four, S]))
        have hsum : (1 / 5 : ℝ) + ∑ r ∈ ({0, 1, 4} : Finset (Fin 5)), V r 0 / 5 = 4 / 5 := by
          simp [V]; norm_num
        have hβ0 : β 0 = 7 / 10 := by simp [β]
        dsimp only [l0] at hlo
        linarith
    have hl1_3 : l1 3 = 4 := by
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset3]
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_four, hl0_3, iteZero, S, V,
          β]; norm_num
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (4 : ℝ) < 10))
        have hlo := evalRisk_ge_of_subset (Finset.univ.erase (3 : Fin 5)) ({1, 4} : Finset (Fin 5))
          (fun r => S r 1) (fun r => iteZero (S r 0 ≤ l0 3) (V r 1 / 5)) (1 / 5) (l1 3)
          (by rw [hset3]; intro r hr; simp at hr ⊢; tauto)
          (fun _ _ => by unfold iteZero; split_ifs <;> norm_num [V])
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact lt_of_lt_of_le hlt (by simp [S])
            · exact lt_of_lt_of_le hlt (by simp [-Matrix.cons_val, Matrix.cons_val_four, S]))
        have hsum : (1 / 5 : ℝ) + ∑ r ∈ ({1, 4} : Finset (Fin 5)),
          iteZero (S r 0 ≤ l0 3) (V r 1 / 5) = 3 / 5 := by
          rw [hl0_3]; simp [-Matrix.cons_val, Matrix.cons_val_four, iteZero, S, V]; norm_num
        have hβ1 : β 1 = 2 / 5 := by simp [β]
        dsimp only [l1] at hlo
        linarith
    have hl2_3 : l2 3 ≤ 5 := by
      refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      unfold evalRisk; rw [hset3]
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_four, hl1_3, iteZero, S, V,
        β]; norm_num
    have hL3 : lossOf (S 3 1 ≤ l1 3) (S 3 2) (l2 3) (V 3 2) = 1 := by
      unfold lossOf
      have ha : S 3 1 ≤ l1 3 := by
        rw [hl1_3]; simp [-Matrix.cons_val, Matrix.cons_val_three, S]; norm_num
      have hb : l2 3 < S 3 2 := lt_of_le_of_lt hl2_3 (by
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S]; norm_num)
      rw [ite_eq_left ⟨ha, hb⟩]
    rw [Fin.sum_univ_five, hL0, hL3]
    have h1 :=
      lossOf_nonneg (act := S 1 1 ≤ l1 1) (s := S 1 2) (lam :=
      l2 1) (show (0 : ℝ) ≤ V 1 2 by norm_num [V])
    have h2 :=
      lossOf_nonneg (act := S 2 1 ≤ l1 2) (s := S 2 2) (lam :=
      l2 2) (show (0 : ℝ) ≤ V 2 2 by norm_num [V])
    have h4 :=
      lossOf_nonneg (act := S 4 1 ≤ l1 4) (s := S 4 2) (lam :=
      l2 4) (show (0 : ℝ) ≤ V 4 2 by norm_num [V])
    have hβ2 : β 2 = 1 / 5 := by simp [β]
    rw [hβ2]; linarith
  · have h := multiLevel_loo_risk_le chain3DAG (n := 4) (S := S) (V := V) A
      (lamMin := lamMin) (lamMax := lamMax) (Vmax := Vmax) (β := β)
      (fun _ => by norm_num [lamMin, lamMax])
      (fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [S, lamMax]; norm_num))
      (fun _ _ => by norm_num [V]) (fun _ _ => by norm_num [V, Vmax])
      (fun j => by fin_cases j <;> norm_num [β]) 2
    have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
    rw [h5] at h; exact h

/-- Depth-2 recursive OR DAG (`0 → 1`, `1 → 3 ← 2`, `D = 2`). -/
def depth2OrDAG : DAG 4 where
  pa := fun j => match j with
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {⟨0, by omega⟩}
    | ⟨2, _⟩ => ∅
    | ⟨3, _⟩ => {⟨1, by omega⟩, ⟨2, by omega⟩}
  topo := by
    intro j u hu
    fin_cases j
    · simp at hu
    · simp only [Finset.mem_singleton] at hu; subst hu; decide
    · simp at hu
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> decide

/-- Recursive OR gate family on `depth2OrDAG` (`phi 1 x = x 0`, `phi 3 x = x 1 || x 2`). -/
def depth2OrGate : RecMonotoneGate depth2OrDAG where
  phi := fun j x => match j with
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => x ⟨0, by omega⟩
    | ⟨2, _⟩ => true
    | ⟨3, _⟩ => x ⟨1, by omega⟩ || x ⟨2, by omega⟩
  local_pa := by
    intro j x y h
    fin_cases j
    · rfl
    · exact h ⟨0, by omega⟩ (by simp [depth2OrDAG])
    · rfl
    · dsimp only
      rw [h ⟨1, by omega⟩ (by simp [depth2OrDAG]), h ⟨2, by omega⟩ (by simp [depth2OrDAG])]
  mono := by
    intro j x y h hx
    fin_cases j
    · exact hx
    · exact h ⟨0, by omega⟩ (by simp [depth2OrDAG]) hx
    · exact hx
    · dsimp only at hx ⊢
      simp only [Bool.or_eq_true] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inl (h ⟨1, by omega⟩ (by simp [depth2OrDAG]) h1)
      · exact Or.inr (h ⟨2, by omega⟩ (by simp [depth2OrDAG]) h2)
  all_true := by intro j; fin_cases j <;> rfl

/-- **Prop E4 (`onePass_fails_depth2_const_V`)**: Sharp complement to Theorem A4:
    with CONSTANT unit weights `V ≡ 1`, `D = 2` is the exact minimal depth where `OnePass`
    fails on recursive monotone OR DAGs! On `depth2OrDAG` (`N = 4`, `V ≡ 1`, `β = (3/4, 3/4, 5/8,
    7/8)`),
    `OnePass` yields exact LOO risk `1 > 7/8 = β_3`, while `MultiLevel` controls `≤ 7/8`. -/
theorem onePass_fails_depth2_const_V :
    let S : Fin 4 → Fin 4 → ℝ := ![![2, 4, 4, 4], ![2, 2, 4, 2], ![1, 2, 5, 5], ![2, 4, 4, 2]]
    let V : Fin 4 → Fin 4 → ℝ := fun _ _ => 1
    let lamMin : Fin 4 → ℝ := fun _ => 0
    let lamMax : Fin 4 → ℝ := fun _ => 6
    let Vmax : Fin 4 → ℝ := fun _ => 1
    let β : Fin 4 → ℝ := ![3 / 4, 3 / 4, 5 / 8, 7 / 8]
    let A : MonotoneActivation depth2OrDAG (Fin 4) :=
      { actSet := fun j i => {lam | recReach depth2OrDAG depth2OrGate S i lam j}
        local_anc := fun _ _ _ _ h => recReach_local_anc depth2OrDAG depth2OrGate h
        mono := fun _ _ _ _ h => recReach_mono depth2OrDAG depth2OrGate h }
    (β 3 < (∑ i : Fin 4,
      let lamHat :=
        onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase i) 4 S V lamMin lamMax Vmax β
      lossOf (recReach depth2OrDAG depth2OrGate S i lamHat 3) (S i 3) (lamHat 3) (V i 3)) / 4) ∧
    ((∑ i : Fin 4,
      let lamHat :=
        fun u => multiLevelAlg depth2OrDAG (Finset.univ.erase i) 4 S V A lamMin lamMax Vmax β u 1
      lossOf (A.act 3 i lamHat) (S i 3) (lamHat 3) (V i 3)) / 4 ≤ β 3) := by
  intro S V lamMin lamMax Vmax β A
  have hR0 : ∀ i lam, recReach depth2OrDAG depth2OrGate S i lam 0 ↔ True := fun i lam => by
    unfold recReach; rw [evalRecBool_eq]; simp [depth2OrDAG]
  have hR1 : ∀ i lam, recReach depth2OrDAG depth2OrGate S i lam 1 ↔ S i 0 ≤ lam 0 := fun i lam => by
    unfold recReach; rw [evalRecBool_eq]
    have hne : depth2OrDAG.pa 1 ≠ ∅ := by simp [depth2OrDAG]
    rw [ite_eq_right hne]
    change (evalRecBool depth2OrDAG depth2OrGate 0 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) &&
      @decide (S i 0 ≤ lam 0) (Classical.propDecidable _)) = true ↔ _
    have h0 :
      evalRecBool depth2OrDAG depth2OrGate 0 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true := by
      rw [evalRecBool_eq]; simp [depth2OrDAG]
    rw [h0]; simp [decide_eq_true_eq]
  have hR2 : ∀ i lam, recReach depth2OrDAG depth2OrGate S i lam 2 ↔ True := fun i lam => by
    unfold recReach; rw [evalRecBool_eq]; simp [depth2OrDAG]
  have hR3 : ∀ i lam, recReach depth2OrDAG depth2OrGate S i lam 3 ↔
      ((S i 0 ≤ lam 0 ∧ S i 1 ≤ lam 1) ∨ S i 2 ≤ lam 2) := fun i lam => by
    unfold recReach; rw [evalRecBool_eq]
    have hne : depth2OrDAG.pa 3 ≠ ∅ := by simp [depth2OrDAG]
    rw [ite_eq_right hne]
    change ((evalRecBool depth2OrDAG depth2OrGate 1 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) &&
        @decide (S i 1 ≤ lam 1) (Classical.propDecidable _)) ||
      (evalRecBool depth2OrDAG depth2OrGate 2 (fun u =>
        @decide (S i u ≤ lam u) (Classical.propDecidable _)) &&
        @decide (S i 2 ≤ lam 2) (Classical.propDecidable _))) = true ↔ _
    have h1 :
      evalRecBool depth2OrDAG depth2OrGate 1 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) =
        @decide (S i 0 ≤ lam 0) (Classical.propDecidable _) := by
      rw [evalRecBool_eq]
      have hne1 : depth2OrDAG.pa 1 ≠ ∅ := by simp [depth2OrDAG]
      rw [ite_eq_right hne1]
      change (evalRecBool depth2OrDAG depth2OrGate 0 (fun u =>
        @decide (S i u ≤ lam u) (Classical.propDecidable _)) &&
        @decide (S i 0 ≤ lam 0) (Classical.propDecidable _)) = _
      have h0 :
        evalRecBool depth2OrDAG depth2OrGate 0 (fun u =>
        @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true := by
        rw [evalRecBool_eq]; simp [depth2OrDAG]
      rw [h0]; simp
    have h2 :
      evalRecBool depth2OrDAG depth2OrGate 2 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true := by
      rw [evalRecBool_eq]; simp [depth2OrDAG]
    rw [h1, h2]
    simp [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · -- Prove L_3(i) = 1 for all i : Fin 4!
    have hfin4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := fun j => by fin_cases j <;> simp
    have hset0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by ext r; fin_cases r <;> simp
    have hset1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by ext r; fin_cases r <;> simp
    have hset2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by ext r; fin_cases r <;> simp
    have hset3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by ext r; fin_cases r <;> simp
    set L : Fin 4 → Fin 4 → ℝ := fun i =>
      onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase i) 4 S V lamMin lamMax Vmax β
    have hL2_eq : ∀ i : Fin 4, L i 2 = 4 := by
      intro i
      apply le_antisymm
      · dsimp only [L]; rw [onePassRecAlg_eq]
        refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
        unfold evalRisk
        have hw : ∀ r, iteZero (recReach depth2OrDAG depth2OrGate S r
            (onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase i) 4 S V lamMin lamMax Vmax
              β) 2) (V r 2 / 4) = 1 / 4 := fun r => by
          rw [iteZero_congr (hR2 r _)]; unfold iteZero; rw [ite_eq_left trivial]
        have hsum_eq : (∑ r ∈ Finset.univ.erase i, if (4 : ℝ) < S r 2 then
            iteZero (recReach depth2OrDAG depth2OrGate S r
              (onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase i) 4 S V lamMin lamMax
                Vmax β) 2) (V r 2 / 4) else 0) =
            ∑ r ∈ Finset.univ.erase i, if (4 : ℝ) < S r 2 then (1 / 4 : ℝ) else 0 :=
          Finset.sum_congr rfl fun r _ => by rw [hw r]
        rw [hsum_eq]
        have hβ2 : β 2 = 5 / 8 := by simp [β]
        rw [hβ2]; dsimp only [Vmax]
        rcases hfin4 i with rfl | rfl | rfl | rfl
        · rw [hset0]; simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S];
            norm_num
        · rw [hset1]; simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S];
            norm_num
        · rw [hset2]; simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S];
            norm_num
        · rw [hset3]; simp [-Matrix.cons_val, Matrix.cons_val_two, S]; norm_num
      · by_contra hlt; push Not at hlt
        have hev : evalRisk (Finset.univ.erase i) (fun r => S r 2)
            (fun r => iteZero (recReach depth2OrDAG depth2OrGate S r (L i) 2) (V r 2 / 4))
            (Vmax 2 / 4) (L i 2) ≤ β 2 := by
          dsimp only [L] at hlt ⊢; rw [onePassRecAlg_eq] at hlt ⊢
          exact eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num [lamMax]))
        unfold evalRisk at hev
        have hall : ∀ r ∈ Finset.univ.erase i,
            (if L i 2 <
              S r 2 then iteZero (recReach depth2OrDAG depth2OrGate S r (L i) 2) (V r 2 /
              4) else 0) = 1 / 4 := by
          intro r _
          have hr : L i 2 < S r 2 := lt_of_lt_of_le hlt (by
            rcases hfin4 r with rfl | rfl | rfl | rfl
            · simp [-Matrix.cons_val, Matrix.cons_val_two, S]
            · simp [-Matrix.cons_val, Matrix.cons_val_two, S]
            · simp [-Matrix.cons_val, Matrix.cons_val_two, S]; norm_num
            · simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S])
          rw [ite_eq_left hr, iteZero_congr (hR2 r _)]; unfold iteZero; rw [ite_eq_left trivial]
        rw [Finset.sum_congr rfl hall, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at hev
        simp [Vmax, β] at hev; norm_num at hev
    have hL0_ne2 : ∀ i : Fin 4, i ≠ 2 → L i 0 ≤ 1 := by
      intro i hi
      dsimp only [L]; rw [onePassRecAlg_eq]
      refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
      unfold evalRisk
      have hw : ∀ r, iteZero (recReach depth2OrDAG depth2OrGate S r
          (onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase i) 4 S V lamMin lamMax Vmax β)
            0) (V r 0 / 4) = 1 / 4 := fun r => by
        rw [iteZero_congr (hR0 r _)]; unfold iteZero; rw [ite_eq_left trivial]
      have hsum_eq : (∑ r ∈ Finset.univ.erase i, if (1 : ℝ) < S r 0 then
          iteZero (recReach depth2OrDAG depth2OrGate S r
            (onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase i) 4 S V lamMin lamMax Vmax
              β) 0) (V r 0 / 4) else 0) =
          ∑ r ∈ Finset.univ.erase i, if (1 : ℝ) < S r 0 then (1 / 4 : ℝ) else 0 :=
        Finset.sum_congr rfl fun r _ => by rw [hw r]
      rw [hsum_eq]
      have hβ0 : β 0 = 3 / 4 := by simp [β]
      rw [hβ0]; dsimp only [Vmax]
      rcases hfin4 i with rfl | rfl | rfl | rfl
      · rw [hset0]; simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S];
          norm_num
      · rw [hset1]; simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S];
          norm_num
      · exact absurd rfl hi
      · rw [hset3]; simp [-Matrix.cons_val, Matrix.cons_val_two, S]; norm_num
    have hL1_ne2 : ∀ i : Fin 4, i ≠ 2 → L i 1 = 0 := by
      intro i hi
      have h0le := hL0_ne2 i hi
      apply le_antisymm
      · dsimp only [L]; rw [onePassRecAlg_eq]
        refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
        unfold evalRisk
        have hle1 : (∑ r ∈ Finset.univ.erase i,
            if (0 : ℝ) <
              S r 1 then iteZero (recReach depth2OrDAG depth2OrGate S r (L i) 1) (V r 1 /
              4) else 0) ≤
            ∑ r ∈ Finset.univ.erase i, iteZero (S r 0 ≤ 1) (1 / 4) := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs
          · rw [iteZero_congr (hR1 r _)]
            exact iteZero_le_of_le (by unfold iteZero; split_ifs <;> norm_num) fun hr => by
              unfold iteZero; rw [ite_eq_left (le_trans hr h0le)]
          · unfold iteZero; split_ifs <;> norm_num
        have hsum_eq : (∑ r ∈ Finset.univ.erase i, iteZero (S r 0 ≤ 1) (1 / 4 : ℝ)) = 1 / 4 := by
          rcases hfin4 i with rfl | rfl | rfl | rfl
          · rw [hset0];
              simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, iteZero, S]
          · rw [hset1];
              simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, iteZero, S]
          · exact absurd rfl hi
          · rw [hset3]; simp [-Matrix.cons_val, Matrix.cons_val_two, iteZero, S]
        have hβ1 : β 1 = 3 / 4 := by simp [β]
        dsimp only [L] at hle1
        simp only [Vmax, hβ1]; linarith
      · dsimp only [L]; rw [onePassRecAlg_eq];
          exact (genInv_mem_Icc _ _ _ _ (by norm_num [lamMin, lamMax]) _).1
    have hL3_ne2 : ∀ i : Fin 4, i ≠ 2 → L i 3 = 0 := by
      intro i hi
      have h0le := hL0_ne2 i hi
      have h1eq := hL1_ne2 i hi
      have h2eq := hL2_eq i
      apply le_antisymm
      · dsimp only [L]; rw [onePassRecAlg_eq]
        refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
        unfold evalRisk
        have hle2 : (∑ r ∈ Finset.univ.erase i,
            if (0 : ℝ) <
              S r 3 then iteZero (recReach depth2OrDAG depth2OrGate S r (L i) 3) (V r 3 /
              4) else 0) ≤
            ∑ r ∈ Finset.univ.erase i, iteZero ((S r 0 ≤ 1 ∧ S r 1 ≤ 0) ∨ S r 2 ≤ 4) (1 / 4) := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs
          · rw [iteZero_congr (hR3 r _)]
            exact iteZero_le_of_le (by unfold iteZero; split_ifs <;> norm_num) fun hr => by
              unfold iteZero
              have hcond : (S r 0 ≤ 1 ∧ S r 1 ≤ 0) ∨ S r 2 ≤ 4 := by
                rcases hr with ⟨ha, hb⟩ | hc
                · exact Or.inl ⟨le_trans ha h0le, by linarith⟩
                · exact Or.inr (by linarith)
              rw [ite_eq_left hcond]
          · unfold iteZero; split_ifs <;> norm_num
        have hsum_eq :
          (∑ r ∈ Finset.univ.erase i, iteZero ((S r 0 ≤ 1 ∧ S r 1 ≤ 0) ∨ S r 2 ≤ 4) (1 / 4 : ℝ)) =
          1 / 2 := by
          rcases hfin4 i with rfl | rfl | rfl | rfl
          · rw [hset0];
              simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, iteZero, S];
              norm_num
          · rw [hset1];
              simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, iteZero, S];
              norm_num
          · exact absurd rfl hi
          · rw [hset3]; simp [-Matrix.cons_val, Matrix.cons_val_two, iteZero, S]; norm_num
        have hβ3 : β 3 = 7 / 8 := by simp [β]
        dsimp only [L] at hle2
        simp only [Vmax, hβ3]; linarith
      · dsimp only [L]; rw [onePassRecAlg_eq];
          exact (genInv_mem_Icc _ _ _ _ (by norm_num [lamMin, lamMax]) _).1
    have hLoss_ne2 : ∀ i : Fin 4, i ≠ 2 →
      lossOf (recReach depth2OrDAG depth2OrGate S i (L i) 3) (S i 3) (L i 3) (V i 3) = 1 := by
      intro i hi
      rw [lossOf_congr (hR3 i _), hL2_eq i, hL3_ne2 i hi]
      unfold lossOf
      have hact : (S i 0 ≤ L i 0 ∧ S i 1 ≤ L i 1) ∨ S i 2 ≤ 4 :=
        Or.inr (by
          rcases hfin4 i with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | simp
          [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S])
      have hgt : (0 : ℝ) < S i 3 := by
        rcases hfin4 i with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | simp
          [-Matrix.cons_val, Matrix.cons_val_three, S]
      rw [ite_eq_left ⟨hact, hgt⟩]
    -- Now i = 2:
    have hL0_2 : L 2 0 = 2 := by
      apply le_antisymm
      · dsimp only [L]; rw [onePassRecAlg_eq]
        refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
        unfold evalRisk; rw [hset2]; simp [-Matrix.cons_val, Matrix.cons_val_three, S, Vmax, β];
          norm_num
      · by_contra hlt; push Not at hlt
        have hev : evalRisk (Finset.univ.erase 2) (fun r => S r 0)
            (fun r => iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 0) (V r 0 / 4))
            (Vmax 0 / 4) (L 2 0) ≤ β 0 := by
          dsimp only [L] at hlt ⊢; rw [onePassRecAlg_eq] at hlt ⊢
          exact eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num [lamMax]))
        have hlo :=
          evalRisk_ge_of_subset (Finset.univ.erase (2 : Fin 4)) (Finset.univ.erase (2 : Fin 4))
          (fun r => S r 0) (fun r =>
            iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 0) (V r 0 / 4)) (Vmax 0 /
            4) (L 2 0)
          Finset.Subset.rfl
          (fun _ _ => by unfold iteZero; split_ifs <;> norm_num [V])
          (fun r hr => by
            rw [hset2] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> exact lt_of_lt_of_le hlt (by
              simp [-Matrix.cons_val, Matrix.cons_val_three, S]))
        have hsum : Vmax 0 / 4 + ∑ r ∈ Finset.univ.erase (2 : Fin 4),
            iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 0) (V r 0 / 4) = 1 := by
          have hw : ∀ r ∈ Finset.univ.erase (2 : Fin 4),
              iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 0) (V r 0 / 4) = 1 / 4 :=
                fun r _ => by
            rw [iteZero_congr (hR0 r _)]; unfold iteZero; rw [ite_eq_left trivial]
          rw [Finset.sum_congr rfl hw, hset2]; simp [Vmax]; norm_num
        have hβ0 : β 0 = 3 / 4 := by simp [β]
        linarith
    have hL1_2 : L 2 1 = 2 := by
      apply le_antisymm
      · dsimp only [L]; rw [onePassRecAlg_eq]
        refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
        unfold evalRisk
        have hw : ∀ r ∈ Finset.univ.erase (2 : Fin 4),
            iteZero (recReach depth2OrDAG depth2OrGate S r
              (onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase (2 :
                Fin 4)) 4 S V lamMin lamMax Vmax β) 1)
              (V r 1 / 4) = 1 / 4 := by
          intro r hr
          rw [iteZero_congr (hR1 r _)]
          have h0eq :
            onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase (2 :
            Fin 4)) 4 S V lamMin lamMax Vmax β 0 = 2 := hL0_2
          rw [h0eq]; unfold iteZero
          have hsr : S r 0 ≤ 2 := by
            rw [hset2] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> simp [-Matrix.cons_val, Matrix.cons_val_three, S]
          rw [ite_eq_left hsr]
        have hsum_eq : (∑ r ∈ Finset.univ.erase (2 : Fin 4), if (2 : ℝ) < S r 1 then
            iteZero (recReach depth2OrDAG depth2OrGate S r
              (onePassRecAlg depth2OrDAG depth2OrGate (Finset.univ.erase (2 :
                Fin 4)) 4 S V lamMin lamMax Vmax β) 1)
              (V r 1 / 4) else 0) =
            ∑ r ∈ Finset.univ.erase (2 : Fin 4), if (2 : ℝ) < S r 1 then (1 / 4 : ℝ) else 0 :=
          Finset.sum_congr rfl fun r hr => by rw [hw r hr]
        rw [hsum_eq, hset2]
        have hβ1 : β 1 = 3 / 4 := by simp [β]
        rw [hβ1]; simp [-Matrix.cons_val, Matrix.cons_val_three, S, Vmax]; norm_num
      · by_contra hlt; push Not at hlt
        have hev : evalRisk (Finset.univ.erase 2) (fun r => S r 1)
            (fun r => iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 1) (V r 1 / 4))
            (Vmax 1 / 4) (L 2 1) ≤ β 1 := by
          dsimp only [L] at hlt ⊢; rw [onePassRecAlg_eq] at hlt ⊢
          exact eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num [lamMax]))
        have hlo :=
          evalRisk_ge_of_subset (Finset.univ.erase (2 : Fin 4)) (Finset.univ.erase (2 : Fin 4))
          (fun r => S r 1) (fun r =>
            iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 1) (V r 1 / 4)) (Vmax 1 /
            4) (L 2 1)
          Finset.Subset.rfl
          (fun _ _ => by unfold iteZero; split_ifs <;> norm_num [V])
          (fun r hr => by
            rw [hset2] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact lt_of_lt_of_le hlt (by simp [S]; norm_num)
            · exact lt_of_lt_of_le hlt (by simp [S])
            · exact lt_of_lt_of_le hlt (by
                simp [-Matrix.cons_val, Matrix.cons_val_three, S]; norm_num))
        have hsum : Vmax 1 / 4 + ∑ r ∈ Finset.univ.erase (2 : Fin 4),
            iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 1) (V r 1 / 4) = 1 := by
          have hw : ∀ r ∈ Finset.univ.erase (2 : Fin 4),
              iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 1) (V r 1 / 4) = 1 / 4 :=
                fun r hr => by
            rw [iteZero_congr (hR1 r _), hL0_2]; unfold iteZero
            have hs0 : S r 0 ≤ 2 := by
              rw [hset2] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl <;> simp [-Matrix.cons_val, Matrix.cons_val_three, S]
            rw [ite_eq_left hs0]
          rw [Finset.sum_congr rfl hw, hset2]; simp [Vmax]; norm_num
        have hβ1 : β 1 = 3 / 4 := by simp [β]
        linarith
    have hL3_2 : L 2 3 ≤ 2 := by
      dsimp only [L]; rw [onePassRecAlg_eq]
      refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
      unfold evalRisk
      have hle : (∑ r ∈ Finset.univ.erase (2 : Fin 4),
          if (2 : ℝ) <
            S r 3 then iteZero (recReach depth2OrDAG depth2OrGate S r (L 2) 3) (V r 3 / 4) else 0) ≤
          ∑ r ∈ Finset.univ.erase (2 : Fin 4), if (2 : ℝ) < S r 3 then (1 / 4 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun r _ => ?_
        split_ifs
        · unfold iteZero; split_ifs <;> norm_num [V]
        · exact le_rfl
      have hval :
        (∑ r ∈ Finset.univ.erase (2 : Fin 4), if (2 : ℝ) < S r 3 then (1 / 4 : ℝ) else 0) =
        1 / 4 := by
        rw [hset2]; simp [-Matrix.cons_val, Matrix.cons_val_three, S]; norm_num
      have hβ3 : β 3 = 7 / 8 := by simp [β]
      have hVmax3 : Vmax 3 = 1 := rfl
      dsimp only [L] at hle
      rw [hVmax3, hβ3]; linarith
    have hLoss_2 : lossOf (recReach depth2OrDAG depth2OrGate S 2 (L 2) 3) (S 2 3) (L 2 3) (V 2 3) =
      1 := by
      rw [lossOf_congr (hR3 2 _), hL0_2, hL1_2]
      unfold lossOf
      have hact : (S 2 0 ≤ 2 ∧ S 2 1 ≤ 2) ∨ S 2 2 ≤ L 2 2 :=
        Or.inl ⟨by simp [-Matrix.cons_val, Matrix.cons_val_two, S],
          by simp [-Matrix.cons_val, Matrix.cons_val_two, S]⟩
      have hgt : L 2 3 < S 2 3 := lt_of_le_of_lt hL3_2 (by
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S]; norm_num)
      rw [ite_eq_left ⟨hact, hgt⟩]
    change β 3 <
      (∑ i : Fin 4,
      lossOf (recReach depth2OrDAG depth2OrGate S i (L i) 3) (S i 3) (L i 3) (V i 3)) / 4
    rw [Fin.sum_univ_four, hLoss_ne2 0 (by decide), hLoss_ne2 1 (by
      decide), hLoss_2, hLoss_ne2 3 (by decide)]
    simp [β]; norm_num
  · have h := multiLevel_loo_risk_le depth2OrDAG (n := 3) (S := S) (V := V) A
      (lamMin := lamMin) (lamMax := lamMax) (Vmax := Vmax) (β := β)
      (fun _ => by norm_num [lamMin, lamMax])
      (fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [S, lamMax]; norm_num))
      (fun _ _ => by norm_num [V]) (fun _ _ => by norm_num [V, Vmax])
      (fun j => by fin_cases j <;> (simp [β]; norm_num)) 3
    have h4' : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
    rw [h4'] at h; exact h

/-- Parametric score matrix for Prop E5 (`N = 20 * m₀`, `m₀ ≥ 2`) on the 3-node Direct-Parent chain:
    - Block `L` (`i < 9 m₀`): `S_0, S_1, S_2 ∈ (1, 2)`
    - Block `H` (`9 m₀ ≤ i < 12 m₀`): `S_0 ∈ (2, 3)`, `S_1 ∈ (7, 8)`, `S_2 ∈ (3, 4)`
    - Block `A` (`12 m₀ ≤ i < 20 m₀`): `S_0 ∈ (7, 8)`, `S_1 ∈ (4, 5)`, `S_2 ∈ (7, 8)`. -/
noncomputable def e5Score (m₀ : ℕ) (i : Fin (20 * m₀)) (j : Fin 3) : ℝ :=
  if i.val < 9 * m₀ then
    1 + ((i.val : ℝ) + 1) / (9 * (m₀ : ℝ) + 1)
  else if i.val < 12 * m₀ then
    match j with
    | ⟨0, _⟩ => 2 + (((i.val - 9 * m₀ : ℕ) : ℝ) + 1) / (3 * (m₀ : ℝ) + 1)
    | ⟨1, _⟩ => 7 + (((i.val - 9 * m₀ : ℕ) : ℝ) + 1) / (3 * (m₀ : ℝ) + 1)
    | ⟨2, _⟩ => 3 + (((i.val - 9 * m₀ : ℕ) : ℝ) + 1) / (3 * (m₀ : ℝ) + 1)
  else
    match j with
    | ⟨0, _⟩ => 7 + (((i.val - 12 * m₀ : ℕ) : ℝ) + 1) / (8 * (m₀ : ℝ) + 1)
    | ⟨1, _⟩ => 4 + (((i.val - 12 * m₀ : ℕ) : ℝ) + 1) / (8 * (m₀ : ℝ) + 1)
    | ⟨2, _⟩ => 7 + (((i.val - 12 * m₀ : ℕ) : ℝ) + 1) / (8 * (m₀ : ℝ) + 1)

/-- Auxiliary definition `e5Beta`. -/
noncomputable def e5Beta (m₀ : ℕ) : Fin 3 → ℝ :=
  ![(8 * (m₀ : ℝ) + 2) / (20 * (m₀ : ℝ)), (3 * (m₀ : ℝ) + 1) / (20 * (m₀ : ℝ)), 3 / 10]

lemma e5_ranges (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
    (∀ i : Fin (20 * m₀), i.val < 9 * m₀ → ∀ j : Fin 3, 1 < e5Score m₀ i j ∧ e5Score m₀ i j < 2) ∧
    (∀ i : Fin (20 * m₀), 9 * m₀ ≤ i.val → i.val < 12 * m₀ →
      (2 < e5Score m₀ i 0 ∧ e5Score m₀ i 0 < 3) ∧
      (7 < e5Score m₀ i 1 ∧ e5Score m₀ i 1 < 8) ∧
      (3 < e5Score m₀ i 2 ∧ e5Score m₀ i 2 < 4)) ∧
    (∀ i : Fin (20 * m₀), 12 * m₀ ≤ i.val →
      (7 < e5Score m₀ i 0 ∧ e5Score m₀ i 0 < 8) ∧
      (4 < e5Score m₀ i 1 ∧ e5Score m₀ i 1 < 5) ∧
      (7 < e5Score m₀ i 2 ∧ e5Score m₀ i 2 < 8)) ∧
    ((Finset.univ.filter (fun r : Fin (20 * m₀) => 12 * m₀ ≤ r.val)).card = 8 * m₀) ∧
    ((Finset.univ.filter (fun r : Fin (20 * m₀) => 9 * m₀ ≤ r.val ∧ r.val < 12 * m₀)).card =
      3 * m₀) := by
  have hm₀R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hfrac_L : ∀ i : Fin (20 * m₀), i.val < 9 * m₀ →
      0 < ((i.val : ℝ) + 1) / (9 * (m₀ : ℝ) + 1) ∧ ((i.val : ℝ) + 1) / (9 * (m₀ : ℝ) + 1) < 1 := by
    intro i hi
    have hiR : (i.val : ℝ) + 1 ≤ 9 * (m₀ : ℝ) := by exact_mod_cast hi
    exact ⟨div_pos (by positivity) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hfrac_H : ∀ i : Fin (20 * m₀), 9 * m₀ ≤ i.val → i.val < 12 * m₀ →
      0 < (((i.val - 9 * m₀ : ℕ) : ℝ) + 1) / (3 * (m₀ : ℝ) + 1) ∧
      (((i.val - 9 * m₀ : ℕ) : ℝ) + 1) / (3 * (m₀ : ℝ) + 1) < 1 := by
    intro i h1 h2
    have hdiff : i.val - 9 * m₀ < 3 * m₀ := by omega
    have hiR : ((i.val - 9 * m₀ : ℕ) : ℝ) + 1 ≤ 3 * (m₀ : ℝ) := by exact_mod_cast hdiff
    exact ⟨div_pos (by positivity) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hfrac_A : ∀ i : Fin (20 * m₀), 12 * m₀ ≤ i.val →
      0 < (((i.val - 12 * m₀ : ℕ) : ℝ) + 1) / (8 * (m₀ : ℝ) + 1) ∧
      (((i.val - 12 * m₀ : ℕ) : ℝ) + 1) / (8 * (m₀ : ℝ) + 1) < 1 := by
    intro i h1
    have hdiff : i.val - 12 * m₀ < 8 * m₀ := by have := i.isLt; omega
    have hiR : ((i.val - 12 * m₀ : ℕ) : ℝ) + 1 ≤ 8 * (m₀ : ℝ) := by exact_mod_cast hdiff
    exact ⟨div_pos (by positivity) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j; dsimp only [e5Score]; rw [ite_eq_left hi]; have :=
      hfrac_L i hi; exact ⟨by linarith, by linarith⟩
  · intro i h1 h2; have := hfrac_H i h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [e5Score]; rw [ite_eq_right (by omega), ite_eq_left h2]
      exact ⟨by linarith, by linarith⟩)
  · intro i h1; have := hfrac_A i h1
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [e5Score]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨by linarith, by linarith⟩)
  · have hbij : (Finset.univ.filter (fun r : Fin (20 * m₀) => 12 * m₀ ≤ r.val)).card =
        (Finset.univ : Finset (Fin (8 * m₀))).card := by
      refine Finset.card_bij (fun (r : Fin (20 * m₀)) hr =>
          (⟨r.val - 12 * m₀, by have h1 := (Finset.mem_filter.mp hr).2; have h2 := r.isLt; omega⟩ :
            Fin (8 * m₀)))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
          have hval : r₁.val - 12 * m₀ = r₂.val - 12 * m₀ := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun k _ => ⟨⟨12 * m₀ + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  · have hbij :
      (Finset.univ.filter (fun r : Fin (20 * m₀) => 9 * m₀ ≤ r.val ∧ r.val < 12 * m₀)).card =
        (Finset.univ : Finset (Fin (3 * m₀))).card := by
      refine Finset.card_bij (fun (r : Fin (20 * m₀)) hr =>
          (⟨r.val - 9 * m₀, by have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (3 * m₀)))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
          have hval : r₁.val - 9 * m₀ = r₂.val - 9 * m₀ := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun k _ => ⟨⟨9 * m₀ + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma e5_lam02_le_three (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (i : Fin (20 * m₀)) :
    multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
      (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
      (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 0 2 ≤ 3 := by
  have ⟨hL_range, hH_range, _, hcardA, _⟩ := e5_ranges m₀ hm₀
  have hm₀R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < ((20 * m₀ : ℕ) : ℝ) := by push_cast; linarith
  have hNcast : ((20 * m₀ : ℕ) : ℝ) = 20 * (m₀ : ℝ) := by push_cast; ring
  set blkA : Finset (Fin (20 * m₀)) := Finset.univ.filter (fun r => 12 * m₀ ≤ r.val)
  dsimp only [multiLevelAlg]; rw [signedEvenAlg_eq]
  refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
  rw [evalRisk_lossOf_eq, zero_add]
  have hsub : (∑ r ∈ Finset.univ.erase i,
      lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 0 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (2 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 2)))
        (e5Score m₀ r 0) 3 1) ≤ (blkA.card : ℝ) := by
    have hle : (∑ r ∈ Finset.univ.erase i,
        lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 0 r
          (fun u =>
            signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
            ℝ) (e5Score m₀) (fun _ _ => 1)
            (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
              1) (e5Beta m₀) u (2 + 1))
          (fun u =>
            signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
            ℝ) (e5Score m₀) (fun _ _ => 1)
            (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
              1) (e5Beta m₀) u (1 - 2)))
          (e5Score m₀ r 0) 3 1) ≤ ∑ r : Fin (20 * m₀), if r ∈ blkA then (1 : ℝ) else 0 := by
      calc _ ≤ ∑ r : Fin (20 * m₀),
            lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 0 r
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (2 + 1))
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (1 - 2)))
              (e5Score m₀ r 0) 3 1 := Finset.sum_le_univ_sum_of_nonneg fun _ => lossOf_nonneg (by
                norm_num)
        _ ≤ ∑ r : Fin (20 * m₀), if r ∈ blkA then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun r _ => ?_
            unfold lossOf
            by_cases hA_r : r ∈ blkA
            · rw [ite_eq_left hA_r]; split_ifs <;> norm_num
            · rw [ite_eq_right hA_r]
              have hle3 : e5Score m₀ r 0 ≤ 3 := by
                have hlt12 : r.val < 12 * m₀ := by
                  have := (Finset.mem_filter.not.mp hA_r); simp at this; omega
                by_cases hL : r.val < 9 * m₀
                · linarith [(hL_range r hL 0).2]
                · linarith [(hH_range r (by omega) hlt12).1.2]
              rw [ite_eq_right (fun h => not_lt_of_ge hle3 h.2)]
    have hcard_eq : (∑ r : Fin (20 * m₀), if r ∈ blkA then (1 : ℝ) else 0) = (blkA.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hNR)
  have hcardA_div : (blkA.card : ℝ) / ((20 * m₀ : ℕ) : ℝ) = (8 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) := by
    rw [hcardA, hNcast]; push_cast; rfl
  have hβ0_val : e5Beta m₀ 0 = (8 * (m₀ : ℝ) + 2) / (20 * (m₀ : ℝ)) := rfl
  have hβ0 : e5Beta m₀ 0 - ((2 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) =
    (8 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) := by
    rw [hβ0_val, hNcast]; field_simp [show (m₀ : ℝ) ≠ 0 by linarith]; ring
  linarith

lemma e5_lam11_le_two (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (i : Fin (20 * m₀)) :
    multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
      (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
      (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 1 1 ≤ 2 := by
  have ⟨hL_range, _, hA_range, _, hcardH⟩ := e5_ranges m₀ hm₀
  have hl0_2 := e5_lam02_le_three m₀ hm₀ i
  have hm₀R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < ((20 * m₀ : ℕ) : ℝ) := by push_cast; linarith
  have hNcast : ((20 * m₀ : ℕ) : ℝ) = 20 * (m₀ : ℝ) := by push_cast; ring
  set blkH : Finset (Fin (20 * m₀)) :=
    Finset.univ.filter (fun r => 9 * m₀ ≤ r.val ∧ r.val < 12 * m₀)
  dsimp only [multiLevelAlg]; rw [signedEvenAlg_eq]
  refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
  rw [evalRisk_lossOf_eq, zero_add]
  have hsub : (∑ r ∈ Finset.univ.erase i,
      lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 1 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 1)))
        (e5Score m₀ r 1) 2 1) ≤ (blkH.card : ℝ) := by
    have hle : (∑ r ∈ Finset.univ.erase i,
        lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 1 r
          (fun u =>
            signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
            ℝ) (e5Score m₀) (fun _ _ => 1)
            (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
              1) (e5Beta m₀) u (1 + 1))
          (fun u =>
            signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
            ℝ) (e5Score m₀) (fun _ _ => 1)
            (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
              1) (e5Beta m₀) u (1 - 1)))
          (e5Score m₀ r 1) 2 1) ≤ ∑ r : Fin (20 * m₀), if r ∈ blkH then (1 : ℝ) else 0 := by
      calc _ ≤ ∑ r : Fin (20 * m₀),
            lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 1 r
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (1 + 1))
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (1 - 1)))
              (e5Score m₀ r 1) 2 1 := Finset.sum_le_univ_sum_of_nonneg fun _ => lossOf_nonneg (by
                norm_num)
        _ ≤ ∑ r : Fin (20 * m₀), if r ∈ blkH then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun r _ => ?_
            unfold lossOf
            by_cases hH_r : r ∈ blkH
            · rw [ite_eq_left hH_r]; split_ifs <;> norm_num
            · rw [ite_eq_right hH_r]
              have hnot : ¬(((dpChain3Act (e5Score m₀)).toBimonotone).act 1 r
                  (fun u =>
                    signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                    ℝ) (e5Score m₀) (fun _ _ => 1)
                    (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                      1) (e5Beta m₀) u (1 + 1))
                  (fun u =>
                    signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                    ℝ) (e5Score m₀) (fun _ _ => 1)
                    (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                      1) (e5Beta m₀) u (1 - 1)) ∧
                  2 < e5Score m₀ r 1) := by
                rintro ⟨hact, hgt⟩
                change e5Score m₀ r 0 ≤
                  multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
                  (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
                  (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 0 2 at hact
                by_cases hL : r.val < 9 * m₀
                · linarith [(hL_range r hL 1).2]
                · have hA_r : 12 * m₀ ≤ r.val := by
                    have := (Finset.mem_filter.not.mp hH_r); simp at this; omega
                  linarith [(hA_range r hA_r).1.1, hl0_2]
              rw [ite_eq_right hnot]
    have hcard_eq : (∑ r : Fin (20 * m₀), if r ∈ blkH then (1 : ℝ) else 0) = (blkH.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hNR)
  have hcardH_div : (blkH.card : ℝ) / ((20 * m₀ : ℕ) : ℝ) = (3 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) := by
    rw [hcardH, hNcast]; push_cast; rfl
  have hβ1_val : e5Beta m₀ 1 = (3 * (m₀ : ℝ) + 1) / (20 * (m₀ : ℝ)) := rfl
  have hβ1 : e5Beta m₀ 1 - ((1 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) =
    (3 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) := by
    rw [hβ1_val, hNcast]; field_simp [show (m₀ : ℝ) ≠ 0 by linarith]; ring
  linarith

lemma e5_lam03_ge_seven (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (i : Fin (20 * m₀)) (hiL : i.val < 9 * m₀) :
    7 ≤ multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
      (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
      (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 0 3 := by
  have ⟨_, _, hA_range, hcardA, _⟩ := e5_ranges m₀ hm₀
  have hm₀R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < ((20 * m₀ : ℕ) : ℝ) := by push_cast; linarith
  have hNcast : ((20 * m₀ : ℕ) : ℝ) = 20 * (m₀ : ℝ) := by push_cast; ring
  set blkA : Finset (Fin (20 * m₀)) := Finset.univ.filter (fun r => 12 * m₀ ≤ r.val)
  have hA_sub : blkA ⊆ Finset.univ.erase i := fun r hr =>
    Finset.mem_erase.mpr ⟨fun heq => by
      have := (Finset.mem_filter.mp hr).2; subst heq; omega, Finset.mem_univ r⟩
  by_contra hlt; push Not at hlt
  have hev : evalRisk (Finset.univ.erase i) (fun r => e5Score m₀ r 0)
      (fun r => iteZero (((dpChain3Act (e5Score m₀)).toBimonotone).act 0 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (3 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 3)))
        (1 / ((20 * m₀ : ℕ) : ℝ)))
      0 (multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ) (e5Score m₀) (fun _ _ =>
        1)
        (dpChain3Act (e5Score m₀)) (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 0 3) ≤
      e5Beta m₀ 0 - ((3 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) := by
    dsimp only [multiLevelAlg] at hlt ⊢; rw [signedEvenAlg_eq] at hlt ⊢
    exact eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num))
  rw [evalRisk_lossOf_eq, zero_add] at hev
  have hsum_ge : (blkA.card : ℝ) ≤ ∑ r ∈ Finset.univ.erase i,
      lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 0 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (3 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 3)))
        (e5Score m₀ r 0) (multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)) (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 0 3) 1 :=
            by
    calc (blkA.card : ℝ) = ∑ _r ∈ blkA, (1 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ r ∈ blkA, _ := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrA := (Finset.mem_filter.mp hr).2
          unfold lossOf
          rw [ite_eq_left ⟨trivial, lt_trans hlt (hA_range r hrA).1.1⟩]
      _ ≤ ∑ r ∈ Finset.univ.erase i, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => lossOf_nonneg (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hsum_ge (le_of_lt hNR)
  have hcardA_div : (blkA.card : ℝ) / ((20 * m₀ : ℕ) : ℝ) = (8 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) := by
    rw [hcardA, hNcast]; push_cast; rfl
  have hβ0_val : e5Beta m₀ 0 = (8 * (m₀ : ℝ) + 2) / (20 * (m₀ : ℝ)) := rfl
  have hβ0 : e5Beta m₀ 0 - ((3 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) =
    (8 * (m₀ : ℝ) - 1) / (20 * (m₀ : ℝ)) := by
    rw [hβ0_val, hNcast]; field_simp [show (m₀ : ℝ) ≠ 0 by linarith]; ring
  have hgt : (8 * (m₀ : ℝ) - 1) / (20 * (m₀ : ℝ)) < (8 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  linarith

lemma e5_lam12_ge_seven (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (i : Fin (20 * m₀)) (hiL : i.val < 9 * m₀) :
    7 ≤ multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
      (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
      (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 1 2 := by
  have ⟨_, hH_range, _, _, hcardH⟩ := e5_ranges m₀ hm₀
  have hl0_3 := e5_lam03_ge_seven m₀ hm₀ i hiL
  have hm₀R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < ((20 * m₀ : ℕ) : ℝ) := by push_cast; linarith
  have hNcast : ((20 * m₀ : ℕ) : ℝ) = 20 * (m₀ : ℝ) := by push_cast; ring
  set blkH : Finset (Fin (20 * m₀)) :=
    Finset.univ.filter (fun r => 9 * m₀ ≤ r.val ∧ r.val < 12 * m₀)
  have hH_sub : blkH ⊆ Finset.univ.erase i := fun r hr =>
    Finset.mem_erase.mpr ⟨fun heq => by
      have := (Finset.mem_filter.mp hr).2; subst heq; omega, Finset.mem_univ r⟩
  by_contra hlt; push Not at hlt
  have hev : evalRisk (Finset.univ.erase i) (fun r => e5Score m₀ r 1)
      (fun r => iteZero (((dpChain3Act (e5Score m₀)).toBimonotone).act 1 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (2 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 2)))
        (1 / ((20 * m₀ : ℕ) : ℝ)))
      0 (multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ) (e5Score m₀) (fun _ _ =>
        1)
        (dpChain3Act (e5Score m₀)) (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 1 2) ≤
      e5Beta m₀ 1 - ((2 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) := by
    dsimp only [multiLevelAlg] at hlt ⊢; rw [signedEvenAlg_eq] at hlt ⊢
    exact eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num))
  rw [evalRisk_lossOf_eq, zero_add] at hev
  have hsum_ge : (blkH.card : ℝ) ≤ ∑ r ∈ Finset.univ.erase i,
      lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 1 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (2 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 2)))
        (e5Score m₀ r 1) (multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)) (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 1 2) 1 :=
            by
    calc (blkH.card : ℝ) = ∑ _r ∈ blkH, (1 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ r ∈ blkH, _ := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrH := (Finset.mem_filter.mp hr).2
          unfold lossOf
          have hact : ((dpChain3Act (e5Score m₀)).toBimonotone).act 1 r
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (2 + 1))
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (1 - 2)) := by
            change e5Score m₀ r 0 ≤
              multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
              (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
              (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 0 3
            linarith [(hH_range r hrH.1 hrH.2).1.2, hl0_3]
          rw [ite_eq_left ⟨hact, lt_trans hlt (hH_range r hrH.1 hrH.2).2.1.1⟩]
      _ ≤ ∑ r ∈ Finset.univ.erase i, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun _ _ _ => lossOf_nonneg (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hsum_ge (le_of_lt hNR)
  have hcardH_div : (blkH.card : ℝ) / ((20 * m₀ : ℕ) : ℝ) = (3 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) := by
    rw [hcardH, hNcast]; push_cast; rfl
  have hβ1_val : e5Beta m₀ 1 = (3 * (m₀ : ℝ) + 1) / (20 * (m₀ : ℝ)) := rfl
  have hβ1 : e5Beta m₀ 1 - ((2 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) =
    (3 * (m₀ : ℝ) - 1) / (20 * (m₀ : ℝ)) := by
    rw [hβ1_val, hNcast]; field_simp [show (m₀ : ℝ) ≠ 0 by linarith]; ring
  have hgt : (3 * (m₀ : ℝ) - 1) / (20 * (m₀ : ℝ)) < (3 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  linarith

lemma e5_lam21_ge_seven (m₀ : ℕ) (hm₀ : 2 ≤ m₀) (i : Fin (20 * m₀)) (hiL : i.val < 9 * m₀) :
    7 ≤ multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
      (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
      (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 2 1 := by
  have ⟨_, _, hA_range, hcardA, _⟩ := e5_ranges m₀ hm₀
  have hl1_2 := e5_lam12_ge_seven m₀ hm₀ i hiL
  have hm₀R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < ((20 * m₀ : ℕ) : ℝ) := by push_cast; linarith
  have hNcast : ((20 * m₀ : ℕ) : ℝ) = 20 * (m₀ : ℝ) := by push_cast; ring
  set blkA : Finset (Fin (20 * m₀)) := Finset.univ.filter (fun r => 12 * m₀ ≤ r.val)
  have hA_sub : blkA ⊆ Finset.univ.erase i := fun r hr =>
    Finset.mem_erase.mpr ⟨fun heq => by
      have := (Finset.mem_filter.mp hr).2; subst heq; omega, Finset.mem_univ r⟩
  by_contra hlt; push Not at hlt
  have hev : evalRisk (Finset.univ.erase i) (fun r => e5Score m₀ r 2)
      (fun r => iteZero (((dpChain3Act (e5Score m₀)).toBimonotone).act 2 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 1)))
        (1 / ((20 * m₀ : ℕ) : ℝ)))
      0 (multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ) (e5Score m₀) (fun _ _ =>
        1)
        (dpChain3Act (e5Score m₀)) (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 2 1) ≤
      e5Beta m₀ 2 - ((1 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) := by
    dsimp only [multiLevelAlg] at hlt ⊢; rw [signedEvenAlg_eq] at hlt ⊢
    exact eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num))
  rw [evalRisk_lossOf_eq, zero_add] at hev
  have hsum_ge : (blkA.card : ℝ) ≤ ∑ r ∈ Finset.univ.erase i,
      lossOf (((dpChain3Act (e5Score m₀)).toBimonotone).act 2 r
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 + 1))
        (fun u =>
          signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
            1) (e5Beta m₀) u (1 - 1)))
        (e5Score m₀ r 2) (multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
          ℝ) (e5Score m₀) (fun _ _ => 1)
          (dpChain3Act (e5Score m₀)) (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 2 1) 1 :=
            by
    calc (blkA.card : ℝ) = ∑ _r ∈ blkA, (1 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ r ∈ blkA, _ := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrA := (Finset.mem_filter.mp hr).2
          unfold lossOf
          have hact : ((dpChain3Act (e5Score m₀)).toBimonotone).act 2 r
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (1 + 1))
              (fun u =>
                signedEvenAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) :
                ℝ) (e5Score m₀) (fun _ _ => 1)
                (dpChain3Act (e5Score m₀)).toBimonotone (fun _ => 0) (fun _ => 10) (fun _ =>
                  1) (e5Beta m₀) u (1 - 1)) := by
            change e5Score m₀ r 1 ≤
              multiLevelAlg chain3DAG (Finset.univ.erase i) ((20 * m₀ : ℕ) : ℝ)
              (e5Score m₀) (fun _ _ => 1) (dpChain3Act (e5Score m₀))
              (fun _ => 0) (fun _ => 10) (fun _ => 1) (e5Beta m₀) 1 2
            linarith [(hA_range r hrA).2.1.2, hl1_2]
          rw [ite_eq_left ⟨hact, lt_trans hlt (hA_range r hrA).2.2.1⟩]
      _ ≤ ∑ r ∈ Finset.univ.erase i, _ :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => lossOf_nonneg (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hsum_ge (le_of_lt hNR)
  have hcardA_div : (blkA.card : ℝ) / ((20 * m₀ : ℕ) : ℝ) = (8 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) := by
    rw [hcardA, hNcast]; push_cast; rfl
  have hβ2_val : e5Beta m₀ 2 = 3 / 10 := rfl
  have hβ2 : e5Beta m₀ 2 - ((1 : ℤ) : ℝ) * (1 / ((20 * m₀ : ℕ) : ℝ)) =
    (6 * (m₀ : ℝ) - 1) / (20 * (m₀ : ℝ)) := by
    rw [hβ2_val, hNcast]; field_simp [show (m₀ : ℝ) ≠ 0 by linarith]; ring
  have hgt : (6 * (m₀ : ℝ) - 1) / (20 * (m₀ : ℝ)) < (8 * (m₀ : ℝ)) / (20 * (m₀ : ℝ)) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  linarith

/-- **Prop E5 (`direct_parent_tightness_collapse_family`)**: Infinite parametric family (`m₀ ≥ 2`,
    `N = 20 m₀`) proving that `O(1/n)` tightness FAILS with `Ω(1)` collapse under non-recursive
    Direct-Parent activation even when ALL regularity hypotheses hold (tie-free strict interior
    scores,
    constant unit weights `V ≡ 1`, strict non-vacuity budget sum `β_0 + β_1 + β_2 < 1`):
    the `MultiLevel` LOO risk at node 2 is IDENTICALLY `0` while `β_2 = 3/10`! -/
theorem direct_parent_tightness_collapse_family (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
    let N : ℕ := 20 * m₀
    let S := e5Score m₀
    let V : Fin N → Fin 3 → ℝ := fun _ _ => 1
    let lamMin : Fin 3 → ℝ := fun _ => 0
    let lamMax : Fin 3 → ℝ := fun _ => 10
    let Vmax : Fin 3 → ℝ := fun _ => 1
    let β : Fin 3 → ℝ := ![(8 * (m₀ : ℝ) + 2) / (20 * (m₀ : ℝ)),
                           (3 * (m₀ : ℝ) + 1) / (20 * (m₀ : ℝ)), 3 / 10]
    let A := dpChain3Act S
    (∀ j : Fin 3, Function.Injective (fun i => S i j)) ∧
    (∀ i : Fin N, ∀ j : Fin 3, 0 < S i j ∧ S i j < 10) ∧
    (β 0 + β 1 + β 2 < 1) ∧
    ((∑ i : Fin N,
        let lamHat :=
          fun u => multiLevelAlg chain3DAG (Finset.univ.erase i) (N :
          ℝ) S V A lamMin lamMax Vmax β u 1
        lossOf (A.act 2 i lamHat) (S i 2) (lamHat 2) (V i 2)) / (N : ℝ) = 0) := by
  intro N S V lamMin lamMax Vmax β A
  have hm₀R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have ⟨hL_range, hH_range, hA_range, _, _⟩ := e5_ranges m₀ hm₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Strict injectivity (tie-free)
    intro j i₁ i₂ heq
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    by_cases h1L : i₁.val < 9 * m₀
    · by_cases h2L : i₂.val < 9 * m₀
      · dsimp only [S, e5Score] at heq; rw [ite_eq_left h1L, ite_eq_left h2L] at heq
        have hdiv : ((i₁.val : ℝ) + 1) / (9 * (m₀ : ℝ) + 1) =
          ((i₂.val : ℝ) + 1) / (9 * (m₀ : ℝ) + 1) := by linarith
        have hne : (9 * (m₀ : ℝ) + 1) ≠ 0 := by linarith
        have hEqR : (i₁.val : ℝ) = (i₂.val : ℝ) := by
          have := (div_left_inj₀ hne).mp hdiv; linarith
        exact Fin.ext (Nat.cast_injective hEqR)
      · exfalso
        have hr1 := hL_range i₁ h1L j
        by_cases h2H : i₂.val < 12 * m₀
        · have hr2 := hH_range i₂ (by omega) h2H
          rcases hj_cases with rfl | rfl | rfl <;> linarith
        · have hr2 := hA_range i₂ (by omega)
          rcases hj_cases with rfl | rfl | rfl <;> linarith
    · by_cases h1H : i₁.val < 12 * m₀
      · by_cases h2L : i₂.val < 9 * m₀
        · exfalso; have hr1 := hH_range i₁ (by omega) h1H; have hr2 := hL_range i₂ h2L j
          rcases hj_cases with rfl | rfl | rfl <;> linarith
        · by_cases h2H : i₂.val < 12 * m₀
          · have hne : (3 * (m₀ : ℝ) + 1) ≠ 0 := by linarith
            have hdiv : (((i₁.val - 9 * m₀ : ℕ) : ℝ) + 1) / (3 * (m₀ : ℝ) + 1) =
                (((i₂.val - 9 * m₀ : ℕ) : ℝ) + 1) / (3 * (m₀ : ℝ) + 1) := by
              rcases hj_cases with rfl | rfl | rfl <;>
                (dsimp only [S, e5Score] at heq;
                  rw [ite_eq_right h1L, ite_eq_left h1H, ite_eq_right h2L, ite_eq_left h2H] at heq;
                    linarith)
            have hEqR : ((i₁.val - 9 * m₀ : ℕ) : ℝ) = ((i₂.val - 9 * m₀ : ℕ) : ℝ) := by
              have := (div_left_inj₀ hne).mp hdiv; linarith
            have hEqN : i₁.val - 9 * m₀ = i₂.val - 9 * m₀ := Nat.cast_injective hEqR
            exact Fin.ext (by omega)
          · exfalso; have hr1 := hH_range i₁ (by omega) h1H; have hr2 := hA_range i₂ (by omega)
            rcases hj_cases with rfl | rfl | rfl <;> linarith
      · by_cases h2L : i₂.val < 9 * m₀
        · exfalso; have hr1 := hA_range i₁ (by omega); have hr2 := hL_range i₂ h2L j
          rcases hj_cases with rfl | rfl | rfl <;> linarith
        · by_cases h2H : i₂.val < 12 * m₀
          · exfalso; have hr1 := hA_range i₁ (by omega); have hr2 := hH_range i₂ (by omega) h2H
            rcases hj_cases with rfl | rfl | rfl <;> linarith
          · have hne : (8 * (m₀ : ℝ) + 1) ≠ 0 := by linarith
            have hdiv : (((i₁.val - 12 * m₀ : ℕ) : ℝ) + 1) / (8 * (m₀ : ℝ) + 1) =
                (((i₂.val - 12 * m₀ : ℕ) : ℝ) + 1) / (8 * (m₀ : ℝ) + 1) := by
              rcases hj_cases with rfl | rfl | rfl <;>
                (dsimp only [S, e5Score] at heq;
                  rw [ite_eq_right h1L, ite_eq_right h1H, ite_eq_right h2L,
                    ite_eq_right h2H] at heq; linarith)
            have hEqR : ((i₁.val - 12 * m₀ : ℕ) : ℝ) = ((i₂.val - 12 * m₀ : ℕ) : ℝ) := by
              have := (div_left_inj₀ hne).mp hdiv; linarith
            have hEqN : i₁.val - 12 * m₀ = i₂.val - 12 * m₀ := Nat.cast_injective hEqR
            exact Fin.ext (by omega)
  · -- (2) Strict interior scores 0 < S i j < 10
    intro i j
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    by_cases hL : i.val < 9 * m₀
    · have := hL_range i hL j; exact ⟨by linarith, by linarith⟩
    · by_cases hH : i.val < 12 * m₀
      · have := hH_range i (by omega) hH
        rcases hj_cases with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      · have := hA_range i (by omega)
        rcases hj_cases with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  · -- (3) Strict non-vacuity budget sum β 0 + β 1 + β 2 < 1
    have h0 : β 0 = (8 * (m₀ : ℝ) + 2) / (20 * (m₀ : ℝ)) := rfl
    have h1 : β 1 = (3 * (m₀ : ℝ) + 1) / (20 * (m₀ : ℝ)) := rfl
    have h2 : β 2 = 3 / 10 := rfl
    have hsum : β 0 + β 1 + β 2 = (17 * (m₀ : ℝ) + 3) / (20 * (m₀ : ℝ)) := by
      rw [h0, h1, h2]; field_simp [show (m₀ : ℝ) ≠ 0 by linarith]; ring
    rw [hsum, div_lt_one (by linarith)]; linarith
  · -- (4) LOO risk at node 2 is IDENTICALLY 0 (every summand i gives loss = 0!)
    suffices ∀ i : Fin N,
        let lamHat :=
          fun u => multiLevelAlg chain3DAG (Finset.univ.erase i) (N :
          ℝ) S V A lamMin lamMax Vmax β u 1
        lossOf (A.act 2 i lamHat) (S i 2) (lamHat 2) (V i 2) = 0 by
      simp [this]
    intro i
    by_cases hiL : i.val < 9 * m₀
    · have hl2_1 : 7 ≤
        multiLevelAlg chain3DAG (Finset.univ.erase i) (N : ℝ) S V A lamMin lamMax Vmax β 2 1 :=
        e5_lam21_ge_seven m₀ hm₀ i hiL
      dsimp only; unfold lossOf
      rw [ite_eq_right (fun h => by linarith [(hL_range i hiL 2).2, hl2_1, h.2])]
    · have hl1_1 :
        multiLevelAlg chain3DAG (Finset.univ.erase i) (N : ℝ) S V A lamMin lamMax Vmax β 1 1 ≤ 2 :=
        e5_lam11_le_two m₀ hm₀ i
      dsimp only; unfold lossOf
      have hgt4 : 4 < S i 1 := by
        by_cases hiH : i.val < 12 * m₀
        · linarith [(hH_range i (by omega) hiH).2.1.1]
        · exact (hA_range i (by omega)).2.1.1
      rw [ite_eq_right (fun h => by
        have h1 : S i 1 ≤
          multiLevelAlg chain3DAG (Finset.univ.erase i) (N : ℝ) S V A lamMin lamMax Vmax β 1 1 :=
          h.1
        linarith)]

/-- **Prop E6 (`fail_triggered_greedy_suboptimal`)**: Population greedy optimality FAILS under
    non-monotone / fail-triggered edges (Class IV): on the uniform law over
    `{(1, 1), (1, 2), (2, 1), (2, 2)}` with `Λ = [0, 2]²`, `β = (1/2, 1/4)`, fail-triggered
    risks `R_0(lam) = P(S_0 > lam_0)`, `R_1(lam) = P(S_0 > lam_0 ∧ S_1 > lam_1)`, and
    objective `Robj(lam) = P(S_0 ≤ lam_0 ∧ S_1 ≤ lam_1)`:
    - Greedy topological selection yields `lamG = (1, 1)` with objective `1/4`;
    - Feasible `lamOpt = (2, 0)` achieves risks `(0, 0) ≤ (1/2, 1/4)` and strictly better
      objective `0 < 1/4`! -/
theorem fail_triggered_greedy_suboptimal :
    letI : MeasurableSpace (Fin 4) := ⊤
    let P₀ : ProbSpace (Fin 4) := discreteUniformProbSpace 4 (by norm_num)
    let S : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![1, 2], ![2, 1], ![2, 2]]
    let R0 : (Fin 2 → ℝ) → ℝ := fun lam => P₀.prob {z : Fin 4 | lam 0 < S z 0}
    let R1 : (Fin 2 → ℝ) → ℝ := fun lam => P₀.prob {z : Fin 4 | lam 0 < S z 0 ∧ lam 1 < S z 1}
    let Robj : (Fin 2 → ℝ) → ℝ := fun lam => P₀.prob {z : Fin 4 | S z 0 ≤ lam 0 ∧ S z 1 ≤ lam 1}
    let β0 : ℝ := 1 / 2
    let β1 : ℝ := 1 / 4
    let lamG0 : ℝ := sInf {t : ℝ | 0 ≤ t ∧ t ≤ 2 ∧ R0 ![t, 0] ≤ β0}
    let lamG1 : ℝ := sInf {t : ℝ | 0 ≤ t ∧ t ≤ 2 ∧ R1 ![lamG0, t] ≤ β1}
    let lamG : Fin 2 → ℝ := ![lamG0, lamG1]
    let lamOpt : Fin 2 → ℝ := ![2, 0]
    (lamG 0 = 1 ∧ lamG 1 = 1) ∧
    (R0 lamOpt ≤ β0 ∧ R1 lamOpt ≤ β1) ∧
    (Robj lamOpt < Robj lamG) := by
  let : MeasurableSpace (Fin 4) := ⊤
  intro P₀ S R0 R1 Robj β0 β1 lamG0 lamG1 lamG lamOpt
  have hR0_eval : ∀ t : ℝ, R0 ![t, 0] =
      ((if t < 1 then (1 : ℝ) else 0) + (if t < 1 then 1 else 0) +
       (if t < 2 then 1 else 0) + (if t < 2 then 1 else 0)) / 4 := by
    intro t
    change (∑ z : Fin 4, indSet {z : Fin 4 | (![t, 0] : Fin 2 → ℝ) 0 < S z 0} z) / (4 : ℝ) = _
    rw [Fin.sum_univ_four]
    have ht0 : (![t, 0] : Fin 2 → ℝ) 0 = t := rfl
    have h0 : S 0 0 = 1 := rfl
    have h1 : S 1 0 = 1 := rfl
    have h2 : S 2 0 = 2 := rfl
    have h3 : S 3 0 = 2 := rfl
    simp only [indSet, Set.mem_ofPred_eq, ht0, h0, h1, h2, h3]
  have hG0 : lamG0 = 1 := by
    set T0 := {t : ℝ | 0 ≤ t ∧ t ≤ 2 ∧ R0 ![t, 0] ≤ β0}
    have h1_mem : (1 : ℝ) ∈ T0 := by
      refine ⟨by norm_num, by norm_num, ?_⟩
      rw [hR0_eval]; norm_num [β0]
    have hlo : ∀ t ∈ T0, (1 : ℝ) ≤ t := by
      intro t ht; by_contra hlt; push Not at hlt
      have hlt2 : t < 2 := by linarith
      have hr := ht.2.2
      rw [hR0_eval, ite_eq_left hlt, ite_eq_left hlt2] at hr
      norm_num [β0] at hr
    exact le_antisymm (csInf_le ⟨1, hlo⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ hlo)
  have hR1_eval : ∀ t : ℝ, R1 ![1, t] =
      ((if t < 1 then (1 : ℝ) else 0) + (if t < 2 then 1 else 0)) / 4 := by
    intro t
    change (∑ z : Fin 4,
      indSet {z : Fin 4 | (![1, t] : Fin 2 → ℝ) 0 < S z 0 ∧ (![1, t] : Fin 2 → ℝ) 1 < S z 1} z) /
      (4 : ℝ) = _
    rw [Fin.sum_univ_four]
    simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, indSet, S]
  have hG1 : lamG1 = 1 := by
    dsimp only [lamG1]; rw [hG0]
    set T1 := {t : ℝ | 0 ≤ t ∧ t ≤ 2 ∧ R1 ![1, t] ≤ β1}
    have h1_mem : (1 : ℝ) ∈ T1 := by
      refine ⟨by norm_num, by norm_num, ?_⟩
      rw [hR1_eval]; norm_num [β1]
    have hlo : ∀ t ∈ T1, (1 : ℝ) ≤ t := by
      intro t ht; by_contra hlt; push Not at hlt
      have hlt2 : t < 2 := by linarith
      have hr := ht.2.2
      rw [hR1_eval, ite_eq_left hlt, ite_eq_left hlt2] at hr
      norm_num [β1] at hr
    exact le_antisymm (csInf_le ⟨1, hlo⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ hlo)
  have hR0_opt : R0 lamOpt = 0 := by
    change (∑ z : Fin 4, indSet {z : Fin 4 | lamOpt 0 < S z 0} z) / (4 : ℝ) = 0
    rw [Fin.sum_univ_four];
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, indSet, S, lamOpt]
  have hR1_opt : R1 lamOpt = 0 := by
    change (∑ z : Fin 4, indSet {z : Fin 4 | lamOpt 0 < S z 0 ∧ lamOpt 1 < S z 1} z) / (4 : ℝ) = 0
    rw [Fin.sum_univ_four];
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, indSet, S, lamOpt]
  have hObj_opt : Robj lamOpt = 0 := by
    change (∑ z : Fin 4, indSet {z : Fin 4 | S z 0 ≤ lamOpt 0 ∧ S z 1 ≤ lamOpt 1} z) / (4 : ℝ) = 0
    rw [Fin.sum_univ_four];
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, indSet, S, lamOpt];
      norm_num
  have hObj_G : Robj lamG = 1 / 4 := by
    have hGeq : lamG = ![1, 1] := by ext j; fin_cases j <;> simp [lamG, hG0, hG1]
    rw [hGeq]
    change (∑ z : Fin 4,
      indSet {z : Fin 4 | S z 0 ≤ (![1, 1] : Fin 2 → ℝ) 0 ∧ S z 1 ≤ (![1, 1] : Fin 2 → ℝ) 1} z) /
      (4 : ℝ) = 1 / 4
    rw [Fin.sum_univ_four];
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, indSet, S]
  refine ⟨⟨by simp [lamG, hG0], by simp [lamG, hG1]⟩,
    ⟨by rw [hR0_opt]; norm_num [β0], by rw [hR1_opt]; norm_num [β1]⟩,
    by rw [hObj_opt, hObj_G]; norm_num⟩

end RefutationsAndSeparations

end SolveAll.GraphStructuredMultipleRiskControl


end

end Papers.multirisk_dag
