module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp
Thresholds and Adaptive Query Complexity",
Hexagon 2612.01047v1 (30 November 2026), https://hexagonmath.org/2612.01047v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/robust-confounder-elicitation-lean/tree/3bfe0a146ccdf52894b899235501ee806be6f5c8
-/

public import Papers.robust_confounder_elicitation.Part05

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 6)

Part 6 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section ImpossibilityFamilies

open Classical in
/-- Exact collapse of Model (ii-prob) to Model (i) at `n = 2` under Interp. A (`singleSet`) for
ALL `δ ≥ 0`. -/
theorem n2_singleSet_model2Prob_iff_model1 {X Y : Fin 2} (hXY : X ≠ Y)
    {δ ε η : ℝ} (hδ0 : 0 ≤ δ) {B : ℕ} :
    AchievableModel2Prob .singleSet 2 X Y δ ε η B ↔ AchievableModel1 .singleSet 2 X Y ε η B := by
  constructor
  · exact achievableModel1_of_model2Prob hδ0
  · rintro ⟨π, hπ⟩
    have hmap_use : ∀ {b} (T : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2)),
        T.UsesAtMost b → (mapTreeN2 T).UsesAtMost b := by
      intro b T
      induction T generalizing b with
      | halt out => intro _; cases b <;> dsimp [mapTreeN2, DetProtocol.UsesAtMost]
      | ask q cont ih =>
        intro hT
        cases b with
        | zero => exact False.elim hT
        | succ b' => exact fun a => ih (collapseN2 a) (hT (collapseN2 a))
    let π' : RandProtocol (Query 2) (Answer 2 .singleSet) (Output 2) B :=
      { numCoins := π.numCoins
        hCoins := π.hCoins
        weights := π.weights
        tree := fun i => mapTreeN2 (π.tree i)
        hBudget := fun i => hmap_use (π.tree i) (π.hBudget i) }
    refine ⟨π', ?_⟩
    intro m G hnoYX O hO N hN
    -- For any `G` at `n = 2`, `O q ∈ {none, some ∅}` for every `q`!
    have hO_collapse : ∀ q : Query 2, collapseN2 (O q) = O q := by
      intro q
      have hOq := hO q
      cases hval : O q with
      | none => rfl
      | some C =>
        rw [hval] at hOq
        have hall_XY : ∀ v : Fin 2, v = X ∨ v = Y := fun v => by omega
        have hdesc_all : ∀ v : Fin 2, v ∈ descXY G X Y := by
          intro v; rw [mem_descXY]; rcases hall_XY v with rfl | rfl
          · exact Or.inl Relation.ReflTransGen.refl
          · exact Or.inr Relation.ReflTransGen.refl
        have hC0 : C = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro v hvC
          exact Finset.disjoint_left.mp ((mem_minPrimarySets G X Y).mp hOq).1.1 hvC
            (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hdesc_all v))))
        subst hC0; rfl
    have hwRaw_nonneg : ∀ (h_col : List (Query 2 × Answer 2 .singleSet)) v, 0 ≤ wRawN2 N h_col v :=
      by
      intro h_col
      induction h_col with
      | nil => intro _; norm_num [wRawN2]
      | cons hd rest ih =>
        rcases hd with ⟨q, b⟩
        intro v
        dsimp [wRawN2]
        by_cases h : collapseN2 (v 0) = b <;>
          simp only [h, ite_true, ite_false]
        · exact mul_nonneg ((N _ q).nonneg _) (ih _)
        · exact le_rfl
    let Z : List (Query 2 × Answer 2 .singleSet) → ℝ := fun h_col => ∑ v, wRawN2 N h_col v
    have hZ_nonneg : ∀ h_col, 0 ≤ Z h_col :=
      fun h_col => Finset.sum_nonneg (fun v _ => hwRaw_nonneg h_col v)
    let pushPMF : PMFFin (Answer 2 .singleSet) → PMFFin (Answer 2 .singleSet) := fun μ =>
      { prob := fun b => ∑ a : Answer 2 .singleSet, if collapseN2 a = b then μ.prob a else 0
        nonneg :=
          fun b => Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact μ.nonneg a; exact le_rfl])
        sum_eq_one := by
          rw [Finset.sum_comm]
          calc ∑ a : Answer 2 .singleSet, ∑ b : Answer 2 .singleSet,
            (if collapseN2 a = b then μ.prob a else 0)
              = ∑ a : Answer 2 .singleSet, μ.prob a := by
                apply Finset.sum_congr rfl; intro a _; simp
            _ = 1 := μ.sum_eq_one }
    let N_avg : NoiseKernel (Query 2) (Answer 2 .singleSet) := fun h_col q =>
      if hZ : 0 < Z h_col then
        { prob :=
          fun b => (Z h_col)⁻¹ * ∑ v, wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob b
          nonneg := fun b => by
            apply mul_nonneg (inv_nonneg.mpr (le_of_lt hZ))
            exact Finset.sum_nonneg (fun v _ =>
              mul_nonneg (hwRaw_nonneg h_col v) ((pushPMF _).nonneg b))
          sum_eq_one := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hsum :
              (∑ v, ∑ b : Answer 2 .singleSet,
              wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob b) = Z h_col := by
              calc _ = ∑ v, wRawN2 N h_col v * ∑ b : Answer 2 .singleSet,
                (pushPMF (N (mkRawN2 h_col v) q)).prob b := by
                    apply Finset.sum_congr rfl; intro v _; rw [← Finset.mul_sum]
                _ = ∑ v, wRawN2 N h_col v * 1 := by
                    apply Finset.sum_congr rfl; intro v _; rw [(pushPMF _).sum_eq_one]
                _ = Z h_col := by simp [Z]
            rw [hsum, inv_mul_cancel₀ (ne_of_gt hZ)] }
      else PMFFin.dirac (O q)
    -- Step 1: `N_avg` obeys Model (i) with parameter `ε`!
    have hNavg_m1 : ObeysModel1 O ε N_avg := by
      intro h_col q
      dsimp [N_avg]
      split_ifs with hZ
      · have hstep_v : ∀ v, 1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q) ≤ ε := by
          intro v
          rw [← (pushPMF (N (mkRawN2 h_col v) q)).sum_ne_eq_one_sub (O q)]
          have hle_raw :
            (∑ b : Answer 2 .singleSet,
            if b ≠ O q then (pushPMF (N (mkRawN2 h_col v) q)).prob b else 0) ≤
              ∑ a : Answer 2 .singleSet,
                if ¬ WithinDist .singleSet a (O q) δ then (N (mkRawN2 h_col v) q).prob a else 0 :=
                by
            dsimp [pushPMF]
            have hrew : (∑ b : Answer 2 .singleSet,
                if b ≠ O q then ∑ a : Answer 2 .singleSet,
                  if collapseN2 a = b then (N (mkRawN2 h_col v) q).prob a else 0 else 0) =
                ∑ a : Answer 2 .singleSet,
                  if collapseN2 a ≠ O q then (N (mkRawN2 h_col v) q).prob a else 0 := by
              have h1 : ∀ b,
                (if b ≠ O q then ∑ a : Answer 2 .singleSet,
                if collapseN2 a = b then (N (mkRawN2 h_col v) q).prob a else 0 else 0) =
                  ∑ a : Answer 2 .singleSet, if b ≠ O q ∧
                    collapseN2 a = b then (N (mkRawN2 h_col v) q).prob a else 0 := by
                intro b; by_cases hb : b ≠ O q <;> simp [hb]
              simp_rw [h1]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              by_cases hc : collapseN2 a ≠ O q
              · rw [ite_eq_left hc]
                rw [Finset.sum_eq_single (collapseN2 a)]
                · simp [hc]
                · intro b _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · push Not at hc
                rw [ite_eq_right (not_not.mpr hc)]
                apply Finset.sum_eq_zero; intro b _
                by_cases hcb : collapseN2 a = b
                · rw [← hcb, hc]; simp
                · simp [hcb]
            rw [hrew]
            apply Finset.sum_le_sum; intro a _
            by_cases hne : collapseN2 a ≠ O q
            · have hnw : ¬ WithinDist .singleSet a (O q) δ := by
                intro hwd
                apply hne
                cases ha : a <;> cases hO' : O q
                · rfl
                · rw [ha, hO'] at hwd; exact False.elim hwd
                · rw [ha, hO'] at hwd; exact False.elim hwd
                · have hc := hO_collapse q; rw [hO'] at hc; exact hc
              simp [hne, hnw]
            · simp only [hne, ite_false]; split_ifs <;> [exact le_rfl; exact (N _ q).nonneg a]
          exact le_trans hle_raw (hN (mkRawN2 h_col v) q)
        have hsum_le : ∑ v,
          wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q)) ≤ Z h_col * ε := by
          calc ∑ v, wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q))
              ≤ ∑ v, wRawN2 N h_col v * ε :=
                Finset.sum_le_sum (fun v _ =>
                  mul_le_mul_of_nonneg_left (hstep_v v) (hwRaw_nonneg h_col v))
            _ = Z h_col * ε := by rw [← Finset.sum_mul]
        have hrew2 : 1 - (Z h_col)⁻¹ * ∑ v,
          wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob (O q) =
            (Z h_col)⁻¹ * ∑ v,
              wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q)) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          have hZne : Z h_col ≠ 0 := ne_of_gt hZ
          change _ = (Z h_col)⁻¹ * (Z h_col - _)
          rw [mul_sub, inv_mul_cancel₀ hZne]
        rw [hrew2]
        calc (Z h_col)⁻¹ * ∑ v,
          wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q))
            ≤ (Z h_col)⁻¹ * (Z h_col * ε) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hZ))
          _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hZ), one_mul]
      · simp only [PMFFin.dirac, ite_true, sub_self]
        have h0le : (0 : ℝ) ≤ ∑ a : Answer 2 .singleSet,
            if ¬ WithinDist .singleSet a (O q) δ then (N [] q).prob a else 0 :=
          Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact le_rfl; exact (N [] q).nonneg a])
        exact le_trans h0le (hN [] q)
    -- Step 2: Exact identity `∑ v, wRawN2 N h_col v * evalProbAt (mkRawN2 h_col v) (mapTreeN2 T)
    -- N E = Z h_col * evalProbAt h_col T N_avg E`!
    have heq_tree : ∀ (T : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2))
        (h_col : List (Query 2 × Answer 2 .singleSet)),
        ∑ v, wRawN2 N h_col v * evalProbAt (mkRawN2 h_col v) (mapTreeN2 T) N (Correct G X Y) =
        Z h_col * evalProbAt h_col T N_avg (Correct G X Y) := by
      intro T
      induction T with
      | halt out =>
        intro h_col
        simp only [mapTreeN2, evalProbAt, Z]
        rw [← Finset.sum_mul]
      | ask q cont ih =>
        intro h_col
        dsimp only [mapTreeN2, evalProbAt]
        have hgroup : ∀ v,
            (∑ a : Answer 2 .singleSet, (N (mkRawN2 h_col v) q).prob a *
              evalProbAt ((q,
                a) :: mkRawN2 h_col v) (mapTreeN2 (cont (collapseN2 a))) N (Correct G X Y)) =
            ∑ b : Answer 2 .singleSet, ∑ a : Answer 2 .singleSet,
              if collapseN2 a = b then
                (N (mkRawN2 h_col v) q).prob a *
                  evalProbAt ((q, a) :: mkRawN2 h_col v) (mapTreeN2 (cont b)) N (Correct G X Y)
              else 0 := by
          intro v
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single (collapseN2 a)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hgroup, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep_b : ∀ b : Answer 2 .singleSet,
            (∑ v, ∑ a : Answer 2 .singleSet, wRawN2 N h_col v *
              (if collapseN2 a = b then
                (N (mkRawN2 h_col v) q).prob a *
                  evalProbAt ((q, a) :: mkRawN2 h_col v) (mapTreeN2 (cont b)) N (Correct G X Y)
              else 0)) =
            Z ((q, b) :: h_col) * evalProbAt ((q, b) :: h_col) (cont b) N_avg (Correct G X Y) := by
          intro b
          rw [← ih b ((q, b) :: h_col)]
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_nbij (fun v' =>
            (fun i : Fin h_col.length =>
            v' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, v' ⟨0, Nat.succ_pos _⟩)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ _ v₂ _ h
            simp only [Prod.mk.injEq] at h
            funext i
            rcases i with ⟨iv, hiv⟩
            cases iv with
            | zero => exact h.2
            | succ k => exact congrFun h.1 ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
          · intro p _
            refine ⟨Fin.cons p.2 p.1, Finset.mem_univ _, ?_⟩
            exact Prod.ext (funext fun _ => rfl) rfl
          · intro v' _
            dsimp [wRawN2, mkRawN2]
            by_cases h : collapseN2 (v' 0) = b <;>
              simp only [h, ite_true, ite_false] <;> ring
        simp_rw [hstep_b]
        have hZ_step : ∀ b : Answer 2 .singleSet,
            Z ((q, b) :: h_col) = Z h_col * (N_avg h_col q).prob b := by
          intro b
          have hZ_eq : Z ((q, b) :: h_col) =
              ∑ v, wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob b := by
            dsimp [Z, pushPMF]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            refine Finset.sum_nbij (fun v' =>
              (fun i : Fin h_col.length =>
              v' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, v' ⟨0, Nat.succ_pos _⟩)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro v₁ _ v₂ _ h
              simp only [Prod.mk.injEq] at h
              funext i
              rcases i with ⟨iv, hiv⟩
              cases iv with
              | zero => exact h.2
              | succ k => exact congrFun h.1 ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
            · intro p _
              refine ⟨Fin.cons p.2 p.1, Finset.mem_univ _, ?_⟩
              exact Prod.ext (funext fun _ => rfl) rfl
            · intro v' _
              dsimp [wRawN2, mkRawN2]
              by_cases h : collapseN2 (v' 0) = b <;>
                simp only [h, ite_true, ite_false] <;> ring
          rw [hZ_eq]
          dsimp [N_avg]
          split_ifs with hZ
          · rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hZ), one_mul]
          · have hZ0 : Z h_col = 0 := le_antisymm (not_lt.mp hZ) (hZ_nonneg h_col)
            rw [hZ0, zero_mul]
            apply Finset.sum_eq_zero; intro v _
            have hv0 : wRawN2 N h_col v = 0 := by
              have hle : wRawN2 N h_col v ≤ Z h_col :=
                Finset.single_le_sum (fun u _ => hwRaw_nonneg h_col u) (Finset.mem_univ v)
              linarith [hwRaw_nonneg h_col v]
            rw [hv0, zero_mul]
        simp_rw [hZ_step, mul_assoc]
    have hrand_eq : evalRand π' N (Correct G X Y) = evalRand π N_avg (Correct G X Y) := by
      unfold evalRand
      apply Finset.sum_congr rfl; intro i _
      congr 1
      have h0 := heq_tree (π.tree i) []
      have hZ0 : Z [] = 1 := by
        dsimp [Z, wRawN2]
        simp
      have hsum0 : (∑ v : Fin 0 → Answer 2 .singleSet, wRawN2 N [] v *
          evalProbAt (mkRawN2 [] v) (mapTreeN2 (π.tree i)) N (Correct G X Y)) =
          evalProb (mapTreeN2 (π.tree i)) N (Correct G X Y) := by
        rw [Finset.sum_eq_single Fin.elim0]
        · simp [wRawN2, mkRawN2, evalProb]
        · intro v _ hv; exact absurd (Subsingleton.elim v Fin.elim0) hv
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [List.length_nil] at h0
      rw [hsum0, hZ0, one_mul] at h0
      exact h0
    rw [hrand_eq]
    exact hπ m G hnoYX O hO N_avg hNavg_m1

/-! ### Lemma L4.2: Parallel M-Bias Family (`n ≥ 4`, Even & Odd) & Theorem B1 (`ε ≥ 1/2`) -/

section ParallelMBias

variable {n : ℕ} (hn : 4 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)

/-- Auxiliary definition `mbiasK`. -/
def mbiasK (n : ℕ) : ℕ := (n - 2) / 2

/-- Auxiliary definition `mbiasA`. -/
noncomputable def mbiasA (i : Fin (mbiasK n)) : Fin n :=
  (otherEquiv hXY ⟨i.val, by unfold mbiasK; omega⟩).val

/-- Auxiliary definition `mbiasB`. -/
noncomputable def mbiasB (i : Fin (mbiasK n)) : Fin n :=
  (otherEquiv hXY ⟨mbiasK n + i.val, by unfold mbiasK; omega⟩).val

lemma mbiasA_ne_X (i : Fin (mbiasK n)) : mbiasA hXY i ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).1

lemma mbiasA_ne_Y (i : Fin (mbiasK n)) : mbiasA hXY i ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).2

lemma mbiasB_ne_X (i : Fin (mbiasK n)) : mbiasB hXY i ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).1

lemma mbiasB_ne_Y (i : Fin (mbiasK n)) : mbiasB hXY i ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).2

lemma mbiasA_inj : Function.Injective (mbiasA (n := n) hXY) := by
  intro i j h
  have := (otherEquiv hXY).injective (Subtype.ext h)
  exact Fin.ext (by simpa using congrArg Fin.val this)

lemma mbiasB_inj : Function.Injective (mbiasB (n := n) hXY) := by
  intro i j h
  have := (otherEquiv hXY).injective (Subtype.ext h)
  have hval : mbiasK n + i.val = mbiasK n + j.val := congrArg Fin.val this
  exact Fin.ext (by omega)

lemma mbiasA_ne_B (i j : Fin (mbiasK n)) : mbiasA hXY i ≠ mbiasB hXY j := by
  intro h
  have := (otherEquiv hXY).injective (Subtype.ext h)
  have hval : i.val = mbiasK n + j.val := congrArg Fin.val this
  omega

/-- Latent vertex indices for gadget `i`: `uX i`, `uM1 i`, `uM2 i` in `Fin (3 * mbiasK n)`. -/
def mbiasUX (i : Fin (mbiasK n)) : Fin (3 * mbiasK n) := ⟨i.val, by omega⟩
/-- Auxiliary definition `mbiasUM1`. -/
def mbiasUM1 (i : Fin (mbiasK n)) : Fin (3 * mbiasK n) := ⟨mbiasK n + i.val, by omega⟩
/-- Auxiliary definition `mbiasUM2`. -/
def mbiasUM2 (i : Fin (mbiasK n)) : Fin (3 * mbiasK n) := ⟨2 * mbiasK n + i.val, by omega⟩

/-- Parallel M-Bias DAG `G_b` for bitstring `b : Fin (mbiasK n) → Bool`. -/
noncomputable def mbiasDAG (b : Fin (mbiasK n) → Bool) : CausalDAG n (3 * mbiasK n) where
  edgeSet := fun a => Set.ofPred fun c =>
    match a, c with
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (∃ i, u = mbiasA hXY i ∧ v = Y) ∨
        (∃ i, b i = true ∧ u = mbiasB hXY i ∧ (v = mbiasA hXY i ∨ v = Y))
    | Sum.inr u, Sum.inl v =>
        (∃ i, u = mbiasUX i ∧ (v = X ∨ v = mbiasA hXY i)) ∨
        (∃ i, b i = false ∧ u = mbiasUM1 i ∧ (v = X ∨ v = mbiasB hXY i)) ∨
        (∃ i, b i = false ∧ u = mbiasUM2 i ∧ (v = Y ∨ v = mbiasB hXY i))
    | _, _ => False
  topo a :=
    match a with
    | Sum.inr _ => 0
    | Sum.inl v =>
        if ∃ i, v = mbiasB hXY i then 1
        else if ∃ i, v = mbiasA hXY i then 2
        else if v = X then 3
        else if v = Y then 4
        else 5
  acyclic := by
    intro a c hac
    cases a with
    | inr u =>
      cases c with
      | inr _ => exact False.elim hac
      | inl v =>
        dsimp only
        split_ifs <;> omega
    | inl u =>
      cases c with
      | inr _ => exact False.elim hac
      | inl v =>
        have hXnB : ¬ ∃ i, X = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_X hXY i h.symm
        have hXnA : ¬ ∃ i, X = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_X hXY i h.symm
        have hYnB : ¬ ∃ i, Y = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_Y hXY i h.symm
        have hYnA : ¬ ∃ i, Y = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_Y hXY i h.symm
        rcases hac with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, _, rfl, rfl | rfl⟩
        · simp [hXnB, hXnA, hYnB, hYnA, hXY.symm]
        · have hAnB : ¬ ∃ j, mbiasA hXY i = mbiasB hXY j := fun ⟨j, h⟩ => mbiasA_ne_B hXY i j h
          simp [hAnB, hYnB, hYnA, hXY.symm, show ∃ j, mbiasA hXY i = mbiasA hXY j from ⟨i, rfl⟩]
        · have hAnB : ¬ ∃ j, mbiasA hXY i = mbiasB hXY j := fun ⟨j, h⟩ => mbiasA_ne_B hXY i j h
          simp [hAnB, show ∃ j, mbiasB hXY i = mbiasB hXY j from ⟨i, rfl⟩,
            show ∃ j, mbiasA hXY i = mbiasA hXY j from ⟨i, rfl⟩]
        · simp [hYnB, hYnA, hXY.symm, show ∃ j, mbiasB hXY i = mbiasB hXY j from ⟨i, rfl⟩]

lemma mbiasDAG_no_Y_to_X (b : Fin (mbiasK n) → Bool) :
    ¬ Reaches (mbiasDAG hXY b).edge (Sum.inl Y) (Sum.inl X) := by
  intro h
  have hle := reaches_topo_le (mbiasDAG hXY b).acyclic h
  have hXnB : ¬ ∃ i, X = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_X hXY i h.symm
  have hXnA : ¬ ∃ i, X = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_X hXY i h.symm
  have hYnB : ¬ ∃ i, Y = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_Y hXY i h.symm
  have hYnA : ¬ ∃ i, Y = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_Y hXY i h.symm
  simp [mbiasDAG, hXnB, hXnA, hYnB, hYnA, hXY.symm] at hle

/-- Canonical valid adjustment set `S_b = {A_i} ∪ {B_i | b i = true}`. -/
noncomputable def mbiasTargetSet (b : Fin (mbiasK n) → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (∃ i, v = mbiasA hXY i) ∨ (∃ i, b i = true ∧ v = mbiasB hXY i))

lemma mbiasDAG_descXY (b : Fin (mbiasK n) → Bool) (v : Fin n) :
    v ∈ descXY (mbiasDAG hXY b) X Y ↔ v = X ∨ v = Y := by
  rw [mem_descXY]
  constructor
  · rintro (hXv | hYv)
    · rcases Relation.ReflTransGen.cases_head hXv with heq | ⟨w, hstep, hrest⟩
      · exact Or.inl (Sum.inl.inj heq).symm
      · cases w with
        | inr _ => exact False.elim hstep
        | inl wv =>
          have hwY : wv = Y := by
            rcases hstep with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
            · rfl
            · exact absurd h.symm (mbiasA_ne_X hXY i)
            · exact absurd h.symm (mbiasB_ne_X hXY i)
          subst hwY
          rcases Relation.ReflTransGen.cases_head hrest with heq2 | ⟨w2, hstep2, _⟩
          · exact Or.inr (Sum.inl.inj heq2).symm
          · cases w2 with
            | inr _ => exact False.elim hstep2
            | inl _ =>
              rcases hstep2 with ⟨hYX, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
              · exact absurd hYX.symm hXY
              · exact absurd h.symm (mbiasA_ne_Y hXY i)
              · exact absurd h.symm (mbiasB_ne_Y hXY i)
    · rcases Relation.ReflTransGen.cases_head hYv with heq | ⟨w, hstep, _⟩
      · exact Or.inr (Sum.inl.inj heq).symm
      · cases w with
        | inr _ => exact False.elim hstep
        | inl _ =>
          rcases hstep with ⟨hYX, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
          · exact absurd hYX.symm hXY
          · exact absurd h.symm (mbiasA_ne_Y hXY i)
          · exact absurd h.symm (mbiasB_ne_Y hXY i)
  · rintro (rfl | rfl)
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr Relation.ReflTransGen.refl

/-- Every valid adjustment set of `mbiasDAG b` uniquely recovers `b` (`B_i ∈ S ↔ b i = true`),
and `mbiasTargetSet b` is valid! -/
lemma mbiasDAG_valid_recovers_bit (b : Fin (mbiasK n) → Bool) {S : Finset (Fin n)}
    (hS : IsValidAdjSet (mbiasDAG hXY b) X Y S) (i : Fin (mbiasK n)) :
    mbiasA hXY i ∈ S ∧ (mbiasB hXY i ∈ S ↔ b i = true) := by
  have hAi_in : mbiasA hXY i ∈ S := by
    by_contra hnot
    have he1 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl X) :=
      ⟨Or.inl ⟨i, rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have he2 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl (mbiasA hXY i)) :=
      ⟨Or.inl ⟨i, rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have he3 : pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inl Y) :=
      ⟨Or.inr (Or.inl ⟨i, rfl, rfl⟩), fun h => mbiasA_ne_X hXY i (Sum.inl.inj h.1)⟩
    let w : DAGWalk (pbdRel (mbiasDAG hXY b) X Y) (Sum.inl X) (Sum.inl Y) :=
      .cons (Or.inr he1) (.cons (Or.inl he2) (.cons (Or.inl he3) .nil))
    have hsimp : w.IsSimple := by
      simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY, mbiasA_ne_Y hXY i,
        (mbiasA_ne_X hXY i).symm]
    have hopen : IsAncOpen (pbdRel (mbiasDAG hXY b) X Y) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl X) (Sum.inr (mbiasUX i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inr (mbiasUX i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
      have hnc2 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl (mbiasA hXY i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl Y) (Sum.inl (mbiasA hXY i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he3 hc.2
      rw [ite_eq_right hnc1, ite_eq_right hnc2]
      exact ⟨inr_not_mem_obsSet, by simp [obsSet, hnot], trivial⟩
    exact hS.2.2.2 w hsimp hopen
  refine ⟨hAi_in, ?_⟩
  cases hb : b i with
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    intro hBi_in
    -- Open M-bias path `X ← uM1 i → B_i ← uM2 i → Y` with collider `B_i ∈ S`!
    have he1 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM1 i)) (Sum.inl X) :=
      ⟨Or.inr (Or.inl ⟨i, hb, rfl, Or.inl rfl⟩), fun h => by cases h.1⟩
    have he2 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM1 i)) (Sum.inl (mbiasB hXY i)) :=
      ⟨Or.inr (Or.inl ⟨i, hb, rfl, Or.inr rfl⟩), fun h => by cases h.1⟩
    have he3 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM2 i)) (Sum.inl (mbiasB hXY i)) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inr rfl⟩), fun h => by cases h.1⟩
    have he4 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM2 i)) (Sum.inl Y) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inl rfl⟩), fun h => by cases h.1⟩
    let w : DAGWalk (pbdRel (mbiasDAG hXY b) X Y) (Sum.inl X) (Sum.inl Y) :=
      .cons (Or.inr he1) (.cons (Or.inl he2) (.cons (Or.inr he3) (.cons (Or.inl he4) .nil)))
    have hM12 : mbiasUM1 i ≠ mbiasUM2 i := by
      intro h; have := congrArg Fin.val h; simp [mbiasUM1, mbiasUM2] at this; omega
    have hsimp : w.IsSimple := by
      simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY, hM12, mbiasB_ne_Y hXY i,
        (mbiasB_ne_X hXY i).symm]
    have hopen : IsAncOpen (pbdRel (mbiasDAG hXY b) X Y) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl X) (Sum.inr (mbiasUM1 i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inr (mbiasUM1 i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
      have hnc3 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inr (mbiasUM2 i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl Y) (Sum.inr (mbiasUM2 i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he3 hc.1
      rw [ite_eq_right hnc1, ite_eq_left ⟨he2, he3⟩, ite_eq_right hnc3]
      exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr hBi_in), inr_not_mem_obsSet, trivial⟩
    exact hS.2.2.2 w hsimp hopen
  | true =>
    simp only [iff_true]
    by_contra hBi_not
    -- Open path `X ← uX i → A_i ← B_i → Y` with collider `A_i ∈ S` and non-collider `B_i ∉ S`!
    have he1 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl X) :=
      ⟨Or.inl ⟨i, rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have he2 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl (mbiasA hXY i)) :=
      ⟨Or.inl ⟨i, rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have he3 : pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inl (mbiasA hXY i)) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inl rfl⟩), fun h => mbiasB_ne_X hXY i (Sum.inl.inj h.1)⟩
    have he4 : pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inl Y) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inr rfl⟩), fun h => mbiasB_ne_X hXY i (Sum.inl.inj h.1)⟩
    let w : DAGWalk (pbdRel (mbiasDAG hXY b) X Y) (Sum.inl X) (Sum.inl Y) :=
      .cons (Or.inr he1) (.cons (Or.inl he2) (.cons (Or.inr he3) (.cons (Or.inl he4) .nil)))
    have hsimp : w.IsSimple := by
      simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY, mbiasA_ne_Y hXY i,
        mbiasB_ne_Y hXY i, (mbiasA_ne_X hXY i).symm, (mbiasB_ne_X hXY i).symm,
        mbiasA_ne_B hXY i i]
    have hopen : IsAncOpen (pbdRel (mbiasDAG hXY b) X Y) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl X) (Sum.inr (mbiasUX i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inr (mbiasUX i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
      have hnc3 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inl (mbiasB hXY i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl Y) (Sum.inl (mbiasB hXY i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he3 hc.1
      rw [ite_eq_right hnc1, ite_eq_left ⟨he2, he3⟩, ite_eq_right hnc3]
      exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr hAi_in), by simp [obsSet, hBi_not],
        trivial⟩
    exact hS.2.2.2 w hsimp hopen

lemma mbiasDAG_target_valid (b : Fin (mbiasK n) → Bool) :
    IsValidAdjSet (mbiasDAG hXY b) X Y (mbiasTargetSet hXY b) := by
  set S := mbiasTargetSet hXY b
  have hndesc : ∀ v ∈ S, v ∉ descXY (mbiasDAG hXY b) X Y := by
    intro v hv hdv
    rw [mbiasDAG_descXY] at hdv
    have hv' := (Finset.mem_filter.mp hv).2
    rcases hdv with rfl | rfl <;> rcases hv' with ⟨i, h⟩ | ⟨i, _, h⟩
    · exact mbiasA_ne_X hXY i h.symm
    · exact mbiasB_ne_X hXY i h.symm
    · exact mbiasA_ne_Y hXY i h.symm
    · exact mbiasB_ne_Y hXY i h.symm
  rw [district_criterion _ hXY (mbiasDAG_no_Y_to_X hXY b) hndesc]
  -- Show `Y` has NO incident district edge in `D(S)`!
  have hstep_B_false : ∀ {i : Fin (mbiasK n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
      b i = false →
        ¬ DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl (mbiasB hXY i)) (Sum.inl t) := by
    intro i t Obs hbi ⟨w, hlw, hfw, _, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ _ =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl _ =>
        rcases hfw.1 with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, hbj, h, _⟩
        · exact mbiasB_ne_X hXY i h
        · exact mbiasA_ne_B hXY j i h.symm
        · rw [mbiasB_inj hXY h] at hbi; rw [hbi] at hbj; cases hbj
  have hnoY : ∀ u : Fin n, ¬ DistrictEdge (mbiasDAG hXY b) X Y S u Y := by
    intro u hde
    rcases confoundingArc_exists_branch_peak (mbiasDAG hXY b) hde.2.2.1 hde.2.2.2 with
      ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
    -- Notice `Obs = obsSet (insert X (insert Y S))` contains `X, Y`, all `A_i`, and all `B_i`
    -- with `b i = true`!
    have hObs_eq : insert u (insert Y (((insert X (insert Y S)).erase u).erase Y)) =
      insert X (insert Y S) := by
      ext z
      have hYmem : Y ∈ insert X (insert Y S) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self Y _)
      constructor
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hde.1
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hYmem
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      · intro hz
        by_cases hzu : z = u
        · subst hzu; exact Finset.mem_insert_self _ _
        · by_cases hzY : z = Y
          · subst hzY; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hzY, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩))
    rw [hObs_eq] at hc_av ha_path hb_path
    have hX_in : (Sum.inl X : Fin n ⊕ Fin (3 * mbiasK n)) ∈ obsSet (insert X (insert Y S)) :=
      mem_obsSet.mpr (Finset.mem_insert_self X _)
    have hAi_in : ∀ i,
      (Sum.inl (mbiasA hXY i) : Fin n ⊕ Fin (3 * mbiasK n)) ∈ obsSet (insert X (insert Y S)) :=
      fun i =>
      mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨i, rfl⟩⟩)))
    -- Check all possible branching peaks `c`!
    cases c with
    | inl cv =>
      cases a₁ with
      | inr _ => exact False.elim hca
      | inl va =>
        -- Only `cv = mbiasB hXY i` with `b i = true` can have 2 distinct children — but then `cv
        -- ∈ S ⊆ Obs`!
        rcases hca with ⟨hcv, hva⟩ | ⟨i, hcv, hva⟩ | ⟨i, hbi, hcv, _⟩
        · subst cv; subst va
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            rcases hcb with ⟨_, hvb⟩ | ⟨j, h, _⟩ | ⟨j, _, h, _⟩
            · subst vb; exact hab₁ rfl
            · exact mbiasA_ne_X hXY j h.symm
            · exact mbiasB_ne_X hXY j h.symm
        · subst cv; subst va
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            rcases hcb with ⟨h, _⟩ | ⟨_, _, hvb⟩ | ⟨j, _, h, _⟩
            · exact mbiasA_ne_X hXY i h
            · subst vb; exact hab₁ rfl
            · exact mbiasA_ne_B hXY i j h
        · subst cv
          exact hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, hbi, rfl⟩⟩))))
    | inr lu =>
      -- `b₁` must reach `Y` avoiding `Obs` internally, so `b₁ = inl Y` OR `b₁ ∉ Obs` and reaches
      -- `Y`.
      cases b₁ with
      | inr _ => exact False.elim hcb
      | inl vb =>
        rcases hcb with ⟨i, hlu, hvb | hvb⟩ | ⟨i, hbi, hlu, hvb | hvb⟩ | ⟨i, hbi, hlu, hvb | hvb⟩
        · -- `vb = X`: `X ≠ Y` and `X ∈ Obs`, so `hb_path` fails!
          subst vb
          rcases hb_path with hXY' | hdp
          · exact hXY (Sum.inl.inj hXY')
          · exact hdp.choose_spec.2.2.1 hX_in
        · -- `vb = A_i`: `A_i ≠ Y` and `A_i ∈ Obs`, so `hb_path` fails!
          subst vb
          rcases hb_path with hAY | hdp
          · exact mbiasA_ne_Y hXY i (Sum.inl.inj hAY)
          · exact hdp.choose_spec.2.2.1 (hAi_in i)
        · -- `lu = uM1 i, vb = X`: `X ∈ Obs`, fails!
          subst vb
          rcases hb_path with hXY' | hdp
          · exact hXY (Sum.inl.inj hXY')
          · exact hdp.choose_spec.2.2.1 hX_in
        · -- `lu = uM1 i, b i = false, vb = B_i`: `B_i` has NO outgoing edges when `b i = false`!
          subst vb
          rcases hb_path with hBY | hdp
          · exact mbiasB_ne_Y hXY i (Sum.inl.inj hBY)
          · exact hstep_B_false hbi hdp
        -- `lu = uM2 i, b i = false, vb = Y`: then `a₁` must be `B_i`, which has NO outgoing edges
        -- and `B_i ∉ Obs`!
        · subst lu; subst vb
          have ha_Bi : a₁ = Sum.inl (mbiasB hXY i) := by
            cases a₁ with
            | inr _ => exact False.elim hca
            | inl va =>
              rcases hca with ⟨j, hu_eq, _⟩ | ⟨j, _, hu_eq, _⟩ | ⟨j, _, hu_eq, hva | hva⟩
              · have := congrArg Fin.val hu_eq; simp [mbiasUX, mbiasUM2] at this; omega
              · have := congrArg Fin.val hu_eq; simp [mbiasUM1, mbiasUM2] at this; omega
              · subst va; exact absurd rfl hab₁
              · have hij : i = j := Fin.ext (by
                  have := congrArg Fin.val hu_eq; simp [mbiasUM2] at this; omega)
                subst hij; rw [hva]
          rw [ha_Bi] at ha_path
          rcases ha_path with huB | hdp
          · have hu_eq : mbiasB hXY i = u := Sum.inl.inj huB
            have hBmem : mbiasB hXY i ∈ insert X (insert Y S) := hu_eq ▸ hde.1
            simp only [Finset.mem_insert] at hBmem
            rcases hBmem with hBX | hBY | hBS
            · exact mbiasB_ne_X hXY i hBX
            · exact mbiasB_ne_Y hXY i hBY
            · rcases (Finset.mem_filter.mp hBS).2 with ⟨j, hBA⟩ | ⟨j, hbj, hBB⟩
              · exact mbiasA_ne_B hXY j i hBA.symm
              · rw [mbiasB_inj hXY hBB] at hbi; rw [hbi] at hbj; cases hbj
          · exact hstep_B_false hbi hdp
        · -- `lu = uM2 i, b i = false, vb = B_i`: `B_i` has no outgoing edges!
          subst vb
          rcases hb_path with hBY | hdp
          · exact mbiasB_ne_Y hXY i (Sum.inl.inj hBY)
          · exact hstep_B_false hbi hdp
  intro hreach
  rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨u, _, hde⟩
  · exact hXY heq.symm
  · exact hnoY u hde


end ParallelMBias
end ImpossibilityFamilies
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
