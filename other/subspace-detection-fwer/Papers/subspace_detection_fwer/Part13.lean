module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness
Obstructions under the Linear Subspace Model",
Hexagon 2612.01056v1 (30 November 2026), https://hexagonmath.org/2612.01056v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subspace-detection-fwer-lean/tree/bdd162c927c4953f0bd04006cdcbb2a1427ad6a1
-/

public import Papers.subspace_detection_fwer.Part12

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 13)

Part 13 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal
attribute [local irreducible] leb1 leb1Int leb2Int
attribute [local irreducible] stdNormalProb gaussZ

open Classical in
/-- Theorem 3(b)(1): For every `σ > 0`, every `α ∈ (0, 1)`, and both calibration modes A & B,
at `d = 1, r = 1, K = 0, n = 2` (where `γ₁(U) = γ(U, 1) = 0`), Benjamini–Hochberg satisfies
`bhMFDR M mode = (α + α²) / (1 + α²) > α`, proving zero-slack mFDR control is impossible. -/
theorem bh_mfdr_exact_counterexample_K0 (σ α : ℝ) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (mode : CalibrationMode) :
    let M := counterexampleModelK0 σ α hσ hα0 hα1
    bhMFDR M mode = (α + α ^ 2) / (1 + α ^ 2) ∧ α < bhMFDR M mode := by
  intro M
  have hMn2 : blockCount 2 1 = 2 := by unfold blockCount; norm_num
  have hq1_0 : 0 < α / 2 := by linarith
  have hq1_1 : α / 2 ≤ 1 := by linarith
  set u₁ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq1_0 hq1_1
  set u₂ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hα0 hα1.le
  have hu2_le_u1 : u₂ ≤ u₁ :=
    nullThreshold_anti mode M.U M.hU M.hr M.hd M.hσ hq1_0 hq1_1 hα0 hα1.le (by linarith)
  have hobs : ∀ ε : Fin 2 → ℝ, observedSignal M ε = ε := fun ε => by
    ext i; simp [observedSignal, cleanSignal]
  have hscore : ∀ (ε : Fin 2 → ℝ) (t : Fin (2 - 1 + 1)),
      scoreMap M.U M.hdn (observedSignal M ε) t = (ε t) ^ 2 := fun ε t => by
    rw [hobs]
    unfold scoreMap l2NormSq projectedVec windowExtract
    simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply]
    simp [M, counterexampleModelK0]
  have hL_len : ∀ ε : Fin 2 → ℝ,
      (greedyPeaksList 1 M.hd (scoreMap M.U M.hdn (observedSignal M ε))).length = 2 := by
    intro ε
    set s := scoreMap M.U M.hdn (observedSignal M ε)
    have hLfull : ∀ (A : Finset (Fin 2)), ∀ t ∈ A, t ∈ greedyPeaksAux 1 M.hd s A := by
      intro A
      induction hcard : A.card using Nat.strong_induction_on generalizing A with
      | ind k ih =>
        intro t htA
        rw [greedyPeaksAux, dite_eq_left ⟨t, htA⟩]
        by_cases heq : t = argmaxFin s A ⟨t, htA⟩
        · exact List.mem_cons.mpr (Or.inl heq)
        · apply List.mem_cons_of_mem
          have htA' : t ∈ eraseNbhd 1 A (argmaxFin s A ⟨t, htA⟩) := by
            simp only [eraseNbhd, Finset.mem_filter]
            have hne : t.val ≠ (argmaxFin s A ⟨t, htA⟩).val := fun h => heq (Fin.ext h)
            exact ⟨htA, by omega⟩
          exact ih _ (hcard ▸ eraseNbhd_card_lt M.hd (argmaxFin_mem s A ⟨t, htA⟩)) _ rfl t htA'
    have huniv : (greedyPeaksList 1 M.hd s).toFinset = Finset.univ := by
      ext t; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact hLfull Finset.univ t (Finset.mem_univ t)
    have hc := congrArg Finset.card huniv
    rw [List.toFinset_card_of_nodup (greedyPeaksList_nodup 1 M.hd s), Finset.card_univ,
      Fintype.card_fin] at hc
    exact hc
  -- Define the 3 disjoint measurable events `E₂, E₁a, E₁b`
  set A₁ : Set ℝ := {x : ℝ | u₁ ≤ x ^ 2}
  set A₂ : Set ℝ := {x : ℝ | u₂ ≤ x ^ 2}
  set B₂ : Set ℝ := {x : ℝ | x ^ 2 < u₂}
  have hmA₁ : MeasurableSet A₁ :=
    (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Ici_real u₁)
  have hmA₂ : MeasurableSet A₂ :=
    (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Ici_real u₂)
  have hmB₂ : MeasurableSet B₂ :=
    (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Iio_real u₂)
  set E₂ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => A₂
  set E₁a : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 => if i = 0 then A₁ else B₂
  set E₁b : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 => if i = 0 then B₂ else A₁
  have hmE₂ : MeasurableSet E₂ := MeasurableSet.univ_pi fun _ => hmA₂
  have hmE₁a : MeasurableSet E₁a :=
    MeasurableSet.univ_pi fun i => by
      split_ifs
      · exact hmA₁
      · exact hmB₂
  have hmE₁b : MeasurableSet E₁b :=
    MeasurableSet.univ_pi fun i => by
      split_ifs
      · exact hmB₂
      · exact hmA₁
  -- Exact probabilities of `A₁, A₂, B₂` and `E₂, E₁a, E₁b`
  have hPA₁ : normalProb σ A₁ = ENNReal.ofReal (α / 2) :=
    normalProb_sq_ge_nullThreshold_d1_r1 mode hσ hq1_0 hq1_1
  have hPA₂ : normalProb σ A₂ = ENNReal.ofReal α :=
    normalProb_sq_ge_nullThreshold_d1_r1 mode hσ hα0 hα1.le
  have hPB₂ : normalProb σ B₂ = ENNReal.ofReal (1 - α) := by
    have hdisj : Disjoint A₂ B₂ := by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [A₂, B₂, Set.mem_ofPred_eq] at hx1 hx2;
        linarith
    have hunion : A₂ ∪ B₂ = Set.univ := by
      ext x; simp only [A₂, B₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true];
        exact le_or_gt u₂ (x ^ 2)
    have hsum : normalProb σ A₂ + normalProb σ B₂ = 1 := by
      rw [← (normalProb σ).union_disjoint hmA₂ hmB₂ hdisj, hunion, (normalProb σ).univ]
    rw [hPA₂] at hsum
    have hntB : normalProb σ B₂ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((normalProb σ).le_one hmB₂)
    have htr : α + (normalProb σ B₂).toReal = 1 := by
      have h1 := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hntB, ENNReal.toReal_ofReal hα0.le] at h1
      simpa using h1
    rw [← ENNReal.ofReal_toReal hntB]; congr 1; linarith
  have hPE₂ : noiseProb 2 σ E₂ = ENNReal.ofReal (α ^ 2) := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun _ => hmA₂), Fin.prod_univ_two, hPA₂,
      ← ENNReal.ofReal_mul hα0.le, sq]
  have hPE₁a : noiseProb 2 σ E₁a = ENNReal.ofReal ((α / 2) * (1 - α)) := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun i => by
      split_ifs
      · exact hmA₁
      · exact hmB₂),
      Fin.prod_univ_two, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hPA₁, hPB₂,
      ← ENNReal.ofReal_mul hq1_0.le]
  have hPE₁b : noiseProb 2 σ E₁b = ENNReal.ofReal ((1 - α) * (α / 2)) := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun i => by
      split_ifs
      · exact hmB₂
      · exact hmA₁),
      Fin.prod_univ_two, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hPA₁, hPB₂,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - α)]
  -- Exact pointwise characterization of `bhCutoff M mode (observedSignal M ε)`
  have hcut_char : ∀ ε : Fin 2 → ℝ,
      (bhCutoff M mode (observedSignal M ε) = 2 ↔ ε ∈ E₂) ∧
      (bhCutoff M mode (observedSignal M ε) = 1 ↔ ε ∈ E₁a ∨ ε ∈ E₁b) ∧
      (bhCutoff M mode (observedSignal M ε) ≤ 2) := by
    intro ε
    set y := observedSignal M ε
    set s := scoreMap M.U M.hdn y
    set L := greedyPeaksList 1 M.hd s
    have hlen : L.length = 2 := hL_len ε
    have hnodup : L.Nodup := greedyPeaksList_nodup 1 M.hd s
    have h01_ne : L[0]'(by omega) ≠ L[1]'(by omega) := by
      intro h
      have hfin :=
        List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hlen' : (greedyPeaksList 1 M.hd s).length = 2 := hlen
    have hanti : s (L[1]'(by omega)) ≤ s (L[0]'(by omega)) :=
      greedyPeaksList_antitone 1 M.hd s (by omega : 0 < (greedyPeaksList 1 M.hd s).length)
        (by omega : 1 < (greedyPeaksList 1 M.hd s).length) (by omega)
    have hpair : (L[0]'(by omega) = 0 ∧ L[1]'(by omega) = 1) ∨
      (L[0]'(by omega) = 1 ∧ L[1]'(by omega) = 0) := by
      have h0lt : 0 < L.length := by omega
      have h1lt : 1 < L.length := by omega
      have h0 : (L[0]'h0lt).val < 2 := (L[0]'h0lt).isLt
      have h1 : (L[1]'h1lt).val < 2 := (L[1]'h1lt).isLt
      have hne : (L[0]'h0lt).val ≠ (L[1]'h1lt).val := fun h => h01_ne (Fin.ext h)
      have hcases : (L[0]'h0lt).val = 0 ∨ (L[0]'h0lt).val = 1 := by omega
      rcases hcases with ha | ha
      · left;
          exact ⟨Fin.ext (by change (L[0]'h0lt).val = 0; omega), Fin.ext (by
          change (L[1]'h1lt).val = 1; omega)⟩
      · right;
          exact ⟨Fin.ext (by change (L[0]'h0lt).val = 1; omega), Fin.ext (by
          change (L[1]'h1lt).val = 0; omega)⟩
    have hmax_s : s (L[0]'(by omega)) = max ((ε 0) ^ 2) ((ε 1) ^ 2) := by
      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · dsimp only [s, y] at hanti ⊢; rw [h0, hscore]; rw [h0, h1, hscore, hscore] at hanti;
          exact (max_eq_left hanti).symm
      · dsimp only [s, y] at hanti ⊢; rw [h0, hscore]; rw [h0, h1, hscore, hscore] at hanti;
          exact (max_eq_right hanti).symm
    have hmin_s : s (L[1]'(by omega)) = min ((ε 0) ^ 2) ((ε 1) ^ 2) := by
      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · dsimp only [s, y] at hanti ⊢; rw [h1, hscore]; rw [h0, h1, hscore, hscore] at hanti;
          exact (min_eq_right hanti).symm
      · dsimp only [s, y] at hanti ⊢; rw [h1, hscore]; rw [h0, h1, hscore, hscore] at hanti;
          exact (min_eq_left hanti).symm
    have hle2 : bhCutoff M mode y ≤ 2 := (bhCutoff_le_blockCount M mode y).trans (by rw [hMn2])
    have h2_iff : bhCutoff M mode y = 2 ↔ ε ∈ E₂ := by
      have hcond2 : nullPValue mode M.U M.hr M.hd M.σ (s (L[1]'(by omega))) ≤
          ((2 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) ↔ ε ∈ E₂ := by
        have hqeq : ((2 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) = α := by
          rw [hMn2]; change (2 : ℝ) * α / 2 = α; ring
        have hs1_nn : (0 : ℝ) ≤ s (L[1]'(by omega)) := l2NormSq_nonneg _
        rw [hqeq, ← nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hα0 hα1.le hs1_nn,
          hmin_s, le_min_iff]
        change (u₂ ≤ (ε 0) ^ 2 ∧ u₂ ≤ (ε 1) ^ 2) ↔ ∀ i : Fin 2, i ∈ Set.univ → u₂ ≤ (ε i) ^ 2
        exact ⟨fun ⟨h0, h1⟩ i _ => by
          fin_cases i
          · exact h0
          · exact h1,
               fun h => ⟨h 0 (Set.mem_univ _), h 1 (Set.mem_univ _)⟩⟩
      constructor
      · intro heq
        have hspec := bhCutoff_spec_pos M mode y (by omega : 1 ≤ bhCutoff M mode y)
        have hspec2 : nullPValue mode M.U M.hr M.hd M.σ (s (L[1]'(by omega))) ≤
            ((2 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) := by
          simpa [heq] using hspec
        exact hcond2.mp hspec2
      · intro hE₂
        exact le_antisymm hle2 (bhCutoff_ge_of_mem M mode y (by omega) (by
          rw [hL_len]) (hcond2.mpr hE₂))
    have h1_iff : bhCutoff M mode y = 1 ↔ ε ∈ E₁a ∨ ε ∈ E₁b := by
      have hcond1 : nullPValue mode M.U M.hr M.hd M.σ (s (L[0]'(by omega))) ≤
          ((1 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) ↔ u₁ ≤ (ε 0) ^ 2 ∨ u₁ ≤ (ε 1) ^ 2 := by
        have hqeq : ((1 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) = α / 2 := by
          rw [hMn2]; push_cast; change (1 : ℝ) * α / 2 = α / 2; ring
        have hs0_nn : (0 : ℝ) ≤ s (L[0]'(by omega)) := l2NormSq_nonneg _
        rw [hqeq, ← nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq1_0 hq1_1 hs0_nn,
          hmax_s, le_max_iff]
      constructor
      · intro heq
        have hnot2 : ε ∉ E₂ := fun h => by have := h2_iff.mpr h; omega
        have hspec := bhCutoff_spec_pos M mode y (by omega : 1 ≤ bhCutoff M mode y)
        have hspec1 : nullPValue mode M.U M.hr M.hd M.σ (s (L[0]'(by omega))) ≤
            ((1 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) := by
          simpa [heq] using hspec
        have hmax := hcond1.mp hspec1
        have hlt2 : (ε 0) ^ 2 < u₂ ∨ (ε 1) ^ 2 < u₂ := by
          by_contra h; push Not at h
          exact hnot2 (fun i _ => by
            fin_cases i
            · exact h.1
            · exact h.2)
        rcases hmax with h0 | h1
        · left; intro i _; fin_cases i
          · simp [A₁, h0]
          · change (ε 1) ^ 2 < u₂
            rcases hlt2 with ha | hb
            · linarith
            · exact hb
        · right; intro i _; fin_cases i
          · change (ε 0) ^ 2 < u₂
            rcases hlt2 with ha | hb
            · exact ha
            · linarith
          · simp [A₁, h1]
      · intro h1ab
        have hnot2 : bhCutoff M mode y ≠ 2 := by
          intro h2
          have hmem2 := h2_iff.mp h2
          rcases h1ab with ha | hb
          · have hlt : (ε 1) ^ 2 < u₂ := by simpa [B₂] using ha 1 (Set.mem_univ _)
            have hge : u₂ ≤ (ε 1) ^ 2 := by simpa [A₂] using hmem2 1 (Set.mem_univ _)
            linarith
          · have hlt : (ε 0) ^ 2 < u₂ := by simpa [B₂] using hb 0 (Set.mem_univ _)
            have hge : u₂ ≤ (ε 0) ^ 2 := by simpa [A₂] using hmem2 0 (Set.mem_univ _)
            linarith
        have hge1 : 1 ≤ bhCutoff M mode y := by
          refine bhCutoff_ge_of_mem M mode y le_rfl (by rw [hL_len]; omega) (hcond1.mpr ?_)
          rcases h1ab with ha | hb
          · left; simpa [A₁] using ha 0 (Set.mem_univ _)
          · right; simpa [A₁] using hb 1 (Set.mem_univ _)
        omega
    exact ⟨h2_iff, h1_iff, hle2⟩
  -- Pointwise identities for `V = R` and `max(R, 1) = 1 + 1_{E₂}`
  have hV_eq_R : ∀ ε : Fin 2 → ℝ, detV M (bhDetect M mode (observedSignal M ε)) =
      bhCutoff M mode (observedSignal M ε) := fun ε => by
    rw [← bhDetect_card M mode (observedSignal M ε)]
    unfold detV detR
    have hT0 : trueSet M = ∅ := by ext t; simp [trueSet]
    rw [hT0, Finset.sdiff_empty]
  have hdisj_1a_1b : ∀ ε : Fin 2 → ℝ, ¬ (ε ∈ E₁a ∧ ε ∈ E₁b) := by
    intro ε ⟨ha, hb⟩
    have h1 : u₁ ≤ (ε 0) ^ 2 := by simpa [A₁] using ha 0 (Set.mem_univ _)
    have h2 : (ε 0) ^ 2 < u₂ := by simpa [B₂] using hb 0 (Set.mem_univ _)
    linarith
  have hdisj_2_1a : ∀ ε : Fin 2 → ℝ, ¬ (ε ∈ E₂ ∧ ε ∈ E₁a) := by
    intro ε ⟨h2, ha⟩
    have h1 : u₂ ≤ (ε 1) ^ 2 := by simpa [A₂] using h2 1 (Set.mem_univ _)
    have hlt : (ε 1) ^ 2 < u₂ := by simpa [B₂] using ha 1 (Set.mem_univ _)
    linarith
  have hdisj_2_1b : ∀ ε : Fin 2 → ℝ, ¬ (ε ∈ E₂ ∧ ε ∈ E₁b) := by
    intro ε ⟨h2, hb⟩
    have h1 : u₂ ≤ (ε 0) ^ 2 := by simpa [A₂] using h2 0 (Set.mem_univ _)
    have hlt : (ε 0) ^ 2 < u₂ := by simpa [B₂] using hb 0 (Set.mem_univ _)
    linarith
  have hV_pt : ∀ ε : Fin 2 → ℝ,
      (detV M (bhDetect M mode (observedSignal M ε)) : ℝ) =
        2 * (if ε ∈ E₂ then (1 : ℝ) else 0) +
          ((if ε ∈ E₁a then (1 : ℝ) else 0) + (if ε ∈ E₁b then (1 : ℝ) else 0)) := by
    intro ε
    rw [hV_eq_R]
    obtain ⟨h2, h1, hle2⟩ := hcut_char ε
    rcases (by omega : bhCutoff M mode (observedSignal M ε) = 0 ∨
        bhCutoff M mode (observedSignal M ε) = 1 ∨
          bhCutoff M mode (observedSignal M ε) = 2) with h0 | h1e | h2e
    · rw [h0]
      have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      have hn1 : ¬ (ε ∈ E₁a ∨ ε ∈ E₁b) := fun h => by have := h1.mpr h; omega
      push Not at hn1; simp [hn2, hn1.1, hn1.2]
    · rw [h1e]
      have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      rcases h1.mp h1e with ha | hb
      · have hnb : ε ∉ E₁b := fun h => hdisj_1a_1b ε ⟨ha, h⟩
        simp [hn2, ha, hnb]
      · have hna : ε ∉ E₁a := fun h => hdisj_1a_1b ε ⟨h, hb⟩
        simp [hn2, hna, hb]
    · rw [h2e]
      have hm2 : ε ∈ E₂ := h2.mp h2e
      have hna : ε ∉ E₁a := fun h => hdisj_2_1a ε ⟨hm2, h⟩
      have hnb : ε ∉ E₁b := fun h => hdisj_2_1b ε ⟨hm2, h⟩
      simp [hm2, hna, hnb]
  have hR_pt : ∀ ε : Fin 2 → ℝ,
      (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) =
        1 + (if ε ∈ E₂ then (1 : ℝ) else 0) := by
    intro ε
    rw [bhDetect_card]
    obtain ⟨h2, _, hle2⟩ := hcut_char ε
    rcases (by omega : bhCutoff M mode (observedSignal M ε) = 0 ∨
        bhCutoff M mode (observedSignal M ε) = 1 ∨
          bhCutoff M mode (observedSignal M ε) = 2) with h0 | h1e | h2e
    · rw [h0]; have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      simp [hn2]
    · rw [h1e]; have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      simp [hn2]
    · rw [h2e]; have hm2 : ε ∈ E₂ := h2.mp h2e
      simp [hm2]; norm_num
  -- Compute `E[V] = α + α²` and `E[max(R, 1)] = 1 + α²`
  have hm_i2 : Measurable (fun ε : Fin 2 → ℝ => if ε ∈ E₂ then (1 : ℝ) else 0) :=
    measurable_ite_real hmE₂ measurable_const
  have hm_i1a : Measurable (fun ε : Fin 2 → ℝ => if ε ∈ E₁a then (1 : ℝ) else 0) :=
    measurable_ite_real hmE₁a measurable_const
  have hm_i1b : Measurable (fun ε : Fin 2 → ℝ => if ε ∈ E₁b then (1 : ℝ) else 0) :=
    measurable_ite_real hmE₁b measurable_const
  have hEV : (nnIntegral (noiseProb 2 σ) fun ε =>
      ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M ε)) : ℝ)).toReal = α + α ^ 2 := by
    simp_rw [hV_pt]
    rw [nnIntegral_add_ofReal (noiseProb 2 σ) (measurable_const_mul_real 2 hm_i2)
        (measurable_add_real hm_i1a hm_i1b) (M := 2) (by norm_num)
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num)
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_const_mul_ofReal (noiseProb 2 σ) (by norm_num) hm_i2 zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_add_ofReal (noiseProb 2 σ) hm_i1a hm_i1b (M := 1) zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num)
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₂,
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₁a,
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₁b,
      hPE₂, hPE₁a, hPE₁b,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg hq1_0.le (by linarith)) (mul_nonneg (by linarith) hq1_0.le),
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
      ENNReal.toReal_ofReal (by nlinarith)]
    ring
  have hER : (nnIntegral (noiseProb 2 σ) fun ε =>
      ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal =
        1 + α ^ 2 := by
    simp_rw [hR_pt]
    rw [nnIntegral_add_ofReal (noiseProb 2 σ) measurable_const hm_i2 (M := 1) zero_le_one
        (fun _ => zero_le_one) (fun ε => by split_ifs <;> norm_num)
        (fun _ => le_rfl) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_const_ofReal _ zero_le_one,
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₂,
      hPE₂, ← ENNReal.ofReal_add zero_le_one (sq_nonneg α),
      ENNReal.toReal_ofReal (by nlinarith)]
  have hmfdr_eq : bhMFDR M mode = (α + α ^ 2) / (1 + α ^ 2) := by
    unfold bhMFDR
    change (nnIntegral (noiseProb 2 σ) fun ε =>
        ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M ε)) : ℝ)).toReal /
      (nnIntegral (noiseProb 2 σ) fun ε =>
        ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal = _
    rw [hEV, hER]
  refine ⟨hmfdr_eq, ?_⟩
  rw [hmfdr_eq, lt_div_iff₀ (by nlinarith : 0 < 1 + α ^ 2)]
  nlinarith [sq_pos_of_pos hα0]

/-! ### Theorem 3(c)(2): Two-Object Bridge Obstruction (`γ₁ = 1/2 < 1` but `γ(U, 2) = 1`) -/

/-- The `d = 2, r = 1` constant-vector subspace `U = (1/√2, 1/√2)ᵀ`. -/
noncomputable def bridgeU : Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ _ => 1 / Real.sqrt 2

lemma bridgeU_orthonormal : bridgeU.transpose * bridgeU = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, bridgeU,
    Fin.sum_univ_two]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  nlinarith

lemma bridgeU_singleShiftIncoherence : singleShiftIncoherence bridgeU = 1 / 2 := by
  unfold singleShiftIncoherence
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [dite_eq_left ⟨1, by rw [hIco]; simp⟩]
  simp only [hIco, Finset.sup'_singleton, opNorm_fin1]
  have hval : (bridgeU.transpose * shiftMatrix 2 1 * bridgeU) 0 0 = 1 / 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, bridgeU, shiftMatrix, Fin.sum_univ_two]
    norm_num
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith
  rw [hval, abs_of_pos (by norm_num)]

lemma bridgeU_shiftIncoherence_two : shiftIncoherence bridgeU 2 = 1 := by
  unfold shiftIncoherence
  have htwo : twoShiftSet 2 2 = {(1, 1)} := by decide
  rw [bridgeU_singleShiftIncoherence, dite_eq_left ⟨(1, 1), by rw [htwo]; simp⟩]
  simp only [htwo, Finset.sup'_singleton, opNorm_fin1]
  have hval : (bridgeU.transpose * shiftMatrix 2 1 * bridgeU) 0 0 = 1 / 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, bridgeU, shiftMatrix, Fin.sum_univ_two]
    norm_num
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith
  rw [hval, abs_of_pos (by norm_num)]; norm_num

/-- Theorem 3(c)(2): At `d = 2, r = 1, U = (1/√2, 1/√2)ᵀ`, we have `singleShiftIncoherence U = 1/2
< 1`
yet `shiftIncoherence U 2 = 1`. With two objects of amplitude `μ > 0` at separation `sMin = d = 2`
(`τ₁ = 0, τ₂ = 2` inside `n = 4`), with probability at least `1/4 - 4 exp(-μ² / (16 σ²)) → 1/4`,
greedy peak extraction returns ONLY the single false bridge index `[1]` with score `> (μ / 2)²`,
simultaneously erasing BOTH true locations `{0, 2}` and producing a false positive for every
threshold
`u ≤ (μ / 2)²`. -/
theorem two_object_bridge_obstruction {σ μ u : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (hu : u ≤ (μ / 2) ^ 2) :
    let x : Fin 4 → ℝ := fun _ => μ / Real.sqrt 2
    singleShiftIncoherence bridgeU = 1 / 2 ∧
    shiftIncoherence bridgeU 2 = 1 ∧
    ENNReal.ofReal (1 / 4 - 4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) ≤
      noiseProb 4 σ {ε : Fin 4 → ℝ |
        greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = [⟨1, by omega⟩] ∧
        u ≤ scoreMap bridgeU (by omega) (x + ε) ⟨1, by omega⟩} := by
  intro x
  refine ⟨bridgeU_singleShiftIncoherence, bridgeU_shiftIncoherence_two, ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Orthonormal `4 × 2` contrast matrix `Q` giving `((ε₂ - ε₀)/√2, (ε₁ - ε₃)/√2)`
  let Q : Matrix (Fin 4) (Fin 2) ℝ := fun i j =>
    match i.val, j.val with
    | 0, 0 => -(1 / Real.sqrt 2)
    | 2, 0 => 1 / Real.sqrt 2
    | 1, 1 => 1 / Real.sqrt 2
    | 3, 1 => -(1 / Real.sqrt 2)
    | _, _ => 0
  have hQ : Q.transpose * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
       simp only [Fin.sum_univ_four, Q, Matrix.one_apply]) <;>
      norm_num <;>
      (field_simp [ne_of_gt hsq2_pos]; nlinarith)
  set A : Set (Fin 4 → ℝ) := {ε | ε 0 < ε 2 ∧ ε 3 < ε 1}
  set c_bd : ℝ := μ / (2 * Real.sqrt 2)
  have hc_pos : 0 < c_bd := div_pos hμ (mul_pos (by norm_num) hsq2_pos)
  set B : Set (Fin 4 → ℝ) := ⋂ k : Fin 4, {ε | |ε k| < c_bd}
  have hpreA : A =
    (fun ε => Q.transpose.mulVec ε) ⁻¹' Set.univ.pi (fun _ : Fin 2 => Set.Ioi (0 : ℝ)) := by
    ext ε
    simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
    have hQ0 : -(1 / Real.sqrt 2) * ε 0 + 0 * ε 1 + 1 / Real.sqrt 2 * ε 2 + 0 * ε 3 =
      (ε 2 - ε 0) / Real.sqrt 2 := by ring
    have hQ1 : 0 * ε 0 + 1 / Real.sqrt 2 * ε 1 + 0 * ε 2 + -(1 / Real.sqrt 2) * ε 3 =
      (ε 1 - ε 3) / Real.sqrt 2 := by ring
    constructor
    · intro ⟨h02, h31⟩ j
      fin_cases j
      · change -(1 / Real.sqrt 2) * ε 0 + 0 * ε 1 + 1 / Real.sqrt 2 * ε 2 + 0 * ε 3 > 0
        rw [hQ0]; exact div_pos (by linarith) hsq2_pos
      · change 0 * ε 0 + 1 / Real.sqrt 2 * ε 1 + 0 * ε 2 + -(1 / Real.sqrt 2) * ε 3 > 0
        rw [hQ1]; exact div_pos (by linarith) hsq2_pos
    · intro h
      have h0 : 0 < (ε 2 - ε 0) / Real.sqrt 2 := by
        rw [← hQ0]; exact h 0
      have h1 : 0 < (ε 1 - ε 3) / Real.sqrt 2 := by
        rw [← hQ1]; exact h 1
      exact ⟨by linarith [(div_pos_iff_of_pos_right hsq2_pos).mp h0],
             by linarith [(div_pos_iff_of_pos_right hsq2_pos).mp h1]⟩
  have hmA : MeasurableSet A := by
    rw [hpreA]
    exact measurable_mulVec Q.transpose (MeasurableSet.univ_pi fun _ => measurableSet_Ioi_real 0)
  have hmB : MeasurableSet B := MeasurableSet.iInter fun k =>
    (measurable_of_continuous_fin_real (continuous_apply k).abs) (measurableSet_Iio_real c_bd)
  -- Exact probability `P(A) = 1/4`
  have hPA : noiseProb 4 σ A = ENNReal.ofReal (1 / 4) := by
    rw [hpreA,
      noiseProb_orthonormal_proj σ Q hQ (MeasurableSet.univ_pi fun _ => measurableSet_Ioi_real 0),
      noiseProb, finPiProb_univ_pi _ _ (fun _ => measurableSet_Ioi_real 0), Fin.prod_univ_two]
    have hhalf : normalProb σ (Set.Ioi (0 : ℝ)) = 2⁻¹ := by
      change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ioi 0) = 2⁻¹
      have hpr : (fun z : ℝ => σ * z) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi]; exact mul_pos_iff_of_pos_left hσ
      rw [hpr, stdNormalProb_Ioi_eq_Ici 0, stdNormalProb_Ici_zero]
    rw [hhalf]
    have hof2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hof2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  -- Bound `P(Bᶜ) ≤ 4 exp(-μ² / (16 σ²))`
  have hPBc : noiseProb 4 σ Bᶜ ≤ ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) := by
    have hBc : Bᶜ = ⋃ k ∈ (Finset.univ : Finset (Fin 4)), {ε : Fin 4 → ℝ | c_bd ≤ |ε k|} := by
      ext ε; simp only [B, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_univ, exists_true_left, not_forall, not_lt]
    have hmk : ∀ k : Fin 4, MeasurableSet {ε : Fin 4 → ℝ | c_bd ≤ |ε k|} := fun k =>
      (measurable_of_continuous_fin_real (continuous_apply k).abs) (measurableSet_Ici_real c_bd)
    rw [hBc]
    calc noiseProb 4 σ (⋃ k ∈ (Finset.univ : Finset (Fin 4)), {ε | c_bd ≤ |ε k|})
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)), noiseProb 4 σ {ε | c_bd ≤ |ε k|} :=
          (noiseProb 4 σ).biUnion_finset_le Finset.univ _ fun k _ => hmk k
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin 4)),
        ENNReal.ofReal (expReal (-(c_bd ^ 2) / (2 * σ ^ 2))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hpi : {ε : Fin 4 → ℝ | c_bd ≤ |ε k|} =
              Set.univ.pi fun j : Fin 4 => if j = k then {v : ℝ | c_bd ≤ |v|} else Set.univ := by
            ext ε; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
            exact ⟨fun h j => by
              split_ifs with hjk
              · exact hjk ▸ h
              · trivial,
                   fun h => by have := h k; simpa using this⟩
          have hma : MeasurableSet {v : ℝ | c_bd ≤ |v|} :=
            (measurable_of_continuous_borel continuous_abs) (measurableSet_Ici_real c_bd)
          rw [hpi, noiseProb,
            finPiProb_univ_pi _ _ (fun j => by
              split_ifs
              · exact hma
              · exact MeasurableSet.univ)]
          rw [Finset.prod_eq_single k (fun j _ hne => by rw [ite_eq_right hne, (normalProb σ).univ])
            (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl]
          exact normalProb_abs_ge_le hσ hc_pos.le
      _ = ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) := by
          have hexp_eq : -(c_bd ^ 2) / (2 * σ ^ 2) = -μ ^ 2 / (16 * σ ^ 2) := by
            dsimp only [c_bd]; rw [div_pow, mul_pow, hsq2_sq]; field_simp [ne_of_gt hσ]; ring
          rw [hexp_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  -- Deterministic implication on `A ∩ B`
  set E_target : Set (Fin 4 → ℝ) := {ε : Fin 4 → ℝ |
    greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = [⟨1, by omega⟩] ∧
    u ≤ scoreMap bridgeU (by omega) (x + ε) ⟨1, by omega⟩}
  have hsub : A ∩ B ⊆ E_target := by
    intro ε ⟨⟨h02, h31⟩, hB⟩
    have hk : ∀ k : Fin 4, |ε k| < c_bd := fun k => Set.mem_iInter.mp hB k
    set s := scoreMap bridgeU (by omega) (x + ε)
    have hz : ∀ t : Fin 3,
        projectedVec bridgeU (by omega) t (x + ε) 0 =
          μ + (ε ⟨t.val, by omega⟩ + ε ⟨t.val + 1, by omega⟩) / Real.sqrt 2 := by
      intro t
      unfold projectedVec windowExtract
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, bridgeU, Pi.add_apply, x,
        Fin.sum_univ_two]
      have h0 : (⟨t.val + (0 : Fin 2).val, by omega⟩ : Fin 4) = ⟨t.val, by omega⟩ := Fin.ext (by
        simp)
      have h1 : (⟨t.val + (1 : Fin 2).val, by omega⟩ : Fin 4) = ⟨t.val + 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [h0, h1]
      field_simp [ne_of_gt hsq2_pos]
      nlinarith
    have hs_eq : ∀ t : Fin 3,
      s t = (μ + (ε ⟨t.val, by omega⟩ + ε ⟨t.val + 1, by omega⟩) / Real.sqrt 2) ^ 2 := fun t => by
      unfold s scoreMap l2NormSq; rw [Fin.sum_univ_one, hz t]
    have hbd_pair : ∀ i j : Fin 4, -(μ / 2) < (ε i + ε j) / Real.sqrt 2 := by
      intro i j
      have hi := (abs_lt.mp (hk i)).1; have hj := (abs_lt.mp (hk j)).1
      have hsum : -2 * c_bd < ε i + ε j := by linarith
      have hdiv : (-2 * c_bd) / Real.sqrt 2 < (ε i + ε j) / Real.sqrt 2 :=
        div_lt_div_of_pos_right hsum hsq2_pos
      have hsimp : (-2 * c_bd) / Real.sqrt 2 = -(μ / 2) := by
        dsimp only [c_bd]; field_simp [ne_of_gt hsq2_pos]; nlinarith
      linarith
    have hz0_pos : 0 < μ + (ε 0 + ε 1) / Real.sqrt 2 := by linarith [hbd_pair 0 1]
    have hz1_ge : μ / 2 < μ + (ε 1 + ε 2) / Real.sqrt 2 := by linarith [hbd_pair 1 2]
    have hz2_pos : 0 < μ + (ε 2 + ε 3) / Real.sqrt 2 := by linarith [hbd_pair 2 3]
    have hz1_gt0 : μ + (ε 0 + ε 1) / Real.sqrt 2 < μ + (ε 1 + ε 2) / Real.sqrt 2 := by
      have : 0 < (ε 2 - ε 0) / Real.sqrt 2 := div_pos (by linarith) hsq2_pos
      have heq : (ε 1 + ε 2) / Real.sqrt 2 - (ε 0 + ε 1) / Real.sqrt 2 =
        (ε 2 - ε 0) / Real.sqrt 2 := by ring
      linarith
    have hz1_gt2 : μ + (ε 2 + ε 3) / Real.sqrt 2 < μ + (ε 1 + ε 2) / Real.sqrt 2 := by
      have : 0 < (ε 1 - ε 3) / Real.sqrt 2 := div_pos (by linarith) hsq2_pos
      have heq : (ε 1 + ε 2) / Real.sqrt 2 - (ε 2 + ε 3) / Real.sqrt 2 =
        (ε 1 - ε 3) / Real.sqrt 2 := by ring
      linarith
    have hs0_val : s ⟨0, by omega⟩ = (μ + (ε 0 + ε 1) / Real.sqrt 2) ^ 2 := hs_eq ⟨0, by omega⟩
    have hs1_val : s ⟨1, by omega⟩ = (μ + (ε 1 + ε 2) / Real.sqrt 2) ^ 2 := hs_eq ⟨1, by omega⟩
    have hs2_val : s ⟨2, by omega⟩ = (μ + (ε 2 + ε 3) / Real.sqrt 2) ^ 2 := hs_eq ⟨2, by omega⟩
    have hs1_gt : ∀ t : Fin 3, t ≠ ⟨1, by omega⟩ → s t < s ⟨1, by omega⟩ := by
      intro t ht
      fin_cases t
      · change s ⟨0, by omega⟩ < s ⟨1, by omega⟩; rw [hs0_val, hs1_val]; nlinarith
      · exact absurd rfl ht
      · change s ⟨2, by omega⟩ < s ⟨1, by omega⟩; rw [hs2_val, hs1_val]; nlinarith
    have harg : argmaxFin s Finset.univ ⟨⟨1, by omega⟩, Finset.mem_univ _⟩ = ⟨1, by omega⟩ := by
      by_contra hne
      have hge :=
        argmaxFin_ge s Finset.univ ⟨⟨1, by omega⟩,
        Finset.mem_univ _⟩ (Finset.mem_univ ⟨1, by omega⟩)
      exact not_lt_of_ge hge (hs1_gt _ hne)
    have herase : eraseNbhd 2 (Finset.univ : Finset (Fin 3)) ⟨1, by omega⟩ = ∅ := by
      ext t; simp only [eraseNbhd, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      fin_cases t <;> decide
    have hL : greedyPeaksList 2 (by omega) s = [⟨1, by omega⟩] := by
      unfold greedyPeaksList
      rw [greedyPeaksAux, dite_eq_left ⟨⟨1, by omega⟩, Finset.mem_univ _⟩]
      dsimp only
      rw [harg, herase, greedyPeaksAux, dite_eq_right Finset.not_nonempty_empty]
    refine ⟨hL, ?_⟩
    change u ≤ s ⟨1, by omega⟩
    rw [hs1_val]
    nlinarith
  -- Measurability of `E_target` via finite-set characterization + probability lower bound
  have hmE_target : MeasurableSet E_target := by
    have hsc_c : ∀ t : Fin 3,
      Continuous (fun ε : Fin 4 → ℝ => scoreMap bridgeU (by omega) (x + ε) t) := fun t => by
      unfold scoreMap l2NormSq projectedVec windowExtract
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      refine continuous_finsetSum _ fun l _ => (Continuous.pow ?_ 2)
      exact continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_const.add (continuous_apply _))
    have hsc_m : ∀ t : Fin 3,
      Measurable (fun ε : Fin 4 → ℝ => scoreMap bridgeU (by omega) (x + ε) t) :=
      fun t => measurable_of_continuous_fin_real (hsc_c t)
    have hL_meas : ∀ L0 : List (Fin 3), MeasurableSet {ε : Fin 4 → ℝ |
        greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = L0} := by
      have haux : ∀ (Aset : Finset (Fin 3)) (L : List (Fin 3)),
          MeasurableSet {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by
            omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = L} := by
        intro Aset
        induction hcard : Aset.card using Nat.strong_induction_on generalizing Aset with
        | ind k ih =>
          intro L
          by_cases hAne : Aset.Nonempty
          · cases L with
            | nil =>
              have hemp :
                {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by
                omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = []} = ∅ := by
                ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                rw [greedyPeaksAux, dite_eq_left hAne]; simp
              rw [hemp]; exact MeasurableSet.empty
            | cons t₀ tail =>
              have hsplit :
                {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by
                omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = t₀ :: tail} =
                  {ε | argmaxFin (scoreMap bridgeU (by omega) (x + ε)) Aset hAne = t₀} ∩
                  {ε | greedyPeaksAux 2 (by
                    omega) (scoreMap bridgeU (by omega) (x + ε)) (eraseNbhd 2 Aset t₀) = tail} := by
                ext ε; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
                rw [greedyPeaksAux, dite_eq_left hAne]
                simp only [List.cons.injEq]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [h1] at h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rwa [h1]⟩⟩
              rw [hsplit]
              by_cases ht₀A : t₀ ∈ Aset
              · refine MeasurableSet.inter ?_ (ih _ (hcard ▸ eraseNbhd_card_lt (by
                  omega) ht₀A) _ rfl tail)
                have harg_eq :
                  {ε : Fin 4 → ℝ | argmaxFin (scoreMap bridgeU (by omega) (x + ε)) Aset hAne = t₀} =
                    ⋂ s ∈ Aset,
                      {ε | scoreMap bridgeU (by omega) (x + ε) s ≤ scoreMap bridgeU (by
                        omega) (x + ε) t₀} ∩
                      (if s.val <
                        t₀.val then {ε | scoreMap bridgeU (by
                          omega) (x + ε) s < scoreMap bridgeU (by
                        omega) (x + ε) t₀} else Set.univ) := by
                  ext ε
                  simp only [Set.mem_ofPred_eq, argmaxFin_eq_iff _ Aset hAne t₀, ht₀A, true_and,
                    Set.mem_iInter, Set.mem_inter_iff]
                  constructor
                  · intro ⟨h1, h2⟩ s hs
                    refine ⟨h1 s hs, ?_⟩
                    split_ifs with hlt
                    · exact h2 s hs hlt
                    · trivial
                  · intro h
                    refine ⟨fun s hs => (h s hs).1, fun s hs hlt => ?_⟩
                    have h2 := (h s hs).2; rwa [ite_eq_left hlt] at h2
                rw [harg_eq]
                refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
                  MeasurableSet.inter ?_ ?_
                · have :
                    {ε : Fin 4 → ℝ | scoreMap bridgeU (by omega) (x + ε) s ≤ scoreMap bridgeU (by
                    omega) (x + ε) t₀} =
                      (fun ε => scoreMap bridgeU (by
                        omega) (x + ε) t₀ +
                        -(scoreMap bridgeU (by omega) (x + ε) s)) ⁻¹' Set.Ici 0 := by
                    ext ε; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici];
                      constructor <;> intro h <;> linarith
                  rw [this];
                    exact (measurable_add_real (hsc_m t₀) (measurable_neg_real (hsc_m s)))
                    (measurableSet_Ici_real 0)
                · split_ifs
                  · have :
                      {ε : Fin 4 → ℝ | scoreMap bridgeU (by omega) (x + ε) s < scoreMap bridgeU (by
                      omega) (x + ε) t₀} =
                        (fun ε => scoreMap bridgeU (by
                          omega) (x + ε) t₀ +
                          -(scoreMap bridgeU (by omega) (x + ε) s)) ⁻¹' Set.Ioi 0 := by
                      ext ε; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi];
                        constructor <;> intro h <;> linarith
                    rw [this];
                      exact (measurable_add_real (hsc_m t₀) (measurable_neg_real (hsc_m s)))
                      (measurableSet_Ioi_real 0)
                  · exact MeasurableSet.univ
              · have hemp :
                  {ε : Fin 4 →
                  ℝ | argmaxFin (scoreMap bridgeU (by omega) (x + ε)) Aset hAne = t₀} = ∅ := by
                  ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  intro heq; exact ht₀A (heq ▸ argmaxFin_mem _ Aset hAne)
                rw [hemp, Set.empty_inter]; exact MeasurableSet.empty
          · cases L with
            | nil =>
              have huniv :
                {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by
                omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = []} = Set.univ := by
                ext ε; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true];
                  rw [greedyPeaksAux, dite_eq_right hAne]
              rw [huniv]; exact MeasurableSet.univ
            | cons t₀ tail =>
              have hemp :
                {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by
                omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = t₀ :: tail} = ∅ := by
                ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false];
                  rw [greedyPeaksAux, dite_eq_right hAne]; simp
              rw [hemp]; exact MeasurableSet.empty
      exact haux Finset.univ
    exact (hL_meas [⟨1, by omega⟩]).inter ((hsc_m ⟨1, by omega⟩) (measurableSet_Ici_real u))
  have hAB_ge : ENNReal.ofReal (1 / 4 - 4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) ≤
    noiseProb 4 σ (A ∩ B) := by
    have hsplit : A = (A ∩ B) ∪ (A \ B) := by
      ext ε; by_cases h :
      ε ∈ B <;> simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, h, and_true, and_false,
      not_true_eq_false, not_false_eq_true, or_false, false_or]
    have hdisj : Disjoint (A ∩ B) (A \ B) := by
      rw [Set.disjoint_left]; intro ε h1 h2; exact h2.2 h1.2
    have hsum : noiseProb 4 σ (A ∩ B) + noiseProb 4 σ (A \ B) = ENNReal.ofReal (1 / 4) := by
      rw [← (noiseProb 4 σ).union_disjoint (hmA.inter hmB) (hmA.diff hmB) hdisj, ← hsplit, hPA]
    have hdiff_le : noiseProb 4 σ (A \ B) ≤ ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) :=
      ((noiseProb 4 σ).mono (hmA.diff hmB) hmB.compl (fun _ h => h.2)).trans hPBc
    have hnt1 : noiseProb 4 σ (A ∩ B) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb 4 σ).le_one (hmA.inter hmB))
    have hnt2 : noiseProb 4 σ (A \ B) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb 4 σ).le_one (hmA.diff hmB))
    have htr_sum : (noiseProb 4 σ (A ∩ B)).toReal + (noiseProb 4 σ (A \ B)).toReal = 1 / 4 := by
      have := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add hnt1 hnt2, ENNReal.toReal_ofReal (by norm_num)] at this; exact this
    have htr_diff : (noiseProb 4 σ (A \ B)).toReal ≤ 4 * expReal (-μ ^ 2 / (16 * σ ^ 2)) := by
      calc (noiseProb 4 σ (A \ B)).toReal
          ≤ (ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2)))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_le
        _ = 4 * expReal (-μ ^ 2 / (16 * σ ^ 2)) :=
            ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (expReal_pos _).le)
    rw [← ENNReal.ofReal_toReal hnt1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hAB_ge.trans ((noiseProb 4 σ).mono (hmA.inter hmB) hmE_target hsub)

/-! ### Theorem 3(a)(2): Concrete Pure-Rational Bonferroni FWER `> 0.05` Witness (Modes A & B) -/

/-- Helper: `expReal (-t) ≥ (1 - t / 8) ^ 8` whenever `0 ≤ t ≤ 8`. -/
lemma expReal_neg_ge_pow8 {t : ℝ} (ht : t ≤ 8) : (1 - t / 8) ^ 8 ≤ expReal (-t) := by
  have h1 : 1 - t / 8 ≤ expReal (-(t / 8)) := by
    have := one_add_le_expReal (-(t / 8)); linarith
  have hnn : 0 ≤ 1 - t / 8 := by linarith
  have hpow : (1 - t / 8) ^ 8 ≤ (expReal (-(t / 8))) ^ 8 := pow_le_pow_left₀ hnn h1 8
  have hexp8 : (expReal (-(t / 8))) ^ 8 = expReal (-t) := by
    have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
      intro m a; induction m with
      | zero => simp [expReal_zero]
      | succ m ih => rw [pow_succ, ih, ← expReal_add]; congr 1; push_cast; ring
    rw [hnp]; congr 1; ring
  rwa [hexp8] at hpow

/-- Helper: two-piece upper bound on `nnIntegral unif01` using `[0, 1/2)` and `[1/2, 1)`. -/
lemma nnIntegral_unif01_two_piece_le {f : ℝ → ℝ} (hf : Measurable f)
    (_hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), f u ≤ c₁)
    (h₂ : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1, f u ≤ c₂) :
    nnIntegral unif01 (fun u => ENNReal.ofReal (f u)) ≤ ENNReal.ofReal (c₁ / 2 + c₂ / 2) := by
  set S₁ : Set ℝ := Set.Ioo 0 (1 / 2)
  set S₂ : Set ℝ := Set.Ioo (1 / 2) 1
  set N : Set ℝ := ({0} : Set ℝ) ∪ {1 / 2} ∪ (Set.Ico (0 : ℝ) 1)ᶜ
  have hm1 : MeasurableSet S₁ := measurableSet_Ioo_real 0 (1 / 2)
  have hm2 : MeasurableSet S₂ := measurableSet_Ioo_real (1 / 2) 1
  have hmIco : MeasurableSet (Set.Ico (0 : ℝ) 1) :=
    (measurableSet_Ici_real (0 : ℝ)).inter (measurableSet_Iio_real (1 : ℝ))
  have hmN : MeasurableSet N :=
    ((measurableSet_singleton_real 0).union (measurableSet_singleton_real (1 /
      2))).union hmIco.compl
  have hN0 : unif01 N = 0 := by
    have hu : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      unif01 (A ∪ B) ≤ unif01 A + unif01 B := by
      intro A B hA hB
      have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
      rw [hsp, unif01.union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
      gcongr; exact unif01.mono (hB.diff hA) hB Set.sdiff_subset
    have hle : unif01 N ≤ unif01 {0} + unif01 {1 / 2} + unif01 (Set.Ico (0 : ℝ) 1)ᶜ := by
      refine (hu _ _ ((measurableSet_singleton_real 0).union (measurableSet_singleton_real (1 /
        2))) hmIco.compl).trans ?_
      gcongr
      exact hu _ _ (measurableSet_singleton_real 0) (measurableSet_singleton_real (1 / 2))
    rw [unif01_singleton 0, unif01_singleton (1 / 2), unif01_Ico01_compl] at hle
    exact le_antisymm (by simpa using hle) (zero_le)
  have hpt : ∀ u : ℝ, f u ≤ c₁ * (if u ∈ S₁ then (1 : ℝ) else 0) +
      (c₂ * (if u ∈ S₂ then (1 : ℝ) else 0) + (if u ∈ N then (1 : ℝ) else 0)) := by
    intro u
    by_cases h1 : u ∈ S₁
    · have h2 : u ∉ S₂ := fun h => by linarith [h1.2, h.1]
      rw [ite_eq_left h1, ite_eq_right h2, mul_one, mul_zero, zero_add]
      have hnn : 0 ≤ (if u ∈ N then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith [h₁ u h1]
    · by_cases h2 : u ∈ S₂
      · rw [ite_eq_right h1, ite_eq_left h2, mul_zero, mul_one, zero_add]
        have hnn : 0 ≤ (if u ∈ N then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith [h₂ u h2]
      · have hN : u ∈ N := by
          by_cases h01 : u ∈ Set.Ico (0 : ℝ) 1
          · rcases lt_trichotomy u (1 / 2) with hlt | heq | hgt
            · rcases eq_or_lt_of_le h01.1 with rfl | h0lt
              · exact Or.inl (Or.inl rfl)
              · exact absurd ⟨h0lt, hlt⟩ h1
            · exact Or.inl (Or.inr heq)
            · exact absurd ⟨hgt, h01.2⟩ h2
          · exact Or.inr h01
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hN, mul_zero, mul_zero, zero_add,
          zero_add]
        exact hf1 u
  have hi1 : Measurable (fun u => if u ∈ S₁ then (1 : ℝ) else 0) :=
    measurable_ite_real hm1 measurable_const
  have hi2 : Measurable (fun u => if u ∈ S₂ then (1 : ℝ) else 0) :=
    measurable_ite_real hm2 measurable_const
  have hiN : Measurable (fun u => if u ∈ N then (1 : ℝ) else 0) :=
    measurable_ite_real hmN measurable_const
  have hM2 :
    Measurable (fun u => c₂ * (if u ∈ S₂ then (1 : ℝ) else 0) + (if u ∈ N then (1 : ℝ) else 0)) :=
    measurable_add_real (measurable_const_mul_real c₂ hi2) hiN
  have hMrhs : Measurable (fun u => c₁ * (if u ∈ S₁ then (1 : ℝ) else 0) +
      (c₂ * (if u ∈ S₂ then (1 : ℝ) else 0) + (if u ∈ N then (1 : ℝ) else 0))) :=
    measurable_add_real (measurable_const_mul_real c₁ hi1) hM2
  have hmono := nnIntegral_mono unif01 (IsNNMeas.of_ofReal hf).1 (IsNNMeas.of_ofReal hf).2
    (IsNNMeas.of_ofReal hMrhs).1 (IsNNMeas.of_ofReal hMrhs).2 (fun u =>
      ENNReal.ofReal_le_ofReal (hpt u))
  have hM_val : 0 ≤ max c₁ (c₂ + 1) := le_max_of_le_left hc₁
  rw [nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₁ hi1) hM2 (M :=
    max c₁ (c₂ + 1)) hM_val
      (fun u => by split_ifs <;> linarith [hc₁])
      (fun u => by split_ifs <;> linarith [hc₂])
      (fun u =>
        by split_ifs <;> linarith [le_max_left c₁ (c₂ + 1), le_max_right c₁ (c₂ + 1), hc₁, hc₂])
      (fun u =>
        by split_ifs <;> linarith [le_max_left c₁ (c₂ + 1), le_max_right c₁ (c₂ + 1), hc₁, hc₂]),
    nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₂ hi2) hiN (M :=
      max c₂ 1) (le_max_of_le_left hc₂)
      (fun u => by split_ifs <;> linarith [hc₂]) (fun u => by split_ifs <;> norm_num)
      (fun u => by split_ifs <;> linarith [le_max_left c₂ 1, le_max_right c₂ 1, hc₂])
      (fun u => by split_ifs <;> linarith [le_max_left c₂ 1, le_max_right c₂ 1, hc₂]),
    nnIntegral_const_mul_ofReal unif01 hc₁ hi1 zero_le_one (fun u =>
      by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
    nnIntegral_const_mul_ofReal unif01 hc₂ hi2 zero_le_one (fun u =>
      by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
    nnIntegral_ofReal_ite_one unif01 hm1, nnIntegral_ofReal_ite_one unif01 hm2,
    nnIntegral_ofReal_ite_one unif01 hmN, hN0, add_zero,
    unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
    unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
    ← ENNReal.ofReal_add (mul_nonneg hc₁ (by norm_num)) (mul_nonneg hc₂ (by norm_num))] at hmono
  refine hmono.trans (ENNReal.ofReal_le_ofReal ?_); linarith

open Classical in
/-- Elementary zero-calculus upper bound `gaussZ < 16 / 5`. -/
lemma gaussZ_lt_16_div_5 : gaussZ < ENNReal.ofReal (16 / 5) := by
  -- From `stdNormalProb (Set.Ici 0) = 2⁻¹`, `gaussZ = 2 * ∫_{x ≥ 0} exp(-x²/2) dx`
  set F : ℝ → ℝ≥0∞ := fun x => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0
  have hhalf_eq : gaussZ = 2 * leb1Int F := by
    have h1 := stdNormalProb_apply (Set.Ici (0 : ℝ))
    rw [stdNormalProb_Ici_zero] at h1
    have h2 : (2 : ℝ≥0∞) * gaussZ * 2⁻¹ = 2 * gaussZ * (gaussZ⁻¹ * leb1Int F) := by
      rw [← h1]
    have hL : (2 : ℝ≥0∞) * gaussZ * 2⁻¹ = gaussZ := by
      rw [mul_comm (2 : ℝ≥0∞) gaussZ, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by
        norm_num), mul_one]
    have hR : (2 : ℝ≥0∞) * gaussZ * (gaussZ⁻¹ * leb1Int F) = 2 * leb1Int F := by
      rw [mul_assoc, ← mul_assoc gaussZ, ENNReal.mul_inv_cancel gaussZ_ne_zero gaussZ_ne_top,
        one_mul]
    rw [← hL, ← hR]; exact h2
  -- Unfold `leb1Int` over `ℤ`: negative `k` contribute `0`
  have hneg_zero : ∀ k : ℤ, k < 0 → nnIntegral unif01 (fun u => F (u + (k : ℝ))) = 0 := by
    intro k hk
    set C : Set ℝ := (Set.Ico (0 : ℝ) 1)ᶜ
    have hmC : MeasurableSet C :=
      ((measurableSet_Ici_real (0 : ℝ)).inter (measurableSet_Iio_real (1 : ℝ))).compl
    have hle : ∀ u : ℝ, F (u + (k : ℝ)) ≤ ENNReal.ofReal (if u ∈ C then (1 : ℝ) else 0) := by
      intro u
      by_cases hu : u ∈ C
      · rw [ite_eq_left hu, ENNReal.ofReal_one]
        dsimp only [F]; split_ifs
        · calc ENNReal.ofReal (gaussKernel (u + (k : ℝ)))
              ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by
                unfold gaussKernel; rw [← expReal_zero]; exact expReal_mono (by
                  nlinarith [sq_nonneg (u + (k : ℝ))]))
            _ = 1 := ENNReal.ofReal_one
        · exact zero_le_one
      · have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := by by_contra hnot; exact hu hnot
        have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have hlt : u + (k : ℝ) < 0 := by linarith [hu01.2]
        have hnot : u + (k : ℝ) ∉ Set.Ici (0 : ℝ) := not_le.mpr hlt
        dsimp only [F]; rw [ite_eq_right hnot]; exact zero_le
    have hmF : IsNNMeas (fun u => F (u + (k : ℝ))) := by
      have hre : (fun u => F (u + (k : ℝ))) = fun u =>
        ENNReal.ofReal (if (0 : ℝ) ≤ u + (k : ℝ) then gaussKernel (u + (k : ℝ)) else 0) := by
        ext u; dsimp only [F]; by_cases h : (0 : ℝ) ≤ u + (k : ℝ) <;> simp [h]
      rw [hre]
      have hset_m : MeasurableSet {u : ℝ | (0 : ℝ) ≤ u + (k : ℝ)} :=
        (measurable_of_continuous_borel (continuous_id.add continuous_const))
          (measurableSet_Ici_real 0)
      have hf_m : Measurable (fun u : ℝ => gaussKernel (u + (k : ℝ))) :=
        measurable_of_continuous_borel
          (gaussKernel_continuous.comp (continuous_id.add continuous_const))
      exact IsNNMeas.of_ofReal (by
        simpa only [Set.mem_ofPred_eq] using measurable_ite_real hset_m hf_m)
    have hmI : IsNNMeas (fun u => ENNReal.ofReal (if u ∈ C then (1 : ℝ) else 0)) :=
      IsNNMeas.of_ofReal (measurable_ite_real hmC measurable_const)
    have h0 := nnIntegral_mono unif01 hmF.1 hmF.2 hmI.1 hmI.2 hle
    rw [nnIntegral_ofReal_ite_one unif01 hmC, unif01_Ico01_compl] at h0
    exact le_antisymm h0 (zero_le)
  have htsum_nat : leb1Int F = ∑' m : ℕ, nnIntegral unif01 (fun u => F (u + (m : ℝ))) := by
    rw [leb1Int_def]
    set g : ℤ → ℝ≥0∞ := fun k => nnIntegral unif01 (fun u => F (u + (k : ℝ)))
    have hg_nat : ∀ m : ℕ, g (m : ℤ) = nnIntegral unif01 (fun u => F (u + (m : ℝ))) :=
      fun m => by simp [g]
    change (∑' k : ℤ, g k) = ∑' m : ℕ, g (m : ℤ)
    refine le_antisymm ?_ ?_
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have hfilt : ∑ k ∈ s, g k = ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), g k := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 ≤ k)]
        have h0 : ∑ k ∈ s.filter (fun k : ℤ => ¬ 0 ≤ k), g k = 0 :=
          Finset.sum_eq_zero fun k hk => hneg_zero k (by have := (Finset.mem_filter.mp hk).2; omega)
        rw [h0, add_zero]
      rw [hfilt]
      have hbij : ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), g k =
          ∑ m ∈ (s.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat, g (m : ℤ) := by
        symm
        rw [Finset.sum_image fun a ha b hb hab => by
          have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2; omega]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 := (Finset.mem_filter.mp hk).2
        congr 1; omega
      rw [hbij]
      exact sum_le_tsum ((s.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat)
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have hbij : ∑ m ∈ s, g (m : ℤ) = ∑ k ∈ s.image Int.ofNat, g k := by
        rw [Finset.sum_image fun a _ b _ hab => Int.ofNat.inj hab]
        rfl
      rw [hbij]
      exact sum_le_tsum (s.image Int.ofNat)
  -- Reusable bound `nnIntegral F(u + m) ≤ nnIntegral gaussKernel(u + m)`
  have hF_le : ∀ m : ℕ, nnIntegral unif01 (fun u => F (u + (m : ℝ))) ≤
      nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (m : ℝ)))) := fun m => by
    have hre : (fun u => F (u + (m : ℝ))) = fun u =>
      ENNReal.ofReal (if (0 : ℝ) ≤ u + (m : ℝ) then gaussKernel (u + (m : ℝ)) else 0) := by
      ext u; dsimp only [F]; by_cases h : (0 : ℝ) ≤ u + (m : ℝ) <;> simp [h]
    have hmL : IsNNMeas (fun u => F (u + (m : ℝ))) := by
      rw [hre]
      exact IsNNMeas.of_ofReal (measurable_ite_real
        ((measurable_of_continuous_borel (continuous_id.add continuous_const))
          (measurableSet_Ici_real 0))
        (measurable_of_continuous_borel
          (gaussKernel_continuous.comp (continuous_id.add continuous_const))))
    have hmR : IsNNMeas (fun u => ENNReal.ofReal (gaussKernel (u + (m : ℝ)))) :=
      IsNNMeas.of_ofReal
        (measurable_of_continuous_borel
        (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
    exact nnIntegral_mono unif01 hmL.1 hmL.2 hmR.1 hmR.2 fun u => by
      dsimp only [F]; split_ifs
      · exact le_rfl
      · exact zero_le
  have hgk_nn : ∀ x : ℝ, 0 ≤ gaussKernel x := fun x => (expReal_pos _).le
  have hgk_le1 : ∀ x : ℝ, gaussKernel x ≤ 1 := fun x => by
    unfold gaussKernel; rw [← expReal_zero]; exact expReal_mono (by nlinarith [sq_nonneg x])
  have hgk_inv : ∀ {x a : ℝ}, 0 ≤ a → a ≤ x →
    gaussKernel x ≤ (1 + a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2)⁻¹ := by
    intro x a ha hax
    have hpos : 0 < 1 + a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2 := by positivity
    have hexp_ge : 1 + a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2 ≤ expReal (x ^ 2 / 2) :=
      (expReal_ge_one_add_sq (by positivity)).trans (expReal_mono (by nlinarith))
    have hprod : expReal (-(x ^ 2 / 2)) * expReal (x ^ 2 / 2) = 1 := by
      rw [← expReal_add, neg_add_cancel, expReal_zero]
    have hinv_eq : (expReal (x ^ 2 / 2))⁻¹ = expReal (-(x ^ 2 / 2)) := by
      field_simp [ne_of_gt (expReal_pos _)]; linarith
    unfold gaussKernel
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, ← hinv_eq]
    exact inv_anti₀ hpos hexp_ge
  have hm0 : nnIntegral unif01 (fun u => F (u + ((0 : ℕ) : ℝ))) ≤
    ENNReal.ofReal (1 / 2 + 64 / 145) := by
    refine (hF_le 0).trans ((nnIntegral_unif01_two_piece_le (f :=
      fun u => gaussKernel (u + ((0 : ℕ) : ℝ)))
      (measurable_of_continuous_borel
        (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
      (fun u => hgk_nn _) (fun u => hgk_le1 _) zero_le_one (by norm_num : (0 : ℝ) ≤ 128 / 145)
      (fun u _ => hgk_le1 _) (fun u hu => by
        have := hgk_inv (a := 1 / 2) (x := u + ((0 : ℕ) : ℝ)) (by norm_num) (by
          push_cast; linarith [hu.1])
        linarith [(by
          norm_num : (1 + (1 / 2 : ℝ) ^ 2 / 2 + ((1 / 2 : ℝ) ^ 2 / 2) ^ 2 / 2)⁻¹ =
          128 / 145)])).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hm1 : nnIntegral unif01 (fun u => F (u + ((1 : ℕ) : ℝ))) ≤
    ENNReal.ofReal (4 / 13 + 64 / 353) := by
    refine (hF_le 1).trans ((nnIntegral_unif01_two_piece_le (f :=
      fun u => gaussKernel (u + ((1 : ℕ) : ℝ)))
      (measurable_of_continuous_borel
        (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
      (fun u => hgk_nn _) (fun u => hgk_le1 _) (by norm_num : (0 : ℝ) ≤ 8 / 13) (by
        norm_num : (0 : ℝ) ≤ 128 / 353)
      (fun u hu => by
        have := hgk_inv (a := 1) (x := u + ((1 : ℕ) : ℝ)) zero_le_one (by
          push_cast; linarith [hu.1])
        linarith [(by norm_num : (1 + (1 : ℝ) ^ 2 / 2 + ((1 : ℝ) ^ 2 / 2) ^ 2 / 2)⁻¹ = 8 / 13)])
      (fun u hu => by
        have := hgk_inv (a := 3 / 2) (x := u + ((1 : ℕ) : ℝ)) (by norm_num) (by
          push_cast; linarith [hu.1])
        linarith [(by
          norm_num : (1 + (3 / 2 : ℝ) ^ 2 / 2 + ((3 / 2 : ℝ) ^ 2 / 2) ^ 2 / 2)⁻¹ =
          128 / 353)])).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hexp_neg2 : expReal (-2) ≤ 1 / 7 := by
    have h2 : (7 : ℝ) < expReal 2 := by
      have he1 := expReal_one_gt_163_div_60
      have hsq : ((163 : ℝ) / 60) ^ 2 < (expReal 1) ^ 2 := by nlinarith
      have he2 : (expReal 1) ^ 2 = expReal 2 := by rw [sq, ← expReal_add]; norm_num
      linarith
    have hprod : expReal (-2) * expReal 2 = 1 := by rw [← expReal_add, neg_add_cancel, expReal_zero]
    nlinarith [expReal_pos (-2)]
  have hm_tail : ∀ j : ℕ,
    nnIntegral unif01 (fun u => F (u + ((j + 2 : ℕ) : ℝ))) ≤
    ENNReal.ofReal ((1 / 7 : ℝ) ^ (j + 1)) := by
    intro j
    have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      gaussKernel (u + ((j + 2 : ℕ) : ℝ)) ≤ (1 / 7 : ℝ) ^ (j + 1) := by
      intro u hu
      have hx : u + ((j + 2 : ℕ) : ℝ) ≥ (j : ℝ) + 2 := by push_cast; linarith [hu.1]
      have hsq : (u + ((j + 2 : ℕ) : ℝ)) ^ 2 / 2 ≥ 2 * ((j + 1 : ℕ) : ℝ) := by
        have h1 : (u + ((j + 2 : ℕ) : ℝ) - 2) ^ 2 ≥ 0 := sq_nonneg _
        push_cast at hx h1 ⊢; nlinarith
      have hpow : (expReal (-2)) ^ (j + 1) = expReal (-(2 * ((j + 1 : ℕ) : ℝ))) := by
        have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
          intro m a; induction m with
          | zero => simp [expReal_zero]
          | succ m ih => rw [pow_succ, ih, ← expReal_add]; congr 1; push_cast; ring
        rw [hnp]; congr 1; ring
      calc gaussKernel (u + ((j + 2 : ℕ) : ℝ))
          ≤ expReal (-(2 * ((j + 1 : ℕ) : ℝ))) := expReal_mono (by linarith)
        _ = (expReal (-2)) ^ (j + 1) := hpow.symm
        _ ≤ (1 / 7 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (expReal_pos _).le hexp_neg2 (j + 1)
    refine (hF_le (j +
      2)).trans ((nnIntegral_unif01_two_piece_le (f := fun u => gaussKernel (u + ((j + 2 : ℕ) : ℝ)))
      (measurable_of_continuous_borel
        (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
      (fun u => hgk_nn _) (fun u => hgk_le1 _) (by positivity) (by positivity)
      (fun u hu => hpt u ⟨hu.1, hu.2.trans (by norm_num)⟩)
      (fun u hu => hpt u ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩)).trans
      (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)))
  have hgeom : (∑' j : ℕ, ENNReal.ofReal ((1 / 7 : ℝ) ^ (j + 1))) = ENNReal.ofReal (1 / 6) := by
    have hrew : (fun j : ℕ => ENNReal.ofReal ((1 / 7 : ℝ) ^ (j + 1))) =
        fun j : ℕ => ENNReal.ofReal (1 / 7) * (ENNReal.ofReal (1 / 7)) ^ j := by
      ext j; rw [pow_succ', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 7) = ENNReal.ofReal (6 / 7) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hhalf_le : leb1Int F ≤ ENNReal.ofReal (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6) := by
    rw [htsum_nat, ennreal_tsum_eq_zero_add, ennreal_tsum_eq_zero_add]
    have htail_le : (∑' j : ℕ, nnIntegral unif01 (fun u => F (u + ((j + 1 + 1 : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (1 / 6) := by
      rw [← hgeom]; exact tsum_le_tsum fun j => hm_tail j
    calc nnIntegral unif01 (fun u => F (u + ((0 : ℕ) : ℝ))) +
          (nnIntegral unif01 (fun u => F (u + ((1 : ℕ) : ℝ))) +
            ∑' j : ℕ, nnIntegral unif01 (fun u => F (u + ((j + 1 + 1 : ℕ) : ℝ))))
        ≤ ENNReal.ofReal (1 / 2 + 64 / 145) +
          (ENNReal.ofReal (4 / 13 + 64 / 353) + ENNReal.ofReal (1 / 6)) :=
          add_le_add hm0 (add_le_add hm1 htail_le)
      _ = ENNReal.ofReal (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by
            norm_num) (by norm_num)]
          congr 1; ring
  rw [hhalf_eq]
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  calc (2 : ℝ≥0∞) * leb1Int F
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6) := by
        rw [h2eq]; gcongr
    _ = ENNReal.ofReal (2 * (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6)) :=
        (ENNReal.ofReal_mul (by norm_num)).symm
    _ < ENNReal.ofReal (16 / 5) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

open Classical in
/-- Elementary zero-calculus Gaussian tail lower bound `P(Z ≥ 5/6) > 1 / 10`. -/
lemma stdNormalProb_Ici_5_div_6_gt_one_tenth :
    ENNReal.ofReal (1 / 10) < stdNormalProb (Set.Ici (5 / 6 : ℝ)) := by
  rw [stdNormalProb_apply (Set.Ici (5 / 6 : ℝ))]
  set G : ℝ → ℝ≥0∞ := fun x => if x ∈ Set.Ici (5 / 6 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0
  have hG_meas : ∀ (k : ℤ), IsNNMeas (fun u => G (u + (k : ℝ))) := fun k => by
    have hre : (fun u => G (u + (k : ℝ))) =
        fun u => ENNReal.ofReal (if (5 / 6 : ℝ) ≤
          u + (k : ℝ) then gaussKernel (u + (k : ℝ)) else 0) := by
      ext u; dsimp only [G]; by_cases h : (5 / 6 : ℝ) ≤ u + (k : ℝ) <;> simp [h]
    rw [hre]
    exact IsNNMeas.of_ofReal (measurable_ite_real
      ((measurable_of_continuous_borel (continuous_id.add continuous_const))
        (measurableSet_Ici_real (5 / 6)))
      (measurable_of_continuous_borel
        (gaussKernel_continuous.comp (continuous_id.add continuous_const))))
  -- Piece `k = 0`: `u ∈ (5/6, 1) → gaussKernel u ≥ (15/16)^8`
  have hk0 : ENNReal.ofReal ((1 / 6 : ℝ) * (15 / 16 : ℝ) ^ 8) ≤
      nnIntegral unif01 (fun u => G (u + ((0 : ℤ) : ℝ))) := by
    set S₀ : Set ℝ := Set.Ioo (5 / 6) 1
    have hmS₀ : MeasurableSet S₀ := measurableSet_Ioo_real (5 / 6) 1
    have hi0 : Measurable (fun u => if u ∈ S₀ then (1 : ℝ) else 0) :=
      measurable_ite_real hmS₀ measurable_const
    have hpt : ∀ u : ℝ,
      ENNReal.ofReal ((15 / 16 : ℝ) ^ 8 * (if u ∈ S₀ then (1 : ℝ) else 0)) ≤
      G (u + ((0 : ℤ) : ℝ)) := by
      intro u
      by_cases hu : u ∈ S₀
      · have hge : u + ((0 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by
          simp only [Set.mem_Ici, Int.cast_zero, add_zero]; linarith [hu.1]
        rw [ite_eq_left hu, mul_one]; dsimp only [G]; rw [ite_eq_left hge]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (15 / 16 : ℝ) ^ 8 = (1 - (1 / 2 : ℝ) / 8) ^ 8 := by norm_num
          _ ≤ expReal (-(1 / 2 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
          _ ≤ gaussKernel (u + ((0 : ℤ) : ℝ)) := by
              unfold gaussKernel; exact expReal_mono (by simp; nlinarith [hu.1, hu.2])
      · rw [ite_eq_right hu, mul_zero, ENNReal.ofReal_zero]; exact zero_le
    have hmono := nnIntegral_mono unif01 (IsNNMeas.of_ofReal (measurable_const_mul_real _ hi0)).1
      (IsNNMeas.of_ofReal (measurable_const_mul_real _ hi0)).2 (hG_meas 0).1 (hG_meas 0).2 hpt
    rw [nnIntegral_const_mul_ofReal unif01 (by positivity) hi0 zero_le_one
        (fun u => by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_ofReal_ite_one unif01 hmS₀,
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)] at hmono
    exact (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)).trans hmono
  -- Piece `k = 1`: split `(0, 1)` into `(0, 1/3), (1/3, 2/3), (2/3, 1)`
  have hk1 :
    ENNReal.ofReal ((1 / 3 : ℝ) * ((8 / 9 : ℝ) ^ 8 + (119 / 144 : ℝ) ^ 8 + (3 / 4 : ℝ) ^ 8)) ≤
      nnIntegral unif01 (fun u => G (u + ((1 : ℤ) : ℝ))) := by
    set J₁ : Set ℝ := Set.Ioo 0 (1 / 3)
    set J₂ : Set ℝ := Set.Ioo (1 / 3) (2 / 3)
    set J₃ : Set ℝ := Set.Ioo (2 / 3) 1
    have hm1 : MeasurableSet J₁ := measurableSet_Ioo_real 0 (1 / 3)
    have hm2 : MeasurableSet J₂ := measurableSet_Ioo_real (1 / 3) (2 / 3)
    have hm3 : MeasurableSet J₃ := measurableSet_Ioo_real (2 / 3) 1
    have hi1 : Measurable (fun u => if u ∈ J₁ then (1 : ℝ) else 0) :=
      measurable_ite_real hm1 measurable_const
    have hi2 : Measurable (fun u => if u ∈ J₂ then (1 : ℝ) else 0) :=
      measurable_ite_real hm2 measurable_const
    have hi3 : Measurable (fun u => if u ∈ J₃ then (1 : ℝ) else 0) :=
      measurable_ite_real hm3 measurable_const
    set c₁ : ℝ := (8 / 9 : ℝ) ^ 8
    set c₂ : ℝ := (119 / 144 : ℝ) ^ 8
    set c₃ : ℝ := (3 / 4 : ℝ) ^ 8
    have hc1 : 0 ≤ c₁ := by positivity
    have hc2 : 0 ≤ c₂ := by positivity
    have hc3 : 0 ≤ c₃ := by positivity
    have hpt : ∀ u : ℝ, ENNReal.ofReal (c₁ * (if u ∈ J₁ then (1 : ℝ) else 0) +
        (c₂ * (if u ∈ J₂ then (1 : ℝ) else 0) + c₃ * (if u ∈ J₃ then (1 : ℝ) else 0))) ≤
          G (u + ((1 : ℤ) : ℝ)) := by
      intro u
      by_cases h1 : u ∈ J₁
      · have h2 : u ∉ J₂ := fun h => by linarith [h1.2, h.1]
        have h3 : u ∉ J₃ := fun h => by linarith [h1.2, h.1]
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_one, mul_zero, mul_zero,
          add_zero, add_zero]
        have hge : u + ((1 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by
          simp only [Set.mem_Ici, Int.cast_one]; linarith [h1.1]
        dsimp only [G]; rw [ite_eq_left hge]
        refine ENNReal.ofReal_le_ofReal ?_
        calc c₁ = (1 - (8 / 9 : ℝ) / 8) ^ 8 := by dsimp only [c₁]; norm_num
          _ ≤ expReal (-(8 / 9 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
          _ ≤ gaussKernel (u + ((1 : ℤ) : ℝ)) := by
              unfold gaussKernel; exact expReal_mono (by simp; nlinarith [h1.1, h1.2])
      · by_cases h2 : u ∈ J₂
        · have h3 : u ∉ J₃ := fun h => by linarith [h2.2, h.1]
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, mul_zero, mul_one, mul_zero,
            zero_add, add_zero]
          have hge : u + ((1 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by
            simp only [Set.mem_Ici, Int.cast_one]; linarith [h2.1]
          dsimp only [G]; rw [ite_eq_left hge]
          refine ENNReal.ofReal_le_ofReal ?_
          calc c₂ = (1 - (25 / 18 : ℝ) / 8) ^ 8 := by dsimp only [c₂]; norm_num
            _ ≤ expReal (-(25 / 18 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
            _ ≤ gaussKernel (u + ((1 : ℤ) : ℝ)) := by
                unfold gaussKernel; exact expReal_mono (by simp; nlinarith [h2.1, h2.2])
        · by_cases h3 : u ∈ J₃
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, mul_zero, mul_zero, mul_one,
              zero_add, zero_add]
            have hge : u + ((1 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by
              simp only [Set.mem_Ici, Int.cast_one]; linarith [h3.1]
            dsimp only [G]; rw [ite_eq_left hge]
            refine ENNReal.ofReal_le_ofReal ?_
            calc c₃ = (1 - (2 : ℝ) / 8) ^ 8 := by dsimp only [c₃]; norm_num
              _ ≤ expReal (-(2 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
              _ ≤ gaussKernel (u + ((1 : ℤ) : ℝ)) := by
                  unfold gaussKernel; exact expReal_mono (by simp; nlinarith [h3.1, h3.2])
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; simp
    have hm23 :
      Measurable (fun u =>
      c₂ * (if u ∈ J₂ then (1 : ℝ) else 0) + c₃ * (if u ∈ J₃ then (1 : ℝ) else 0)) :=
      measurable_add_real (measurable_const_mul_real c₂ hi2) (measurable_const_mul_real c₃ hi3)
    have hm123 : Measurable (fun u => c₁ * (if u ∈ J₁ then (1 : ℝ) else 0) +
        (c₂ * (if u ∈ J₂ then (1 : ℝ) else 0) + c₃ * (if u ∈ J₃ then (1 : ℝ) else 0))) :=
      measurable_add_real (measurable_const_mul_real c₁ hi1) hm23
    have hmono := nnIntegral_mono unif01 (IsNNMeas.of_ofReal hm123).1 (IsNNMeas.of_ofReal hm123).2
      (hG_meas 1).1 (hG_meas 1).2 hpt
    rw [nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₁ hi1) hm23 (M :=
      c₁ + c₂ + c₃) (by linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith),
      nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₂ hi2)
        (measurable_const_mul_real c₃ hi3)
        (M := c₂ + c₃) (by linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith),
      nnIntegral_const_mul_ofReal unif01 hc1 hi1 zero_le_one (fun u =>
        by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_const_mul_ofReal unif01 hc2 hi2 zero_le_one (fun u =>
        by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_const_mul_ofReal unif01 hc3 hi3 zero_le_one (fun u =>
        by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_ofReal_ite_one unif01 hm1, nnIntegral_ofReal_ite_one unif01 hm2,
      nnIntegral_ofReal_ite_one unif01 hm3,
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc3,
      ← ENNReal.ofReal_add (mul_nonneg hc2 (by norm_num)) (mul_nonneg hc3 (by norm_num)),
      ← ENNReal.ofReal_add (mul_nonneg hc1 (by
        norm_num)) (add_nonneg (mul_nonneg hc2 (by norm_num)) (mul_nonneg hc3 (by
        norm_num)))] at hmono
    exact (ENNReal.ofReal_le_ofReal (by dsimp only [c₁, c₂, c₃]; ring_nf; exact le_rfl)).trans hmono
  have hnum_gt : ENNReal.ofReal (33 / 100) < leb1Int G := by
    rw [leb1Int_def]
    have hsum2 : nnIntegral unif01 (fun u => G (u + ((0 : ℤ) : ℝ))) +
        nnIntegral unif01 (fun u => G (u + ((1 : ℤ) : ℝ))) ≤
        ∑' k : ℤ, nnIntegral unif01 (fun u => G (u + (k : ℝ))) := by
      have h : ∑ k ∈ ({0, 1} : Finset ℤ), nnIntegral unif01 (fun u => G (u + (k : ℝ))) ≤
          ∑' k : ℤ, nnIntegral unif01 (fun u => G (u + (k : ℝ))) :=
        sum_le_tsum ({0, 1} : Finset ℤ)
      simpa using h
    calc ENNReal.ofReal (33 / 100)
        < ENNReal.ofReal ((1 / 6 : ℝ) * (15 / 16 : ℝ) ^ 8 +
            (1 / 3 : ℝ) * ((8 / 9 : ℝ) ^ 8 + (119 / 144 : ℝ) ^ 8 + (3 / 4 : ℝ) ^ 8)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by norm_num)
      _ = ENNReal.ofReal ((1 / 6 : ℝ) * (15 / 16 : ℝ) ^ 8) +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            ((8 / 9 : ℝ) ^ 8 + (119 / 144 : ℝ) ^ 8 + (3 / 4 : ℝ) ^ 8)) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ nnIntegral unif01 (fun u => G (u + ((0 : ℤ) : ℝ))) +
          nnIntegral unif01 (fun u => G (u + ((1 : ℤ) : ℝ))) := add_le_add hk0 hk1
      _ ≤ ∑' k : ℤ, nnIntegral unif01 (fun u => G (u + (k : ℝ))) := hsum2
  -- Multiply `ENNReal.ofReal (1 / 10) * gaussZ < leb1Int G` by `gaussZ⁻¹`
  have hprod : ENNReal.ofReal (1 / 10) * gaussZ < leb1Int G := by
    calc ENNReal.ofReal (1 / 10) * gaussZ
        ≤ ENNReal.ofReal (1 / 10) * ENNReal.ofReal (16 / 5) :=
          mul_le_mul_right gaussZ_lt_16_div_5.le _
      _ = ENNReal.ofReal (8 / 25) := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ < ENNReal.ofReal (33 / 100) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by
        norm_num)
      _ < leb1Int G := hnum_gt
  have hmul : ENNReal.ofReal (1 / 10) * gaussZ * gaussZ⁻¹ < leb1Int G * gaussZ⁻¹ :=
    ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr gaussZ_ne_top)
      (ENNReal.inv_ne_top.mpr gaussZ_ne_zero) hprod
  rw [mul_assoc, ENNReal.mul_inv_cancel gaussZ_ne_zero gaussZ_ne_top, mul_one,
    mul_comm (leb1Int G)] at hmul
  exact hmul

/-- The concrete `d = 10, r = 1, n = 29, K = 1, σ = 1, α = 1/20` witness model (Theorem 3(a)(2)). -/
noncomputable def witnessU10 : Matrix (Fin 10) (Fin 1) ℝ :=
  fun _ _ => 1 / Real.sqrt 10

lemma witnessU10_orthonormal : witnessU10.transpose * witnessU10 = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, witnessU10,
    Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [ne_of_gt hsp]; nlinarith

lemma witnessU10_shift_entry (s : ℕ) (hs : s ≤ 10) :
    (witnessU10.transpose * shiftMatrix 10 s * witnessU10) 0 0 = ((10 - s : ℕ) : ℝ) / 10 := by
  have hsp : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsum_inner : ∀ i : Fin 10,
      ((shiftMatrix 10 s).mulVec (fun _ : Fin 10 => (1 : ℝ) / Real.sqrt 10) i) =
        if i.val + s < 10 then 1 / Real.sqrt 10 else 0 := fun i => by
    rw [shiftMatrix_mulVec]; split_ifs <;> rfl
  have heq : (witnessU10.transpose * shiftMatrix 10 s * witnessU10) 0 0 =
      ∑ i : Fin 10, (1 / Real.sqrt 10) * (if i.val + s < 10 then 1 / Real.sqrt 10 else 0) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, witnessU10]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : (∑ l : Fin 10, shiftMatrix 10 s i l * (1 / Real.sqrt 10)) =
        (shiftMatrix 10 s).mulVec (fun _ => 1 / Real.sqrt 10) i := rfl
    rw [hinner, hsum_inner]
  rw [heq]
  have hcard : (Finset.univ.filter fun i : Fin 10 => i.val + s < 10).card = 10 - s := by
    rw [← Fintype.card_fin (10 - s), ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (k : Fin (10 - s)) _ => (⟨k.val, by omega⟩ : Fin 10)) ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val (n := 10)) h)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 10 => i.val + s < 10)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => ¬ i.val + s < 10),
      (1 / Real.sqrt 10) * (if i.val + s < 10 then 1 / Real.sqrt 10 else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [ite_eq_right (Finset.mem_filter.mp hi).2, mul_zero]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val + s < 10),
      (1 / Real.sqrt 10) * (if i.val + s < 10 then 1 / Real.sqrt 10 else 0) =
      ((10 - s : ℕ) : ℝ) * ((1 / Real.sqrt 10) * (1 / Real.sqrt 10)) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.mp hi).2],
      Finset.sum_const, hcard, nsmul_eq_mul]
  rw [h0, add_zero, h1]
  field_simp [ne_of_gt hsp]; nlinarith


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
