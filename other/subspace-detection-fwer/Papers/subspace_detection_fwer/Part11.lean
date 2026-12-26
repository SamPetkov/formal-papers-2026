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

public import Papers.subspace_detection_fwer.Part10

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 11)

Part 11 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal
attribute [local irreducible] leb1 leb1Int leb2Int
attribute [local irreducible] stdNormalProb gaussZ

/-- Measurability of `{ε | bhCutoff M mode (observedSignal M ε) = k}`. -/
lemma measurableSet_bhCutoff_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (k : ℕ) :
    MeasurableSet {ε : Fin n → ℝ | bhCutoff M mode (observedSignal M ε) = k} := by
  have hu : {ε : Fin n → ℝ | bhCutoff M mode (observedSignal M ε) = k} =
      ⋃ L : List (Fin (n - d + 1)),
        if k ≤ L.length then
          {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
            {ε | bhCutoff M mode (observedSignal M ε) = k}
        else ∅ := by
    ext ε
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hk
      refine ⟨greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)), ?_⟩
      rw [ite_eq_left (hk ▸ bhCutoff_le_length M mode _)]
      exact ⟨rfl, hk⟩
    · rintro ⟨L, h⟩
      split_ifs at h with hle
      · exact h.2
      · exact h.elim
  rw [hu]
  refine MeasurableSet.iUnion fun L => ?_
  split_ifs with hle
  · let P_ok : ℕ → Set (Fin n → ℝ) := fun j =>
      if h : 1 ≤ j ∧ j ≤ L.length then
        {ε | nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn (observedSignal M ε) (L[j -
          1]'(by omega))) ≤
          (j : ℝ) * M.α / (blockCount n d : ℝ)}
      else ∅
    have hPok_m : ∀ j, MeasurableSet (P_ok j) := fun j => by
      dsimp only [P_ok]
      split_ifs with hj
      · exact
          ((measurable_of_continuous_borel
          (nullPValue_continuous mode M.U M.hU M.hr M.hd M.hσ)).comp
          (measurable_scoreMap_obs M (L[j - 1]'(by omega)))) (measurableSet_Iic_real _)
      · exact MeasurableSet.empty
    have heq :
      ({ε : Fin n → ℝ | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        {ε | bhCutoff M mode (observedSignal M ε) = k}) =
        {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        ((if k = 0 then Set.univ else P_ok k) ∩
          ⋂ j ∈ Finset.Icc (k + 1) L.length, (P_ok j)ᶜ) := by
      ext ε
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc,
        Set.mem_compl_iff]
      refine and_congr_right fun hL => ?_
      set S := (Finset.Icc 1 L.length).filter fun k0 =>
        if h : 1 ≤ k0 ∧ k0 ≤ L.length then
          nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn (observedSignal M ε) (L[k0 - 1]'(by
            omega))) ≤
            (k0 : ℝ) * M.α / (blockCount n d : ℝ)
        else False
      have hmem_S : ∀ j, 1 ≤ j → j ≤ L.length → (j ∈ S ↔ ε ∈ P_ok j) := by
        intro j hj1 hjl
        dsimp only [S, P_ok]
        rw [Finset.mem_filter, Finset.mem_Icc, dite_eq_left ⟨hj1, hjl⟩, dite_eq_left ⟨hj1, hjl⟩]
        simp [hj1, hjl]
      have hcut_eq : bhCutoff M mode (observedSignal M ε) =
        if hS : S.Nonempty then S.max' hS else 0 := by
        unfold bhCutoff; simp only [hL]; rfl
      rw [hcut_eq]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, Set.mem_univ, true_and, zero_add]
        constructor
        · intro h j ⟨hj1, hjl⟩ hjP
          by_cases hS : S.Nonempty
          · rw [dite_eq_left hS] at h
            have hge1 : 1 ≤ S.max' hS :=
              (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1).1
            omega
          · exact hS ⟨j, (hmem_S j hj1 hjl).mpr hjP⟩
        · intro hall
          have hS : ¬S.Nonempty := by
            rintro ⟨j, hj⟩
            have hjb := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
            exact hall j ⟨hjb.1, hjb.2⟩ ((hmem_S j hjb.1 hjb.2).mp hj)
          rw [dite_eq_right hS]
      · simp only [ite_eq_right hk0]
        have hk1 : 1 ≤ k := by omega
        constructor
        · intro h
          by_cases hS : S.Nonempty
          · rw [dite_eq_left hS] at h
            refine ⟨(hmem_S k hk1 hle).mp (h ▸ Finset.max'_mem S hS), fun j ⟨hj1, hjl⟩ hjP => ?_⟩
            have hle' := Finset.le_max' S j ((hmem_S j (by omega) hjl).mpr hjP)
            omega
          · rw [dite_eq_right hS] at h; omega
        · rintro ⟨hkP, hgt⟩
          have hkS : k ∈ S := (hmem_S k hk1 hle).mpr hkP
          rw [dite_eq_left ⟨k, hkS⟩]
          apply le_antisymm
          · by_contra hmore; push Not at hmore
            have hm := Finset.max'_mem S ⟨k, hkS⟩
            have hmb := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
            exact hgt (S.max' ⟨k, hkS⟩) ⟨hmore, hmb.2⟩ ((hmem_S _ hmb.1 hmb.2).mp hm)
          · exact Finset.le_max' S k hkS
    rw [heq]
    have hm_k : MeasurableSet (if k = 0 then Set.univ else P_ok k) := by
      split_ifs
      · exact MeasurableSet.univ
      · exact hPok_m k
    exact (measurableSet_greedyPeaksList_eq M L).inter (hm_k.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hPok_m j).compl))
  · exact MeasurableSet.empty

/-- Measurability of `{ε | bhDetect M mode (observedSignal M ε) = D}`. -/
lemma measurableSet_bhDetect_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (D : Finset (Fin (n - d + 1))) :
    MeasurableSet {ε : Fin n → ℝ | bhDetect M mode (observedSignal M ε) = D} := by
  have hsplit : {ε : Fin n → ℝ | bhDetect M mode (observedSignal M ε) = D} =
      ⋃ L : List (Fin (n - d + 1)),
        {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        ⋃ k ∈ Finset.range (L.length + 1),
          {ε | bhCutoff M mode (observedSignal M ε) = k} ∩ {ε | (L.take k).toFinset = D} := by
    ext ε
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
    constructor
    · intro h
      refine ⟨greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)), rfl,
        bhCutoff M mode (observedSignal M ε), Nat.lt_succ_of_le (bhCutoff_le_length M mode _), rfl,
          h⟩
    · rintro ⟨L, hL, k, _, hk, hD⟩
      unfold bhDetect; rwa [hL, hk]
  rw [hsplit]
  exact MeasurableSet.iUnion fun L => (measurableSet_greedyPeaksList_eq M L).inter
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (measurableSet_bhCutoff_eq M mode k).inter (MeasurableSet.const _))

open Classical in
/-- Any function of a finite-valued measurable detector is measurable! -/
lemma measurable_of_finset_detector {n m : ℕ} {D_fn : (Fin n → ℝ) → Finset (Fin m)}
    (hD : ∀ D : Finset (Fin m), MeasurableSet {ε | D_fn ε = D}) (g : Finset (Fin m) → ℝ) :
    Measurable (fun ε => g (D_fn ε)) := by
  intro E hE
  have hpre : (fun ε => g (D_fn ε)) ⁻¹' E =
    ⋃ D ∈ (Finset.univ.filter fun D : Finset (Fin m) => g D ∈ E),
      {ε | D_fn ε = D} := by
    ext ε
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨D_fn ε, h, rfl⟩, fun ⟨D, hDE, hEq⟩ => by rwa [hEq]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun _ => hD D

open Classical in
lemma measurableSet_of_finset_detector_pred {n m : ℕ} {D_fn : (Fin n → ℝ) → Finset (Fin m)}
    (hD : ∀ D : Finset (Fin m), MeasurableSet {ε | D_fn ε = D}) (P : Finset (Fin m) → Prop) :
    MeasurableSet {ε | P (D_fn ε)} := by
  have heq : {ε | P (D_fn ε)} = ⋃ D ∈ (Finset.univ.filter fun D : Finset (Fin m) => P D),
      {ε | D_fn ε = D} := by
    ext ε
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨D_fn ε, h, rfl⟩, fun ⟨D, hPD, hEq⟩ => by rwa [hEq]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun _ => hD D

lemma measurable_nullBlockMax {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (j : Fin (blockCount n d)) :
    Measurable (fun ε : Fin n → ℝ => nullBlockMax U hd hdn j ε) := by
  have hcont : Continuous (fun ε : Fin n → ℝ => nullBlockMax U hd hdn j ε) := by
    unfold nullBlockMax
    refine continuous_finset_sup' (blockSet n d j) (blockSet_nonempty hd hdn j) _ fun t _ => ?_
    unfold scoreMap l2NormSq projectedVec windowExtract
    refine continuous_finsetSum Finset.univ fun l _ => Continuous.pow ?_ 2
    change Continuous (fun ε : Fin n → ℝ => ∑ k : Fin d, U k l * ε ⟨t.val + k.val, by omega⟩)
    exact continuous_finsetSum Finset.univ fun k _ =>
      continuous_const.mul (continuous_apply (⟨t.val + k.val, by omega⟩ : Fin n))
  exact measurable_of_continuous_fin_real hcont

/-- Explicit finite-sample Bonferroni FWER slack `δ_n^{FWER}` (Theorem 1(1)). -/
noncomputable def deltaFWER {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℝ :=
  if 1 ≤ K ∧ 0 < singleShiftIncoherence M.U then barDeltaLoc M else 0

/-- Explicit finite-sample Bonferroni support-recovery error bound `β_n^{Bon}` (Theorem 1(2)). -/
noncomputable def betaBon {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  if 1 ≤ K then
    min 1 (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBon M mode - M.μMin) / M.σ))
  else 0

/-- Theorem 1(1): Explicit finite-sample Bonferroni FWER control for both Mode A and Mode B. -/
theorem bonferroni_fwer_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) :
    bonferroniFWER M mode ≤ M.α + deltaFWER M := by
  have hMn_pos_nat : 0 < blockCount n d := blockCount_pos M.hd M.hdn
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast hMn_pos_nat
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast hMn_pos_nat))
  set uB : ℝ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have huB_p : nullPValue mode M.U M.hr M.hd M.σ uB = M.α / (blockCount n d : ℝ) :=
    nullPValue_nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have hV_eq : ∀ ε : Fin n → ℝ, detV M (bonferroniDetect M mode (observedSignal M ε)) =
      falseDiscAtThresh M ε uB := by
    intro ε
    unfold detV falseDiscAtThresh
    rw [bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)]
    congr 1; ext t
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  set E_fwer : Set (Fin n → ℝ) := {ε | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))}
  set E_blk : Set (Fin n → ℝ) := ⋃ j ∈ (Finset.univ : Finset (Fin (blockCount n d))),
      {ε | uB ≤ nullBlockMax M.U M.hd M.hdn j ε}
  have hm_fwer : MeasurableSet E_fwer :=
    measurableSet_of_finset_detector_pred (measurableSet_bonferroniDetect_eq M mode) (fun D =>
      1 ≤ detV M D)
  have hm_blk_j : ∀ j : Fin (blockCount n d),
    MeasurableSet {ε : Fin n → ℝ | uB ≤ nullBlockMax M.U M.hd M.hdn j ε} :=
    fun j => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real uB)
  have hm_blk : MeasurableSet E_blk :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm_blk_j j
  have hblk_ub : noiseProb n M.σ E_blk ≤ ENNReal.ofReal M.α := by
    calc noiseProb n M.σ E_blk
        ≤ ∑ j : Fin (blockCount n d), noiseProb n M.σ {ε | uB ≤ nullBlockMax M.U M.hd M.hdn j ε} :=
          (noiseProb n M.σ).biUnion_finset_le Finset.univ _ fun j _ => hm_blk_j j
      _ ≤ ∑ _j : Fin (blockCount n d), ENNReal.ofReal (nullPValue mode M.U M.hr M.hd M.σ uB) :=
          Finset.sum_le_sum fun j _ =>
            noiseProb_nullBlockMax_ge_le mode M.U M.hU M.hr M.hd M.hdn M.hσ j uB
      _ = ENNReal.ofReal ((blockCount n d : ℝ) * (M.α / (blockCount n d : ℝ))) := by
          rw [huB_p, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal M.α := by congr 1; field_simp [ne_of_gt hMn_pos]
  by_cases hzero : K = 0 ∨ singleShiftIncoherence M.U = 0
  · -- Exact zero-slack case: `V(u_Bon) ≤ U_≥(u_Bon)` everywhere!
    have hdelta : deltaFWER M = 0 := by
      unfold deltaFWER
      rw [ite_eq_right]; rintro ⟨hK, hγ⟩
      rcases hzero with rfl | hγ0
      · omega
      · linarith
    rw [hdelta, add_zero]
    have hsub : E_fwer ⊆ E_blk := by
      intro ε hε
      simp only [E_fwer, Set.mem_ofPred_eq, hV_eq] at hε
      have hnull : ∀ t ∈ greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)),
          t ∉ trueSet M → scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t := by
        intro t _ htnot
        simp only [scoreMap, observedSignal, projectedVec_add,
          projectedVec_cleanSignal_zero_of_no_leakage M hzero htnot, zero_add]
      have hle := falseDiscAtThresh_le_blockExceedCount M hnull uB
      have hpos : 0 < blockExceedCount M.U M.hd M.hdn ε uB := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hj
      exact Set.mem_biUnion (Finset.mem_univ j) hj.2
    have hprob := ((noiseProb n M.σ).mono hm_fwer hm_blk hsub).trans hblk_ub
    unfold bonferroniFWER
    calc (noiseProb n M.σ E_fwer).toReal
        ≤ (ENNReal.ofReal M.α).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
      _ = M.α := ENNReal.toReal_ofReal M.hα0.le
  · -- General case `K ≥ 1 ∧ γ₁(U) > 0`: `{V(u_Bon) ≥ 1} ⊆ E_blk ∪ locFailureEvent M`
    have hcond : 1 ≤ K ∧ 0 < singleShiftIncoherence M.U := by
      push Not at hzero
      exact ⟨by omega, lt_of_le_of_ne (singleShiftIncoherence_nonneg M.U) (Ne.symm hzero.2)⟩
    have hdelta : deltaFWER M = barDeltaLoc M := by unfold deltaFWER; rw [ite_eq_left hcond]
    rw [hdelta]
    have hsub : E_fwer ⊆ E_blk ∪ locFailureEvent M := by
      intro ε hε
      by_cases hloc : ε ∈ locFailureEvent M
      · exact Or.inr hloc
      · left
        simp only [E_fwer, Set.mem_ofPred_eq, hV_eq] at hε
        have hnull := (locEvent_implies_greedy M hloc).2.1
        have hle := falseDiscAtThresh_le_blockExceedCount M hnull uB
        have hpos : 0 < blockExceedCount M.U M.hd M.hdn ε uB := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hj
        exact Set.mem_biUnion (Finset.mem_univ j) hj.2
    have hunion : noiseProb n M.σ (E_blk ∪ locFailureEvent M) ≤
        noiseProb n M.σ E_blk + noiseProb n M.σ (locFailureEvent M) := by
      have hsp : E_blk ∪ locFailureEvent M = E_blk ∪ (locFailureEvent M \ E_blk) := by
        ext x; by_cases hx : x ∈ E_blk <;> simp [hx]
      rw [hsp,
        (noiseProb n M.σ).union_disjoint hm_blk ((locFailureEvent_measurable M).diff hm_blk)
        disjoint_sdiff_self_right]
      gcongr;
        exact (noiseProb n M.σ).mono ((locFailureEvent_measurable M).diff hm_blk)
        (locFailureEvent_measurable M) Set.sdiff_subset
    have hprob : noiseProb n M.σ E_fwer ≤ ENNReal.ofReal (M.α + barDeltaLoc M) := by
      calc noiseProb n M.σ E_fwer
          ≤ noiseProb n M.σ (E_blk ∪ locFailureEvent M) :=
            (noiseProb n M.σ).mono hm_fwer (hm_blk.union (locFailureEvent_measurable M)) hsub
        _ ≤ noiseProb n M.σ E_blk + noiseProb n M.σ (locFailureEvent M) := hunion
        _ ≤ ENNReal.ofReal M.α + ENNReal.ofReal (barDeltaLoc M) :=
            add_le_add hblk_ub (noiseProb_locFailureEvent_le M)
        _ = ENNReal.ofReal (M.α + barDeltaLoc M) :=
            (ENNReal.ofReal_add M.hα0.le (barDeltaLoc_nonneg M)).symm
    unfold bonferroniFWER
    calc (noiseProb n M.σ E_fwer).toReal
        ≤ (ENNReal.ofReal (M.α + barDeltaLoc M)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
      _ = M.α + barDeltaLoc M := ENNReal.toReal_ofReal (add_nonneg M.hα0.le (barDeltaLoc_nonneg M))

/-- Theorem 1(1b): Exact zero-slack FWER `≤ α` whenever `K = 0` or `γ₁(U) = 0`. -/
theorem bonferroni_fwer_exact_zero_slack {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hzero : K = 0 ∨ singleShiftIncoherence M.U = 0) :
    bonferroniFWER M mode ≤ M.α := by
  have h := bonferroni_fwer_le M mode
  have hd : deltaFWER M = 0 := by
    unfold deltaFWER; rw [ite_eq_right]; rintro ⟨hK, hγ⟩
    rcases hzero with rfl | hγ0
    · omega
    · linarith
  linarith

/-- Center score threshold failure bound: for any `u ≥ 0` with `√u ≤ R_ub`,
`P(∃ j, S^Y(τ_j) < u) ≤ K * Φ((R_ub - μMin) / σ)`. -/
lemma noiseProb_center_threshold_fail_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {u R_ub : ℝ} (_hu : 0 ≤ u) (hRub : Real.sqrt u ≤ R_ub) :
    noiseProb n M.σ (⋃ j : Fin K, {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u}) ≤
      ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((R_ub - M.μMin) / M.σ)) := by
  have hm_j : ∀ j : Fin K,
    MeasurableSet {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} :=
    fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real u)
  have hbi : (⋃ j : Fin K, {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u}) =
      ⋃ j ∈ (Finset.univ : Finset (Fin K)),
        {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} := by
    ext ε; simp
  rw [hbi]
  calc noiseProb n M.σ (⋃ j ∈ (Finset.univ : Finset (Fin K)), _)
      ≤ ∑ j : Fin K, noiseProb n M.σ {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} :=
        (noiseProb n M.σ).biUnion_finset_le Finset.univ _ fun j _ => hm_j j
    _ ≤ ∑ _j : Fin K, ENNReal.ofReal (stdNormalCDF ((R_ub - M.μMin) / M.σ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hsub : {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} ⊆
            (fun ε =>
              -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ioi (M.μMin -
              R_ub) := by
          intro ε hε
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi] at hε ⊢
          have hz : projectedVec M.U M.hdn (M.τ j) (observedSignal M ε) =
              M.a j + projectedVec M.U M.hdn (M.τ j) ε := by
            rw [observedSignal, projectedVec_add, projectedVec_cleanSignal_center]
          have hcs := dotProduct_le_l2Norm_mul (unitDir M j)
            (projectedVec M.U M.hdn (M.τ j) (observedSignal M ε))
          rw [l2Norm_unitDir, one_mul] at hcs
          have hdot :
            dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) (observedSignal M ε)) =
              l2Norm (M.a j) + dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) := by
            rw [hz, dotProduct_add]
            congr 1
            rw [unitDir, smul_dotProduct, ← l2NormSq_eq_dotProduct, ← l2Norm_sq, smul_eq_mul]
            have hpos : 0 < l2Norm (M.a j) := lt_of_lt_of_le M.hμ_min (M.ha j)
            field_simp [ne_of_gt hpos]
          have hlt_norm : l2Norm (projectedVec M.U M.hdn (M.τ j) (observedSignal M ε)) <
            Real.sqrt u := by
            rw [l2Norm]; exact Real.sqrt_lt_sqrt (l2NormSq_nonneg _) hε
          have haj := M.ha j
          linarith
        have hm_rhs : MeasurableSet ((fun ε : Fin n → ℝ =>
            -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ioi (M.μMin -
              R_ub)) :=
          (measurable_neg_real (measurable_finset_sum_real Finset.univ _ fun l _ =>
            measurable_const_mul_real (unitDir M j l)
              ((measurable_pi_apply l).comp (measurable_projectedVec M.U M.hdn (M.τ j)))))
            (measurableSet_Ioi_real _)
        calc noiseProb n M.σ {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u}
            ≤ noiseProb n M.σ ((fun ε =>
              -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ioi (M.μMin -
              R_ub)) :=
              (noiseProb n M.σ).mono (hm_j j) hm_rhs hsub
          _ = normalProb M.σ (Set.Ioi (M.μMin - R_ub)) :=
              noiseProb_neg_center_dot_law M j (measurableSet_Ioi_real _)
          _ = stdNormalProb (Set.Iic ((R_ub - M.μMin) / M.σ)) := by
              rw [normalProb_Ioi M.hσ]; congr 2; ring
          _ = ENNReal.ofReal (stdNormalCDF ((R_ub - M.μMin) / M.σ)) := by
              rw [stdNormalCDF, ENNReal.ofReal_toReal
                (ne_top_of_le_ne_top ENNReal.one_ne_top
                  (stdNormalProb.le_one (measurableSet_Iic_real _)))]
    _ = ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((R_ub - M.μMin) / M.σ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg K),
          ENNReal.ofReal_natCast]

/-- Theorem 1(2): Explicit finite-sample Bonferroni simultaneous exact support-recovery power. -/
theorem bonferroni_power_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) :
    1 - betaBon M mode ≤ bonferroniPower M mode := by
  by_cases hK : 1 ≤ K
  · have hMn_pos_nat : 0 < blockCount n d := blockCount_pos M.hd M.hdn
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast hMn_pos_nat
    have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
    have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
      (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast hMn_pos_nat))
    set uB : ℝ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    have huB_nn : 0 ≤ uB := nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    set E_pow : Set (Fin n → ℝ) := {ε | trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)}
    set E_thr : Set (Fin n → ℝ) :=
      ⋃ j : Fin K, {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < uB}
    have hm_pow : MeasurableSet E_pow :=
      measurableSet_of_finset_detector_pred (measurableSet_bonferroniDetect_eq M mode) (fun D =>
        trueSet M ⊆ D)
    have hm_thr : MeasurableSet E_thr :=
      MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uB)
    have hsub : E_powᶜ ⊆ locFailureEvent M ∪ E_thr := by
      intro ε hε
      by_cases hloc : ε ∈ locFailureEvent M
      · exact Or.inl hloc
      · right
        by_contra hnot
        apply hε
        change trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)
        rw [bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)]
        have hTsub := (locEvent_implies_greedy M hloc).1
        intro t ht
        refine Finset.mem_filter.mpr ⟨hTsub ht, ?_⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        by_contra hlt; push Not at hlt
        exact hnot (Set.mem_iUnion.mpr ⟨j, hlt⟩)
    have hunion : noiseProb n M.σ (locFailureEvent M ∪ E_thr) ≤
        noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr := by
      have hsp : locFailureEvent M ∪ E_thr = locFailureEvent M ∪ (E_thr \ locFailureEvent M) := by
        ext x; by_cases hx : x ∈ locFailureEvent M <;> simp [hx]
      rw [hsp, (noiseProb n M.σ).union_disjoint (locFailureEvent_measurable M)
        (hm_thr.diff (locFailureEvent_measurable M)) disjoint_sdiff_self_right]
      gcongr;
        exact (noiseProb n M.σ).mono (hm_thr.diff (locFailureEvent_measurable M)) hm_thr
        Set.sdiff_subset
    have hfail_le : noiseProb n M.σ E_powᶜ ≤ ENNReal.ofReal (betaBon M mode) := by
      unfold betaBon; rw [ite_eq_left hK]
      have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
        rcases le_total 1 x with h | h
        · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
        · rw [min_eq_right h, min_eq_right (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      rw [hofmin]
      refine le_min ((noiseProb n M.σ).le_one hm_pow.compl) ?_
      calc noiseProb n M.σ E_powᶜ
          ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) :=
            (noiseProb n M.σ).mono hm_pow.compl ((locFailureEvent_measurable M).union hm_thr) hsub
        _ ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr := hunion
        _ ≤ ENNReal.ofReal (barDeltaLoc M) +
            ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((sqrtThresholdUBBon M mode - M.μMin) / M.σ)) :=
            add_le_add (noiseProb_locFailureEvent_le M)
              (noiseProb_center_threshold_fail_le M huB_nn (sqrt_nullThreshold_bon_le M mode))
        _ = ENNReal.ofReal (barDeltaLoc M +
          (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBon M mode - M.μMin) / M.σ)) :=
            (ENNReal.ofReal_add (barDeltaLoc_nonneg M)
              (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _))).symm
    have hcompl : noiseProb n M.σ E_pow + noiseProb n M.σ E_powᶜ = 1 := by
      rw [← (noiseProb n M.σ).union_disjoint hm_pow hm_pow.compl disjoint_compl_right,
        Set.union_compl_self, (noiseProb n M.σ).univ]
    have hnt1 : noiseProb n M.σ E_pow ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow)
    have hnt2 : noiseProb n M.σ E_powᶜ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow.compl)
    have hsum_r : (noiseProb n M.σ E_pow).toReal + (noiseProb n M.σ E_powᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add hnt1 hnt2, hcompl]; simp
    have hbeta_nn : 0 ≤ betaBon M mode := by
      unfold betaBon; rw [ite_eq_left hK]
      exact le_min zero_le_one
        (add_nonneg (barDeltaLoc_nonneg M) (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _)))
    have hfail_r : (noiseProb n M.σ E_powᶜ).toReal ≤ betaBon M mode := by
      calc (noiseProb n M.σ E_powᶜ).toReal
          ≤ (ENNReal.ofReal (betaBon M mode)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail_le
        _ = betaBon M mode := ENNReal.toReal_ofReal hbeta_nn
    unfold bonferroniPower
    change 1 - betaBon M mode ≤ (noiseProb n M.σ E_pow).toReal
    linarith
  · have hK0 : K = 0 := by omega
    subst hK0
    unfold betaBon bonferroniPower
    rw [ite_eq_right (by omega), sub_zero]
    have huniv : {ε : Fin n → ℝ | trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)} =
      Set.univ := by
      ext ε; simp [trueSet]
    rw [huniv, (noiseProb n M.σ).univ]; simp

/-! ## Section 9: Lemma 5(1), Lemma 6A, Theorem 2 (BH Power, FDR, mFDR), and Master Theorem -/

lemma logReal_pos {x : ℝ} (hx : 1 < x) : 0 < logReal x := by
  by_contra hle; push Not at hle
  have h1 : expReal (logReal x) ≤ expReal 0 := expReal_mono hle
  rw [expReal_logReal (lt_trans zero_lt_one hx), expReal_zero] at h1
  linarith

lemma nnIntegral_congr_probMeas {α : Type*} [MeasurableSpace α] {μ ν : ProbMeas α}
    (h : ∀ E : Set α, MeasurableSet E → μ E = ν E) {f : α → ℝ≥0∞} (hf : IsNNMeas f) :
    nnIntegral μ f = nnIntegral ν f := by
  unfold nnIntegral probExpect dyadicL
  refine iSup_congr fun K => congrArg (((2 ^ K : ℕ) : ℝ≥0∞) * ·) (iSup_congr fun n =>
    congrArg (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_))
  exact h _ ((isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2).2.1 _)

lemma nnIntegral_ofReal_ite_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {s : Set α} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    nnIntegral μ (fun x => ENNReal.ofReal (if x ∈ s then (1 : ℝ) else 0)) = μ s := by
  have heq : (fun x => ENNReal.ofReal (if x ∈ s then (1 : ℝ) else 0)) =
      fun x => @ite ℝ≥0∞ (x ∈ s) (Classical.propDecidable _) 1 0 := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [heq]
  exact nnIntegral_indicator_one μ hs

/-- Coordinate-mixing map combining coordinates in `S` from `p.1` and outside `S` from `p.2`. -/
def mixCoords {n : ℕ} (S : Finset (Fin n)) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun k => if k ∈ S then p.1 k else p.2 k

lemma measurable_mixCoords {n : ℕ} (S : Finset (Fin n)) :
    Measurable (mixCoords S) := by
  refine measurable_pi_iff.mpr fun k => ?_
  dsimp only [mixCoords]
  split_ifs
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

/-- Mixing independent copies of `noiseProb n σ` across complementary coordinate sets `S` and `Sᶜ`
preserves `noiseProb n σ`. -/
lemma noiseProb_mix_law (n : ℕ) (σ : ℝ) (S : Finset (Fin n)) {E : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) :
    (prodProb (noiseProb n σ) (noiseProb n σ)).map (mixCoords S) (measurable_mixCoords S) E =
      noiseProb n σ E := by
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨A, rfl⟩
  change prodProb (noiseProb n σ) (noiseProb n σ) (mixCoords S ⁻¹' (Set.univ.pi fun k =>
    (A k).val)) =
    noiseProb n σ (Set.univ.pi fun k => (A k).val)
  have hpre : mixCoords S ⁻¹' (Set.univ.pi fun k => (A k).val) =
      (Set.univ.pi fun k : Fin n => if k ∈ S then (A k).val else Set.univ) ×ˢ
      (Set.univ.pi fun k : Fin n => if k ∈ S then Set.univ else (A k).val) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mixCoords]
    constructor
    · intro h
      refine ⟨fun k => ?_, fun k => ?_⟩
      · have hk := h k; split_ifs at hk ⊢
        · exact hk
        · trivial
      · have hk := h k; split_ifs at hk ⊢
        · trivial
        · exact hk
    · rintro ⟨hx, hy⟩ k
      split_ifs with hk
      · have := hx k; rwa [ite_eq_left hk] at this
      · have := hy k; rwa [ite_eq_right hk] at this
  have hm1 : MeasurableSet (Set.univ.pi fun k : Fin n => if k ∈ S then (A k).val else Set.univ) :=
    MeasurableSet.univ_pi fun k => by
      split_ifs
      · exact (A k).property
      · exact MeasurableSet.univ
  have hm2 : MeasurableSet (Set.univ.pi fun k : Fin n => if k ∈ S then Set.univ else (A k).val) :=
    MeasurableSet.univ_pi fun k => by
      split_ifs
      · exact MeasurableSet.univ
      · exact (A k).property
  rw [hpre, prodProb_prod (noiseProb n σ) (noiseProb n σ) hm1 hm2,
    noiseProb,
      finPiProb_univ_pi _ _ (fun k => by
        split_ifs
        · exact (A k).property
        · exact MeasurableSet.univ),
    finPiProb_univ_pi _ _ (fun k => by
      split_ifs
      · exact MeasurableSet.univ
      · exact (A k).property),
    finPiProb_univ_pi _ _ (fun k => (A k).property), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [(normalProb σ).univ, mul_one]
  · rw [(normalProb σ).univ, one_mul]

/-- Two-factor independence under `noiseProb n σ` for functions depending on complementary
coordinates. -/
lemma nnIntegral_noiseProb_mul_disjoint {n : ℕ} (σ : ℝ) (S : Finset (Fin n))
    {f g : (Fin n → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_dep : ∀ x y, (∀ k ∈ S, x k = y k) → f x = f y)
    (hg_dep : ∀ x y, (∀ k, k ∉ S → x k = y k) → g x = g y) :
    nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f ε * g ε)) =
      nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f ε)) *
      nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (g ε)) := by
  have hm_fg : IsNNMeas (fun ε => ENNReal.ofReal (f ε * g ε)) :=
    IsNNMeas.of_ofReal (measurable_mul_real hf hg)
  rw [← nnIntegral_congr_probMeas (fun E hE => noiseProb_mix_law n σ S hE) hm_fg, nnIntegral_map]
  have hrew :
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal (f (mixCoords S p) * g (mixCoords S p))) =
      fun p => ENNReal.ofReal (f p.1 * g p.2) := by
    ext ⟨x, y⟩
    have hf1 : f (mixCoords S (x, y)) = f x := hf_dep _ _ fun k hk => by simp [mixCoords, hk]
    have hg1 : g (mixCoords S (x, y)) = g y := hg_dep _ _ fun k hk => by simp [mixCoords, hk]
    rw [hf1, hg1]
  rw [hrew]
  exact nnIntegral_prod_mul_ofReal_unbounded (noiseProb n σ) (noiseProb n σ) hf hg hf_nn hg_nn

/-- Finite-family independence under `noiseProb n σ` for functions depending on pairwise disjoint
coordinate blocks. -/
lemma nnIntegral_noiseProb_finset_prod_disjoint {n : ℕ} {ι : Type*} (σ : ℝ) (I : Finset ι)
    (W : ι → Finset (Fin n)) (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (W a) (W b))
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ I, Measurable (f i))
    (hf_nn : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hf_dep : ∀ i ∈ I, ∀ x y, (∀ k ∈ W i, x k = y k) → f i x = f i y) :
    nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (∏ i ∈ I, f i ε)) =
      ∏ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [nnIntegral_const_ofReal _ zero_le_one, ENNReal.ofReal_one]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Measurable (fun ε => ∏ i ∈ s, f i ε) :=
      measurable_finset_prod_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa_nn : ∀ x, 0 ≤ f a x := hf_nn a (Finset.mem_insert_self a s)
    have hfs_nn : ∀ x, 0 ≤ ∏ i ∈ s, f i x := fun x =>
      Finset.prod_nonneg fun i hi => hf_nn i (Finset.mem_insert_of_mem hi) x
    have hfa_dep : ∀ x y, (∀ k ∈ W a, x k = y k) → f a x = f a y :=
      hf_dep a (Finset.mem_insert_self a s)
    have hfs_dep : ∀ x y, (∀ k, k ∉ W a → x k = y k) → (∏ i ∈ s, f i x) = ∏ i ∈ s, f i y := by
      intro x y hxy
      refine Finset.prod_congr rfl fun i hi =>
        hf_dep i (Finset.mem_insert_of_mem hi) x y fun k hk => ?_
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      have hd := hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne
      exact hxy k (Finset.disjoint_right.mp hd hk)
    rw [nnIntegral_noiseProb_mul_disjoint σ (W a) hfa hfs hfa_nn hfs_nn hfa_dep hfs_dep,
      ih (fun b hb c hc hbc =>
        hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf_nn i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf_dep i (Finset.mem_insert_of_mem hi))]

/-! ### Lemma 5(1): 1-Dependence Odd/Even Block Parity Split -/

/-- Coordinate support `W_j = {i ∈ Fin n | j*d ≤ i < (j+2)*d - 1}` of block `j`. -/
def blockCoordSupport (n d : ℕ) (j : Fin (blockCount n d)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => j.val * d ≤ i.val ∧ i.val < (j.val + 2) * d - 1

lemma nullBlockMax_depends_on_support {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hd : 1 ≤ d) (hdn : d ≤ n) (j : Fin (blockCount n d)) {ε₁ ε₂ : Fin n → ℝ}
    (h : ∀ i ∈ blockCoordSupport n d j, ε₁ i = ε₂ i) :
    nullBlockMax U hd hdn j ε₁ = nullBlockMax U hd hdn j ε₂ := by
  have hpt : ∀ t ∈ blockSet n d j, scoreMap U hdn ε₁ t = scoreMap U hdn ε₂ t := by
    intro t ht
    rw [mem_blockSet_iff] at ht
    have ht_lo : j.val * d ≤ t.val := by rw [← ht]; exact Nat.div_mul_le_self t.val d
    have ht_hi : t.val < (j.val + 1) * d := by
      have := Nat.lt_mul_div_succ t.val (by omega : 0 < d)
      rw [ht] at this; linarith
    unfold scoreMap projectedVec windowExtract
    refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
    funext k
    apply h ⟨t.val + k.val, by omega⟩
    simp only [blockCoordSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    have hk := k.isLt
    have hmul : (j.val + 2) * d = (j.val + 1) * d + d := by ring
    omega
  unfold nullBlockMax
  exact le_antisymm
    (Finset.sup'_le _ _ fun t ht =>
      by rw [hpt t ht]; exact Finset.le_sup' (fun t => scoreMap U hdn ε₂ t) ht)
    (Finset.sup'_le _ _ fun t ht =>
      by rw [← hpt t ht]; exact Finset.le_sup' (fun t => scoreMap U hdn ε₁ t) ht)

/-- Even-indexed (0-based: `0, 2, 4, ...`, i.e., 1-based odd) block indices `O`. -/
def oddBlocks (n d : ℕ) : Finset (Fin (blockCount n d)) :=
  Finset.univ.filter fun j : Fin (blockCount n d) => j.val % 2 = 0

/-- Odd-indexed (0-based: `1, 3, 5, ...`, i.e., 1-based even) block indices `E`. -/
def evenBlocks (n d : ℕ) : Finset (Fin (blockCount n d)) :=
  Finset.univ.filter fun j : Fin (blockCount n d) => j.val % 2 = 1

lemma oddBlocks_card (n d : ℕ) : (oddBlocks n d).card = (blockCount n d + 1) / 2 := by
  symm
  rw [← Fintype.card_fin ((blockCount n d + 1) / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin ((blockCount n d + 1) / 2)) _ =>
    (⟨2 * k.val, by omega⟩ : Fin (blockCount n d))) ?_ ?_ ?_
  · intro k _; simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · intro j hj
    simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

lemma evenBlocks_card (n d : ℕ) : (evenBlocks n d).card = blockCount n d / 2 := by
  symm
  rw [← Fintype.card_fin (blockCount n d / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin (blockCount n d / 2)) _ =>
    (⟨2 * k.val + 1, by omega⟩ : Fin (blockCount n d))) ?_ ?_ ?_
  · intro k _; simp only [evenBlocks, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · intro j hj
    simp only [evenBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

lemma blockCoordSupport_disjoint_of_parity {n d : ℕ} {j₁ j₂ : Fin (blockCount n d)}
    (hpar : j₁.val % 2 = j₂.val % 2) (hne : j₁ ≠ j₂) :
    Disjoint (blockCoordSupport n d j₁) (blockCoordSupport n d j₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [blockCoordSupport, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hstep : j₁.val + 2 ≤ j₂.val := by omega
    have hmul : (j₁.val + 2) * d ≤ j₂.val * d := Nat.mul_le_mul_right d hstep
    omega
  · have hstep : j₂.val + 2 ≤ j₁.val := by omega
    have hmul : (j₂.val + 2) * d ≤ j₁.val * d := Nat.mul_le_mul_right d hstep
    omega

lemma blockExceedCount_eq_odd_add_even {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hd : 1 ≤ d) (hdn : d ≤ n) (ε : Fin n → ℝ) (u : ℝ) :
    blockExceedCount U hd hdn ε u =
      ((oddBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε)).card +
      ((evenBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε)).card := by
  unfold blockExceedCount
  have hu : Finset.univ.filter (fun j : Fin (blockCount n d) => u ≤ nullBlockMax U hd hdn j ε) =
      (oddBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε) ∪
      (evenBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, oddBlocks,
      evenBlocks]
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h]
  have hd_oe : Disjoint ((oddBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε))
      ((evenBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, oddBlocks, evenBlocks, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hu, Finset.card_union_of_disjoint hd_oe]

/-! ### Lemma 6A: Non-Identical Bernoulli MGF Chernoff & Geometric Peeling -/

/-- Kullback–Leibler divergence function `h(x) = x ln x - x + 1`. -/
noncomputable def klH (x : ℝ) : ℝ :=
  x * logReal x - x + 1

open Classical in
/-- Lemma 6A(1): Non-identical Bernoulli MGF Chernoff bound for disjoint-block indicators. -/
lemma chernoff_bernoulli_disjoint {n : ℕ} {ι : Type*} (σ : ℝ) (I : Finset ι)
    (W : ι → Finset (Fin n)) (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (W a) (W b))
    (A : ι → Set (Fin n → ℝ)) (hAm : ∀ i ∈ I, MeasurableSet (A i))
    (hA_dep : ∀ i ∈ I, ∀ x y, (∀ k ∈ W i, x k = y k) → (x ∈ A i ↔ y ∈ A i))
    {q lam : ℝ} (hq0 : 0 ≤ q) (hlam0 : 0 < lam)
    (hprob : ∀ i ∈ I, noiseProb n σ (A i) ≤ ENNReal.ofReal q) :
    noiseProb n σ {ε : Fin n →
      ℝ | (1 + lam) * (I.card : ℝ) * q ≤ ((I.filter (fun i => ε ∈ A i)).card : ℝ)} ≤
      ENNReal.ofReal (expReal (-((I.card : ℝ) * q * klH (1 + lam)))) := by
  set θ : ℝ := logReal (1 + lam)
  have h1lam : 0 < 1 + lam := by linarith
  have hθ_pos : 0 < θ := logReal_pos (by linarith)
  have hexpθ : expReal θ = 1 + lam := expReal_logReal h1lam
  let f : ι → (Fin n → ℝ) → ℝ := fun i ε => if ε ∈ A i then expReal θ else 1
  have hf_meas : ∀ i ∈ I, Measurable (f i) := by
    intro i hi
    have hrew : f i = fun ε => 1 + (expReal θ - 1) * (if ε ∈ A i then (1 : ℝ) else 0) := by
      ext ε; dsimp only [f]; split_ifs <;> ring
    rw [hrew]
    exact measurable_add_real measurable_const
      (measurable_const_mul_real _ (measurable_ite_real (hAm i hi) measurable_const))
  have hf_nn : ∀ i ∈ I, ∀ ε, 0 ≤ f i ε := fun i _ ε => by
    dsimp only [f]; split_ifs
    · exact (expReal_pos _).le
    · exact zero_le_one
  have hf_dep : ∀ i ∈ I, ∀ x y, (∀ k ∈ W i, x k = y k) → f i x = f i y := by
    intro i hi x y hxy
    dsimp only [f]
    by_cases hx : x ∈ A i
    · rw [ite_eq_left hx, ite_eq_left ((hA_dep i hi x y hxy).mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun hy => hx ((hA_dep i hi x y hxy).mpr hy))]
  -- Product equals `expReal (θ * card)`
  have hprod_eq : ∀ ε : Fin n → ℝ, (∏ i ∈ I, f i ε) =
      expReal (θ * ((I.filter (fun i => ε ∈ A i)).card : ℝ)) := by
    intro ε
    have hfi : ∀ i ∈ I, f i ε = expReal (if ε ∈ A i then θ else 0) := fun i _ => by
      dsimp only [f]; split_ifs
      · rfl
      · exact expReal_zero.symm
    rw [Finset.prod_congr rfl hfi]
    have hpe : ∀ (J : Finset ι) (g : ι → ℝ), (∏ i ∈ J, expReal (g i)) = expReal (∑ i ∈ J, g i) := by
      intro J g
      classical
      induction J using Finset.induction_on with
      | empty => simp [expReal_zero]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, expReal_add]
    rw [hpe]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound each MGF factor `E[f i] ≤ expReal (lam * q)`
  have hmgf_i : ∀ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε)) ≤
      ENNReal.ofReal (expReal (lam * q)) := by
    intro i hi
    have hrew : (fun ε => ENNReal.ofReal (f i ε)) =
        fun ε => ENNReal.ofReal ((1 : ℝ) + lam * (if ε ∈ A i then (1 : ℝ) else 0)) := by
      ext ε; dsimp only [f]; congr 1; split_ifs <;> linarith [hexpθ]
    have h1m : Measurable (fun ε => if ε ∈ A i then (1 : ℝ) else 0) :=
      measurable_ite_real (hAm i hi) measurable_const
    have hlam_m : Measurable (fun ε => lam * (if ε ∈ A i then (1 : ℝ) else 0)) :=
      measurable_const_mul_real lam h1m
    have hind :
      nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (if ε ∈ A i then (1 : ℝ) else 0)) =
        noiseProb n σ (A i) := nnIntegral_ofReal_ite_one (noiseProb n σ) (hAm i hi)
    rw [hrew, nnIntegral_add_ofReal (noiseProb n σ) measurable_const hlam_m (M := max 1 lam)
      (le_max_of_le_left zero_le_one) (fun _ => zero_le_one)
      (fun ε => by split_ifs <;> linarith) (fun _ => le_max_left _ _)
      (fun ε => by split_ifs <;> linarith [le_max_left (1 : ℝ) lam, le_max_right (1 : ℝ) lam]),
      nnIntegral_const_ofReal _ zero_le_one,
      nnIntegral_const_mul_ofReal (noiseProb n σ) hlam0.le h1m zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      hind]
    calc ENNReal.ofReal 1 + ENNReal.ofReal lam * noiseProb n σ (A i)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal lam * ENNReal.ofReal q :=
          add_le_add_right (mul_le_mul_right (hprob i hi) _) _
      _ = ENNReal.ofReal (1 + lam * q) := by
          rw [← ENNReal.ofReal_mul hlam0.le,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg hlam0.le hq0)]
      _ ≤ ENNReal.ofReal (expReal (lam * q)) := ENNReal.ofReal_le_ofReal (one_add_le_expReal _)
  -- Markov on `∏ i ∈ I, f i`
  have hprod_meas : Measurable (fun ε => ∏ i ∈ I, f i ε) :=
    measurable_finset_prod_real I f hf_meas
  have hset_eq :
    {ε : Fin n → ℝ | (1 + lam) * (I.card : ℝ) * q ≤ ((I.filter (fun i => ε ∈ A i)).card : ℝ)} =
      {ε : Fin n → ℝ | expReal (θ * ((1 + lam) * (I.card : ℝ) * q)) ≤ ∏ i ∈ I, f i ε} := by
    ext ε
    simp only [Set.mem_ofPred_eq, hprod_eq]
    constructor
    · intro h; exact expReal_mono (mul_le_mul_of_nonneg_left h hθ_pos.le)
    · intro h
      have h1 : θ * ((1 + lam) * (I.card : ℝ) * q) ≤
        θ * ((I.filter (fun i => ε ∈ A i)).card : ℝ) := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge h (expReal_strictMono hlt)
      exact le_of_mul_le_mul_left h1 hθ_pos
  rw [hset_eq]
  have hmarkov := mul_prob_le_nnIntegral_ofReal (noiseProb n σ) hprod_meas
    (fun ε => Finset.prod_nonneg fun i hi => hf_nn i hi ε)
    (c := expReal (θ * ((1 + lam) * (I.card : ℝ) * q))) (expReal_pos _).le
  rw [nnIntegral_noiseProb_finset_prod_disjoint σ I W hdisj f hf_meas hf_nn hf_dep] at hmarkov
  have hprod_ub : (∏ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε))) ≤
      ENNReal.ofReal (expReal ((I.card : ℝ) * lam * q)) := by
    calc ∏ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε))
        ≤ ∏ _i ∈ I, ENNReal.ofReal (expReal (lam * q)) :=
          Finset.prod_le_prod fun i hi => hmgf_i i hi
      _ = ENNReal.ofReal ((expReal (lam * q)) ^ I.card) := by
          rw [Finset.prod_const, ENNReal.ofReal_pow (expReal_pos _).le]
      _ = ENNReal.ofReal (expReal ((I.card : ℝ) * lam * q)) := by
          congr 1
          have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
            intro m a; induction m with
            | zero => simp [expReal_zero]
            | succ m ihm => rw [pow_succ, ihm, ← expReal_add]; congr 1; push_cast; ring
          rw [hnp]; congr 1; ring
  have hle_mgf := hmarkov.trans hprod_ub
  have hmul :=
    mul_le_mul_right hle_mgf (ENNReal.ofReal (expReal (-(θ * ((1 + lam) * (I.card : ℝ) * q)))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (expReal_pos _).le, ← expReal_add, neg_add_cancel,
    expReal_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (expReal_pos _).le,
      ← expReal_add] at hmul
  refine hmul.trans (ENNReal.ofReal_le_ofReal (expReal_mono ?_))
  have hident : -(θ * ((1 + lam) * (I.card : ℝ) * q)) + (I.card : ℝ) * lam * q =
      -((I.card : ℝ) * q * klH (1 + lam)) := by
    unfold klH; dsimp only [θ]; ring
  linarith

/-- Explicit geometric peeling parameter `L = ⌈ln(M_n / K) / ln(√(1 + ε))⌉` (Lemma 6A(2)). -/
noncomputable def peelSteps {n d r K : ℕ} (_M : LinearSubspaceModel n d r K) (ε : ℝ) : ℕ :=
  Nat.ceil (logReal ((blockCount n d : ℝ) / (K : ℝ)) / logReal (Real.sqrt (1 + ε)))

/-- Explicit geometric peeling endpoint `b_ℓ = min(α, (K α / M_n) (√(1 + ε))^{ℓ + 1})`. -/
noncomputable def peelRight {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) (ℓ : ℕ) : ℝ :=
  min M.α (((K : ℝ) * M.α / (blockCount n d : ℝ)) * (Real.sqrt (1 + ε)) ^ (ℓ + 1))

/-- Explicit geometric peeling uniform-control failure bound `p_peel(ε)` (Lemma 6A(2)). -/
noncomputable def pPeel {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) : ℝ :=
  min 1 (∑ ℓ ∈ Finset.range (peelSteps M ε),
    (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) +
     expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)))))

lemma pPeel_nonneg {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) : 0 ≤ pPeel M ε :=
  le_min zero_le_one (Finset.sum_nonneg fun _ _ => add_nonneg (expReal_pos _).le (expReal_pos _).le)

lemma peelRight_pos {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) : 0 < peelRight M ε ℓ := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsr_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith)
  exact lt_min M.hα0 (mul_pos (div_pos (mul_pos hK_pos M.hα0) hMn_pos) (pow_pos hsr_pos _))

lemma peelRight_le_one {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) (ℓ : ℕ) :
    peelRight M ε ℓ ≤ 1 :=
  (min_le_left _ _).trans M.hα1.le

/-- Peeling failure event `E_peelᶜ` on the geometric grid `ℓ = 0, ..., L - 1`. -/
noncomputable def bhPeelFailEvent {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode)
    (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) : Set (Fin n → ℝ) :=
  ⋃ ℓ ∈ Finset.range (peelSteps M ε),
    let uℓ :=
      nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ)
    {w | Real.sqrt (1 + ε) * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
      (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)} ∪
    {w | Real.sqrt (1 + ε) * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
      (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}

open Classical in
lemma measurableSet_filter_card_ge {n : ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hAm : ∀ i ∈ I, MeasurableSet (A i)) (c : ℝ) :
    MeasurableSet {w : Fin n → ℝ | c ≤ ((I.filter (fun i => w ∈ A i)).card : ℝ)} := by
  have heq : {w : Fin n → ℝ | c ≤ ((I.filter (fun i => w ∈ A i)).card : ℝ)} =
      ⋃ J ∈ (I.powerset.filter fun J : Finset ι => c ≤ (J.card : ℝ)),
        (⋂ i ∈ J, A i) ∩ (⋂ i ∈ I \ J, (A i)ᶜ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff, Set.mem_compl_iff]
    constructor
    · intro hc
      refine ⟨I.filter (fun i => w ∈ A i), ⟨Finset.filter_subset _ _, hc⟩,
        fun i hi => (Finset.mem_filter.mp hi).2, fun i ⟨hiI, hinot⟩ => fun hmem =>
          hinot (Finset.mem_filter.mpr ⟨hiI, hmem⟩)⟩
    · rintro ⟨J, ⟨hJI, hc⟩, hin, hout⟩
      have hJeq : I.filter (fun i => w ∈ A i) = J := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hiI, hwi⟩ => by by_contra hnot; exact hout i ⟨hiI, hnot⟩ hwi,
               fun hiJ => ⟨hJI hiJ, hin i hiJ⟩⟩
      rwa [hJeq]
  rw [heq]
  have hfinU : ∀ (S : Finset (Finset ι)) (f : Finset ι → Set (Fin n → ℝ)),
      (∀ a ∈ S, MeasurableSet (f a)) → MeasurableSet (⋃ a ∈ S, f a) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have hrew : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
        ext w; simp
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).union (ih fun x hx =>
        hf x (Finset.mem_insert_of_mem hx))
  have hfinI : ∀ (S : Finset ι) (f : ι → Set (Fin n → ℝ)),
      (∀ a ∈ S, MeasurableSet (f a)) → MeasurableSet (⋂ a ∈ S, f a) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have hrew : (⋂ x ∈ insert a s, f x) = f a ∩ ⋂ x ∈ s, f x := by
        ext w; simp
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).inter (ih fun x hx =>
        hf x (Finset.mem_insert_of_mem hx))
  refine hfinU _ _ fun J hJ => ?_
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  exact (hfinI J A fun i hi => hAm i (hJI hi)).inter
    (hfinI (I \ J) (fun i => (A i)ᶜ) fun i hi => (hAm i (Finset.mem_sdiff.mp hi).1).compl)

lemma bhPeelFailEvent_measurable {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (bhPeelFailEvent M mode hK hε) := by
  unfold bhPeelFailEvent
  refine MeasurableSet.iUnion fun ℓ => MeasurableSet.iUnion fun _ => ?_
  dsimp only
  refine (measurableSet_filter_card_ge (oddBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _).union
    (measurableSet_filter_card_ge (evenBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _)

/-- Lemma 6A(2a): Probability bound `P(E_peelᶜ) ≤ p_peel(ε)`. -/
lemma noiseProb_bhPeelFailEvent_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    noiseProb n M.σ (bhPeelFailEvent M mode hK hε) ≤ ENNReal.ofReal (pPeel M ε) := by
  have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
  unfold pPeel
  rw [hofmin]
  refine le_min ((noiseProb n M.σ).le_one (bhPeelFailEvent_measurable M mode hK hε)) ?_
  set lam : ℝ := Real.sqrt (1 + ε) - 1
  have hlam0 : 0 < lam := by
    have h1 : (1 : ℝ) < Real.sqrt (1 + ε) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + ε) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    dsimp only [lam]; linarith
  have h1lam : 1 + lam = Real.sqrt (1 + ε) := by dsimp only [lam]; ring
  have hterm_m : ∀ ℓ : ℕ, MeasurableSet (
      let uℓ :=
        nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ)
        (peelRight_le_one M ε ℓ)
      {w : Fin n → ℝ | Real.sqrt (1 + ε) * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)} ∪
      {w : Fin n → ℝ | Real.sqrt (1 + ε) * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}) :=
          fun ℓ =>
    (measurableSet_filter_card_ge (oddBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _).union
    (measurableSet_filter_card_ge (evenBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _)
  calc noiseProb n M.σ (bhPeelFailEvent M mode hK hε)
      ≤ ∑ ℓ ∈ Finset.range (peelSteps M ε), noiseProb n M.σ _ :=
        (noiseProb n M.σ).biUnion_finset_le (Finset.range (peelSteps M ε)) _ fun ℓ _ => hterm_m ℓ
    _ ≤ ∑ ℓ ∈ Finset.range (peelSteps M ε),
          ENNReal.ofReal (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ *
            klH (Real.sqrt (1 + ε))) +
            expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ *
              klH (Real.sqrt (1 + ε)))) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        set uℓ :=
          nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ)
          (peelRight_le_one M ε ℓ)
        set E_o : Set (Fin n → ℝ) :=
          {w | Real.sqrt (1 + ε) * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
          (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}
        set E_e : Set (Fin n → ℝ) :=
          {w | Real.sqrt (1 + ε) * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
          (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}
        have hmo : MeasurableSet E_o := measurableSet_filter_card_ge (oddBlocks n d) _
          (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _
        have hme : MeasurableSet E_e := measurableSet_filter_card_ge (evenBlocks n d) _
          (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _
        have hu2 : noiseProb n M.σ (E_o ∪ E_e) ≤ noiseProb n M.σ E_o + noiseProb n M.σ E_e := by
          have hsp : E_o ∪ E_e = E_o ∪ (E_e \ E_o) := by ext x; by_cases hx : x ∈ E_o <;> simp [hx]
          rw [hsp, (noiseProb n M.σ).union_disjoint hmo (hme.diff hmo) disjoint_sdiff_self_right]
          gcongr; exact (noiseProb n M.σ).mono (hme.diff hmo) hme Set.sdiff_subset
        have hdom_j : ∀ j : Fin (blockCount n d),
            noiseProb n M.σ {w | uℓ ≤ nullBlockMax M.U M.hd M.hdn j w} ≤
              ENNReal.ofReal (peelRight M ε ℓ) := fun j => by
          have h := noiseProb_nullBlockMax_ge_le mode M.U M.hU M.hr M.hd M.hdn M.hσ j uℓ
          rwa [nullPValue_nullThreshold] at h
        have hodd_ub : noiseProb n M.σ E_o ≤
            ENNReal.ofReal (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ *
              klH (Real.sqrt (1 + ε)))) := by
          have hch := chernoff_bernoulli_disjoint M.σ (oddBlocks n d) (blockCoordSupport n d)
            (fun a ha b hb hne => blockCoordSupport_disjoint_of_parity
              (by simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb;
                    omega) hne)
            (fun j => {w | uℓ ≤ nullBlockMax M.U M.hd M.hdn j w})
            (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real uℓ))
            (fun j _ x y hxy =>
              by simp only [Set.mem_ofPred_eq,
              nullBlockMax_depends_on_support M.U M.hd M.hdn j hxy])
            (peelRight_pos M hK hε ℓ).le hlam0 (fun j _ => hdom_j j)
          rw [h1lam, oddBlocks_card] at hch
          have heq_exp :
            -((((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) =
              -(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)) :=
                by ring
          rw [heq_exp] at hch
          refine le_trans (le_of_eq ?_) hch
          congr 1; ext w; simp only [E_o, oddBlocks_card, Set.mem_ofPred_eq]
        have heven_ub : noiseProb n M.σ E_e ≤
            ENNReal.ofReal (expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ *
              klH (Real.sqrt (1 + ε)))) := by
          have hch := chernoff_bernoulli_disjoint M.σ (evenBlocks n d) (blockCoordSupport n d)
            (fun a ha b hb hne => blockCoordSupport_disjoint_of_parity
              (by simp only [evenBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb;
                    omega) hne)
            (fun j => {w | uℓ ≤ nullBlockMax M.U M.hd M.hdn j w})
            (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real uℓ))
            (fun j _ x y hxy =>
              by simp only [Set.mem_ofPred_eq,
              nullBlockMax_depends_on_support M.U M.hd M.hdn j hxy])
            (peelRight_pos M hK hε ℓ).le hlam0 (fun j _ => hdom_j j)
          rw [h1lam, evenBlocks_card] at hch
          have heq_exp :
            -(((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) =
              -((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)) := by ring
          rw [heq_exp] at hch
          refine le_trans (le_of_eq ?_) hch
          congr 1; ext w; simp only [E_e, evenBlocks_card, Set.mem_ofPred_eq]
        rw [ENNReal.ofReal_add (expReal_pos _).le (expReal_pos _).le]
        exact hu2.trans (add_le_add hodd_ub heven_ub)
    _ = ENNReal.ofReal (∑ ℓ ∈ Finset.range (peelSteps M ε),
          (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ *
            klH (Real.sqrt (1 + ε))) +
           expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ *
             klH (Real.sqrt (1 + ε))))) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
          add_nonneg (expReal_pos _).le (expReal_pos _).le).symm

/-- Lemma 6A(2b): Deterministic uniform exceedance bound on `(bhPeelFailEvent)ᶜ` for every `t ∈ [K
α / M_n, α]`. -/
lemma peel_uniform_bound {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) (hKlt : K < blockCount n d)
    {ε : ℝ} (hε : 0 < ε) {w : Fin n → ℝ} (hw : w ∉ bhPeelFailEvent M mode hK hε)
    {t : ℝ} (ht_lo : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ t) (ht_hi : t ≤ M.α)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((blockExceedCount M.U M.hd M.hdn w
      (nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1) : ℕ) : ℝ) <
      (1 + ε) * (blockCount n d : ℝ) * t := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set t₀ : ℝ := (K : ℝ) * M.α / (blockCount n d : ℝ)
  have ht0_pos : 0 < t₀ := div_pos (mul_pos hK_pos M.hα0) hMn_pos
  set ρ : ℝ := Real.sqrt (1 + ε)
  have hρ_gt1 : 1 < ρ :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + ε) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hρ_sq : ρ ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hlogρ_pos : 0 < logReal ρ := logReal_pos hρ_gt1
  have hMnK_gt1 : (1 : ℝ) < (blockCount n d : ℝ) / (K : ℝ) :=
    (one_lt_div hK_pos).mpr (by exact_mod_cast hKlt)
  have hlogMnK_pos : 0 < logReal ((blockCount n d : ℝ) / (K : ℝ)) := logReal_pos hMnK_gt1
  set L : ℕ := peelSteps M ε
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (div_pos hlogMnK_pos hlogρ_pos)
  -- Verify `M.α ≤ t₀ * ρ ^ L`
  have hcover_top : M.α ≤ t₀ * ρ ^ L := by
    have hceil : logReal ((blockCount n d : ℝ) / (K : ℝ)) / logReal ρ ≤ (L : ℝ) := Nat.le_ceil _
    have hlog_le : logReal ((blockCount n d : ℝ) / (K : ℝ)) ≤ (L : ℝ) * logReal ρ :=
      (div_le_iff₀ hlogρ_pos).mp hceil
    have hpow_exp : ρ ^ L = expReal ((L : ℝ) * logReal ρ) := by
      have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
        intro m a; induction m with
        | zero => simp [expReal_zero]
        | succ m ihm => rw [pow_succ, ihm, ← expReal_add]; congr 1; push_cast; ring
      rw [← hnp L (logReal ρ), expReal_logReal (lt_trans zero_lt_one hρ_gt1)]
    have hratio : (blockCount n d : ℝ) / (K : ℝ) ≤ ρ ^ L := by
      rw [hpow_exp, ← expReal_logReal (div_pos hMn_pos hK_pos)]
      exact expReal_mono hlog_le
    have hmul := mul_le_mul_of_nonneg_left hratio ht0_pos.le
    have hleft : t₀ * ((blockCount n d : ℝ) / (K : ℝ)) = M.α := by
      dsimp only [t₀]; field_simp [ne_of_gt hMn_pos, ne_of_gt hK_pos]
    linarith
  -- Find `ℓ < L` with `t₀ * ρ^ℓ ≤ t ≤ t₀ * ρ^(ℓ + 1)` by 5-line induction on `m`
  have hex_shell : ∀ m : ℕ, 1 ≤ m → t ≤ t₀ * ρ ^ m →
      ∃ ℓ : ℕ, ℓ < m ∧ t₀ * ρ ^ ℓ ≤ t ∧ t ≤ t₀ * ρ ^ (ℓ + 1) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ htm
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨0, by omega, by simpa using ht_lo, htm⟩
      · rcases le_or_gt t (t₀ * ρ ^ m) with hle | hgt
        · obtain ⟨ℓ, hℓm, h1, h2⟩ := ih (by omega) hle
          exact ⟨ℓ, by omega, h1, h2⟩
        · exact ⟨m, by omega, hgt.le, htm⟩
  obtain ⟨ℓ, hℓL, hlo, hhi⟩ := hex_shell L hL_pos (ht_hi.trans hcover_top)
  have ht_le_b : t ≤ peelRight M ε ℓ := le_min ht_hi hhi
  have hb_le_ρt : peelRight M ε ℓ ≤ ρ * t := by
    calc peelRight M ε ℓ ≤ t₀ * ρ ^ (ℓ + 1) := min_le_right _ _
      _ = ρ * (t₀ * ρ ^ ℓ) := by rw [pow_succ]; ring
      _ ≤ ρ * t := mul_le_mul_of_nonneg_left hlo (by linarith)
  set uℓ :=
    nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ)
  set ut := nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
  have hu_le : uℓ ≤ ut :=
    nullThreshold_anti mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
      (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ) ht_le_b
  have hnot_ℓ : ¬(ρ * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ) ∨
      ρ * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)) := by
    intro hbad
    apply hw
    exact Set.mem_biUnion (Finset.mem_range.mpr hℓL) hbad
  push Not at hnot_ℓ
  have hmono_exceed : blockExceedCount M.U M.hd M.hdn w ut ≤
    blockExceedCount M.U M.hd M.hdn w uℓ := by
    unfold blockExceedCount
    exact Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hu_le.trans hj
  have hsum_card : ((oddBlocks n d).card : ℝ) + ((evenBlocks n d).card : ℝ) =
    (blockCount n d : ℝ) := by
    rw [oddBlocks_card, evenBlocks_card]
    have hnat : (blockCount n d + 1) / 2 + blockCount n d / 2 = blockCount n d := by omega
    exact_mod_cast hnat
  calc ((blockExceedCount M.U M.hd M.hdn w ut : ℕ) : ℝ)
      ≤ ((blockExceedCount M.U M.hd M.hdn w uℓ : ℕ) : ℝ) := by exact_mod_cast hmono_exceed
    _ = (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ) +
        (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ) := by
        rw [blockExceedCount_eq_odd_add_even]; push_cast; rfl
    _ < ρ * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ +
        ρ * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ := add_lt_add hnot_ℓ.1 hnot_ℓ.2
    _ = ρ * (blockCount n d : ℝ) * peelRight M ε ℓ := by
        rw [← hsum_card]; ring
    _ ≤ ρ * (blockCount n d : ℝ) * (ρ * t) :=
        mul_le_mul_of_nonneg_left hb_le_ρt (mul_nonneg (by linarith) hMn_pos.le)
    _ = (1 + ε) * (blockCount n d : ℝ) * t := by
        have : ρ * (blockCount n d : ℝ) * (ρ * t) = ρ ^ 2 * (blockCount n d : ℝ) * t := by ring
        rw [this, hρ_sq]

/-! ### Theorem 2: Explicit Finite-Sample BH Power, FDR, and mFDR (Modes A & B) -/

/-- Explicit finite-sample BH support-recovery error bound `β_n^{BH}` (Theorem 2(1)). -/
noncomputable def betaBH {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) : ℝ :=
  min 1 (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μMin) / M.σ))

lemma betaBH_nonneg {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) : 0 ≤ betaBH M mode hK :=
  le_min zero_le_one
    (add_nonneg (barDeltaLoc_nonneg M) (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _)))

lemma betaBH_le_one {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) : betaBH M mode hK ≤ 1 :=
  min_le_left _ _

/-- Explicit finite-sample BH FDR upper bound (Theorem 2(2–3)). -/
noncomputable def bhFDRUpperBound {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) (ε : ℝ) : ℝ :=
  if K = blockCount n d then barDeltaLoc M
  else (1 + ε) * M.α + max (1 - (1 + ε) * M.α) 0 * min 1 (betaBH M mode hK + pPeel M ε)

/-- Explicit finite-sample BH mFDR upper bound (Theorem 2(2–3)). -/
noncomputable def bhMFDRUpperBound {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) (ε : ℝ) : ℝ :=
  if K = blockCount n d then
    (blockCount n d : ℝ) * barDeltaLoc M / (1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK))
  else
    (1 + ε) * M.α +
      max (1 - (1 + ε) * M.α) 0 * (blockCount n d : ℝ) * min 1 (betaBH M mode hK + pPeel M ε) /
        (1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK))


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
