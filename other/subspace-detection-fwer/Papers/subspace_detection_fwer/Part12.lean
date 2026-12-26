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

public import Papers.subspace_detection_fwer.Part11

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 12)

Part 12 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal
attribute [local irreducible] leb1 leb1Int leb2Int
attribute [local irreducible] stdNormalProb gaussZ

/-- Core deterministic event for BH support recovery (`E₁ ∩ E_BH`). -/
lemma bh_good_event_implies {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {w : Fin n → ℝ}
    (hloc : w ∉ locFailureEvent M)
    (hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ))
    (hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1)
    (hthr : ∀ j : Fin K, nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 ≤
      scoreMap M.U M.hdn (observedSignal M w) (M.τ j)) :
    trueSet M ⊆ bhDetect M mode (observedSignal M w) ∧
    K ≤ bhCutoff M mode (observedSignal M w) := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  set s := scoreMap M.U M.hdn (observedSignal M w)
  set L := greedyPeaksList d M.hd s
  have hTsub : trueSet M ⊆ L.toFinset := (locEvent_implies_greedy M hloc).1
  have hLlen : K ≤ L.length := by
    have hc1 := Finset.card_le_card hTsub
    rw [trueSet_card M, List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd s)] at hc1
    exact hc1
  -- Show `uK ≤ s (L[K - 1])` by cardinality pigeonhole (works in BOTH non-degenerate and
  -- degenerate cases!)
  have hsK_ge : uK ≤ s (L[K - 1]'(by omega)) := by
    by_contra hlt; push Not at hlt
    have hsub_take : trueSet M ⊆ (L.take (K - 1)).toFinset := by
      intro t ht
      have htL : t ∈ L := List.mem_toFinset.mp (hTsub ht)
      obtain ⟨i, hiL, rfl⟩ := List.mem_iff_getElem.mp htL
      have hilt : i < K - 1 := by
        by_contra hge; push Not at hge
        have hanti := greedyPeaksList_antitone d M.hd s (by omega : K - 1 < L.length) hiL hge
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
        have hge_uK : uK ≤ s (L[i]) := hj ▸ hthr j
        linarith
      have hi_take : i < (L.take (K - 1)).length := by
        rw [List.length_take_of_le (by omega)]; exact hilt
      rw [List.mem_toFinset, ← List.getElem_take (h := hi_take)]
      exact List.getElem_mem hi_take
    have hcard := Finset.card_le_card hsub_take
    have htake_card : ((L.take (K - 1)).toFinset).card ≤ K - 1 := by
      rw [List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd s).take,
        List.length_take_of_le (le_trans (Nat.sub_le K 1) hLlen)]
    rw [trueSet_card M] at hcard
    omega
  have hpK : nullPValue mode M.U M.hr M.hd M.σ (s (L[K - 1]'(by omega))) ≤
      (K : ℝ) * M.α / (blockCount n d : ℝ) :=
    (nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 (l2NormSq_nonneg _)).mp hsK_ge
  have hk_ge_K : K ≤ bhCutoff M mode (observedSignal M w) :=
    bhCutoff_ge_of_mem M mode (observedSignal M w) hK hLlen hpK
  refine ⟨?_, hk_ge_K⟩
  have hpos_cut : 1 ≤ bhCutoff M mode (observedSignal M w) := le_trans hK hk_ge_K
  rw [bhDetect_eq_filter_ge M mode (observedSignal M w) hpos_cut]
  intro t ht
  refine Finset.mem_filter.mpr ⟨hTsub ht, ?_⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  have hk_pos : (0 : ℝ) < (bhCutoff M mode (observedSignal M w) : ℝ) := by exact_mod_cast (by
    omega : 0 < bhCutoff M mode (observedSignal M w))
  have hq0' : 0 < (bhCutoff M mode (observedSignal M w) : ℝ) * M.α / (blockCount n d : ℝ) :=
    div_pos (mul_pos hk_pos M.hα0) hMn_pos
  have hq1' : (bhCutoff M mode (observedSignal M w) : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hle : (bhCutoff M mode (observedSignal M w) : ℝ) ≤ (blockCount n d : ℝ) := by
      exact_mod_cast bhCutoff_le_blockCount M mode (observedSignal M w)
    nlinarith [M.hα1]
  have hq_le : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤
    (bhCutoff M mode (observedSignal M w) : ℝ) * M.α / (blockCount n d : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      exact_mod_cast hk_ge_K) M.hα0.le) hMn_pos.le
  exact (nullThreshold_anti mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 hq0' hq1' hq_le).trans (hthr j)

/-- Theorem 2(1): Explicit finite-sample BH simultaneous exact support-recovery power (`1 ≤ K`). -/
theorem bh_power_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) :
    1 - betaBH M mode hK ≤ bhPower M mode := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
  have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
    nlinarith [M.hα1]
  set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have huK_nn : 0 ≤ uK := nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  set E_pow : Set (Fin n → ℝ) := {ε | trueSet M ⊆ bhDetect M mode (observedSignal M ε)}
  set E_thr : Set (Fin n → ℝ) :=
    ⋃ j : Fin K, {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < uK}
  have hm_pow : MeasurableSet E_pow :=
    measurableSet_of_finset_detector_pred (measurableSet_bhDetect_eq M mode) (fun D =>
      trueSet M ⊆ D)
  have hm_thr : MeasurableSet E_thr :=
    MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uK)
  have hsub : E_powᶜ ⊆ locFailureEvent M ∪ E_thr := by
    intro w hw
    by_cases hloc : w ∈ locFailureEvent M
    · exact Or.inl hloc
    · right
      by_contra hnot
      apply hw
      refine (bh_good_event_implies M mode hK hloc hq0 hq1 fun j => ?_).1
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
  have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
  have hfail_le : noiseProb n M.σ E_powᶜ ≤ ENNReal.ofReal (betaBH M mode hK) := by
    unfold betaBH; rw [hofmin]
    refine le_min ((noiseProb n M.σ).le_one hm_pow.compl) ?_
    calc noiseProb n M.σ E_powᶜ
        ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) :=
          (noiseProb n M.σ).mono hm_pow.compl ((locFailureEvent_measurable M).union hm_thr) hsub
      _ ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr := hunion
      _ ≤ ENNReal.ofReal (barDeltaLoc M) +
          ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μMin) / M.σ)) :=
          add_le_add (noiseProb_locFailureEvent_le M)
            (noiseProb_center_threshold_fail_le M huK_nn (sqrt_nullThreshold_bh_le M mode hK))
      _ = ENNReal.ofReal (barDeltaLoc M +
        (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μMin) / M.σ)) :=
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
  have hfail_r : (noiseProb n M.σ E_powᶜ).toReal ≤ betaBH M mode hK := by
    calc (noiseProb n M.σ E_powᶜ).toReal
        ≤ (ENNReal.ofReal (betaBH M mode hK)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail_le
      _ = betaBH M mode hK := ENNReal.toReal_ofReal (betaBH_nonneg M mode hK)
  unfold bhPower
  change 1 - betaBH M mode hK ≤ (noiseProb n M.σ E_pow).toReal
  linarith

/-- Lower bound on `E[max(R_BH, 1)] ≥ 1 + (K - 1)(1 - β_n^{BH}) ≥ 1`. -/
lemma bh_denom_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) :
    1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK) ≤
      (nnIntegral (noiseProb n M.σ) fun ε =>
        ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal := by
  set E_pow : Set (Fin n → ℝ) := {ε | trueSet M ⊆ bhDetect M mode (observedSignal M ε)}
  have hm_pow : MeasurableSet E_pow :=
    measurableSet_of_finset_detector_pred (measurableSet_bhDetect_eq M mode) (fun D =>
      trueSet M ⊆ D)
  have hm_R :
    Measurable (fun ε : Fin n → ℝ => (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode) (fun D => (max (detR D) 1 : ℝ))
  have hm_ind : Measurable (fun ε : Fin n → ℝ => if ε ∈ E_pow then (1 : ℝ) else 0) :=
    measurable_ite_real hm_pow measurable_const
  have hK1_nn : 0 ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hm_lhs :
    Measurable (fun ε : Fin n → ℝ => 1 + ((K : ℝ) - 1) * (if ε ∈ E_pow then (1 : ℝ) else 0)) :=
    measurable_add_real measurable_const (measurable_const_mul_real _ hm_ind)
  have hpt : ∀ ε : Fin n → ℝ,
      1 + ((K : ℝ) - 1) * (if ε ∈ E_pow then (1 : ℝ) else 0) ≤
        (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) := by
    intro ε
    by_cases h : ε ∈ E_pow
    · rw [ite_eq_left h]
      have hcard : K ≤ detR (bhDetect M mode (observedSignal M ε)) :=
        calc K = (trueSet M).card := (trueSet_card M).symm
          _ ≤ detR (bhDetect M mode (observedSignal M ε)) := Finset.card_le_card h
      have hR : (K : ℝ) ≤ (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) := by
        exact_mod_cast le_trans hcard (le_max_left _ _)
      linarith
    · rw [ite_eq_right h]
      have h1 : (1 : ℝ) ≤ (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) := by
        exact_mod_cast le_max_right (detR (bhDetect M mode (observedSignal M ε))) 1
      linarith
  have hR_le : ∀ ε : Fin n →
    ℝ, (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) ≤ (blockCount n d : ℝ) := by
    intro ε
    have h1 : detR (bhDetect M mode (observedSignal M ε)) ≤ blockCount n d := by
      rw [bhDetect_card]; exact bhCutoff_le_blockCount M mode _
    have h2 : 1 ≤ blockCount n d := blockCount_pos M.hd M.hdn
    exact_mod_cast max_le h1 h2
  have hR_nt : nnIntegral (noiseProb n M.σ) (fun ε =>
      ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)) ≠ ⊤ := by
    have hle :=
      nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_R).1 (IsNNMeas.of_ofReal hm_R).2
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).1
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).2
      (fun ε => ENNReal.ofReal_le_ofReal (hR_le ε))
    rw [nnIntegral_const_ofReal _ (Nat.cast_nonneg _)] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hlhs_int : nnIntegral (noiseProb n M.σ)
      (fun ε => ENNReal.ofReal (1 + ((K : ℝ) - 1) * (if ε ∈ E_pow then (1 : ℝ) else 0))) =
      ENNReal.ofReal (1 + ((K : ℝ) - 1) * bhPower M mode) := by
    have hind :
      nnIntegral (noiseProb n M.σ) (fun ε => ENNReal.ofReal (if ε ∈ E_pow then (1 : ℝ) else 0)) =
        noiseProb n M.σ E_pow := nnIntegral_ofReal_ite_one (noiseProb n M.σ) hm_pow
    rw [nnIntegral_add_ofReal (noiseProb n M.σ) measurable_const
      (measurable_const_mul_real _ hm_ind)
        (M := max 1 ((K : ℝ) - 1)) (le_max_of_le_left zero_le_one) (fun _ => zero_le_one)
        (fun ε => by split_ifs <;> linarith) (fun _ => le_max_left _ _)
        (fun ε =>
          by split_ifs <;> linarith [le_max_left (1 : ℝ) ((K : ℝ) - 1),
          le_max_right (1 : ℝ) ((K : ℝ) - 1)]),
      nnIntegral_const_ofReal _ zero_le_one,
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) hK1_nn hm_ind zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      hind]
    have hnt_p : noiseProb n M.σ E_pow ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow)
    rw [← ENNReal.ofReal_toReal hnt_p, ← ENNReal.ofReal_mul hK1_nn,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hK1_nn ENNReal.toReal_nonneg)]
    rfl
  have hmono :=
    nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_lhs).1 (IsNNMeas.of_ofReal hm_lhs).2
    (IsNNMeas.of_ofReal hm_R).1 (IsNNMeas.of_ofReal hm_R).2 (fun ε =>
      ENNReal.ofReal_le_ofReal (hpt ε))
  rw [hlhs_int] at hmono
  have htr := ENNReal.toReal_mono hR_nt hmono
  have hpow_nn : 0 ≤ bhPower M mode := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (add_nonneg zero_le_one (mul_nonneg hK1_nn hpow_nn))] at htr
  have hpow := bh_power_ge M mode hK
  nlinarith

open Classical in
/-- Theorem 2(2–3a): Explicit finite-sample BH FDR control (`1 ≤ K`, Modes A & B). -/
theorem bh_fdr_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    bhFDR M mode ≤ bhFDRUpperBound M mode hK ε := by
  have hm_fdp : Measurable (fun w : Fin n → ℝ =>
      (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
      (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode)
      (fun D => (detV M D : ℝ) / (max (detR D) 1 : ℝ))
  have hfdp_nn : ∀ w : Fin n → ℝ,
      0 ≤ (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
        (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) :=
    fun w => div_nonneg (Nat.cast_nonneg _) (le_max_of_le_right zero_le_one)
  have hfdp_le1 : ∀ w : Fin n → ℝ,
      (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
        (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤ 1 := by
    intro w
    have hden_pos : (0 : ℝ) < (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right _ 1))
    rw [div_le_one hden_pos]
    exact_mod_cast (detV_le_detR M _).trans (le_max_left _ 1)
  by_cases hKeq : K = blockCount n d
  · unfold bhFDRUpperBound; rw [ite_eq_left hKeq]
    have hpt : ∀ w : Fin n → ℝ,
        (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
          (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤
        if w ∈ locFailureEvent M then (1 : ℝ) else 0 := by
      intro w
      by_cases hloc : w ∈ locFailureEvent M
      · rw [ite_eq_left hloc]; exact hfdp_le1 w
      · rw [ite_eq_right hloc]
        -- On `w ∉ locFailureEvent M`, `trueSet M ⊆ L.toFinset` and `L.toFinset.card ≤ M_n = K =
        -- (trueSet M).card`
        set L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M w))
        have hTsub : trueSet M ⊆ L.toFinset := (locEvent_implies_greedy M hloc).1
        have hLcard : L.toFinset.card ≤ (trueSet M).card := by
          rw [trueSet_card M, hKeq, List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd _)]
          exact greedyPeaksList_length_le_blockCount M.hd M.hdn _
        have hLeq : L.toFinset = trueSet M := Finset.eq_of_subset_of_card_le hTsub hLcard |>.symm
        have hDsub : bhDetect M mode (observedSignal M w) ⊆ trueSet M := by
          rw [← hLeq]; intro t ht
          unfold bhDetect at ht; rw [List.mem_toFinset] at ht ⊢
          exact List.mem_of_mem_take ht
        have hV0 : detV M (bhDetect M mode (observedSignal M w)) = 0 := by
          unfold detV; rw [Finset.sdiff_eq_empty_iff_subset.mpr hDsub, Finset.card_empty]
        simp [hV0]
    have hind_m : Measurable (fun w => if w ∈ locFailureEvent M then (1 : ℝ) else 0) :=
      measurable_ite_real (locFailureEvent_measurable M) measurable_const
    have hind_int :
      nnIntegral (noiseProb n M.σ) (fun w =>
      ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
        noiseProb n M.σ (locFailureEvent M) := by
      have heq : (fun w => ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
          fun w => if w ∈ locFailureEvent M then (1 : ℝ≥0∞) else 0 := by
        ext w; by_cases hx : w ∈ locFailureEvent M <;> simp [hx]
      rw [heq, nnIntegral_indicator_one (noiseProb n M.σ) (locFailureEvent_measurable M)]
    have hmono :=
      nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_fdp).1 (IsNNMeas.of_ofReal hm_fdp).2
      (IsNNMeas.of_ofReal hind_m).1 (IsNNMeas.of_ofReal hind_m).2 (fun w =>
        ENNReal.ofReal_le_ofReal (hpt w))
    rw [hind_int] at hmono
    unfold bhFDR
    calc (nnIntegral (noiseProb n M.σ) _).toReal
        ≤ (ENNReal.ofReal (barDeltaLoc M)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans (noiseProb_locFailureEvent_le M))
      _ = barDeltaLoc M := ENNReal.toReal_ofReal (barDeltaLoc_nonneg M)
  · unfold bhFDRUpperBound; rw [ite_eq_right hKeq]
    have hKlt : K < blockCount n d := lt_of_le_of_ne M.K_le_blockCount hKeq
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
    have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
      nlinarith [M.hα1]
    set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    set E_thr : Set (Fin n → ℝ) :=
      ⋃ j : Fin K, {w | scoreMap M.U M.hdn (observedSignal M w) (M.τ j) < uK}
    set E_fail : Set (Fin n → ℝ) := locFailureEvent M ∪ E_thr ∪ bhPeelFailEvent M mode hK hε
    have hm_thr : MeasurableSet E_thr :=
      MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uK)
    have hm_fail : MeasurableSet E_fail :=
      ((locFailureEvent_measurable M).union hm_thr).union (bhPeelFailEvent_measurable M mode hK hε)
    -- Probability bound `P(E_fail) ≤ min 1 (betaBH + pPeel)`
    have hfail_prob : noiseProb n M.σ E_fail ≤
      ENNReal.ofReal (min 1 (betaBH M mode hK + pPeel M ε)) := by
      have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
        rcases le_total 1 x with h | h
        · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
        · rw [min_eq_right h, min_eq_right (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      rw [hofmin]
      refine le_min ((noiseProb n M.σ).le_one hm_fail) ?_
      have hunion2 : ∀ A B : Set (Fin n → ℝ), MeasurableSet A → MeasurableSet B →
          noiseProb n M.σ (A ∪ B) ≤ noiseProb n M.σ A + noiseProb n M.σ B := by
        intro A B hA hB
        have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [hsp, (noiseProb n M.σ).union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
        gcongr; exact (noiseProb n M.σ).mono (hB.diff hA) hB Set.sdiff_subset
      have h12 : noiseProb n M.σ (locFailureEvent M ∪ E_thr) ≤ ENNReal.ofReal (betaBH M mode hK) :=
        by
        unfold betaBH; rw [hofmin]
        refine le_min ((noiseProb n M.σ).le_one ((locFailureEvent_measurable M).union hm_thr)) ?_
        calc noiseProb n M.σ (locFailureEvent M ∪ E_thr)
            ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr :=
              hunion2 _ _ (locFailureEvent_measurable M) hm_thr
          _ ≤ ENNReal.ofReal (barDeltaLoc M) +
              ENNReal.ofReal ((K : ℝ) *
                stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μMin) / M.σ)) :=
              add_le_add (noiseProb_locFailureEvent_le M)
                (noiseProb_center_threshold_fail_le M
                  (nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
                  (sqrt_nullThreshold_bh_le M mode hK))
          _ = ENNReal.ofReal (barDeltaLoc M +
            (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μMin) / M.σ)) :=
              (ENNReal.ofReal_add (barDeltaLoc_nonneg M)
                (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _))).symm
      calc noiseProb n M.σ E_fail
          ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) +
            noiseProb n M.σ (bhPeelFailEvent M mode hK hε) :=
            hunion2 _ _ ((locFailureEvent_measurable M).union hm_thr)
              (bhPeelFailEvent_measurable M mode hK hε)
        _ ≤ ENNReal.ofReal (betaBH M mode hK) + ENNReal.ofReal (pPeel M ε) :=
            add_le_add h12 (noiseProb_bhPeelFailEvent_le M mode hK hε)
        _ = ENNReal.ofReal (betaBH M mode hK + pPeel M ε) :=
            (ENNReal.ofReal_add (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)).symm
    -- Pointwise bound: `FDP ≤ θ + max (1 - θ) 0 * 1_{E_fail}`
    set θ : ℝ := (1 + ε) * M.α
    have hθ_nn : 0 ≤ θ := mul_nonneg (by linarith) M.hα0.le
    have hpt : ∀ w : Fin n → ℝ,
        (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
          (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤
        θ + max (1 - θ) 0 * (if w ∈ E_fail then (1 : ℝ) else 0) := by
      intro w
      by_cases hf : w ∈ E_fail
      · rw [ite_eq_left hf, mul_one]
        have h1 := hfdp_le1 w
        have h2 : 1 ≤ θ + max (1 - θ) 0 := by linarith [le_max_left (1 - θ) 0]
        linarith
      · rw [ite_eq_right hf, mul_zero, add_zero]
        have hloc : w ∉ locFailureEvent M := fun h => hf (Or.inl (Or.inl h))
        have hthr_not : w ∉ E_thr := fun h => hf (Or.inl (Or.inr h))
        have hpeel : w ∉ bhPeelFailEvent M mode hK hε := fun h => hf (Or.inr h)
        have hgood := bh_good_event_implies M mode hK hloc hq0 hq1 fun j => by
          by_contra hlt; push Not at hlt; exact hthr_not (Set.mem_iUnion.mpr ⟨j, hlt⟩)
        set R := bhCutoff M mode (observedSignal M w)
        have hR_ge_K : K ≤ R := hgood.2
        have hR_pos_nat : 1 ≤ R := le_trans hK hR_ge_K
        have hR_le_Mn : R ≤ blockCount n d := bhCutoff_le_blockCount M mode _
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have ht_lo : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ (R : ℝ) * M.α / (blockCount n d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
            exact_mod_cast hR_ge_K) M.hα0.le) hMn_pos.le
        have ht_hi : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ M.α := by
          rw [div_le_iff₀ hMn_pos]
          have : (R : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast hR_le_Mn
          nlinarith [M.hα0]
        have ht0 : 0 < (R : ℝ) * M.α / (blockCount n d : ℝ) :=
          div_pos (mul_pos hR_pos M.hα0) hMn_pos
        have ht1 : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := ht_hi.trans M.hα1.le
        set uR := nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
        have hV_eq : detV M (bhDetect M mode (observedSignal M w)) = falseDiscAtThresh M w uR := by
          unfold detV falseDiscAtThresh
          rw [bhDetect_eq_filter_ge M mode (observedSignal M w) hR_pos_nat]
          congr 1; ext t; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
        have hV_le : detV M (bhDetect M mode (observedSignal M w)) ≤
          blockExceedCount M.U M.hd M.hdn w uR := by
          rw [hV_eq];
            exact falseDiscAtThresh_le_blockExceedCount M (locEvent_implies_greedy M hloc).2.1 uR
        have hpeel_lt := peel_uniform_bound M mode hK hKlt hε hpeel ht_lo ht_hi ht0 ht1
        have hV_lt : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) < θ * (R : ℝ) := by
          have h1 : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
              (blockExceedCount M.U M.hd M.hdn w uR : ℝ) := by exact_mod_cast hV_le
          have h2 : (1 + ε) * (blockCount n d : ℝ) * ((R : ℝ) * M.α / (blockCount n d : ℝ)) =
            θ * (R : ℝ) := by
            dsimp only [θ]; field_simp [ne_of_gt hMn_pos]
          linarith
        have hmax_eq : max (detR (bhDetect M mode (observedSignal M w)) : ℝ) 1 = (R : ℝ) := by
          rw [bhDetect_card]; exact max_eq_left (by exact_mod_cast hR_pos_nat)
        rw [hmax_eq]
        exact (div_le_iff₀ hR_pos).mpr hV_lt.le
    have hind_m : Measurable (fun w => if w ∈ E_fail then (1 : ℝ) else 0) :=
      measurable_ite_real hm_fail measurable_const
    have hrhs_m : Measurable (fun w => θ + max (1 - θ) 0 * (if w ∈ E_fail then (1 : ℝ) else 0)) :=
      measurable_add_real measurable_const (measurable_const_mul_real _ hind_m)
    have hind_int :
      nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (if w ∈ E_fail then (1 : ℝ) else 0)) =
        noiseProb n M.σ E_fail := nnIntegral_ofReal_ite_one (noiseProb n M.σ) hm_fail
    have hmono :=
      nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_fdp).1 (IsNNMeas.of_ofReal hm_fdp).2
      (IsNNMeas.of_ofReal hrhs_m).1 (IsNNMeas.of_ofReal hrhs_m).2 (fun w =>
        ENNReal.ofReal_le_ofReal (hpt w))
    rw [nnIntegral_add_ofReal (noiseProb n M.σ) measurable_const
      (measurable_const_mul_real _ hind_m)
        (M := max θ (max (1 - θ) 0)) (le_max_of_le_left hθ_nn) (fun _ => hθ_nn)
        (fun w => by split_ifs <;> linarith [le_max_right (1 - θ) 0]) (fun _ => le_max_left _ _)
        (fun w =>
          by split_ifs <;> linarith [le_max_left θ (max (1 - θ) 0),
          le_max_right θ (max (1 - θ) 0)]),
      nnIntegral_const_ofReal _ hθ_nn,
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) (le_max_right _ _) hind_m zero_le_one
        (fun w => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num),
      hind_int] at hmono
    have hbound_e : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal
        ((detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
          (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ))) ≤
        ENNReal.ofReal (θ + max (1 - θ) 0 * min 1 (betaBH M mode hK + pPeel M ε)) := by
      refine hmono.trans ?_
      rw [ENNReal.ofReal_add hθ_nn
        (mul_nonneg (le_max_right _ _)
        (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))),
        ENNReal.ofReal_mul (le_max_right _ _)]
      exact add_le_add_right (mul_le_mul_right hfail_prob _) _
    unfold bhFDR
    calc (nnIntegral (noiseProb n M.σ) _).toReal
        ≤ (ENNReal.ofReal (θ + max (1 - θ) 0 * min 1 (betaBH M mode hK + pPeel M ε))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_e
      _ = θ + max (1 - θ) 0 * min 1 (betaBH M mode hK + pPeel M ε) :=
          ENNReal.toReal_ofReal (add_nonneg hθ_nn (mul_nonneg (le_max_right _ _)
            (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))))

open Classical in
/-- Theorem 2(2–3b): Explicit finite-sample BH mFDR control (`1 ≤ K`, Modes A & B). -/
theorem bh_mfdr_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    bhMFDR M mode ≤ bhMFDRUpperBound M mode hK ε := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hm_V :
    Measurable (fun w : Fin n → ℝ => (detV M (bhDetect M mode (observedSignal M w)) : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode) (fun D => (detV M D : ℝ))
  have hm_R :
    Measurable (fun w : Fin n → ℝ => (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode) (fun D => (max (detR D) 1 : ℝ))
  have hV_le_Mn : ∀ w : Fin n →
    ℝ, (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤ (blockCount n d : ℝ) := by
    intro w
    have h1 : detV M (bhDetect M mode (observedSignal M w)) ≤ blockCount n d :=
      (detV_le_detR M _).trans (by rw [bhDetect_card]; exact bhCutoff_le_blockCount M mode _)
    exact_mod_cast h1
  have hR_le_Mn : ∀ w : Fin n →
    ℝ, (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤ (blockCount n d : ℝ) := by
    intro w
    have h1 : detR (bhDetect M mode (observedSignal M w)) ≤ blockCount n d := by
      rw [bhDetect_card]; exact bhCutoff_le_blockCount M mode _
    exact_mod_cast max_le h1 (blockCount_pos M.hd M.hdn)
  set EV : ℝ :=
    (nnIntegral (noiseProb n M.σ) fun w =>
    ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M w)) : ℝ)).toReal
  set ER : ℝ :=
    (nnIntegral (noiseProb n M.σ) fun w =>
    ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)).toReal
  have hER_nt :
    nnIntegral (noiseProb n M.σ) (fun w =>
    ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) ≠ ⊤ := by
    have hle :=
      nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_R).1 (IsNNMeas.of_ofReal hm_R).2
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).1
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).2
      (fun w => ENNReal.ofReal_le_ofReal (hR_le_Mn w))
    rw [nnIntegral_const_ofReal _ hMn_pos.le] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  set D_lb : ℝ := 1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK)
  have hD_ge1 : 1 ≤ D_lb := by
    have hK1 : 0 ≤ (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hb1 : 0 ≤ 1 - betaBH M mode hK := sub_nonneg.mpr (betaBH_le_one M mode hK)
    dsimp only [D_lb]; nlinarith
  have hD_pos : 0 < D_lb := lt_of_lt_of_le zero_lt_one hD_ge1
  have hER_ge : D_lb ≤ ER := bh_denom_ge M mode hK
  have hER_pos : 0 < ER := lt_of_lt_of_le hD_pos hER_ge
  change EV / ER ≤ bhMFDRUpperBound M mode hK ε
  by_cases hKeq : K = blockCount n d
  · unfold bhMFDRUpperBound; rw [ite_eq_left hKeq]
    have hpt : ∀ w : Fin n → ℝ, (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
        (blockCount n d : ℝ) * (if w ∈ locFailureEvent M then (1 : ℝ) else 0) := by
      intro w
      by_cases hloc : w ∈ locFailureEvent M
      · rw [ite_eq_left hloc, mul_one]; exact hV_le_Mn w
      · rw [ite_eq_right hloc, mul_zero]
        set L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M w))
        have hTsub : trueSet M ⊆ L.toFinset := (locEvent_implies_greedy M hloc).1
        have hLcard : L.toFinset.card ≤ (trueSet M).card := by
          rw [trueSet_card M, hKeq, List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd _)]
          exact greedyPeaksList_length_le_blockCount M.hd M.hdn _
        have hLeq : L.toFinset = trueSet M := (Finset.eq_of_subset_of_card_le hTsub hLcard).symm
        have hDsub : bhDetect M mode (observedSignal M w) ⊆ trueSet M := by
          rw [← hLeq]; intro t ht
          unfold bhDetect at ht; rw [List.mem_toFinset] at ht ⊢
          exact List.mem_of_mem_take ht
        have hV0 : detV M (bhDetect M mode (observedSignal M w)) = 0 := by
          unfold detV; rw [Finset.sdiff_eq_empty_iff_subset.mpr hDsub, Finset.card_empty]
        simp [hV0]
    have hind_m : Measurable (fun w => if w ∈ locFailureEvent M then (1 : ℝ) else 0) :=
      measurable_ite_real (locFailureEvent_measurable M) measurable_const
    have hind_int :
      nnIntegral (noiseProb n M.σ) (fun w =>
      ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
        noiseProb n M.σ (locFailureEvent M) := by
      have heq : (fun w => ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
          fun w => if w ∈ locFailureEvent M then (1 : ℝ≥0∞) else 0 := by
        ext w; by_cases hx : w ∈ locFailureEvent M <;> simp [hx]
      rw [heq, nnIntegral_indicator_one (noiseProb n M.σ) (locFailureEvent_measurable M)]
    have hmono :=
      nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_V).1 (IsNNMeas.of_ofReal hm_V).2
      (IsNNMeas.of_ofReal (measurable_const_mul_real _ hind_m)).1
      (IsNNMeas.of_ofReal (measurable_const_mul_real _ hind_m)).2
      (fun w => ENNReal.ofReal_le_ofReal (hpt w))
    rw [nnIntegral_const_mul_ofReal (noiseProb n M.σ) hMn_pos.le hind_m zero_le_one
        (fun w => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num),
          hind_int] at hmono
    have hEV_le : EV ≤ (blockCount n d : ℝ) * barDeltaLoc M := by
      have he :
        nnIntegral (noiseProb n M.σ) (fun w =>
        ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M w)) : ℝ)) ≤
          ENNReal.ofReal ((blockCount n d : ℝ) * barDeltaLoc M) := by
        rw [ENNReal.ofReal_mul hMn_pos.le]
        exact hmono.trans (mul_le_mul_right (noiseProb_locFailureEvent_le M) _)
      calc EV ≤ (ENNReal.ofReal ((blockCount n d : ℝ) * barDeltaLoc M)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top he
        _ = (blockCount n d : ℝ) * barDeltaLoc M :=
          ENNReal.toReal_ofReal (mul_nonneg hMn_pos.le (barDeltaLoc_nonneg M))
    calc EV / ER ≤ ((blockCount n d : ℝ) * barDeltaLoc M) / ER :=
      div_le_div_of_nonneg_right hEV_le hER_pos.le
      _ ≤ ((blockCount n d : ℝ) * barDeltaLoc M) / D_lb :=
          div_le_div_of_nonneg_left (mul_nonneg hMn_pos.le (barDeltaLoc_nonneg M)) hD_pos hER_ge
  · unfold bhMFDRUpperBound; rw [ite_eq_right hKeq]
    have hKlt : K < blockCount n d := lt_of_le_of_ne M.K_le_blockCount hKeq
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
    have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
      nlinarith [M.hα1]
    set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    set E_thr : Set (Fin n → ℝ) :=
      ⋃ j : Fin K, {w | scoreMap M.U M.hdn (observedSignal M w) (M.τ j) < uK}
    set E_fail : Set (Fin n → ℝ) := locFailureEvent M ∪ E_thr ∪ bhPeelFailEvent M mode hK hε
    have hm_thr : MeasurableSet E_thr :=
      MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uK)
    have hm_fail : MeasurableSet E_fail :=
      ((locFailureEvent_measurable M).union hm_thr).union (bhPeelFailEvent_measurable M mode hK hε)
    have hfail_prob : noiseProb n M.σ E_fail ≤
      ENNReal.ofReal (min 1 (betaBH M mode hK + pPeel M ε)) := by
      have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
        rcases le_total 1 x with h | h
        · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
        · rw [min_eq_right h, min_eq_right (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      rw [hofmin]
      refine le_min ((noiseProb n M.σ).le_one hm_fail) ?_
      have hunion2 : ∀ A B : Set (Fin n → ℝ), MeasurableSet A → MeasurableSet B →
          noiseProb n M.σ (A ∪ B) ≤ noiseProb n M.σ A + noiseProb n M.σ B := by
        intro A B hA hB
        have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [hsp, (noiseProb n M.σ).union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
        gcongr; exact (noiseProb n M.σ).mono (hB.diff hA) hB Set.sdiff_subset
      have h12 : noiseProb n M.σ (locFailureEvent M ∪ E_thr) ≤ ENNReal.ofReal (betaBH M mode hK) :=
        by
        unfold betaBH; rw [hofmin]
        refine le_min ((noiseProb n M.σ).le_one ((locFailureEvent_measurable M).union hm_thr)) ?_
        calc noiseProb n M.σ (locFailureEvent M ∪ E_thr)
            ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr :=
              hunion2 _ _ (locFailureEvent_measurable M) hm_thr
          _ ≤ ENNReal.ofReal (barDeltaLoc M) +
              ENNReal.ofReal ((K : ℝ) *
                stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μMin) / M.σ)) :=
              add_le_add (noiseProb_locFailureEvent_le M)
                (noiseProb_center_threshold_fail_le M
                  (nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
                  (sqrt_nullThreshold_bh_le M mode hK))
          _ = ENNReal.ofReal (barDeltaLoc M +
            (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μMin) / M.σ)) :=
              (ENNReal.ofReal_add (barDeltaLoc_nonneg M)
                (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _))).symm
      calc noiseProb n M.σ E_fail
          ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) +
            noiseProb n M.σ (bhPeelFailEvent M mode hK hε) :=
            hunion2 _ _ ((locFailureEvent_measurable M).union hm_thr)
              (bhPeelFailEvent_measurable M mode hK hε)
        _ ≤ ENNReal.ofReal (betaBH M mode hK) + ENNReal.ofReal (pPeel M ε) :=
            add_le_add h12 (noiseProb_bhPeelFailEvent_le M mode hK hε)
        _ = ENNReal.ofReal (betaBH M mode hK + pPeel M ε) :=
            (ENNReal.ofReal_add (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)).symm
    set θ : ℝ := (1 + ε) * M.α
    have hθ_nn : 0 ≤ θ := mul_nonneg (by linarith) M.hα0.le
    set C_err : ℝ := max (1 - θ) 0 * (blockCount n d : ℝ)
    have hCerr_nn : 0 ≤ C_err := mul_nonneg (le_max_right _ _) hMn_pos.le
    have hpt : ∀ w : Fin n → ℝ,
        (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
        θ * (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) +
          C_err * (if w ∈ E_fail then (1 : ℝ) else 0) := by
      intro w
      by_cases hf : w ∈ E_fail
      · rw [ite_eq_left hf, mul_one]
        have hVR : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
            (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) := by
          exact_mod_cast (detV_le_detR M _).trans (le_max_left _ 1)
        have hRle : (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤
          (blockCount n d : ℝ) := hR_le_Mn w
        have hRnn : 0 ≤ (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) :=
          le_max_of_le_right zero_le_one
        dsimp only [C_err]
        rcases le_total 1 θ with hθ1 | hθ1
        · nlinarith [le_max_right (1 - θ) 0]
        · have hmax : max (1 - θ) 0 = 1 - θ := max_eq_left (by linarith)
          rw [hmax]; nlinarith
      · rw [ite_eq_right hf, mul_zero, add_zero]
        have hloc : w ∉ locFailureEvent M := fun h => hf (Or.inl (Or.inl h))
        have hthr_not : w ∉ E_thr := fun h => hf (Or.inl (Or.inr h))
        have hpeel : w ∉ bhPeelFailEvent M mode hK hε := fun h => hf (Or.inr h)
        have hgood := bh_good_event_implies M mode hK hloc hq0 hq1 fun j => by
          by_contra hlt; push Not at hlt; exact hthr_not (Set.mem_iUnion.mpr ⟨j, hlt⟩)
        set R := bhCutoff M mode (observedSignal M w)
        have hR_ge_K : K ≤ R := hgood.2
        have hR_pos_nat : 1 ≤ R := le_trans hK hR_ge_K
        have hR_le_Mn : R ≤ blockCount n d := bhCutoff_le_blockCount M mode _
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have ht_lo : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ (R : ℝ) * M.α / (blockCount n d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
            exact_mod_cast hR_ge_K) M.hα0.le) hMn_pos.le
        have ht_hi : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ M.α := by
          rw [div_le_iff₀ hMn_pos]
          have : (R : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast hR_le_Mn
          nlinarith [M.hα0]
        have ht0 : 0 < (R : ℝ) * M.α / (blockCount n d : ℝ) :=
          div_pos (mul_pos hR_pos M.hα0) hMn_pos
        have ht1 : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := ht_hi.trans M.hα1.le
        set uR := nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
        have hV_eq : detV M (bhDetect M mode (observedSignal M w)) = falseDiscAtThresh M w uR := by
          unfold detV falseDiscAtThresh
          rw [bhDetect_eq_filter_ge M mode (observedSignal M w) hR_pos_nat]
          congr 1; ext t; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
        have hV_le : detV M (bhDetect M mode (observedSignal M w)) ≤
          blockExceedCount M.U M.hd M.hdn w uR := by
          rw [hV_eq];
            exact falseDiscAtThresh_le_blockExceedCount M (locEvent_implies_greedy M hloc).2.1 uR
        have hpeel_lt := peel_uniform_bound M mode hK hKlt hε hpeel ht_lo ht_hi ht0 ht1
        have hmax_eq : max (detR (bhDetect M mode (observedSignal M w)) : ℝ) 1 = (R : ℝ) := by
          rw [bhDetect_card]; exact max_eq_left (by exact_mod_cast hR_pos_nat)
        rw [hmax_eq]
        have h1 : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
            (blockExceedCount M.U M.hd M.hdn w uR : ℝ) := by exact_mod_cast hV_le
        have h2 : (1 + ε) * (blockCount n d : ℝ) * ((R : ℝ) * M.α / (blockCount n d : ℝ)) =
          θ * (R : ℝ) := by
          dsimp only [θ]; field_simp [ne_of_gt hMn_pos]
        linarith
    have hind_m : Measurable (fun w => if w ∈ E_fail then (1 : ℝ) else 0) :=
      measurable_ite_real hm_fail measurable_const
    have hrhs_m :
      Measurable (fun w => θ * (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) +
        C_err * (if w ∈ E_fail then (1 : ℝ) else 0)) :=
      measurable_add_real (measurable_const_mul_real θ hm_R)
        (measurable_const_mul_real C_err hind_m)
    have hind_int :
      nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (if w ∈ E_fail then (1 : ℝ) else 0)) =
        noiseProb n M.σ E_fail := nnIntegral_ofReal_ite_one (noiseProb n M.σ) hm_fail
    have hmono :=
      nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_V).1 (IsNNMeas.of_ofReal hm_V).2
      (IsNNMeas.of_ofReal hrhs_m).1 (IsNNMeas.of_ofReal hrhs_m).2 (fun w =>
        ENNReal.ofReal_le_ofReal (hpt w))
    rw [nnIntegral_add_ofReal (noiseProb n M.σ) (measurable_const_mul_real θ hm_R)
      (measurable_const_mul_real C_err hind_m)
        (M := max (θ *
          (blockCount n d : ℝ)) C_err) (le_max_of_le_left (mul_nonneg hθ_nn hMn_pos.le))
        (fun w => mul_nonneg hθ_nn (le_max_of_le_right zero_le_one))
        (fun w => by split_ifs <;> linarith)
        (fun w => (mul_le_mul_of_nonneg_left (hR_le_Mn w) hθ_nn).trans (le_max_left _ _))
        (fun w =>
          by split_ifs <;> linarith [le_max_left (θ * (blockCount n d : ℝ)) C_err,
          le_max_right (θ * (blockCount n d : ℝ)) C_err, mul_nonneg hθ_nn hMn_pos.le]),
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) hθ_nn hm_R hMn_pos.le (fun _ =>
        le_max_of_le_right zero_le_one) hR_le_Mn,
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) hCerr_nn hind_m zero_le_one
        (fun w => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num),
      hind_int] at hmono
    have hEV_le : EV ≤ θ * ER + C_err * min 1 (betaBH M mode hK + pPeel M ε) := by
      have hnt_rhs : ENNReal.ofReal θ * nnIntegral (noiseProb n M.σ)
            (fun w => ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) +
          ENNReal.ofReal C_err * ENNReal.ofReal (min 1 (betaBH M mode hK + pPeel M ε)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hER_nt,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
      have hle_e := hmono.trans (add_le_add_right (mul_le_mul_right hfail_prob _) _)
      have htr := ENNReal.toReal_mono hnt_rhs hle_e
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hER_nt)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ_nn,
          ENNReal.toReal_ofReal hCerr_nn,
        ENNReal.toReal_ofReal
          (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))] at htr
      exact htr
    have hnum_nn : 0 ≤ C_err * min 1 (betaBH M mode hK + pPeel M ε) :=
      mul_nonneg hCerr_nn
        (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))
    calc EV / ER
        ≤ (θ * ER + C_err * min 1 (betaBH M mode hK + pPeel M ε)) / ER :=
          div_le_div_of_nonneg_right hEV_le hER_pos.le
      _ = θ + C_err * min 1 (betaBH M mode hK + pPeel M ε) / ER := by
          rw [add_div, mul_div_cancel_right₀ θ (ne_of_gt hER_pos)]
      _ ≤ θ + C_err * min 1 (betaBH M mode hK + pPeel M ε) / D_lb :=
          add_le_add_right (div_le_div_of_nonneg_left hnum_nn hD_pos hER_ge) θ

/-! ## Section 10: Companion Sharpness & Structural Obstruction Theorems (Theorem 3) -/

/-- Exact operator norm of a `1 × 1` matrix: `opNorm A = |A 0 0|`. -/
lemma opNorm_fin1 (A : Matrix (Fin 1) (Fin 1) ℝ) : opNorm A = |A 0 0| := by
  have hl2_1 : ∀ v : Fin 1 → ℝ, l2Norm v = |v 0| := fun v => by
    unfold l2Norm l2NormSq
    rw [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have hmul : ∀ v : Fin 1 → ℝ, (A.mulVec v) 0 = A 0 0 * v 0 := fun v => by
    simp [Matrix.mulVec, dotProduct]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_forall (abs_nonneg _) fun v hv => ?_
    rw [hl2_1] at hv ⊢
    rw [hmul, abs_mul]
    nlinarith [abs_nonneg (A 0 0)]
  · have hv1 : l2Norm (fun _ : Fin 1 => (1 : ℝ)) ≤ 1 := by rw [hl2_1]; simp
    have hmem := le_csSup (opNorm_bddAbove A) ⟨fun _ => 1, hv1, rfl⟩
    rw [hl2_1, hmul, mul_one] at hmem
    exact hmem

/-! ### Theorem 3(c)(1): Universal Subspace Dimension Obstruction (`2 r ≥ d + 2 → γ₁(U) = 1`) -/

/-- Theorem 3(c)(1): Whenever `1 ≤ r ≤ d` and `2 * r ≥ d + 2`, every `d × r` matrix `U` with
orthonormal columns (`Uᵀ U = I_r`) satisfies `singleShiftIncoherence U = 1` (and hence
`1 ≤ shiftIncoherence U sMin` for every `sMin`). -/
theorem dim_obstruction_singleShiftIncoherence {d r : ℕ}
    (_hr : 1 ≤ r) (hrd : r ≤ d) (hdim : d + 2 ≤ 2 * r)
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) :
    singleShiftIncoherence U = 1 := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : 0 < d := by omega
  let Φ : (Fin r → ℝ) × (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ :=
    { toFun :=
      fun p => ((shiftMatrix d 1).mulVec (U.mulVec p.1) - U.mulVec p.2, (U.mulVec p.1) ⟨0, hd0⟩)
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_
        · ext i
          change ((shiftMatrix d 1).mulVec (U.mulVec (p.1 + q.1)) - U.mulVec (p.2 + q.2)) i =
            ((shiftMatrix d 1).mulVec (U.mulVec p.1) - U.mulVec p.2) i +
            ((shiftMatrix d 1).mulVec (U.mulVec q.1) - U.mulVec q.2) i
          simp only [Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]; ring
        · change (U.mulVec (p.1 + q.1)) ⟨0, hd0⟩ = (U.mulVec p.1) ⟨0, hd0⟩ + (U.mulVec q.1) ⟨0, hd0⟩
          simp only [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c p => by
        refine Prod.ext ?_ ?_
        · ext i
          change ((shiftMatrix d 1).mulVec (U.mulVec (c • p.1)) - U.mulVec (c • p.2)) i =
            c * ((shiftMatrix d 1).mulVec (U.mulVec p.1) - U.mulVec p.2) i
          simp only [Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        · change (U.mulVec (c • p.1)) ⟨0, hd0⟩ = c * (U.mulVec p.1) ⟨0, hd0⟩
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hdom : Module.finrank ℝ ((Fin r → ℝ) × (Fin r → ℝ)) = r + r := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]
    have hcod : Module.finrank ℝ ((Fin d → ℝ) × ℝ) = d + 1 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    rw [hdom, hcod] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨p₁, p₂, hΦeq, hpne⟩ := hnot_inj
  set a : Fin r → ℝ := p₁.1 - p₂.1
  set b : Fin r → ℝ := p₁.2 - p₂.2
  have hab_ne : (a, b) ≠ (0, 0) := by
    intro h0; apply hpne
    ext i
    · have := congrFun (congrArg Prod.fst h0) i
      dsimp only [a] at this; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
    · have := congrFun (congrArg Prod.snd h0) i
      dsimp only [b] at this; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
  have hΦ0 : Φ (a, b) = (0, 0) := by
    have : (a, b) = p₁ - p₂ := rfl
    rw [this, map_sub, hΦeq, sub_self]; rfl
  have hshift_eq : (shiftMatrix d 1).mulVec (U.mulVec a) = U.mulVec b :=
    sub_eq_zero.mp (congrArg Prod.fst hΦ0)
  have hv0 : (U.mulVec a) ⟨0, hd0⟩ = 0 := congrArg Prod.snd hΦ0
  -- Because `(U a)_0 = 0`, `‖T₁ (U a)‖₂² = ‖U a‖₂²`
  have hnorm_shift : l2NormSq ((shiftMatrix d 1).mulVec (U.mulVec a)) = l2NormSq (U.mulVec a) := by
    unfold l2NormSq
    have hlhs : ∑ i : Fin d, ((shiftMatrix d 1).mulVec (U.mulVec a) i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val + 1 < d),
          ((shiftMatrix d 1).mulVec (U.mulVec a) i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val + 1 < d)]
      have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val + 1 < d),
          ((shiftMatrix d 1).mulVec (U.mulVec a) i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬ i.val + 1 < d := (Finset.mem_filter.mp hi).2
        rw [shiftMatrix_mulVec, dite_eq_right hnot]; norm_num
      rw [htail, add_zero]
    have hrhs : ∑ j : Fin d, ((U.mulVec a) j) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val ≠ 0), ((U.mulVec a) j) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.val ≠ 0)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.val ≠ 0),
        ((U.mulVec a) j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0_val : j.val = 0 := by have := (Finset.mem_filter.mp hj).2; omega
        have hj0 : j = ⟨0, hd0⟩ := Fin.ext hj0_val
        rw [hj0, hv0]; norm_num
      rw [hzero, add_zero]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun (i : Fin d) hi =>
      (⟨i.val + 1, (Finset.mem_filter.mp hi).2⟩ : Fin d)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro j hj
      have hjne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val - 1, by omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by dsimp; omega)⟩
    · intro i hi
      rw [shiftMatrix_mulVec, dite_eq_left (Finset.mem_filter.mp hi).2]
  have ha_eq_b : l2NormSq b = l2NormSq a := by
    rw [← l2Norm_mulVec_orthonormal hU b, ← hshift_eq, hnorm_shift, l2Norm_mulVec_orthonormal hU a]
  have ha_pos : 0 < l2Norm a := by
    by_contra hle; push Not at hle
    have ha0 : a = 0 := l2Norm_eq_zero.mp (le_antisymm hle (l2Norm_nonneg a))
    have hb0 : b = 0 := by
      rw [ha0, l2NormSq_zero] at ha_eq_b
      exact l2Norm_eq_zero.mp (by unfold l2Norm; rw [ha_eq_b, Real.sqrt_zero])
    exact hab_ne (Prod.ext ha0 hb0)
  set a' : Fin r → ℝ := (l2Norm a)⁻¹ • a
  set b' : Fin r → ℝ := (l2Norm a)⁻¹ • b
  have ha'_norm : l2Norm a' = 1 := by
    dsimp only [a'];
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr ha_pos), inv_mul_cancel₀ (ne_of_gt ha_pos)]
  have hb'_norm : l2Norm b' = 1 := by
    have hnb : l2Norm b = l2Norm a := by unfold l2Norm; rw [ha_eq_b]
    dsimp only [b'];
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr ha_pos), hnb, inv_mul_cancel₀ (ne_of_gt ha_pos)]
  have hact : (U.transpose * shiftMatrix d 1 * U).mulVec a' = b' := by
    calc (U.transpose * shiftMatrix d 1 * U).mulVec a'
        = U.transpose.mulVec ((shiftMatrix d 1).mulVec (U.mulVec ((l2Norm a)⁻¹ • a))) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc, a']
      _ = (l2Norm a)⁻¹ • U.transpose.mulVec ((shiftMatrix d 1).mulVec (U.mulVec a)) := by
          simp only [Matrix.mulVec_smul]
      _ = (l2Norm a)⁻¹ • U.transpose.mulVec (U.mulVec b) := by rw [hshift_eq]
      _ = (l2Norm a)⁻¹ • ((U.transpose * U).mulVec b) := by rw [Matrix.mulVec_mulVec]
      _ = b' := by rw [hU, Matrix.one_mulVec]
  have hge1 : 1 ≤ opNorm (U.transpose * shiftMatrix d 1 * U) := by
    have hmem :=
      le_csSup (opNorm_bddAbove (U.transpose * shiftMatrix d 1 * U)) ⟨a', ha'_norm.le, rfl⟩
    rwa [hact, hb'_norm] at hmem
  have hle1 : singleShiftIncoherence U ≤ 1 := by
    unfold singleShiftIncoherence
    split_ifs with hne
    · exact Finset.sup'_le _ _ fun s _ => opNorm_shift_le_one hU s
    · exact zero_le_one
  exact le_antisymm hle1 (hge1.trans (opNorm_le_singleShiftIncoherence U le_rfl (by omega)))

/-! ### Theorem 3(b)(1): Exact BH mFDR `= (α + α²)/(1 + α²) > α` at `d = 1, r = 1, K = 0, n = 2` -/

/-- Exact `d = 1, r = 1, K = 0, n = 2` model witnessing strict BH mFDR exceedance `> α` for all `α
∈ (0, 1)`. -/
def counterexampleModelK0 (σ α : ℝ) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1) :
    LinearSubspaceModel 2 1 1 0 where
  hr := le_rfl
  hrd := le_rfl
  hdn := by omega
  σ := σ
  hσ := hσ
  α := α
  hα0 := hα0
  hα1 := hα1
  U := fun _ _ => 1
  hU := by ext i j; fin_cases i; fin_cases j; change (∑ _ : Fin 1, (1 : ℝ) * 1) = 1; simp
  sMin := 1
  hs_min := le_rfl
  τ := Fin.elim0
  hsep := fun j => Fin.elim0 j
  a := Fin.elim0
  μMin := 1
  hμ_min := zero_lt_one
  ha := fun j => Fin.elim0 j
  hγ := by
    have h1 : singleShiftIncoherence (fun _ _ : Fin 1 => (1 : ℝ)) = 0 := by
      unfold singleShiftIncoherence; simp
    have h2 : twoShiftSet 1 1 = ∅ := by
      unfold twoShiftSet; simp
    unfold shiftIncoherence
    rw [h1, h2]; simp

lemma finset_sup'_fin1 {β : Type*} [SemilatticeSup β]
    (H : (Finset.univ : Finset (Fin 1)).Nonempty) (f : Fin 1 → β) :
    Finset.univ.sup' H f = f 0 :=
  le_antisymm
    (Finset.sup'_le _ _ fun i _ => by rw [Fin.eq_zero i])
    (Finset.le_sup' f (Finset.mem_univ 0))

lemma blockMaxScore_d1_r1 (mode : CalibrationMode) (z : Fin (2 * 1 - 1) → ℝ) :
    blockMaxScore mode (fun _ _ : Fin 1 => (1 : ℝ)) le_rfl le_rfl z = (z ⟨0, by omega⟩) ^ 2 := by
  have hbp : blockProj (fun _ _ : Fin 1 => (1 : ℝ)) le_rfl 0 z 0 = z ⟨0, by omega⟩ := by
    unfold blockProj blockWindow
    change (∑ _ : Fin 1, (1 : ℝ) * z ⟨0, by omega⟩) = z ⟨0, by omega⟩
    simp
  cases mode
  · dsimp only [blockMaxScore, blockScoreA]
    exact (finset_sup'_fin1 _ _).trans (by simp [l2NormSq, hbp])
  · dsimp only [blockMaxScore, blockScoreB]
    refine (finset_sup'_fin1 _ _).trans ?_
    rw [Nat.cast_one, one_mul]
    exact (finset_sup'_fin1 _ _).trans (by simp [hbp])

lemma normalProb_sq_ge_nullThreshold_d1_r1 (mode : CalibrationMode) {σ : ℝ} (hσ : 0 < σ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let U : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    have hU : U.transpose * U = 1 := by
      ext i j; fin_cases i; fin_cases j; change (∑ _ : Fin 1, (1 : ℝ) * 1) = 1; simp
    normalProb σ {x : ℝ | nullThreshold mode U hU le_rfl le_rfl hσ hq0 hq1 ≤ x ^ 2} =
      ENNReal.ofReal q := by
  intro U hU
  set u := nullThreshold mode U hU le_rfl le_rfl hσ hq0 hq1
  have h1D : normalProb σ {x : ℝ | u ≤ x ^ 2} =
      noiseProb (2 * 1 - 1) σ {z | u ≤ blockMaxScore mode U le_rfl le_rfl z} := by
    have hset : {z : Fin (2 * 1 - 1) → ℝ | u ≤ blockMaxScore mode U le_rfl le_rfl z} =
        Set.univ.pi fun _ : Fin (2 * 1 - 1) => {x : ℝ | u ≤ x ^ 2} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      dsimp only [U]; rw [blockMaxScore_d1_r1]
      exact ⟨fun h i => by have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); exact hi ▸ h,
             fun h => h ⟨0, by omega⟩⟩
    have hm : MeasurableSet {x : ℝ | u ≤ x ^ 2} :=
      (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Ici_real u)
    rw [hset, noiseProb, finPiProb_univ_pi _ _ (fun _ => hm), Fin.prod_univ_one]
  rw [h1D, noiseProb_blockMaxScore_ge_eq_gt mode U hU le_rfl le_rfl hσ u]
  have hm_gt : MeasurableSet {z : Fin (2 * 1 - 1) → ℝ | u < blockMaxScore mode U le_rfl le_rfl z} :=
    (measurable_of_continuous_fin_real (blockMaxScore_continuous mode U le_rfl le_rfl))
      (measurableSet_Ioi_real u)
  have hnt : noiseProb (2 * 1 - 1) σ {z | u < blockMaxScore mode U le_rfl le_rfl z} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb (2 * 1 - 1) σ).le_one hm_gt)
  rw [← ENNReal.ofReal_toReal hnt]
  congr 1
  exact nullPValue_nullThreshold mode U hU le_rfl le_rfl hσ hq0 hq1


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
