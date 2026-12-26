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

public import Papers.subspace_detection_fwer.Part09

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 10)

Part 10 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal
attribute [local irreducible] leb1 leb1Int leb2Int
attribute [local irreducible] stdNormalProb gaussZ

/-- Lemma 4(1a): Zero atoms `P(Z = u) = 0` for both Mode A and Mode B. -/
lemma noiseProb_blockMaxScore_eq_zero (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    noiseProb (2 * d - 1) σ {z | blockMaxScore mode U hr hd z = u} = 0 := by
  have hm_eq : MeasurableSet {z : Fin (2 * d - 1) → ℝ | blockMaxScore mode U hr hd z = u} :=
    (blockMaxScore_measurable mode U hr hd) (measurableSet_singleton_real u)
  apply le_antisymm _ (zero_le)
  cases mode
  · have hsub : {z : Fin (2 * d - 1) → ℝ | blockScoreA U hd z = u} ⊆
        ⋃ t ∈ (Finset.univ : Finset (Fin d)), {z | l2NormSq (blockProj U hd t z) = u} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, blockScoreA] at hz
      obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun t : Fin d => l2NormSq (blockProj U hd t z))
      exact Set.mem_biUnion ht (by change l2NormSq (blockProj U hd t z) = u; linarith)
    have hmt : ∀ t : Fin d,
      MeasurableSet {z : Fin (2 * d - 1) → ℝ | l2NormSq (blockProj U hd t z) = u} :=
      fun t => (measurable_of_continuous_fin_real (continuous_finsetSum Finset.univ fun l _ =>
        (blockProj_continuous U hd t l).pow 2)) (measurableSet_singleton_real u)
    calc noiseProb (2 * d - 1) σ {z | blockScoreA U hd z = u}
        ≤ noiseProb (2 * d - 1) σ (⋃ t ∈ (Finset.univ : Finset (Fin d)),
          {z | l2NormSq (blockProj U hd t z) = u}) :=
          (noiseProb (2 * d - 1) σ).mono hm_eq (MeasurableSet.iUnion fun t =>
            MeasurableSet.iUnion fun _ => hmt t) hsub
      _ ≤ ∑ t : Fin d, noiseProb (2 * d - 1) σ {z | l2NormSq (blockProj U hd t z) = u} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun t _ => hmt t
      _ = ∑ _t : Fin d, (0 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hm_l2 : MeasurableSet {w : Fin r → ℝ | l2NormSq w = u} :=
            (measurable_of_continuous_fin_real (continuous_finsetSum Finset.univ fun l _ =>
              (continuous_apply l).pow 2)) (measurableSet_singleton_real u)
          change noiseProb (2 * d - 1) σ ((fun z => blockProj U hd t z) ⁻¹' {w | l2NormSq w = u}) =
            0
          rw [noiseProb_blockProj_law U hU hd σ t hm_l2, noiseProb_l2NormSq_eq_zero hr hσ u]
      _ = 0 := by simp
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hsub : {z : Fin (2 * d - 1) → ℝ | blockScoreB U hr hd z = u} ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)),
          {z | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, blockScoreB] at hz
      obtain ⟨t, _, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun t : Fin d =>
          (r : ℝ) *
          Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r =>
          (blockProj U hd t z l) ^ 2))
      obtain ⟨l, _, hleq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun l : Fin r => (blockProj U hd t z l) ^ 2)
      refine Set.mem_biUnion (Finset.mem_univ (t, l)) ?_
      change (blockProj U hd t z l) ^ 2 = u / (r : ℝ)
      rw [hleq] at hteq
      have : (r : ℝ) * (blockProj U hd t z l) ^ 2 = u := by linarith
      field_simp [ne_of_gt hr_pos]; linarith
    have hmp : ∀ p : Fin d × Fin r,
      MeasurableSet {z : Fin (2 * d - 1) → ℝ | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)} :=
      fun p => (measurable_of_continuous_fin_real ((blockProj_continuous U hd p.1 p.2).pow 2))
        (measurableSet_singleton_real _)
    calc noiseProb (2 * d - 1) σ {z | blockScoreB U hr hd z = u}
        ≤ noiseProb (2 * d - 1) σ (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)),
            {z | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)}) :=
          (noiseProb (2 * d - 1) σ).mono hm_eq (MeasurableSet.iUnion fun p =>
            MeasurableSet.iUnion fun _ => hmp p) hsub
      _ ≤ ∑ p : Fin d × Fin r,
        noiseProb (2 * d - 1) σ {z | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun p _ => hmp p
      _ = ∑ _p : Fin d × Fin r, (0 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hmsq : MeasurableSet {x : ℝ | x ^ 2 = u / (r : ℝ)} :=
            (measurable_of_continuous_borel (continuous_pow 2)) (measurableSet_singleton_real _)
          change noiseProb (2 * d -
            1) σ ((fun z => blockProj U hd p.1 z p.2) ⁻¹' {x : ℝ | x ^ 2 = u / (r : ℝ)}) = 0
          rw [noiseProb_blockProj_coord_law U hU hd σ p.1 p.2 hmsq, normalProb_sq_eq_zero hσ]
      _ = 0 := by simp

lemma noiseProb_blockMaxScore_ge_eq_gt (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    noiseProb (2 * d - 1) σ {z | u ≤ blockMaxScore mode U hr hd z} =
      noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z} := by
  have hu : {z | u ≤ blockMaxScore mode U hr hd z} =
      {z | u < blockMaxScore mode U hr hd z} ∪ {z | blockMaxScore mode U hr hd z = u} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hdisj :
    Disjoint {z | u < blockMaxScore mode U hr hd z} {z | blockMaxScore mode U hr hd z = u} := by
    rw [Set.disjoint_left]; intro z h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  have hm := blockMaxScore_measurable mode U hr hd
  have hm1 : MeasurableSet {z | u < blockMaxScore mode U hr hd z} := hm (measurableSet_Ioi_real u)
  have hm2 : MeasurableSet {z | blockMaxScore mode U hr hd z = u} :=
    hm (measurableSet_singleton_real u)
  rw [hu, (noiseProb (2 * d - 1) σ).union_disjoint hm1 hm2 hdisj,
    noiseProb_blockMaxScore_eq_zero mode U hU hr hd hσ u, add_zero]

lemma nullPValue_nonneg (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ u : ℝ) : 0 ≤ nullPValue mode U hr hd σ u :=
  ENNReal.toReal_nonneg

lemma nullPValue_le_one (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ u : ℝ) : nullPValue mode U hr hd σ u ≤ 1 := by
  unfold nullPValue
  have hm := (blockMaxScore_measurable mode U hr hd) (measurableSet_Ioi_real u)
  calc (noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z}).toReal
      ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top ((noiseProb (2 * d - 1) σ).le_one hm)
    _ = 1 := by simp

lemma nullPValue_antitone (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ : ℝ) : Antitone (nullPValue mode U hr hd σ) := by
  intro u₁ u₂ hu
  unfold nullPValue
  have hm := blockMaxScore_measurable mode U hr hd
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb (2 * d -
      1) σ).le_one (hm (measurableSet_Ioi_real u₁))))
    ((noiseProb (2 * d -
      1) σ).mono (hm (measurableSet_Ioi_real u₂)) (hm (measurableSet_Ioi_real u₁))
      fun z hz => lt_of_le_of_lt hu hz)

lemma nullPValue_zero (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    nullPValue mode U hr hd σ 0 = 1 := by
  unfold nullPValue
  rw [← noiseProb_blockMaxScore_ge_eq_gt mode U hU hr hd hσ 0]
  have huniv : {z : Fin (2 * d - 1) → ℝ | 0 ≤ blockMaxScore mode U hr hd z} = Set.univ := by
    ext z; simp [blockMaxScore_nonneg]
  rw [huniv, (noiseProb (2 * d - 1) σ).univ]; simp

/-- Lemma 4(1b): Continuity of `nullPValue` on all of `ℝ`. -/
lemma nullPValue_continuous (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (nullPValue mode U hr hd σ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  set μ := noiseProb (2 * d - 1) σ
  set Z := blockMaxScore mode U hr hd
  have hmZ : Measurable Z := blockMaxScore_measurable mode U hr hd
  -- Right limit: `⋃ k, {Z > u + 1/(k+1)} = {Z > u}`
  have hright : ∃ k₁ : ℕ,
    nullPValue mode U hr hd σ u - nullPValue mode U hr hd σ (u + 1 / ((k₁ + 1 : ℕ) : ℝ)) < ε := by
    let s : ℕ → Set (Fin (2 * d - 1) → ℝ) := fun k => {z | u + 1 / ((k + 1 : ℕ) : ℝ) < Z z}
    have hsm : ∀ k, MeasurableSet (s k) := fun k => hmZ (measurableSet_Ioi_real _)
    have hs_mono : Monotone s := fun a b hab z hz => by
      have h1 : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ 1 / ((a + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      simp only [s, Set.mem_ofPred_eq] at hz ⊢; linarith
    have hs_union : (⋃ k : ℕ, s k) = {z | u < Z z} := by
      ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, s]
      constructor
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      · intro hz
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        exact ⟨k, by push_cast at hk ⊢; linarith⟩
    have hsup := μ.iUnion_eq_iSup_of_monotone s hsm hs_mono
    rw [hs_union] at hsup
    by_contra hno; push Not at hno
    have hle_b : ∀ k, μ (s k) ≤ ENNReal.ofReal (nullPValue mode U hr hd σ u - ε) := by
      intro k
      have hk : ε ≤ nullPValue mode U hr hd σ u - (μ (s k)).toReal := hno k
      have hnt : μ (s k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hsm k))
      rw [← ENNReal.ofReal_toReal hnt]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hle_sup : μ {z | u < Z z} ≤ ENNReal.ofReal (nullPValue mode U hr hd σ u - ε) := by
      rw [hsup]; exact iSup_le hle_b
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_sup
    rw [ENNReal.toReal_ofReal'] at htr
    have h1 : nullPValue mode U hr hd σ u ≤ max (nullPValue mode U hr hd σ u - ε) 0 := htr
    rcases le_total 0 (nullPValue mode U hr hd σ u - ε) with hnn | hnp
    · rw [max_eq_left hnn] at h1; linarith
    · rw [max_eq_right hnp] at h1
      have h0 : nullPValue mode U hr hd σ u = 0 :=
        le_antisymm h1 (nullPValue_nonneg mode U hr hd σ u)
      have hk0 := hno 0
      linarith [nullPValue_nonneg mode U hr hd σ (u + 1 / ((0 + 1 : ℕ) : ℝ))]
  -- Left limit: `⋂ k, {Z > u - 1/(k+1)} = {Z ≥ u}` and `μ {Z ≥ u} = μ {Z > u}`
  have hleft : ∃ k₂ : ℕ,
    nullPValue mode U hr hd σ (u - 1 / ((k₂ + 1 : ℕ) : ℝ)) - nullPValue mode U hr hd σ u < ε := by
    let s : ℕ → Set (Fin (2 * d - 1) → ℝ) := fun k => {z | u - 1 / ((k + 1 : ℕ) : ℝ) < Z z}
    have hsm : ∀ k, MeasurableSet (s k) := fun k => hmZ (measurableSet_Ioi_real _)
    have hs_anti : Antitone s := fun a b hab z hz => by
      have h1 : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ 1 / ((a + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      simp only [s, Set.mem_ofPred_eq] at hz ⊢; linarith
    have hs_inter : (⋂ k : ℕ, s k) = {z | u ≤ Z z} := by
      ext z; simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
      constructor
      · intro h
        by_contra hlt; push Not at hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hzk := h k
        push_cast at hk hzk; linarith
      · intro h k
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hinf := μ.iInter_eq_iInf_of_antitone s hsm hs_anti
    rw [hs_inter, noiseProb_blockMaxScore_ge_eq_gt mode U hU hr hd hσ u] at hinf
    by_contra hno; push Not at hno
    have hge_b : ∀ k, ENNReal.ofReal (nullPValue mode U hr hd σ u + ε) ≤ μ (s k) := by
      intro k
      have hk : ε ≤ (μ (s k)).toReal - nullPValue mode U hr hd σ u := hno k
      have hnt : μ (s k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hsm k))
      rw [← ENNReal.ofReal_toReal hnt]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hge_inf : ENNReal.ofReal (nullPValue mode U hr hd σ u + ε) ≤ μ {z | u < Z z} := by
      rw [hinf]; exact le_iInf hge_b
    have hnt0 : μ {z | u < Z z} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hmZ (measurableSet_Ioi_real u)))
    have htr := ENNReal.toReal_mono hnt0 hge_inf
    rw [ENNReal.toReal_ofReal (add_nonneg (nullPValue_nonneg mode U hr hd σ u) hε.le)] at htr
    change nullPValue mode U hr hd σ u + ε ≤ nullPValue mode U hr hd σ u at htr
    linarith
  obtain ⟨k₁, hk₁⟩ := hright
  obtain ⟨k₂, hk₂⟩ := hleft
  refine ⟨min (1 / ((k₁ + 1 : ℕ) : ℝ)) (1 / ((k₂ + 1 : ℕ) : ℝ)), lt_min (by positivity) (by
    positivity), fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_lo : u - 1 / ((k₂ + 1 : ℕ) : ℝ) ≤ v := by
    have := (abs_lt.mp hv).1; have :=
      min_le_right (1 / ((k₁ + 1 : ℕ) : ℝ)) (1 / ((k₂ + 1 : ℕ) : ℝ)); linarith
  have hv_hi : v ≤ u + 1 / ((k₁ + 1 : ℕ) : ℝ) := by
    have := (abs_lt.mp hv).2; have :=
      min_le_left (1 / ((k₁ + 1 : ℕ) : ℝ)) (1 / ((k₂ + 1 : ℕ) : ℝ)); linarith
  have hp1 := nullPValue_antitone mode U hr hd σ hv_lo
  have hp2 := nullPValue_antitone mode U hr hd σ hv_hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Lemma 4(2a): `nullPValue` is strictly decreasing on `[0, ∞)`. -/
lemma nullPValue_strictAntiOn (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (nullPValue mode U hr hd σ) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ _ hlt
  have hu1_nn : 0 ≤ u₁ := hu₁
  set u_mid : ℝ := (u₁ + u₂) / 2
  have humid_pos : 0 < u_mid := by dsimp only [u_mid]; linarith
  -- Construct witness `w` with `Z(w) ≥ 1 > 0`
  let w : Fin (2 * d - 1) → ℝ := fun i => if h : i.val < d then U ⟨i.val, h⟩ ⟨0, hr⟩ else 0
  have hw_proj : blockProj U hd ⟨0, hd⟩ w ⟨0, hr⟩ = 1 := by
    simp only [blockProj, blockWindow, Matrix.mulVec, dotProduct, Matrix.transpose_apply, w]
    have hsum : ∑ k : Fin d,
      U k ⟨0, hr⟩ * (if h : 0 + k.val < d then U ⟨0 + k.val, h⟩ ⟨0, hr⟩ else 0) =
        ∑ k : Fin d, U k ⟨0, hr⟩ * U k ⟨0, hr⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : 0 + k.val < d := by omega
      rw [dite_eq_left hk]; congr 2; ext; simp
    rw [hsum]
    have h00 := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M ⟨0, hr⟩ ⟨0, hr⟩) hU
    simpa [Matrix.mul_apply] using h00
  have hw_pos : 0 < blockMaxScore mode U hr hd w := by
    have hA : 1 ≤ blockScoreA U hd w := by
      have h1 : (1 : ℝ) ≤ l2NormSq (blockProj U hd ⟨0, hd⟩ w) := by
        unfold l2NormSq
        calc (1 : ℝ) = (blockProj U hd ⟨0, hd⟩ w ⟨0, hr⟩) ^ 2 := by rw [hw_proj, one_pow]
          _ ≤ ∑ l : Fin r, (blockProj U hd ⟨0, hd⟩ w l) ^ 2 :=
            Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ (⟨0, hr⟩ : Fin r))
      exact h1.trans (Finset.le_sup' (fun t : Fin d =>
        l2NormSq (blockProj U hd t w)) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
    cases mode
    · exact lt_of_lt_of_le zero_lt_one hA
    · exact lt_of_lt_of_le zero_lt_one (hA.trans (blockScoreA_le_blockScoreB U hr hd w))
  let c : ℝ := Real.sqrt (u_mid / blockMaxScore mode U hr hd w)
  let w₀ : Fin (2 * d - 1) → ℝ := fun i => c * w i
  have hw0_val : blockMaxScore mode U hr hd w₀ = u_mid := by
    rw [blockMaxScore_smul, show c ^ 2 = u_mid / blockMaxScore mode U hr hd w from
      Real.sq_sqrt (div_nonneg humid_pos.le hw_pos.le)]
    field_simp [ne_of_gt hw_pos]
  -- Open preimage `O = Z⁻¹(Ioo u₁ u₂)` contains an open product box around `w₀`
  let O : Set (Fin (2 * d - 1) → ℝ) := (blockMaxScore mode U hr hd) ⁻¹' Set.Ioo u₁ u₂
  have hO_open : IsOpen O := isOpen_Ioo.preimage (blockMaxScore_continuous mode U hr hd)
  have hw0_mem : w₀ ∈ O := by
    change blockMaxScore mode U hr hd w₀ ∈ Set.Ioo u₁ u₂
    rw [hw0_val]; exact ⟨by dsimp only [u_mid]; linarith, by dsimp only [u_mid]; linarith⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hO_open w₀ hw0_mem
  let box : Set (Fin (2 * d - 1) → ℝ) := Set.univ.pi fun i => Set.Ioo (w₀ i - δ / 2) (w₀ i + δ / 2)
  have hbox_sub : box ⊆ O := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    have hi := hz i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hbox_pos : 0 < noiseProb (2 * d - 1) σ box := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun i => measurableSet_Ioo_real _ _)]
    have hterm_pos : ∀ i : Fin (2 * d - 1),
      0 < normalProb σ (Set.Ioo (w₀ i - δ / 2) (w₀ i + δ / 2)) := by
      intro i
      rw [normalProb_Ioo hσ]
      exact stdNormalProb_Ioo_pos (div_lt_div_of_pos_right (by linarith) hσ)
    have hprod_ne : ∏ i : Fin (2 * d - 1),
      normalProb σ (Set.Ioo (w₀ i - δ / 2) (w₀ i + δ / 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hterm_pos i)
    exact pos_iff_ne_zero.mpr hprod_ne
  -- `{Z > u₁} = {Z > u₂} ∪ {u₁ < Z ≤ u₂}` disjointly, and `box ⊆ {u₁ < Z ≤ u₂}`
  set μ := noiseProb (2 * d - 1) σ
  set Z := blockMaxScore mode U hr hd
  have hmZ := blockMaxScore_measurable mode U hr hd
  have hm1 : MeasurableSet {z | u₁ < Z z} := hmZ (measurableSet_Ioi_real u₁)
  have hm2 : MeasurableSet {z | u₂ < Z z} := hmZ (measurableSet_Ioi_real u₂)
  have hm_mid : MeasurableSet {z | u₁ < Z z ∧ Z z ≤ u₂} :=
    hm1.inter (hmZ (measurableSet_Iic_real u₂))
  have hsplit : {z | u₁ < Z z} = {z | u₂ < Z z} ∪ {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h; rcases lt_or_ge u₂ (Z z) with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h, h2⟩
    · rintro (h | ⟨h, _⟩)
      · exact lt_trans hlt h
      · exact h
  have hdisj : Disjoint {z | u₂ < Z z} {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    rw [Set.disjoint_left]; intro z h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  have hmid_pos : 0 < μ {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    have hbox_m : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo_real _ _
    have hbox_mid : box ⊆ {z | u₁ < Z z ∧ Z z ≤ u₂} :=
      hbox_sub.trans fun z hz => ⟨hz.1, hz.2.le⟩
    exact lt_of_lt_of_le hbox_pos (μ.mono hbox_m hm_mid hbox_mid)
  have hadd : μ {z | u₁ < Z z} = μ {z | u₂ < Z z} + μ {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    rw [hsplit, μ.union_disjoint hm2 hm_mid hdisj]
  have hnt1 : μ {z | u₁ < Z z} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hm1)
  have hnt2 : μ {z | u₂ < Z z} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hm2)
  have hntm : μ {z | u₁ < Z z ∧ Z z ≤ u₂} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hm_mid)
  unfold nullPValue
  change (μ {z | u₂ < Z z}).toReal < (μ {z | u₁ < Z z}).toReal
  rw [hadd, ENNReal.toReal_add hnt2 hntm]
  linarith [ENNReal.toReal_pos (ne_of_gt hmid_pos) hntm]

/-- Mode A explicit tail upper bound on `nullPValue`. -/
lemma nullPValue_modeA_le {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) {u : ℝ} (_hu : 0 ≤ u) :
    nullPValue .scoreMax U hr hd σ u ≤
      (d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2)) := by
  unfold nullPValue
  rw [← noiseProb_blockMaxScore_ge_eq_gt .scoreMax U hU hr hd hσ u]
  have hsub : {z : Fin (2 * d - 1) → ℝ | u ≤ blockScoreA U hd z} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin d)), {z | Real.sqrt u ≤ l2Norm (blockProj U hd t z)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, blockScoreA] at hz
    obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun t : Fin d => l2NormSq (blockProj U hd t z))
    refine Set.mem_biUnion ht ?_
    change Real.sqrt u ≤ l2Norm (blockProj U hd t z)
    rw [l2Norm]; exact Real.sqrt_le_sqrt (by linarith)
  have hmt : ∀ t : Fin d,
    MeasurableSet {z : Fin (2 * d - 1) → ℝ | Real.sqrt u ≤ l2Norm (blockProj U hd t z)} :=
    fun t =>
      (measurable_of_continuous_fin_real
      (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun l _ =>
      (blockProj_continuous U hd t l).pow 2))) (measurableSet_Ici_real _)
  have hle_e : noiseProb (2 * d - 1) σ {z | u ≤ blockScoreA U hd z} ≤
      ENNReal.ofReal ((d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
    calc noiseProb (2 * d - 1) σ {z | u ≤ blockScoreA U hd z}
        ≤ noiseProb (2 * d - 1) σ (⋃ t ∈ (Finset.univ : Finset (Fin d)),
          {z | Real.sqrt u ≤ l2Norm (blockProj U hd t z)}) :=
          (noiseProb (2 * d -
            1) σ).mono ((blockMaxScore_measurable .scoreMax U hr hd) (measurableSet_Ici_real u))
            (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hmt t) hsub
      _ ≤ ∑ t : Fin d, noiseProb (2 * d - 1) σ {z | Real.sqrt u ≤ l2Norm (blockProj U hd t z)} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun t _ => hmt t
      _ ≤ ∑ _t : Fin d,
        ENNReal.ofReal (expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hm_l2 : MeasurableSet {w : Fin r → ℝ | Real.sqrt u ≤ l2Norm w} :=
            (measurable_of_continuous_fin_real
              (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun l _ =>
              (continuous_apply l).pow 2))) (measurableSet_Ici_real _)
          change noiseProb (2 * d -
            1) σ ((fun z => blockProj U hd t z) ⁻¹' {w | Real.sqrt u ≤ l2Norm w}) ≤ _
          rw [noiseProb_blockProj_law U hU hd σ t hm_l2]
          exact noiseProb_l2Norm_ge_le hr hσ (Real.sqrt u)
      _ = ENNReal.ofReal ((d : ℝ) *
        expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg d),
            ENNReal.ofReal_natCast]
  calc (noiseProb (2 * d - 1) σ {z | u ≤ blockScoreA U hd z}).toReal
      ≤ (ENNReal.ofReal ((d : ℝ) *
        expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
    _ = (d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2)) :=
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (expReal_pos _).le)

/-- Mode B explicit tail upper bound on `nullPValue`. -/
lemma nullPValue_modeB_le {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) {u : ℝ} (hu : 0 ≤ u) :
    nullPValue .coordMax U hr hd σ u ≤
      ((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  unfold nullPValue
  rw [← noiseProb_blockMaxScore_ge_eq_gt .coordMax U hU hr hd hσ u]
  set c : ℝ := Real.sqrt (u / (r : ℝ))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hsub : {z : Fin (2 * d - 1) → ℝ | u ≤ blockScoreB U hr hd z} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)), {z | c ≤ |blockProj U hd p.1 z p.2|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, blockScoreB] at hz
    obtain ⟨t, _, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun t : Fin d =>
        (r : ℝ) *
        Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r => (blockProj U hd t z l) ^ 2))
    obtain ⟨l, _, hleq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      (fun l : Fin r => (blockProj U hd t z l) ^ 2)
    refine Set.mem_biUnion (Finset.mem_univ (t, l)) ?_
    change Real.sqrt (u / (r : ℝ)) ≤ |blockProj U hd t z l|
    rw [hleq] at hteq
    have hsq : u / (r : ℝ) ≤ (blockProj U hd t z l) ^ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hmp : ∀ p : Fin d × Fin r,
    MeasurableSet {z : Fin (2 * d - 1) → ℝ | c ≤ |blockProj U hd p.1 z p.2|} :=
    fun p => (measurable_of_continuous_fin_real (blockProj_continuous U hd p.1 p.2).abs)
      (measurableSet_Ici_real c)
  have hle_e : noiseProb (2 * d - 1) σ {z | u ≤ blockScoreB U hr hd z} ≤
      ENNReal.ofReal (((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2))) := by
    calc noiseProb (2 * d - 1) σ {z | u ≤ blockScoreB U hr hd z}
        ≤ noiseProb (2 * d - 1) σ (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)),
          {z | c ≤ |blockProj U hd p.1 z p.2|}) :=
          (noiseProb (2 * d -
            1) σ).mono ((blockMaxScore_measurable .coordMax U hr hd) (measurableSet_Ici_real u))
            (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => hmp p) hsub
      _ ≤ ∑ p : Fin d × Fin r, noiseProb (2 * d - 1) σ {z | c ≤ |blockProj U hd p.1 z p.2|} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun p _ => hmp p
      _ ≤ ∑ _p : Fin d × Fin r, ENNReal.ofReal (expReal (-u / (2 * (r : ℝ) * σ ^ 2))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hm_abs : MeasurableSet {x : ℝ | c ≤ |x|} :=
            (measurable_of_continuous_borel continuous_abs) (measurableSet_Ici_real c)
          change noiseProb (2 * d -
            1) σ ((fun z => blockProj U hd p.1 z p.2) ⁻¹' {x : ℝ | c ≤ |x|}) ≤ _
          rw [noiseProb_blockProj_coord_law U hU hd σ p.1 p.2 hm_abs]
          have hcsq : -(c ^ 2) / (2 * σ ^ 2) = -u / (2 * (r : ℝ) * σ ^ 2) := by
            dsimp only [c]; rw [Real.sq_sqrt (div_nonneg hu hr_pos.le)]
            field_simp [ne_of_gt hr_pos, ne_of_gt hσ]
          simpa only [hcsq] using normalProb_abs_ge_le hσ hc_nn
      _ = ENNReal.ofReal (((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin,
            nsmul_eq_mul, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg d)),
            ← Nat.cast_mul, mul_comm r d, ENNReal.ofReal_natCast]
  calc (noiseProb (2 * d - 1) σ {z | u ≤ blockScoreB U hr hd z}).toReal
      ≤ (ENNReal.ofReal (((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
    _ = ((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2)) :=
        ENNReal.toReal_ofReal
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg d)) (expReal_pos _).le)

/-- Lemma 4(2b): Exact unique inverse existence on `[0, ∞)` for every `q ∈ (0, 1]`. -/
lemma existsUnique_nullThreshold (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃! u : ℝ, 0 ≤ u ∧ nullPValue mode U hr hd σ u = q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  -- Pick explicit `u_hi ≥ 0` with `nullPValue ... u_hi ≤ q`
  have hex_hi : ∃ u_hi : ℝ, 0 ≤ u_hi ∧ nullPValue mode U hr hd σ u_hi ≤ q := by
    cases mode
    · let u_hi : ℝ := σ ^ 2 * (Real.sqrt r + Real.sqrt (2 * logReal ((d : ℝ) / q))) ^ 2
      have hdq : 1 ≤ (d : ℝ) / q := (one_le_div hq0).mpr (hq1.trans (by exact_mod_cast hd))
      have hlog_nn : 0 ≤ logReal ((d : ℝ) / q) := logReal_nonneg hdq
      have hu_nn : 0 ≤ u_hi := by positivity
      refine ⟨u_hi, hu_nn, ?_⟩
      have hsq : Real.sqrt u_hi = σ * (Real.sqrt r + Real.sqrt (2 * logReal ((d : ℝ) / q))) := by
        dsimp only [u_hi]
        rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_sq (by positivity)]
      have hsub : Real.sqrt u_hi / σ - Real.sqrt r = Real.sqrt (2 * logReal ((d : ℝ) / q)) := by
        rw [hsq]; field_simp [ne_of_gt hσ]; ring
      have htail := nullPValue_modeA_le U hU hr hd hσ hu_nn
      rw [hsub, max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        show -(2 * logReal ((d : ℝ) / q) / 2) = -logReal ((d : ℝ) / q) by ring,
        expReal_neg, expReal_logReal (div_pos hd_pos hq0)] at htail
      have hcancel : (d : ℝ) * ((d : ℝ) / q)⁻¹ = q := by field_simp [ne_of_gt hd_pos, ne_of_gt hq0]
      linarith
    · let u_hi : ℝ := 2 * (r : ℝ) * σ ^ 2 * logReal ((r : ℝ) * (d : ℝ) / q)
      have hrdq : 1 ≤ (r : ℝ) * (d : ℝ) / q := (one_le_div hq0).mpr (hq1.trans (by
        have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith))
      have hlog_nn : 0 ≤ logReal ((r : ℝ) * (d : ℝ) / q) := logReal_nonneg hrdq
      have hu_nn : 0 ≤ u_hi := by positivity
      refine ⟨u_hi, hu_nn, ?_⟩
      have htail := nullPValue_modeB_le U hU hr hd hσ hu_nn
      have harg : -u_hi / (2 * (r : ℝ) * σ ^ 2) = -logReal ((r : ℝ) * (d : ℝ) / q) := by
        dsimp only [u_hi]; field_simp [ne_of_gt hr_pos, ne_of_gt hσ]
      rw [harg, expReal_neg, expReal_logReal (div_pos (mul_pos hr_pos hd_pos) hq0)] at htail
      have hcancel : (r : ℝ) * (d : ℝ) * ((r : ℝ) * (d : ℝ) / q)⁻¹ = q := by
        field_simp [ne_of_gt hr_pos, ne_of_gt hd_pos, ne_of_gt hq0]
      linarith
  obtain ⟨u_hi, hu_hi_nn, hu_hi_le⟩ := hex_hi
  have hivt := intermediate_value_Icc' hu_hi_nn
    ((nullPValue_continuous mode U hU hr hd hσ).continuousOn (s := Set.Icc 0 u_hi))
  have hmem : q ∈ Set.Icc (nullPValue mode U hr hd σ u_hi) (nullPValue mode U hr hd σ 0) :=
    ⟨hu_hi_le, by rw [nullPValue_zero mode U hU hr hd hσ]; exact hq1⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := hivt hmem
  refine ⟨u, ⟨hu_mem.1, hu_eq⟩, fun u' ⟨hu'_nn, hu'_eq⟩ => ?_⟩
  rcases lt_trichotomy u' u with hlt | rfl | hgt
  · exfalso
    have := nullPValue_strictAntiOn mode U hU hr hd hσ hu'_nn hu_mem.1 hlt
    linarith
  · rfl
  · exfalso
    have := nullPValue_strictAntiOn mode U hU hr hd hσ hu_mem.1 hu'_nn hgt
    linarith

/-- Unique exact calibrated threshold `p⁻¹(q) ∈ [0, ∞)` for `q ∈ (0, 1]` (zero fallback branch). -/
noncomputable def nullThreshold (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : ℝ :=
  Classical.choose (existsUnique_nullThreshold mode U hU hr hd hσ hq0 hq1)

lemma nullThreshold_nonneg (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ nullThreshold mode U hU hr hd hσ hq0 hq1 :=
  (Classical.choose_spec (existsUnique_nullThreshold mode U hU hr hd hσ hq0 hq1)).1.1

lemma nullPValue_nullThreshold (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    nullPValue mode U hr hd σ (nullThreshold mode U hU hr hd hσ hq0 hq1) = q :=
  (Classical.choose_spec (existsUnique_nullThreshold mode U hU hr hd hσ hq0 hq1)).1.2

lemma nullThreshold_le_iff (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    nullThreshold mode U hU hr hd hσ hq0 hq1 ≤ x ↔ nullPValue mode U hr hd σ x ≤ q := by
  set u := nullThreshold mode U hU hr hd hσ hq0 hq1
  have hu_nn : 0 ≤ u := nullThreshold_nonneg mode U hU hr hd hσ hq0 hq1
  have hu_eq : nullPValue mode U hr hd σ u = q :=
    nullPValue_nullThreshold mode U hU hr hd hσ hq0 hq1
  constructor
  · intro hle; rw [← hu_eq]; exact nullPValue_antitone mode U hr hd σ hle
  · intro hle
    by_contra hlt; push Not at hlt
    have := nullPValue_strictAntiOn mode U hU hr hd hσ hx hu_nn hlt
    linarith

lemma nullThreshold_anti (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q₁ q₂ : ℝ} (hq10 : 0 < q₁) (hq11 : q₁ ≤ 1)
    (hq20 : 0 < q₂) (hq21 : q₂ ≤ 1) (hq : q₁ ≤ q₂) :
    nullThreshold mode U hU hr hd hσ hq20 hq21 ≤ nullThreshold mode U hU hr hd hσ hq10 hq11 := by
  rw [nullThreshold_le_iff mode U hU hr hd hσ hq20 hq21
    (nullThreshold_nonneg mode U hU hr hd hσ hq10 hq11),
    nullPValue_nullThreshold]
  exact hq

/-- Lemma 4(3): Block-tail domination `P(Z_j ≥ u) ≤ p_A(u) ≤ p_B(u)` for every block `j`
(including the possibly shorter final block `B_{M_n}`). -/
lemma noiseProb_nullBlockMax_ge_le (mode : CalibrationMode) {n d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U =
      1) (hr : 1 ≤ r) (hd : 1 ≤ d) (hdn : d ≤ n)
    {σ : ℝ} (hσ : 0 < σ) (j : Fin (blockCount n d)) (u : ℝ) :
    noiseProb n σ {ε | u ≤ nullBlockMax U hd hdn j ε} ≤
      ENNReal.ofReal (nullPValue mode U hr hd σ u) := by
  -- Extract length `L_j = min d (n - d + 1 - j*d) ∈ [1, d]` and window `W_len = L_j + d - 1 ≤ 2d
  -- - 1`
  have hj_lt : j.val * d < n - d + 1 := by
    have hne := blockSet_nonempty hd hdn j
    obtain ⟨t, ht⟩ := hne
    rw [mem_blockSet_iff] at ht
    have hdiv : j.val * d ≤ t.val := by rw [← ht]; exact Nat.div_mul_le_self t.val d
    omega
  let L : ℕ := min d (n - d + 1 - j.val * d)
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_le_d : L ≤ d := min_le_left _ _
  let W : ℕ := L + d - 1
  have hW_le_2d : W ≤ 2 * d - 1 := by dsimp only [W]; omega
  have hjW_le_n : j.val * d + W ≤ n := by dsimp only [W, L]; omega
  -- Sub-identity coordinate selection matrices `Q_n : Fin n × Fin W` and `Q_2d : Fin (2d-1) × Fin
  -- W`
  let Qn : Matrix (Fin n) (Fin W) ℝ := fun i k => if i.val = j.val * d + k.val then 1 else 0
  let Q2 : Matrix (Fin (2 * d - 1)) (Fin W) ℝ := fun i k => if i.val = k.val then 1 else 0
  have hQn_orth : Qn.transpose * Qn = 1 := by
    ext k₁ k₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    simp only [Matrix.one_apply, Qn]
    let i₀ : Fin n := ⟨j.val * d + k₁.val, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · by_cases hk : k₁ = k₂
      · subst hk; simp [i₀]
      · have hne : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
        simp [i₀, hk, hne]
    · intro i _ hi
      have hne : i.val ≠ j.val * d + k₁.val := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hQ2_orth : Q2.transpose * Q2 = 1 := by
    ext k₁ k₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    simp only [Matrix.one_apply, Q2]
    let i₀ : Fin (2 * d - 1) := ⟨k₁.val, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · by_cases hk : k₁ = k₂
      · subst hk; simp [i₀]
      · have hne : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
        simp [i₀, hk, hne]
    · intro i _ hi
      have hne : i.val ≠ k₁.val := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hQn_mul : ∀ (ε : Fin n → ℝ) (k : Fin W),
    Qn.transpose.mulVec ε k = ε ⟨j.val * d + k.val, by omega⟩ := by
    intro ε k
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply]
    simp only [Qn]
    let i₀ : Fin n := ⟨j.val * d + k.val, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi; have hne : i.val ≠ j.val * d + k.val := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hQ2_mul : ∀ (z : Fin (2 * d - 1) → ℝ) (k : Fin W),
    Q2.transpose.mulVec z k = z ⟨k.val, by omega⟩ := by
    intro z k
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply]
    simp only [Q2]
    let i₀ : Fin (2 * d - 1) := ⟨k.val, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi; have hne : i.val ≠ k.val := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  -- Define truncated block-max score on `Fin W → ℝ`
  let truncScore : (Fin W → ℝ) → ℝ := fun v =>
    Finset.univ.sup' ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩ fun s : Fin L =>
      l2NormSq (U.transpose.mulVec (fun m : Fin d => v ⟨s.val + m.val, by omega⟩))
  have htrunc_cont : Continuous truncScore :=
    continuous_finset_sup' Finset.univ ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩ _ fun s _ =>
      continuous_finsetSum Finset.univ fun l _ =>
        (continuous_finsetSum Finset.univ fun (m : Fin d) _ =>
          continuous_const.mul (continuous_apply (⟨s.val + m.val, by omega⟩ : Fin W))).pow 2
  have hA_meas : MeasurableSet {v : Fin W → ℝ | u ≤ truncScore v} :=
    (measurable_of_continuous_fin_real htrunc_cont) (measurableSet_Ici_real u)
  -- Identify `nullBlockMax U hd hdn j ε = truncScore (Qnᵀ *ᵥ ε)`
  have hmatch_n : ∀ ε : Fin n →
    ℝ, nullBlockMax U hd hdn j ε = truncScore (Qn.transpose.mulVec ε) := by
    intro ε
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun t ht => ?_
      rw [mem_blockSet_iff] at ht
      have ht_lo : j.val * d ≤ t.val := by rw [← ht]; exact Nat.div_mul_le_self t.val d
      have ht_hi : t.val < j.val * d + d := by
        have hlt := Nat.lt_mul_div_succ t.val (by omega : 0 < d)
        rw [ht] at hlt; linarith
      let s : Fin L := ⟨t.val - j.val * d, by dsimp only [L]; omega⟩
      have hsc_eq : scoreMap U hdn ε t =
          l2NormSq (U.transpose.mulVec (fun m : Fin d =>
            (Qn.transpose.mulVec ε) ⟨s.val + m.val, by omega⟩)) := by
        unfold scoreMap projectedVec
        refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
        funext m
        rw [hQn_mul]
        change ε ⟨t.val + m.val, _⟩ = ε ⟨j.val * d + (s.val + m.val), _⟩
        congr 1; ext; dsimp only [s]; omega
      rw [hsc_eq]
      exact Finset.le_sup' (fun s' : Fin L =>
        l2NormSq (U.transpose.mulVec (fun m : Fin d =>
          (Qn.transpose.mulVec ε) ⟨s'.val + m.val, by omega⟩))) (Finset.mem_univ s)
    · refine Finset.sup'_le _ _ fun s _ => ?_
      let t : Fin (n - d + 1) := ⟨j.val * d + s.val, by dsimp only [L] at s; omega⟩
      have ht_mem : t ∈ blockSet n d j := by
        rw [mem_blockSet_iff]
        dsimp only [t]
        have hs_lt_d : s.val < d := lt_of_lt_of_le s.isLt hL_le_d
        rw [Nat.mul_comm j.val d, Nat.mul_add_div (by
          omega : 0 < d), Nat.div_eq_of_lt hs_lt_d, add_zero]
      have hsc_eq :
        l2NormSq (U.transpose.mulVec (fun m : Fin d =>
        (Qn.transpose.mulVec ε) ⟨s.val + m.val, by omega⟩)) =
          scoreMap U hdn ε t := by
        unfold scoreMap projectedVec
        refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
        funext m
        rw [hQn_mul]
        change ε ⟨j.val * d + (s.val + m.val), _⟩ = ε ⟨t.val + m.val, _⟩
        congr 1; ext; dsimp only [t]; omega
      rw [hsc_eq]
      exact Finset.le_sup' (scoreMap U hdn ε) ht_mem
  -- Dominate `truncScore (Q2ᵀ *ᵥ z) ≤ blockMaxScore mode U hr hd z`
  have hdom_2d : ∀ z : Fin (2 * d - 1) →
    ℝ, truncScore (Q2.transpose.mulVec z) ≤ blockMaxScore mode U hr hd z := by
    intro z
    have hA : truncScore (Q2.transpose.mulVec z) ≤ blockScoreA U hd z := by
      refine Finset.sup'_le _ _ fun s _ => ?_
      let s' : Fin d := ⟨s.val, lt_of_lt_of_le s.isLt hL_le_d⟩
      have hsc_eq :
        l2NormSq (U.transpose.mulVec (fun m : Fin d =>
        (Q2.transpose.mulVec z) ⟨s.val + m.val, by omega⟩)) =
          l2NormSq (blockProj U hd s' z) := by
        unfold blockProj
        refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
        funext m
        rw [hQ2_mul]
        rfl
      rw [hsc_eq]
      exact Finset.le_sup' (fun t : Fin d => l2NormSq (blockProj U hd t z)) (Finset.mem_univ s')
    cases mode
    · exact hA
    · exact hA.trans (blockScoreA_le_blockScoreB U hr hd z)
  have hpre_n : {ε : Fin n → ℝ | u ≤ nullBlockMax U hd hdn j ε} =
      (fun ε => Qn.transpose.mulVec ε) ⁻¹' {v : Fin W → ℝ | u ≤ truncScore v} := by
    ext ε; simp [hmatch_n]
  have hsub_2d :
    (fun z : Fin (2 * d - 1) → ℝ => Q2.transpose.mulVec z) ⁻¹' {v : Fin W → ℝ | u ≤ truncScore v} ⊆
      {z | u ≤ blockMaxScore mode U hr hd z} := fun z hz => le_trans hz (hdom_2d z)
  calc noiseProb n σ {ε | u ≤ nullBlockMax U hd hdn j ε}
      = noiseProb W σ {v : Fin W → ℝ | u ≤ truncScore v} := by
        rw [hpre_n, noiseProb_orthonormal_proj σ Qn hQn_orth hA_meas]
    _ = noiseProb (2 * d -
      1) σ ((fun z => Q2.transpose.mulVec z) ⁻¹' {v : Fin W → ℝ | u ≤ truncScore v}) :=
        (noiseProb_orthonormal_proj σ Q2 hQ2_orth hA_meas).symm
    _ ≤ noiseProb (2 * d - 1) σ {z | u ≤ blockMaxScore mode U hr hd z} :=
        (noiseProb (2 * d - 1) σ).mono (measurable_mulVec Q2.transpose hA_meas)
          ((blockMaxScore_measurable mode U hr hd) (measurableSet_Ici_real u)) hsub_2d
    _ = ENNReal.ofReal (nullPValue mode U hr hd σ u) := by
        rw [noiseProb_blockMaxScore_ge_eq_gt mode U hU hr hd hσ u, nullPValue]
        have hnt : noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z} ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top
            ((noiseProb (2 * d -
              1) σ).le_one ((blockMaxScore_measurable mode U hr hd) (measurableSet_Ioi_real u)))
        exact (ENNReal.ofReal_toReal hnt).symm

/-- Lemma 4(4) explicit closed-form `√u_Bon^{ub}` upper bound for Bonferroni threshold. -/
noncomputable def sqrtThresholdUBBon {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  match mode with
  | .scoreMax => M.σ * (Real.sqrt r + Real.sqrt (2 * logReal ((n : ℝ) / M.α)))
  | .coordMax => M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * (n : ℝ) / M.α))

/-- Lemma 4(4) explicit closed-form `√u_BH^{(K),ub}` upper bound for BH `K`-th threshold (`1 ≤
K`). -/
noncomputable def sqrtThresholdUBBH {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (_hK : 1 ≤ K) : ℝ :=
  match mode with
  | .scoreMax => M.σ * (Real.sqrt r + Real.sqrt (2 * logReal ((n : ℝ) / ((K : ℝ) * M.α))))
  | .coordMax => M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * (n : ℝ) / ((K : ℝ) * M.α)))

lemma sqrt_nullThreshold_le_general {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {N : ℝ} (hN : (d : ℝ) / q ≤ N) :
    Real.sqrt (nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1) ≤
      match mode with
      | .scoreMax => M.σ * (Real.sqrt r + Real.sqrt (2 * logReal N))
      | .coordMax => M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * N)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := M.hd; omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by have := M.hr; omega : 0 < r)
  have hdq_ge1 : 1 ≤ (d : ℝ) / q := (one_le_div hq0).mpr (hq1.trans (by exact_mod_cast M.hd))
  have hN_ge1 : 1 ≤ N := hdq_ge1.trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge1
  cases mode
  · dsimp only
    set R : ℝ := M.σ * (Real.sqrt r + Real.sqrt (2 * logReal N))
    have hlog_nn : 0 ≤ logReal N := logReal_nonneg hN_ge1
    have hR_nn : 0 ≤ R := mul_nonneg M.hσ.le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq hR_nn]
    apply Real.sqrt_le_sqrt
    rw [nullThreshold_le_iff .scoreMax M.U M.hU M.hr M.hd M.hσ hq0 hq1 (sq_nonneg R)]
    have htail := nullPValue_modeA_le M.U M.hU M.hr M.hd M.hσ (sq_nonneg R)
    rw [Real.sqrt_sq hR_nn] at htail
    have hsub : R / M.σ - Real.sqrt r = Real.sqrt (2 * logReal N) := by
      dsimp only [R]; field_simp [ne_of_gt M.hσ]; ring
    rw [hsub, max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      show -(2 * logReal N / 2) = -logReal N by ring, expReal_neg, expReal_logReal hN_pos] at htail
    have hdiv : (d : ℝ) * N⁻¹ ≤ q := by
      rw [mul_inv_le_iff₀ hN_pos]
      have := (div_le_iff₀ hq0).mp hN
      linarith
    linarith
  · dsimp only
    set R : ℝ := M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * N))
    have hrN_ge1 : 1 ≤ (r : ℝ) * N := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast M.hr
      nlinarith
    have hlog_nn : 0 ≤ logReal ((r : ℝ) * N) := logReal_nonneg hrN_ge1
    have hR_nn : 0 ≤ R := mul_nonneg M.hσ.le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hR_nn]
    apply Real.sqrt_le_sqrt
    rw [nullThreshold_le_iff .coordMax M.U M.hU M.hr M.hd M.hσ hq0 hq1 (sq_nonneg R)]
    have htail := nullPValue_modeB_le M.U M.hU M.hr M.hd M.hσ (sq_nonneg R)
    have hRsq : R ^ 2 = 2 * (r : ℝ) * M.σ ^ 2 * logReal ((r : ℝ) * N) := by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have harg : -(R ^ 2) / (2 * (r : ℝ) * M.σ ^ 2) = -logReal ((r : ℝ) * N) := by
      rw [hRsq]; field_simp [ne_of_gt hr_pos, ne_of_gt M.hσ]
    rw [harg, expReal_neg, expReal_logReal (mul_pos hr_pos hN_pos)] at htail
    have hdiv : (r : ℝ) * (d : ℝ) * ((r : ℝ) * N)⁻¹ ≤ q := by
      rw [mul_inv_le_iff₀ (mul_pos hr_pos hN_pos)]
      have := (div_le_iff₀ hq0).mp hN
      nlinarith
    linarith

lemma sqrt_nullThreshold_bon_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
    have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
      (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
    Real.sqrt (nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1) ≤ sqrtThresholdUBBon M mode := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
  have hN : (d : ℝ) / (M.α / (blockCount n d : ℝ)) ≤ (n : ℝ) / M.α := by
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ M.hα0.le
    exact_mod_cast blockCount_mul_le (n := n) (d := d)
  have h := sqrt_nullThreshold_le_general M mode hq0 hq1 hN
  cases mode
  · exact h
  · have hmul : (r : ℝ) * ((n : ℝ) / M.α) = (r : ℝ) * (n : ℝ) / M.α := by ring
    simpa only [sqrtThresholdUBBon, hmul] using h

lemma sqrt_nullThreshold_bh_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
    have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
      nlinarith [M.hα1]
    Real.sqrt (nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1) ≤ sqrtThresholdUBBH M mode hK :=
      by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
  have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
    nlinarith [M.hα1]
  have hN : (d : ℝ) / ((K : ℝ) * M.α / (blockCount n d : ℝ)) ≤ (n : ℝ) / ((K : ℝ) * M.α) := by
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (mul_pos hK_pos M.hα0).le
    exact_mod_cast blockCount_mul_le (n := n) (d := d)
  have h := sqrt_nullThreshold_le_general M mode hq0 hq1 hN
  cases mode
  · exact h
  · have hmul : (r : ℝ) * ((n : ℝ) / ((K : ℝ) * M.α)) = (r : ℝ) * (n : ℝ) / ((K : ℝ) * M.α) := by
      ring
    simpa only [sqrtThresholdUBBH, hmul] using h

/-! ## Section 8: Literal Detection Procedures, Measurability, and Theorem 1 (Bonferroni FWER &
Power) -/

/-- Exact characterization of the smallest-index maximizer `argmaxFin s A hA`. -/
lemma argmaxFin_eq_iff {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t₀ : Fin m) :
    argmaxFin s A hA = t₀ ↔
      t₀ ∈ A ∧ (∀ u ∈ A, s u ≤ s t₀) ∧ (∀ u ∈ A, u.val < t₀.val → s u < s t₀) := by
  constructor
  · rintro rfl
    refine ⟨argmaxFin_mem s A hA, fun u hu => argmaxFin_ge s A hA hu, fun u hu hlt => ?_⟩
    have hle := argmaxFin_ge s A hA hu
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hmem : u ∈ A.filter (fun t => s t = A.sup' hA s) :=
        Finset.mem_filter.mpr ⟨hu, heq.trans (argmaxFin_eq_sup' s A hA)⟩
      have hmin : argmaxFin s A hA ≤ u := Finset.min'_le _ u hmem
      have : (argmaxFin s A hA).val ≤ u.val := hmin
      omega
  · rintro ⟨ht0A, hmax, hstrict⟩
    set t := argmaxFin s A hA
    have htA : t ∈ A := argmaxFin_mem s A hA
    have hst : s t = s t₀ := le_antisymm (hmax t htA) (argmaxFin_ge s A hA ht0A)
    have hmem0 : t₀ ∈ A.filter (fun u => s u = A.sup' hA s) :=
      Finset.mem_filter.mpr ⟨ht0A, hst.symm.trans (argmaxFin_eq_sup' s A hA)⟩
    have hle : t.val ≤ t₀.val := Finset.min'_le _ t₀ hmem0
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso; have := hstrict t htA hlt; linarith
    · exact Fin.ext heq

lemma measurable_scoreMap_obs {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (t : Fin (n - d + 1)) :
    Measurable (fun ε : Fin n → ℝ => scoreMap M.U M.hdn (observedSignal M ε) t) := by
  have hcont : Continuous (fun ε : Fin n → ℝ => scoreMap M.U M.hdn (observedSignal M ε) t) := by
    unfold scoreMap l2NormSq projectedVec windowExtract observedSignal
    refine continuous_finsetSum Finset.univ fun l _ => ?_
    refine Continuous.pow ?_ 2
    change Continuous (fun ε : Fin n → ℝ =>
      ∑ k : Fin d, M.U k l * (cleanSignal M + ε) ⟨t.val + k.val, by have := M.hdn; omega⟩)
    refine continuous_finsetSum Finset.univ fun k _ => ?_
    let idx : Fin n := ⟨t.val + k.val, by have := M.hdn; omega⟩
    exact continuous_const.mul (continuous_const.add (continuous_apply idx))
  exact measurable_of_continuous_fin_real hcont

lemma measurableSet_greedyPeaksAux_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    ∀ (A : Finset (Fin (n - d + 1))) (L : List (Fin (n - d + 1))),
      MeasurableSet {ε : Fin n →
        ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = L} := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    intro L
    by_cases hAne : A.Nonempty
    · cases L with
      | nil =>
        have hemp :
          {ε : Fin n →
          ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = []} = ∅ := by
          ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [greedyPeaksAux, dite_eq_left hAne]; simp
        rw [hemp]; exact MeasurableSet.empty
      | cons t₀ L' =>
        have heq :
          {ε : Fin n →
          ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = t₀ :: L'} =
            {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} ∩
            {ε : Fin n →
              ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε))
              (eraseNbhd d A t₀) = L'} := by
          ext ε
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          rw [greedyPeaksAux, dite_eq_left hAne, List.cons.injEq]
          constructor
          · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
          · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
        rw [heq]
        have hm1 :
          MeasurableSet {ε : Fin n →
          ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} := by
          by_cases ht0A : t₀ ∈ A
          · have hch :
              {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} =
                (⋂ u ∈ A,
                  {ε | scoreMap M.U M.hdn (observedSignal M ε) u ≤
                  scoreMap M.U M.hdn (observedSignal M ε) t₀}) ∩
                (⋂ u ∈ A, ⋂ (_ : u.val < t₀.val),
                  {ε | scoreMap M.U M.hdn (observedSignal M ε) u <
                  scoreMap M.U M.hdn (observedSignal M ε) t₀}) := by
              ext ε
              simp only [Set.mem_ofPred_eq, argmaxFin_eq_iff, ht0A, true_and, Set.mem_inter_iff,
                Set.mem_iInter]
            rw [hch]
            refine (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => ?_).inter
              (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
                MeasurableSet.iInter fun _ => ?_)
            · have hdiff : Measurable (fun ε : Fin n → ℝ =>
                  scoreMap M.U M.hdn (observedSignal M ε) t₀ -
                    scoreMap M.U M.hdn (observedSignal M ε) u) :=
                measurable_add_real (measurable_scoreMap_obs M t₀)
                  (measurable_neg_real (measurable_scoreMap_obs M u))
              have hset :
                {ε : Fin n →
                ℝ | scoreMap M.U M.hdn (observedSignal M ε) u ≤
                scoreMap M.U M.hdn (observedSignal M ε) t₀} =
                  (fun ε =>
                    scoreMap M.U M.hdn (observedSignal M ε) t₀ -
                    scoreMap M.U M.hdn (observedSignal M ε) u) ⁻¹' Set.Ici 0 := by
                ext ε; simp [sub_nonneg]
              rw [hset]; exact hdiff (measurableSet_Ici_real 0)
            · have hdiff : Measurable (fun ε : Fin n → ℝ =>
                  scoreMap M.U M.hdn (observedSignal M ε) t₀ -
                    scoreMap M.U M.hdn (observedSignal M ε) u) :=
                measurable_add_real (measurable_scoreMap_obs M t₀)
                  (measurable_neg_real (measurable_scoreMap_obs M u))
              have hset :
                {ε : Fin n →
                ℝ | scoreMap M.U M.hdn (observedSignal M ε) u <
                scoreMap M.U M.hdn (observedSignal M ε) t₀} =
                  (fun ε =>
                    scoreMap M.U M.hdn (observedSignal M ε) t₀ -
                    scoreMap M.U M.hdn (observedSignal M ε) u) ⁻¹' Set.Ioi 0 := by
                ext ε; simp [sub_pos]
              rw [hset]; exact hdiff (measurableSet_Ioi_real 0)
          · have hemp :
              {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} =
              ∅ := by
              ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro h; exact ht0A (h ▸ argmaxFin_mem _ A hAne)
            rw [hemp]; exact MeasurableSet.empty
        by_cases ht0A : t₀ ∈ A
        · exact hm1.inter
            (ih (eraseNbhd d A t₀).card (hcard ▸ eraseNbhd_card_lt M.hd ht0A) (eraseNbhd d A t₀)
            rfl L')
        · have hemp :
            {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} =
            ∅ := by
            ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro h; exact ht0A (h ▸ argmaxFin_mem _ A hAne)
          rw [hemp, Set.empty_inter]; exact MeasurableSet.empty
    · have hset :
        {ε : Fin n → ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = L} =
          {ε : Fin n → ℝ | ([] : List (Fin (n - d + 1))) = L} := by
        ext ε; simp only [Set.mem_ofPred_eq]; rw [greedyPeaksAux, dite_eq_right hAne]
      rw [hset]; exact MeasurableSet.const _

lemma measurableSet_greedyPeaksList_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (L : List (Fin (n - d + 1))) :
    MeasurableSet {ε : Fin n →
      ℝ | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} :=
  measurableSet_greedyPeaksAux_eq M Finset.univ L

/-- Literal Bonferroni detection set: greedy peaks with calibrated `p(S^Y(t)) ≤ α / M_n`. -/
noncomputable def bonferroniDetect {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) : Finset (Fin (n - d + 1)) :=
  let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn y)
  L.toFinset.filter (fun t =>
    nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn y t) ≤ M.α / (blockCount n d : ℝ))

/-- Literal Benjamini–Hochberg cutoff `k̂ = max {k ∈ {1, ..., q} | p(S^Y(t_k)) ≤ k α / M_n}` (or
`0`). -/
noncomputable def bhCutoff {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) : ℕ :=
  let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn y)
  let S := (Finset.Icc 1 L.length).filter fun k =>
    if h : 1 ≤ k ∧ k ≤ L.length then
      nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn y (L[k - 1]'(by omega))) ≤
        (k : ℝ) * M.α / (blockCount n d : ℝ)
    else False
  if hS : S.Nonempty then S.max' hS else 0

/-- Literal Benjamini–Hochberg detection set `{t_1, ..., t_{k̂}}`. -/
noncomputable def bhDetect {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) : Finset (Fin (n - d + 1)) :=
  ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).take (bhCutoff M mode y)).toFinset

/-- Total discovery count `R = |D̂|`. -/
def detR {m : ℕ} (D : Finset (Fin m)) : ℕ := D.card

/-- False discovery count `V = |D̂ \ T*|`. -/
def detV {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (D : Finset (Fin (n - d + 1))) : ℕ :=
  (D \ trueSet M).card

/-- Exact finite-sample Bonferroni Family-Wise Error Rate `FWER = Pr(V ≥ 1)`. -/
noncomputable def bonferroniFWER {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (noiseProb n M.σ {ε | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))}).toReal

/-- Exact finite-sample Bonferroni simultaneous exact support-recovery power `Pr(T* ⊆ D̂_Bon)`. -/
noncomputable def bonferroniPower {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (noiseProb n M.σ {ε | trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)}).toReal

/-- Exact finite-sample BH simultaneous exact support-recovery power `Pr(T* ⊆ D̂_BH)`. -/
noncomputable def bhPower {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (noiseProb n M.σ {ε | trueSet M ⊆ bhDetect M mode (observedSignal M ε)}).toReal

/-- Exact finite-sample BH False Discovery Rate `FDR = E[V / max(R, 1)]`. -/
noncomputable def bhFDR {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (nnIntegral (noiseProb n M.σ) fun ε =>
    ENNReal.ofReal ((detV M (bhDetect M mode (observedSignal M ε)) : ℝ) /
      (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ))).toReal

/-- Exact finite-sample BH marginal False Discovery Rate `mFDR = E[V] / E[max(R, 1)]`. -/
noncomputable def bhMFDR {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (nnIntegral (noiseProb n M.σ) fun ε =>
    ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M ε)) : ℝ)).toReal /
  (nnIntegral (noiseProb n M.σ) fun ε =>
    ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal

lemma bonferroniDetect_eq_filter_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
    have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
      (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
    bonferroniDetect M mode y =
      (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).toFinset.filter
        (fun t => nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 ≤ scoreMap M.U M.hdn y t) := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
  unfold bonferroniDetect
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  exact (nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 (l2NormSq_nonneg _)).symm

lemma bhCutoff_le_length {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    bhCutoff M mode y ≤ (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length := by
  unfold bhCutoff
  dsimp only
  split_ifs with hS
  · have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
    exact (Finset.mem_Icc.mp hmem.1).2
  · exact Nat.zero_le _

lemma bhCutoff_le_blockCount {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    bhCutoff M mode y ≤ blockCount n d :=
  (bhCutoff_le_length M mode y).trans (greedyPeaksList_length_le_blockCount M.hd M.hdn _)

lemma bhCutoff_ge_of_mem {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkl : k ≤ (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length)
    (hp : nullPValue mode M.U M.hr M.hd M.σ
      (scoreMap M.U M.hdn y ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y))[k - 1]'(by omega))) ≤
      (k : ℝ) * M.α / (blockCount n d : ℝ)) :
    k ≤ bhCutoff M mode y := by
  unfold bhCutoff
  dsimp only
  have hmem :
    k ∈ (Finset.Icc 1 (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length).filter fun k' =>
      if h : 1 ≤ k' ∧ k' ≤ (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length then
        nullPValue mode M.U M.hr M.hd M.σ
          (scoreMap M.U M.hdn y ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y))[k' - 1]'(by
            omega))) ≤
          (k' : ℝ) * M.α / (blockCount n d : ℝ)
      else False := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkl⟩, ?_⟩
    rw [dite_eq_left ⟨hk1, hkl⟩]; exact hp
  rw [dite_eq_left ⟨k, hmem⟩]
  exact Finset.le_max' _ k hmem

lemma bhCutoff_spec_pos {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) (hpos : 1 ≤ bhCutoff M mode y) :
    nullPValue mode M.U M.hr M.hd M.σ
      (scoreMap M.U M.hdn y ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y))[bhCutoff M mode y -
        1]'(by
        have := bhCutoff_le_length M mode y; omega))) ≤
      (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) := by
  set L := greedyPeaksList d M.hd (scoreMap M.U M.hdn y)
  set S := (Finset.Icc 1 L.length).filter fun k =>
    if h : 1 ≤ k ∧ k ≤ L.length then
      nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn y (L[k - 1]'(by omega))) ≤
        (k : ℝ) * M.α / (blockCount n d : ℝ)
    else False
  have hmem : bhCutoff M mode y ∈ S := by
    have hdef : bhCutoff M mode y = if hS : S.Nonempty then S.max' hS else 0 := rfl
    by_cases hS : S.Nonempty
    · rw [hdef, dite_eq_left hS]; exact Finset.max'_mem S hS
    · rw [hdef, dite_eq_right hS] at hpos; omega
  have hfilt := Finset.mem_filter.mp hmem
  have hbounds := Finset.mem_Icc.mp hfilt.1
  have hcond := hfilt.2
  rw [dite_eq_left hbounds] at hcond
  exact hcond

lemma bhDetect_card {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    detR (bhDetect M mode y) = bhCutoff M mode y := by
  unfold detR bhDetect
  have hnd : ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).take (bhCutoff M mode y)).Nodup :=
    (greedyPeaksList_nodup d M.hd _).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take_of_le (bhCutoff_le_length M mode y)]

lemma detV_le_detR {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (D : Finset (Fin (n - d + 1))) :
    detV M D ≤ detR D :=
  Finset.card_le_card Finset.sdiff_subset

lemma bhDetect_eq_filter_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) (hpos : 1 ≤ bhCutoff M mode y) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hk_pos : (0 : ℝ) < (bhCutoff M mode y : ℝ) := by exact_mod_cast (by
      omega : 0 < bhCutoff M mode y)
    have hq0 : 0 < (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) :=
      div_pos (mul_pos hk_pos M.hα0) hMn_pos
    have hq1 : (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hle : (bhCutoff M mode y : ℝ) ≤ (blockCount n d : ℝ) := by
        exact_mod_cast bhCutoff_le_blockCount M mode y
      nlinarith [M.hα1]
    bhDetect M mode y =
      (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).toFinset.filter
        (fun t => nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 ≤ scoreMap M.U M.hdn y t) := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hk_pos : (0 : ℝ) < (bhCutoff M mode y : ℝ) := by exact_mod_cast (by
    omega : 0 < bhCutoff M mode y)
  have hq0 : 0 < (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) :=
    div_pos (mul_pos hk_pos M.hα0) hMn_pos
  have hq1 : (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hle : (bhCutoff M mode y : ℝ) ≤ (blockCount n d : ℝ) := by
      exact_mod_cast bhCutoff_le_blockCount M mode y
    nlinarith [M.hα1]
  unfold bhDetect
  exact bh_take_eq_filter_ge d M.hd (scoreMap M.U M.hdn y) (nullPValue mode M.U M.hr M.hd M.σ)
    (fun {x y'} hx hlt =>
      nullPValue_strictAntiOn mode M.U M.hU M.hr M.hd M.hσ hx (hx.trans hlt.le) hlt)
    (fun t => l2NormSq_nonneg _) (blockCount_pos M.hd M.hdn) M.hα0
    (nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
    hpos (bhCutoff_le_length M mode y)
    (nullPValue_nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
    (bhCutoff_spec_pos M mode y hpos)
    (fun k hk1 hkl hpk => bhCutoff_ge_of_mem M mode y hk1 hkl hpk)

/-- Measurability of `{ε | bonferroniDetect M mode (observedSignal M ε) = D}`. -/
lemma measurableSet_bonferroniDetect_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (D : Finset (Fin (n - d + 1))) :
    MeasurableSet {ε : Fin n → ℝ | bonferroniDetect M mode (observedSignal M ε) = D} := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
  let uB : ℝ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have hu_eq : ∀ ε : Fin n → ℝ, bonferroniDetect M mode (observedSignal M ε) =
      (greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))).toFinset.filter
        (fun t => uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t) := fun ε =>
    bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)
  have hsplit : {ε : Fin n → ℝ | bonferroniDetect M mode (observedSignal M ε) = D} =
      ⋃ L : List (Fin (n - d + 1)),
        {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        {ε | L.toFinset.filter (fun t => uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t) = D} := by
    ext ε; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hu_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨L, hL, hD⟩ => by rwa [hL]⟩
  rw [hsplit]
  refine MeasurableSet.iUnion fun L => (measurableSet_greedyPeaksList_eq M L).inter ?_
  have heq :
    {ε : Fin n →
    ℝ | L.toFinset.filter (fun t => uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t) = D} =
      ⋂ t : Fin (n - d + 1),
        if t ∈ D then ({ε | t ∈ L.toFinset} ∩ {ε | uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t})
        else ({ε | t ∉ L.toFinset} ∪ {ε | scoreMap M.U M.hdn (observedSignal M ε) t < uB}) := by
    ext ε
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
    refine forall_congr' fun t => ?_
    by_cases htD : t ∈ D
    · simp only [htD, ↓reduceIte, iff_true, Set.mem_inter_iff, Set.mem_ofPred_eq]
    · simp only [htD, ↓reduceIte, iff_false, not_and, not_le, Set.mem_union, Set.mem_ofPred_eq]
      exact imp_iff_not_or
  rw [heq]
  refine MeasurableSet.iInter fun t => ?_
  split_ifs
  · exact (MeasurableSet.const _).inter ((measurable_scoreMap_obs M t) (measurableSet_Ici_real uB))
  · exact (MeasurableSet.const _).union ((measurable_scoreMap_obs M t) (measurableSet_Iio_real uB))


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
