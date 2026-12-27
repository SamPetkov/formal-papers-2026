module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence
Intervals from Replicate Means Without Integrand Bounds",
Hexagon 2612.01053v1 (30 November 2026), https://hexagonmath.org/2612.01053v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/qmc-ci-bounds-lean/tree/035607762c6c9f3eec9af3a4f07bebdf4cd79d29
-/

public import Papers.qmc_ci_bounds.Part07

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Part 8)

Part 8 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

lemma IsUnitMeasurable.ite {α : Type*} [MeasurableSpace α] {S : Set α}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) :
    IsUnitMeasurable (fun x => if x ∈ S then f x else g x) := by
  refine ⟨fun x => by
      dsimp only
      split_ifs
      · exact hf.1 x
      · exact hg.1 x, fun c => ?_, fun c => ?_⟩
  · have heq : {x | c ≤ if x ∈ S then f x else g x} =
        ({x | c ≤ f x} ∩ S) ∪ ({x | c ≤ g x} ∩ Sᶜ) := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx]
    rw [heq]; exact ((hf.2.1 c).inter hS).union ((hg.2.1 c).inter hS.compl)
  · have heq : {x | c < if x ∈ S then f x else g x} =
        ({x | c < f x} ∩ S) ∪ ({x | c < g x} ∩ Sᶜ) := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx]
    rw [heq]; exact ((hf.2.2 c).inter hS).union ((hg.2.2 c).inter hS.compl)

lemma measurable_of_tendsto_real {α : Type*} [MeasurableSpace α]
    {f_seq : ℕ → α → ℝ} {f : α → ℝ}
    (hm : ∀ n, Measurable (f_seq n))
    (htend : ∀ x, Tendsto (fun n => f_seq n x) atTop (𝓝 (f x))) :
    Measurable f := by
  have hIoi : ∀ (g_seq : ℕ → α → ℝ) (g : α → ℝ),
      (∀ n, Measurable (g_seq n)) →
      (∀ x, Tendsto (fun n => g_seq n x) atTop (𝓝 (g x))) →
      ∀ a : ℝ, MeasurableSet (g ⁻¹' Set.Ioi a) := by
    intro g_seq g hgm hgt a
    have heq : g ⁻¹' Set.Ioi a =
        ⋃ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, (g_seq (N + k)) ⁻¹' Set.Ioi (a + ((m + 1 : ℕ) : ℝ)⁻¹) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hlt
        obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hlt' : a + ((m + 1 : ℕ) : ℝ)⁻¹ < g x := by
          rw [one_div] at hm'
          have hcast : ((m + 1 : ℕ) : ℝ)⁻¹ = ((m : ℝ) + 1)⁻¹ := by norm_cast
          rw [hcast]; linarith
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hgt x).eventually (isOpen_Ioi.mem_nhds hlt'))
        exact ⟨m, N, fun k => hN (N + k) (Nat.le_add_right N k)⟩
      · rintro ⟨m, N, hN⟩
        have hle : a + ((m + 1 : ℕ) : ℝ)⁻¹ ≤ g x :=
          ge_of_tendsto (hgt x) (Filter.eventually_atTop.mpr ⟨N, fun n hn => by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
            exact (hN k).le⟩)
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    rw [heq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun k => (hgm (N + k)) (measurableSet_Ioi_real _)
  change @Measurable α ℝ _ (borelMS ℝ) f
  rw [generateFrom_Ioo_real]
  refine measurable_generateFrom ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hIio : MeasurableSet (f ⁻¹' Set.Iio b) := by
    have heq : f ⁻¹' Set.Iio b = (fun x => -f x) ⁻¹' Set.Ioi (-b) := by
      ext x; simp [Set.mem_Iio, Set.mem_Ioi]
    rw [heq]
    exact hIoi (fun n x => -f_seq n x) (fun x => -f x)
      (fun n => measurable_neg_real (hm n)) (fun x => (htend x).neg) (-b)
  have heq : f ⁻¹' Set.Ioo a b = (f ⁻¹' Set.Ioi a) ∩ (f ⁻¹' Set.Iio b) := by
    ext x; simp [Set.mem_Ioo]
  rw [heq]; exact (hIoi f_seq f hm htend a).inter hIio

lemma tendsto_succ_mul_pow_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * ρ ^ N) atTop (𝓝 0) := by
  by_cases h0 : ρ = 0
  · subst h0
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    simp [zero_pow (by omega : N ≠ 0)]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
    let δ : ℝ := ρ⁻¹ - 1
    have hδ : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hρpos).mpr hρ1)
    have h1δ : 1 + δ = ρ⁻¹ := by dsimp only [δ]; ring
    have hbern : ∀ N : ℕ, 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        calc 1 + ((N + 1 : ℕ) : ℝ) * δ
            ≤ 1 + ((N + 1 : ℕ) : ℝ) * δ + (N : ℝ) * δ ^ 2 := le_add_of_nonneg_right (by positivity)
          _ = (1 + δ) * (1 + (N : ℝ) * δ) := by rw [Nat.cast_add, Nat.cast_one]; ring
          _ ≤ (1 + δ) * (1 + δ) ^ N := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 + δ) ^ (N + 1) := (pow_succ' (1 + δ) N).symm
    have hquad : ∀ N : ℕ, ((N : ℝ) * ((N : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hb := hbern N
        calc (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2
            ≤ ((N : ℝ) * ((N : ℝ) - 1) / 2) * δ ^ 2 + δ * (1 + (N : ℝ) * δ) := by
              rw [Nat.cast_add, Nat.cast_one]; linarith
          _ ≤ (1 + δ) ^ N + δ * (1 + δ) ^ N :=
              add_le_add ih (mul_le_mul_of_nonneg_left hb hδ.le)
          _ = (1 + δ) ^ (N + 1) := by rw [pow_succ']; ring
    refine squeeze_zero'
      (Filter.eventually_atTop.mpr ⟨2, fun N _ => by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
      (tendsto_const_div_atTop_nhds_zero_nat (8 / δ ^ 2))
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden_pos : (0 : ℝ) < (1 + δ) ^ N := by positivity
    have hq_ge : ((N : ℝ) ^ 2 / 4) * δ ^ 2 ≤ (1 + δ) ^ N := by
      have h1 : (N : ℝ) ^ 2 / 4 ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)).trans (hquad N)
    have hq_pos : 0 < ((N : ℝ) ^ 2 / 4) * δ ^ 2 := by positivity
    have hρ_eq : ρ ^ N = ((1 + δ) ^ N)⁻¹ := by rw [h1δ, inv_pow, inv_inv]
    rw [hρ_eq, ← div_eq_mul_inv]
    calc ((N + 1 : ℕ) : ℝ) / (1 + δ) ^ N
        ≤ ((N + 1 : ℕ) : ℝ) / (((N : ℝ) ^ 2 / 4) * δ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hq_pos hq_ge
      _ ≤ (2 * (N : ℝ)) / (((N : ℝ) ^ 2 / 4) * δ ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hq_pos.le
          rw [Nat.cast_add, Nat.cast_one]; linarith
      _ = (8 / δ ^ 2) / (N : ℝ) := by
          have hNne : (N : ℝ) ≠ 0 := by linarith
          have hδne : δ ≠ 0 := hδ.ne'
          field_simp; ring

lemma limsup_le_limsup_ennreal {u v : ℕ → ℝ≥0∞} (h : ∀ n, u n ≤ v n) :
    Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat]
  exact iInf_mono fun M => iSup₂_mono fun n _ => h n

lemma limsup_const_add_le_ennreal (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    Filter.limsup (fun n => c + u n) Filter.atTop ≤ c + Filter.limsup u Filter.atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.add_iInf]
  refine iInf_mono fun M => iSup₂_le fun n hn => ?_
  exact add_le_add_right (le_iSup₂ (f := fun n (_ : M ≤ n) => u n) n hn) c

lemma limsup_const_ennreal (c : ℝ≥0∞) :
    Filter.limsup (fun _ : ℕ => c) Filter.atTop = c := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  apply le_antisymm
  · exact (iInf_le _ 0).trans (iSup₂_le fun _ _ => le_rfl)
  · exact le_iInf fun M => le_iSup₂_of_le M le_rfl le_rfl

lemma limsup_eq_iInf_of_antitone_ennreal {u : ℕ → ℝ≥0∞} (hu : Antitone u) :
    Filter.limsup u Filter.atTop = ⨅ n, u n := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact iInf_congr fun M =>
    le_antisymm (iSup₂_le fun n hn => hu hn) (le_iSup₂_of_le M le_rfl le_rfl)

lemma limsup_eq_zero_of_eventually_le {u : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, u N ≤ ENNReal.ofReal ε) :
    Filter.limsup u Filter.atTop = 0 := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  apply le_antisymm _ (zero_le)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  obtain ⟨N₀, hN₀⟩ := h (ε : ℝ) (NNReal.coe_pos.mpr hε)
  exact (iInf_le _ N₀).trans (iSup₂_le fun N hN => (hN₀ N hN).trans_eq ENNReal.ofReal_coe_nnreal)

lemma unifHalf_Icc_compl : unifHalf (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ = 0 := by
  have h1 : unifHalf (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) = 1 := by
    rw [unifHalf_Ioo]; norm_num
  have h0 : unifHalf (Set.Ioo (-1 / 2 : ℝ) (1 / 2))ᶜ = 0 := by
    rw [unifHalf.compl_eq (measurableSet_Ioo_real _ _), h1, tsub_self]
  exact le_antisymm
    ((unifHalf.mono (measurableSet_Icc_real _ _).compl (measurableSet_Ioo_real _ _).compl
      (Set.compl_subset_compl.mpr Set.Ioo_subset_Icc_self)).trans_eq h0)
    (zero_le)

lemma unifBox_support_compl (r : ℕ) :
    unifBox r ({θ : Fin r → ℝ | ∀ k : Fin r, |θ k| ≤ 1 / 2})ᶜ = 0 := by
  have heq : ({θ : Fin r → ℝ | ∀ k : Fin r, |θ k| ≤ 1 / 2})ᶜ =
      ⋃ k ∈ (Finset.univ : Finset (Fin r)),
        (fun θ : Fin r → ℝ => θ k) ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ := by
    ext θ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, Set.mem_preimage, Set.mem_Icc, not_forall, abs_le]
    refine exists_congr fun k => not_congr ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [heq]
  apply le_antisymm _ (zero_le)
  calc unifBox r (⋃ k ∈ (Finset.univ : Finset (Fin r)),
          (fun θ : Fin r → ℝ => θ k) ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ)
      ≤ ∑ k ∈ (Finset.univ : Finset (Fin r)),
          unifBox r ((fun θ : Fin r → ℝ => θ k) ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ) :=
        (unifBox r).biUnion_finset_le _ _ fun k _ =>
          (measurable_pi_apply k) (measurableSet_Icc_real _ _).compl
    _ = ∑ _k ∈ (Finset.univ : Finset (Fin r)), (0 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun k _ =>
          finPiProb_coord_null (fun _ : Fin r =>
            unifHalf) k (measurableSet_Icc_real _ _).compl unifHalf_Icc_compl
    _ = 0 := by simp

/-! #### Linearity Decomposition of `rqmcEstimatorVec` on the Witness Family -/

lemma summable_perturbFn_term {θ : ℕ → ℝ} (hθ : ∀ k, |θ k| ≤ 1 / 2) (t : ℝ) :
    Summable (fun k : ℕ =>
      (θ k / ((k + 1).factorial : ℝ)) * (t ^ (k + 1) - 1 / ((k + 2 : ℕ) : ℝ))) := by
  have hs := summable_expSeries (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_perturbCoeff_le hθ) t
  have hs1 : Summable (fun k : ℕ => (θ k / ((k + 1).factorial : ℝ)) * t ^ (k + 1)) := by
    simpa only [Function.comp_def, perturbCoeff] using hs.comp_injective Nat.succ_injective
  have hs_e : Summable (fun k : ℕ => (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1)) := by
    simpa only [Function.comp_def] using (summable_expReal 1).comp_injective Nat.succ_injective
  have hs2 : Summable (fun k : ℕ => (θ k / ((k + 1).factorial : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ))) := by
    refine Summable.of_norm_bounded (g :=
      fun k => (1 / 2 : ℝ) * ((1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1)))
      (hs_e.mul_left (1 / 2 : ℝ)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ)), one_pow, mul_one]
    have hle1 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k + 2)
    calc |θ k| / ((k + 1).factorial : ℝ) * (1 / ((k + 2 : ℕ) : ℝ))
        ≤ ((1 / 2 : ℝ) / ((k + 1).factorial : ℝ)) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right (hθ k) (Nat.cast_nonneg _)) hle1 (by
            positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (1 / ((k + 1).factorial : ℝ)) := by ring
  simpa [mul_sub] using hs1.sub hs2

lemma perturbFn_split_head_tail (r : ℕ) (θ_head : Fin r → ℝ) {θ_tail : ℕ → ℝ}
    (hθ_tail : ∀ k, |θ_tail k| ≤ 1 / 2) (hzero : ∀ k < r, θ_tail k = 0) (t : ℝ) :
    perturbFn (fun k => if h : k < r then θ_head ⟨k, h⟩ else θ_tail k) t =
      (∑ k : Fin r,
        (θ_head k / ((k.val + 1).factorial : ℝ)) * (t ^ (k.val + 1) - 1 / ((k.val + 2 : ℕ) : ℝ))) +
      perturbFn θ_tail t := by
  let term_h : ℕ → ℝ := fun k =>
    if h : k <
      r then (θ_head ⟨k, h⟩ / ((k + 1).factorial : ℝ)) *
      (t ^ (k + 1) - 1 / ((k + 2 : ℕ) : ℝ)) else 0
  let term_t : ℕ → ℝ := fun k =>
    (θ_tail k / ((k + 1).factorial : ℝ)) * (t ^ (k + 1) - 1 / ((k + 2 : ℕ) : ℝ))
  have hs_h : Summable term_h :=
    summable_of_ne_finset_zero (s := Finset.range r) fun k hk => by
      dsimp only [term_h]; rw [dite_eq_right (by simpa [Finset.mem_range] using hk)]
  have hs_t : Summable term_t := summable_perturbFn_term hθ_tail t
  have hpoint : ∀ k : ℕ,
      ((if h : k < r then θ_head ⟨k, h⟩ else θ_tail k) / ((k + 1).factorial : ℝ)) *
        (t ^ (k + 1) - 1 / ((k + 2 : ℕ) : ℝ)) = term_h k + term_t k := by
    intro k
    by_cases hk : k < r
    · simp only [term_h, term_t, dite_eq_left hk, hzero k hk, zero_div, zero_mul, add_zero]
    · simp only [term_h, term_t, dite_eq_right hk, zero_add]
  unfold perturbFn
  simp_rw [hpoint]
  rw [hs_h.tsum_add hs_t]
  congr 1
  rw [tsum_eq_sum (s := Finset.range r) fun k hk => by
    dsimp only [term_h]; rw [dite_eq_right (by simpa [Finset.mem_range] using hk)]]
  rw [← Fin.sum_univ_eq_sum_range term_h r]
  refine Finset.sum_congr rfl fun k _ => by simp only [term_h, dite_eq_left k.isLt]

lemma rqmcEstimatorVec_witnessFn_split {s M r : ℕ} (hs : 1 ≤ s)
    (C : Fin s → ℕ → Fin M → ZMod 2) (Δ : ℝ) (N : ℕ)
    (θ_head : Fin r → ℝ) {θ_tail : ℕ → ℝ}
    (hθ_tail : ∀ k, |θ_tail k| ≤ 1 / 2) (hzero : ∀ k < r, θ_tail k = 0)
    (Ω : ReplicateSpace s r) :
    rqmcEstimatorVec C (witnessFn s hs Δ N (fun k =>
      if h : k < r then θ_head ⟨k, h⟩ else θ_tail k)) Ω =
      rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail) Ω +
      wMat hs C Ω *ᵥ θ_head +
      rqmcEstimatorVec C (fun x => Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N) Ω := by
  ext j
  simp only [Pi.add_apply, rqmcEstimatorVec, rqmcMean, wMat, Matrix.mulVec, dotProduct,
    Matrix.of_apply, wRow]
  have hpoint : ∀ i : Fin (2 ^ M),
      witnessFn s hs Δ N (fun k =>
        if h : k < r then θ_head ⟨k, h⟩ else θ_tail k) (netPoint C (Ω j) i) =
      witnessFn s hs 0 0 θ_tail (netPoint C (Ω j) i) +
      (∑ k : Fin r, (θ_head k / ((k.val + 1).factorial : ℝ)) *
        ((netPoint C (Ω j) i ⟨0, hs⟩) ^ (k.val + 1) - 1 / ((k.val + 2 : ℕ) : ℝ))) +
      Δ * ((N + 1 : ℕ) : ℝ) * (netPoint C (Ω j) i ⟨0, hs⟩) ^ N := by
    intro i
    unfold witnessFn
    rw [perturbFn_split_head_tail r θ_head hθ_tail hzero]
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, mul_add]
  have hmid : ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
      ∑ k : Fin r, (θ_head k / ((k.val + 1).factorial : ℝ)) *
        ((netPoint C (Ω j) i ⟨0, hs⟩) ^ (k.val + 1) - 1 / ((k.val + 2 : ℕ) : ℝ)) =
      ∑ k : Fin r, ((k.val + 1).factorial : ℝ)⁻¹ *
        (((2 ^ M : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ M), (netPoint C (Ω j) i ⟨0, hs⟩) ^ (k.val + 1)) -
          1 / ((k.val + 2 : ℕ) : ℝ)) * θ_head k := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hnz : ((2 ^ M : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hmid]

/-! #### Fixed-Schedule Total-Variation Collapse -/

lemma prodProb_toFun_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) (E : Set (α × β)) :
    (prodProb μ ν) E = probExpect μ (fun x => ν {y | (x, y) ∈ E}) := rfl

lemma probMeas_map_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (f : α → β) (hf : Measurable f) (E : Set β) :
    (μ.map f hf) E = μ (f ⁻¹' E) := rfl

lemma IsUnitMeasurable.congr_eq {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (h : ∀ x, f x = g x) :
    IsUnitMeasurable g := by
  rwa [show g = f from funext fun x => (h x).symm]

lemma probExpect_congr_fun {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (h : ∀ x, f x = g x) :
    probExpect μ f = probExpect μ g :=
  congrArg (probExpect μ) (funext h)

lemma limsup_congr_fun {u v : ℕ → ℝ≥0∞} (h : ∀ n, u n = v n) :
    Filter.limsup u Filter.atTop = Filter.limsup v Filter.atTop :=
  congrArg (fun f => Filter.limsup f Filter.atTop) (funext h)

lemma exists_lt_one_bound {ι : Type*} [Finite ι] (g : ι → ℝ)
    (h1 : ∀ i, g i < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, g i ≤ ρ := by
  let := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i ∈ S, g i ≤ ρ by
    obtain ⟨ρ, hρ0, hρ1, hle⟩ := this Finset.univ
    exact ⟨ρ, hρ0, hρ1, fun i => hle i (Finset.mem_univ i)⟩
  intro S
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, zero_lt_one, by simp⟩
  | insert a S _ ih =>
    obtain ⟨ρ, hρ0, hρ1, hle⟩ := ih
    refine ⟨max (g a) ρ, le_max_of_le_right hρ0, max_lt (h1 a) hρ1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact le_max_left _ _
    · exact (hle i hiS).trans (le_max_right _ _)

lemma tv_collapse_err_lim0 {s M r : ℕ} (hs : 1 ≤ s)
    (C : Fin s → ℕ → Fin M → ZMod 2) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (Ω : ReplicateSpace s r)
    (hΩ_lt : ∀ j : Fin r, ∀ i : Fin (2 ^ M), netPoint C (Ω j) i ⟨0, hs⟩ < 1) :
    Filter.limsup (fun N : ℕ =>
      min (1 : ℝ≥0∞) (ENNReal.ofReal (∑ k : Fin r,
        |((wMat hs C Ω)⁻¹ *ᵥ rqmcEstimatorVec C (fun x =>
          Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N) Ω) k|)))
      Filter.atTop = 0 := by
  let b₀ : Fin s := ⟨0, hs⟩
  let spikeVec : ℕ → Fin r → ℝ :=
    fun N => rqmcEstimatorVec C (fun x => Δ * ((N + 1 : ℕ) : ℝ) * (x b₀) ^ N) Ω
  let sumAbs : ℕ → ℝ := fun N => ∑ k : Fin r, |((wMat hs C Ω)⁻¹ *ᵥ spikeVec N) k|
  refine limsup_eq_zero_of_eventually_le fun ε hε => ?_
  obtain ⟨ρ, hρ0, hρ1, hnet_le'⟩ := exists_lt_one_bound
    (fun p : Fin r × Fin (2 ^ M) => netPoint C (Ω p.1) p.2 b₀)
    (fun p => hΩ_lt p.1 p.2)
  have hnet_le : ∀ (j : Fin r) (i : Fin (2 ^ M)), netPoint C (Ω j) i b₀ ≤ ρ :=
    fun j i => hnet_le' (j, i)
  let CΩ : ℝ := Δ * ∑ k : Fin r, ∑ j : Fin r, |(wMat hs C Ω)⁻¹ k j|
  have hsumAbs_le : ∀ N : ℕ, sumAbs N ≤ CΩ * (((N + 1 : ℕ) : ℝ) * ρ ^ N) := by
    intro N
    have hsp_le : ∀ j : Fin r, |spikeVec N j| ≤ Δ * ((N + 1 : ℕ) : ℝ) * ρ ^ N := by
      intro j
      have hnn : 0 ≤ spikeVec N j :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (by positivity) (pow_nonneg (dyadicReal_nonneg _) N))
      rw [abs_of_nonneg hnn]
      change ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
        Δ * ((N + 1 : ℕ) : ℝ) * (netPoint C (Ω j) i b₀) ^ N ≤ _
      calc ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
            Δ * ((N + 1 : ℕ) : ℝ) * (netPoint C (Ω j) i b₀) ^ N
          ≤ ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (2 ^ M), (Δ * ((N + 1 : ℕ) : ℝ) * ρ ^ N) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (dyadicReal_nonneg _) (hnet_le j i) N) (by positivity)
        _ = Δ * ((N + 1 : ℕ) : ℝ) * ρ ^ N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    calc sumAbs N
        = ∑ k : Fin r, |∑ j : Fin r, (wMat hs C Ω)⁻¹ k j * spikeVec N j| := rfl
      _ ≤ ∑ k : Fin r, ∑ j : Fin r, |(wMat hs C Ω)⁻¹ k j * spikeVec N j| :=
          Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin r, ∑ j : Fin r, |(wMat hs C Ω)⁻¹ k j| * (Δ * ((N + 1 : ℕ) : ℝ) * ρ ^ N) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsp_le j) (abs_nonneg _)
      _ = CΩ * (((N + 1 : ℕ) : ℝ) * ρ ^ N) := by
          simp_rw [← Finset.sum_mul]; dsimp only [CΩ]; ring
  have htend := (tendsto_succ_mul_pow_zero hρ0 hρ1).const_mul CΩ
  rw [mul_zero] at htend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (isOpen_Iio.mem_nhds hε))
  refine ⟨N₀, fun N hN => ?_⟩
  exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ((hsumAbs_le N).trans (hN₀ N hN).le))

/-- For any fixed schedule `(M, r, C)` and measurable `[0, 1]`-valued test `φ`, the spike
perturbation
    `Δ (N + 1) x_0^N` collapses in total variation as `N → ∞` against `unifBox r ⊗
    replicateMeasure s r`. -/
lemma tv_collapse_fixed_schedule {s M r : ℕ} (hs : 1 ≤ s)
    (C : Fin s → ℕ → Fin M → ZMod 2) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {baseVec : ReplicateSpace s r → (Fin r → ℝ)} (hbase_m : Measurable baseVec)
    {φ : (Fin r → ℝ) → ℝ≥0∞} (hφ : IsUnitMeasurable φ) :
    Filter.limsup (fun N : ℕ =>
      probExpect (prodProb (unifBox r) (replicateMeasure s r))
        (fun p => φ (baseVec p.2 + wMat hs C p.2 *ᵥ p.1 +
          rqmcEstimatorVec C (fun x => Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N) p.2))) Filter.atTop
      ≤ probExpect (prodProb (unifBox r) (replicateMeasure s r))
          (fun p => φ (baseVec p.2 + wMat hs C p.2 *ᵥ p.1)) := by
  let b₀ : Fin s := ⟨0, hs⟩
  let spikeVec : ℕ → ReplicateSpace s r → (Fin r → ℝ) :=
    fun N Ω => rqmcEstimatorVec C (fun x => Δ * ((N + 1 : ℕ) : ℝ) * (x b₀) ^ N) Ω
  have hspike_m : ∀ N : ℕ, Measurable (spikeVec N) := fun N =>
    measurable_rqmcEstimatorVec C
      (measurable_const_mul_real _ (measurable_pow_real (measurable_pi_apply b₀) N))
  have hWmul_m : Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r => wMat hs C p.2 *ᵥ p.1) :=
    by
    refine measurable_pi_iff.mpr fun j => ?_
    change Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
      ∑ k : Fin r, wRow hs C (p.2 j) k.val * p.1 k)
    exact measurable_finset_sum_real Finset.univ _ fun k _ =>
      measurable_mul_real
        ((measurable_W_row hs C k.val).comp ((measurable_pi_apply j).comp measurable_snd))
        ((measurable_pi_apply k).comp measurable_fst)
  have hbaseW_m :
    Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r => baseVec p.2 + wMat hs C p.2 *ᵥ p.1) :=
    measurable_pi_iff.mpr fun j =>
      measurable_add_real ((measurable_pi_apply j).comp (hbase_m.comp measurable_snd))
        ((measurable_pi_apply j).comp hWmul_m)
  have hfull_m : ∀ N : ℕ, Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
      baseVec p.2 + wMat hs C p.2 *ᵥ p.1 + spikeVec N p.2) := fun N =>
    measurable_pi_iff.mpr fun j =>
      measurable_add_real ((measurable_pi_apply j).comp hbaseW_m)
        ((measurable_pi_apply j).comp ((hspike_m N).comp measurable_snd))
  have hF0 : IsUnitMeasurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
      φ (baseVec p.2 + wMat hs C p.2 *ᵥ p.1)) := hφ.comp hbaseW_m
  have hFN : ∀ N : ℕ, IsUnitMeasurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
      φ (baseVec p.2 + wMat hs C p.2 *ᵥ p.1 + spikeVec N p.2)) := fun N => hφ.comp (hfull_m N)
  let g0 : ReplicateSpace s r → ℝ≥0∞ :=
    fun Ω => probExpect (unifBox r) (fun θ => φ (baseVec Ω + wMat hs C Ω *ᵥ θ))
  let gN : ℕ → ReplicateSpace s r → ℝ≥0∞ :=
    fun N Ω => probExpect (unifBox r) (fun θ => φ (baseVec Ω + wMat hs C Ω *ᵥ θ + spikeVec N Ω))
  have hrw_0 :
      probExpect (prodProb (unifBox r) (replicateMeasure s r))
        (fun p => φ (baseVec p.2 + wMat hs C p.2 *ᵥ p.1)) =
      probExpect (replicateMeasure s r) g0 :=
    (probExpect_prodProb_symm (unifBox r) (replicateMeasure s r) hF0).trans
      (probExpect_congr_fun (replicateMeasure s r) fun Ω =>
        probExpect_congr_fun (unifBox r) fun _ => rfl)
  have hrw_N : ∀ N : ℕ,
      probExpect (prodProb (unifBox r) (replicateMeasure s r))
        (fun p => φ (baseVec p.2 + wMat hs C p.2 *ᵥ p.1 +
          rqmcEstimatorVec C (fun x => Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N) p.2)) =
      probExpect (replicateMeasure s r) (gN N) := fun N =>
    (probExpect_congr_fun (prodProb (unifBox r) (replicateMeasure s r)) fun _ => rfl).trans <|
      (probExpect_prodProb_symm (unifBox r) (replicateMeasure s r) (hFN N)).trans
        (probExpect_congr_fun (replicateMeasure s r) fun Ω =>
          probExpect_congr_fun (unifBox r) fun _ => rfl)
  rw [hrw_0, limsup_congr_fun hrw_N]
  have hg0_m : IsUnitMeasurable g0 :=
    (isUnitMeasurable_probExpect_right (unifBox r) (hF0.comp measurable_swap)).congr_eq
      fun _ => probExpect_congr_fun (unifBox r) fun _ => rfl
  have hgN_m : ∀ N : ℕ, IsUnitMeasurable (gN N) := fun N =>
    (isUnitMeasurable_probExpect_right (unifBox r) ((hFN N).comp measurable_swap)).congr_eq
      fun _ => probExpect_congr_fun (unifBox r) fun _ => rfl
  -- Good full-measure event: `wMat` invertible and all points in coord `0` strictly `< 1`
  let Good : Set (ReplicateSpace s r) :=
    {Ω | (wMat hs C Ω).det ≠ 0} ∩ {Ω | ∀ j : Fin r, ∀ i : Fin (2 ^ M), netPoint C (Ω j) i b₀ < 1}
  have hW_entry_m : ∀ j k : Fin r, Measurable (fun Ω : ReplicateSpace s r => wMat hs C Ω j k) :=
    fun j k => (measurable_W_row hs C k.val).comp (measurable_pi_apply j)
  have hGood_m : MeasurableSet Good := by
    refine ((measurable_matrix_det (wMat hs C) hW_entry_m)
      (measurableSet_singleton_real 0)).compl.inter ?_
    have heq :
      {Ω : ReplicateSpace s r | ∀ j : Fin r, ∀ i : Fin (2 ^ M), netPoint C (Ω j) i b₀ < 1} =
        ⋂ j : Fin r, ⋂ i : Fin (2 ^ M),
          (fun Ω : ReplicateSpace s r => netPoint C (Ω j) i b₀) ⁻¹' Set.Iio 1 := by
      ext Ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
      (((measurable_pi_apply b₀).comp (measurable_netPoint C i)).comp (measurable_pi_apply j))
        (measurableSet_Iio_real 1)
  have hGood_compl0 : replicateMeasure s r Goodᶜ = 0 := by
    have heq : Goodᶜ = {Ω : ReplicateSpace s r | (wMat hs C Ω).det = 0} ∪
        {Ω : ReplicateSpace s r | ∃ j : Fin r, ∃ i : Fin (2 ^ M), netPoint C (Ω j) i b₀ = 1} := by
      ext Ω
      simp only [Good, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or,
        not_not, not_forall, not_lt, Set.mem_union]
      constructor
      · rintro (h | ⟨j, i, hge⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, i, le_antisymm (dyadicReal_le_one _) hge⟩
      · rintro (h | ⟨j, i, h1⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, i, h1.ge⟩
    rw [heq]
    have hm1 : MeasurableSet {Ω : ReplicateSpace s r | (wMat hs C Ω).det = 0} :=
      (measurable_matrix_det (wMat hs C) hW_entry_m) (measurableSet_singleton_real 0)
    have hm2 :
      MeasurableSet {Ω : ReplicateSpace s r | ∃ j : Fin r, ∃ i : Fin (2 ^ M),
      netPoint C (Ω j) i b₀ = 1} := by
      have hu :
        {Ω : ReplicateSpace s r | ∃ j : Fin r, ∃ i : Fin (2 ^ M), netPoint C (Ω j) i b₀ = 1} =
          ⋃ j : Fin r, ⋃ i : Fin (2 ^ M),
            (fun Ω : ReplicateSpace s r => netPoint C (Ω j) i b₀) ⁻¹' {1} := by ext Ω; simp
      rw [hu]
      exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun i =>
        (((measurable_pi_apply b₀).comp (measurable_netPoint C i)).comp (measurable_pi_apply j))
          (measurableSet_singleton_real 1)
    exact (replicateMeasure s r).union_null hm1 hm2 (W_mat_det_ne_zero_ae hs C)
      (netPoint_lt_one_ae hs C)
  -- Pointwise shift vector `vN Ω = (wMat Ω)⁻¹ *ᵥ spikeVec N Ω` and capped L1 error `errN`
  let vN : ℕ → ReplicateSpace s r → (Fin r → ℝ) := fun N Ω => (wMat hs C Ω)⁻¹ *ᵥ spikeVec N Ω
  let sumAbs : ℕ → ReplicateSpace s r → ℝ := fun N Ω => ∑ k : Fin r, |vN N Ω k|
  let errN : ℕ → ReplicateSpace s r → ℝ≥0∞ := fun N Ω =>
    if Ω ∈ Good then min 1 (ENNReal.ofReal (sumAbs N Ω)) else 1
  have herr_m : ∀ N : ℕ, IsUnitMeasurable (errN N) := by
    intro N
    have hsum_m : Measurable (sumAbs N) :=
      measurable_finset_sum_real Finset.univ _ fun k _ =>
        (measurable_of_continuous_borel continuous_abs).comp
          (measurable_finset_sum_real Finset.univ _ fun j _ =>
            measurable_mul_real
              (measurable_matrix_inv_entry (wMat hs C) hW_entry_m k j)
              ((measurable_pi_apply j).comp (hspike_m N)))
    exact IsUnitMeasurable.ite hGood_m (IsUnitMeasurable.ofReal_min_one hsum_m)
      (IsUnitMeasurable.of_const 1 le_rfl)
  -- Pointwise TV bound: `gN N Ω ≤ g0 Ω + errN N Ω` for EVERY `Ω`
  have hpoint_le : ∀ (N : ℕ) (Ω : ReplicateSpace s r), gN N Ω ≤ g0 Ω + errN N Ω := by
    intro N Ω
    by_cases hΩ : Ω ∈ Good
    · dsimp only [errN]; rw [ite_eq_left hΩ]
      by_cases hbig : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sumAbs N Ω)
      · rw [min_eq_left hbig]
        exact ((hgN_m N).1 Ω).trans le_add_self
      · rw [min_eq_right (le_of_not_ge hbig)]
        have hdet : IsUnit (wMat hs C Ω).det := isUnit_iff_ne_zero.mpr hΩ.1
        have hW_eq : ∀ θ : Fin r → ℝ,
            baseVec Ω + wMat hs C Ω *ᵥ θ + spikeVec N Ω =
              baseVec Ω + wMat hs C Ω *ᵥ (θ + vN N Ω) := by
          intro θ
          rw [Matrix.mulVec_add, show wMat hs C Ω *ᵥ vN N Ω = spikeVec N Ω by
            dsimp only [vN];
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]]
          abel
        have hψ_m : IsUnitMeasurable (fun θ : Fin r → ℝ => φ (baseVec Ω + wMat hs C Ω *ᵥ θ)) :=
          (hF0.comp (measurable_prodMk_right (y := Ω))).congr_eq fun _ => rfl
        have hshift := probExpect_unifBox_shift r (vN N Ω) hψ_m
        have hsum_e : ∑ k : Fin r, ENNReal.ofReal |vN N Ω k| = ENNReal.ofReal (sumAbs N Ω) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _).symm
        rw [hsum_e] at hshift
        exact (probExpect_congr_fun (unifBox r) fun θ => congrArg φ (hW_eq θ)).trans_le hshift
    · dsimp only [errN]; rw [ite_eq_right hΩ]
      exact ((hgN_m N).1 Ω).trans le_add_self
  -- Pointwise vanishing of `errN N Ω` on `Good`
  have herr_lim0 : ∀ Ω ∈ Good, Filter.limsup (fun N => errN N Ω) Filter.atTop = 0 := by
    intro Ω hΩ
    have hfun : (fun N : ℕ => errN N Ω) = fun N =>
        min (1 : ℝ≥0∞) (ENNReal.ofReal (∑ k : Fin r,
          |((wMat hs C Ω)⁻¹ *ᵥ rqmcEstimatorVec C (fun x =>
            Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N) Ω) k|)) := by
      ext N; dsimp only [errN, sumAbs, vN, spikeVec]; rw [ite_eq_left hΩ]
    rw [hfun]
    exact tv_collapse_err_lim0 hs C hΔ Ω hΩ.2
  -- Combine expectation bound with Reverse Fatou
  have hstep_E : ∀ N : ℕ,
      probExpect (replicateMeasure s r) (gN N) ≤
        probExpect (replicateMeasure s r) g0 + probExpect (replicateMeasure s r) (errN N) :=
    fun N => probExpect_le_add_of_le_add (replicateMeasure s r) (hgN_m N) hg0_m (herr_m N)
      (hpoint_le N)
  have hlimsup_m :
    IsUnitMeasurable (fun Ω : ReplicateSpace s r =>
    Filter.limsup (fun N => errN N Ω) Filter.atTop) := by
    have heq : (fun Ω : ReplicateSpace s r => Filter.limsup (fun N => errN N Ω) Filter.atTop) =
        fun Ω => ⨅ M : ℕ, ⨆ k : ℕ, errN (M + k) Ω := by
      ext Ω; rw [Filter.limsup_eq_iInf_iSup_of_nat]
      refine iInf_congr fun M => le_antisymm ?_ ?_
      · exact iSup₂_le fun n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          exact le_iSup (fun k => errN (M + k) Ω) k
      · exact iSup_le fun k => le_iSup₂_of_le (M + k) (Nat.le_add_right M k) le_rfl
    rw [heq]
    exact IsUnitMeasurable.iInf fun M => IsUnitMeasurable.iSup fun k => herr_m (M + k)
  calc Filter.limsup (fun N => probExpect (replicateMeasure s r) (gN N)) Filter.atTop
      ≤ Filter.limsup (fun N => probExpect (replicateMeasure s r) g0 +
          probExpect (replicateMeasure s r) (errN N)) Filter.atTop :=
            limsup_le_limsup_ennreal hstep_E
    _ ≤ probExpect (replicateMeasure s r) g0 +
          Filter.limsup (fun N => probExpect (replicateMeasure s r) (errN N)) Filter.atTop :=
        limsup_const_add_le_ennreal _ _
    _ ≤ probExpect (replicateMeasure s r) g0 +
          probExpect (replicateMeasure s r) (fun Ω =>
            Filter.limsup (fun N => errN N Ω) Filter.atTop) :=
        add_le_add_right (limsup_probExpect_le (replicateMeasure s r) herr_m) _
    _ = probExpect (replicateMeasure s r) g0 + 0 := by
        congr 1
        rw [probExpect_congr_ae (replicateMeasure s r) hlimsup_m
          (IsUnitMeasurable.of_const 0 (zero_le))
          hGood_m hGood_compl0 herr_lim0, probExpect_const _ 0 (zero_le)]
    _ = probExpect (replicateMeasure s r) g0 := add_zero _

/-! #### Infinite-Diameter Event `B_∞` for Fixed Schedule and Tail -/

/-- Infinite-diameter target event `B_∞ = ⋂_k ⋃_{n ≥ k} {p | (e-1)^s + (n+1) ∈ I p.1 p.2}`. -/
def infDiamEvent (s r : ℕ) {U : Type*} (I : (Fin r → ℝ) → U → Set ℝ) : Set ((Fin r → ℝ) × U) :=
  ⋂ k : ℕ, ⋃ m : ℕ, {p : (Fin r → ℝ) × U | (expReal 1 - 1) ^ s + ((k + m + 1 : ℕ) : ℝ) ∈ I p.1 p.2}

lemma measurableSet_infDiamEvent (s r : ℕ) {U : Type*} [MeasurableSpace U]
    {I : (Fin r → ℝ) → U → Set ℝ}
    (hI_meas : ∀ μ₀ : ℝ, MeasurableSet {p : (Fin r → ℝ) × U | μ₀ ∈ I p.1 p.2}) :
    MeasurableSet (infDiamEvent s r I) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => hI_meas _

lemma measurable_W_mulVec {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2) :
    Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r => wMat hs C p.2 *ᵥ p.1) := by
  refine measurable_pi_iff.mpr fun j => ?_
  change Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
    ∑ l : Fin r, wRow hs C (p.2 j) l.val * p.1 l)
  exact measurable_finset_sum_real Finset.univ _ fun l _ =>
    measurable_mul_real
      ((measurable_W_row hs C l.val).comp ((measurable_pi_apply j).comp measurable_snd))
      ((measurable_pi_apply l).comp measurable_fst)

lemma measurable_base_add_W_mulVec {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2)
    {baseVec : ReplicateSpace s r → (Fin r → ℝ)} (hbase_m : Measurable baseVec) :
    Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r => baseVec p.2 + wMat hs C p.2 *ᵥ p.1) :=
  measurable_pi_iff.mpr fun j =>
    measurable_add_real ((measurable_pi_apply j).comp (hbase_m.comp measurable_snd))
      ((measurable_pi_apply j).comp (measurable_W_mulVec hs C))

lemma measurable_base_add_W_mulVec_add {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2)
    {baseVec spikeVec : ReplicateSpace s r → (Fin r → ℝ)}
    (hbase_m : Measurable baseVec) (hsp_m : Measurable spikeVec) :
    Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
      baseVec p.2 + wMat hs C p.2 *ᵥ p.1 + spikeVec p.2) :=
  measurable_pi_iff.mpr fun j =>
    measurable_add_real ((measurable_pi_apply j).comp (measurable_base_add_W_mulVec hs C hbase_m))
      ((measurable_pi_apply j).comp (hsp_m.comp measurable_snd))

lemma measurable_base_add_W_mulVec_prod {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2)
    {U : Type*} [MeasurableSpace U]
    {baseVec : ReplicateSpace s r → (Fin r → ℝ)} (hbase_m : Measurable baseVec) :
    Measurable (fun z : (Fin r → ℝ) × (ReplicateSpace s r × U) =>
      (baseVec z.2.1 + wMat hs C z.2.1 *ᵥ z.1, z.2.2)) :=
  ((measurable_base_add_W_mulVec hs C hbase_m).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)

lemma measurable_base_add_W_mulVec_fixed {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2)
    {U : Type*} [MeasurableSpace U]
    {baseVec : ReplicateSpace s r → (Fin r → ℝ)} (hbase_m : Measurable baseVec)
    (θ_head : Fin r → ℝ) :
    Measurable (fun q : ReplicateSpace s r × U =>
      (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2)) :=
  (measurable_base_add_W_mulVec_prod hs C hbase_m).comp measurable_prodMk_left

lemma infDiamEvent_unbounded {s r : ℕ} {U : Type*} {I : (Fin r → ℝ) → U → Set ℝ}
    {p : (Fin r → ℝ) × U} (hp : p ∈ infDiamEvent s r I) :
    ∀ W : ℝ, ∃ a ∈ I p.1 p.2, ∃ b ∈ I p.1 p.2, W < b - a := by
  intro W
  obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hp 0)
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (W + ((m₀ + 1 : ℕ) : ℝ))
  obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hp k₁)
  refine ⟨(expReal 1 - 1) ^ s + ((0 + m₀ + 1 : ℕ) : ℝ), hm₀,
          (expReal 1 - 1) ^ s + ((k₁ + m₁ + 1 : ℕ) : ℝ), hm₁, ?_⟩
  have hge : (k₁ : ℝ) ≤ ((k₁ + m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k₁ ≤ k₁ + m₁ + 1)
  have h0 : ((0 + m₀ + 1 : ℕ) : ℝ) = ((m₀ + 1 : ℕ) : ℝ) := by simp
  linarith

lemma fixed_schedule_Bk_ge {s M r : ℕ} (hs : 1 ≤ s) (α : ℝ)
    (C : Fin s → ℕ → Fin M → ZMod 2)
    {U : Type*} [MeasurableSpace U] (μU : ProbMeas U)
    {I : (Fin r → ℝ) → U → Set ℝ}
    (hI_meas : ∀ μ₀ : ℝ, MeasurableSet {p : (Fin r → ℝ) × U | μ₀ ∈ I p.1 p.2})
    (hvalid : ∀ f : (Fin s → ℝ) → ℝ, PanSmoothClass s f →
      ENNReal.ofReal (1 - α) ≤
        (prodProb (replicateMeasure s r) μU)
          {q | unitCubeIntegral s f ∈ I (rqmcEstimatorVec C f q.1) q.2})
    {θ_tail : ℕ → ℝ} (hθ_tail : ∀ k, |θ_tail k| ≤ 1 / 2) (hzero : ∀ k < r, θ_tail k = 0)
    (k : ℕ) :
    ENNReal.ofReal (1 - α) ≤
      probExpect (unifBox r) (fun θ_head : Fin r → ℝ =>
        (prodProb (replicateMeasure s r) μU)
          {q | (rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail) q.1 + wMat hs C q.1 *ᵥ θ_head,
            q.2) ∈
            ⋃ m : ℕ,
              {p : (Fin r → ℝ) × U | (expReal 1 - 1) ^ s + ((k + m + 1 : ℕ) : ℝ) ∈ I p.1 p.2}}) :=
              by
  let baseVec : ReplicateSpace s r → (Fin r → ℝ) := rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail)
  have hbase_m : Measurable baseVec :=
    measurable_rqmcEstimatorVec C (witnessFn_mem_PanSmoothClass s hs le_rfl 0 hθ_tail).measurable
  let Bk : Set ((Fin r → ℝ) × U) :=
    ⋃ m : ℕ, {p : (Fin r → ℝ) × U | (expReal 1 - 1) ^ s + ((k + m + 1 : ℕ) : ℝ) ∈ I p.1 p.2}
  have hBk_m : MeasurableSet Bk := MeasurableSet.iUnion fun _ => hI_meas _
  let φk : (Fin r → ℝ) → ℝ≥0∞ := fun y => μU {u | (y, u) ∈ Bk}
  have hφk_m : IsUnitMeasurable φk := isUnitMeasurable_slice μU hBk_m
  let Δ : ℝ := ((k + 1 : ℕ) : ℝ)
  have hΔ : 0 ≤ Δ := by positivity
  have hc_le1 : ENNReal.ofReal (1 - α) ≤ 1 := by
    have hv0 :=
      hvalid (witnessFn s hs 0 0 θ_tail) (witnessFn_mem_PanSmoothClass s hs le_rfl 0 hθ_tail)
    have hpair0 : Measurable (fun q : ReplicateSpace s r × U =>
        (rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail) q.1, q.2)) :=
      (hbase_m.comp measurable_fst).prodMk measurable_snd
    exact hv0.trans ((prodProb (replicateMeasure s r) μU).le_one (hpair0 (hI_meas _)))
  let Sbox : Set (Fin r → ℝ) := {θ | ∀ i : Fin r, |θ i| ≤ 1 / 2}
  have hSbox_m : MeasurableSet Sbox := by
    have heq : Sbox = ⋂ i : Fin r, (fun θ : Fin r → ℝ => θ i) ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      ext θ; simp only [Sbox, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc,
        abs_le]
      exact forall_congr' fun i =>
        ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩⟩
    rw [heq]; exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) (measurableSet_Icc_real _ _)
  have hbox1 : unifBox r Sbox = 1 := by
    have := (unifBox r).add_compl hSbox_m
    rw [unifBox_support_compl r, add_zero] at this
    exact this
  have hN_ge : ∀ N : ℕ,
      ENNReal.ofReal (1 - α) ≤
        probExpect (prodProb (unifBox r) (replicateMeasure s r))
          (fun p => φk (baseVec p.2 + wMat hs C p.2 *ᵥ p.1 +
            rqmcEstimatorVec C (fun x => Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N) p.2)) := by
    intro N
    let spikeVecN : ReplicateSpace s r → (Fin r → ℝ) :=
      rqmcEstimatorVec C (fun x => Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N)
    have hsp_m : Measurable spikeVecN :=
      measurable_rqmcEstimatorVec C
        (measurable_const_mul_real _ (measurable_pow_real (measurable_pi_apply (⟨0, hs⟩ :
          Fin s)) N))
    have hmap_m : Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
        baseVec p.2 + wMat hs C p.2 *ᵥ p.1 + spikeVecN p.2) :=
      measurable_base_add_W_mulVec_add hs C hbase_m hsp_m
    rw [probExpect_congr_fun (prodProb (unifBox r) (replicateMeasure s r)) fun _ => rfl,
      probExpect_prodProb (unifBox r) (replicateMeasure s r) (hφk_m.comp hmap_m)]
    have hge_on_box : ∀ θ_head ∈ Sbox,
        ENNReal.ofReal (1 - α) ≤
          probExpect (replicateMeasure s r) (fun Ω =>
            φk (baseVec Ω + wMat hs C Ω *ᵥ θ_head + spikeVecN Ω)) := by
      intro θ_head hθ_box
      let θ_full : ℕ → ℝ := fun j => if h : j < r then θ_head ⟨j, h⟩ else θ_tail j
      have hθ_full : ∀ j, |θ_full j| ≤ 1 / 2 := fun j => by
        dsimp only [θ_full]; split_ifs with h
        · exact hθ_box ⟨j, h⟩
        · exact hθ_tail j
      let f := witnessFn s hs Δ N θ_full
      have hf_pan : PanSmoothClass s f := witnessFn_mem_PanSmoothClass s hs hΔ N hθ_full
      have hf_int : unitCubeIntegral s f = (expReal 1 - 1) ^ s + Δ :=
        unitCubeIntegral_witnessFn s hs hΔ N hθ_full
      have hv := hvalid f hf_pan
      rw [hf_int] at hv
      have hsub :
        {q : ReplicateSpace s r × U | (expReal 1 - 1) ^ s + Δ ∈ I (rqmcEstimatorVec C f q.1) q.2} ⊆
          {q : ReplicateSpace s r × U | (rqmcEstimatorVec C f q.1, q.2) ∈ Bk} := by
        intro q hq
        refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        simpa [Δ] using hq
      have hpair_m :
        Measurable (fun q : ReplicateSpace s r × U => (rqmcEstimatorVec C f q.1, q.2)) :=
        ((measurable_rqmcEstimatorVec C hf_pan.measurable).comp measurable_fst).prodMk
          measurable_snd
      have hv2 :=
        hv.trans
        ((prodProb (replicateMeasure s r) μU).mono (hpair_m (hI_meas _)) (hpair_m hBk_m) hsub)
      rw [prodProb_toFun_eq] at hv2
      have hsplit_f : ∀ Ω : ReplicateSpace s r,
          rqmcEstimatorVec C f Ω = baseVec Ω + wMat hs C Ω *ᵥ θ_head + spikeVecN Ω :=
        fun Ω => rqmcEstimatorVec_witnessFn_split hs C Δ N θ_head hθ_tail hzero Ω
      refine hv2.trans_eq (probExpect_congr_fun (replicateMeasure s r) fun Ω => ?_)
      exact congrArg μU.toFun (by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hsplit_f Ω])
    let rhsFn : (Fin r → ℝ) → ℝ≥0∞ :=
      fun θ_head => probExpect (replicateMeasure s r)
        (fun Ω => φk (baseVec Ω + wMat hs C Ω *ᵥ θ_head + spikeVecN Ω))
    have hrhs_m : IsUnitMeasurable rhsFn :=
      (isUnitMeasurable_probExpect_right (replicateMeasure s r) (hφk_m.comp hmap_m)).congr_eq
        fun _ => probExpect_congr_fun (replicateMeasure s r) fun _ => rfl
    let indFn : (Fin r → ℝ) → ℝ≥0∞ := fun θ_head =>
      @ite ℝ≥0∞ (θ_head ∈ Sbox) (Classical.propDecidable _) (ENNReal.ofReal (1 - α)) 0
    have hind_m : IsUnitMeasurable indFn := IsUnitMeasurable.of_indicator hSbox_m _ hc_le1
    have hle_ind : ∀ θ_head, indFn θ_head ≤ rhsFn θ_head := by
      intro θ_head; dsimp only [indFn]; split_ifs with h
      · exact hge_on_box θ_head h
      · exact zero_le
    have hE_ind : probExpect (unifBox r) indFn = ENNReal.ofReal (1 - α) := by
      rw [probExpect_indicator (unifBox r) hSbox_m _ hc_le1, hbox1, mul_one]
    rw [← hE_ind]
    exact (probExpect_mono (unifBox r) hind_m hrhs_m hle_ind).trans_eq
      (probExpect_congr_fun (unifBox r) fun _ =>
        probExpect_congr_fun (replicateMeasure s r) fun _ => rfl)
  have hlim_ge : ENNReal.ofReal (1 - α) ≤
      Filter.limsup (fun N : ℕ =>
        probExpect (prodProb (unifBox r) (replicateMeasure s r))
          (fun p => φk (baseVec p.2 + wMat hs C p.2 *ᵥ p.1 +
            rqmcEstimatorVec C (fun x =>
              Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N) p.2))) Filter.atTop := by
    rw [← limsup_const_ennreal (ENNReal.ofReal (1 - α))]
    exact limsup_le_limsup_ennreal hN_ge
  have hcol := hlim_ge.trans (tv_collapse_fixed_schedule hs C hΔ hbase_m hφk_m)
  have hmap0_m : Measurable (fun p : (Fin r → ℝ) × ReplicateSpace s r =>
      baseVec p.2 + wMat hs C p.2 *ᵥ p.1) :=
    measurable_base_add_W_mulVec hs C hbase_m
  rw [probExpect_prodProb (unifBox r) (replicateMeasure s r) (hφk_m.comp hmap0_m)] at hcol
  refine hcol.trans_eq (probExpect_congr_fun (unifBox r) fun θ_head => ?_)
  rw [prodProb_toFun_eq]
  exact probExpect_congr_fun (replicateMeasure s r) fun Ω => congrArg μU.toFun (by ext u; rfl)

/-- For any fixed schedule `(M, r, C)` and tail `θ_tail`, finite-sample validity forces
    `E_{θ_head ∼ unifBox r} P( (base + W θ_head, u) ∈ B_∞ ) ≥ 1 - α`. -/
lemma fixed_schedule_infDiam_ge {s M r : ℕ} (hs : 1 ≤ s) (α : ℝ)
    (C : Fin s → ℕ → Fin M → ZMod 2)
    {U : Type*} [MeasurableSpace U] (μU : ProbMeas U)
    {I : (Fin r → ℝ) → U → Set ℝ}
    (hI_meas : ∀ μ₀ : ℝ, MeasurableSet {p : (Fin r → ℝ) × U | μ₀ ∈ I p.1 p.2})
    (hvalid : ∀ f : (Fin s → ℝ) → ℝ, PanSmoothClass s f →
      ENNReal.ofReal (1 - α) ≤
        (prodProb (replicateMeasure s r) μU)
          {q | unitCubeIntegral s f ∈ I (rqmcEstimatorVec C f q.1) q.2})
    {θ_tail : ℕ → ℝ} (hθ_tail : ∀ k, |θ_tail k| ≤ 1 / 2) (hzero : ∀ k < r, θ_tail k = 0) :
    ENNReal.ofReal (1 - α) ≤
      probExpect (unifBox r) (fun θ_head : Fin r → ℝ =>
        (prodProb (replicateMeasure s r) μU)
          {q | (rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail) q.1 + wMat hs C q.1 *ᵥ θ_head,
            q.2) ∈
            infDiamEvent s r I}) := by
  let baseVec : ReplicateSpace s r → (Fin r → ℝ) := rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail)
  have hbase_m : Measurable baseVec :=
    measurable_rqmcEstimatorVec C (witnessFn_mem_PanSmoothClass s hs le_rfl 0 hθ_tail).measurable
  let Bk : ℕ → Set ((Fin r → ℝ) × U) := fun k =>
    ⋃ m : ℕ, {p : (Fin r → ℝ) × U | (expReal 1 - 1) ^ s + ((k + m + 1 : ℕ) : ℝ) ∈ I p.1 p.2}
  have hBk_m : ∀ k, MeasurableSet (Bk k) := fun _ => MeasurableSet.iUnion fun _ => hI_meas _
  have hBk_anti : Antitone Bk := by
    intro k₁ k₂ hle p hp
    simp only [Bk, Set.mem_iUnion, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨m, hm⟩ := hp
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨d + m, by simpa [Nat.add_assoc] using hm⟩
  have hP_m : ∀ k : ℕ, IsUnitMeasurable (fun θ_head : Fin r → ℝ =>
      (prodProb (replicateMeasure s r) μU)
        {q | (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2) ∈ Bk k}) := fun k =>
    (isUnitMeasurable_slice (prodProb (replicateMeasure s r) μU)
      ((measurable_base_add_W_mulVec_prod hs C hbase_m) (hBk_m k))).congr_eq
      fun _ => congrArg (prodProb (replicateMeasure s r) μU).toFun (by ext q; rfl)
  have hBk_ge : ∀ k : ℕ,
      ENNReal.ofReal (1 - α) ≤
        probExpect (unifBox r) (fun θ_head : Fin r → ℝ =>
          (prodProb (replicateMeasure s r) μU)
            {q | (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2) ∈ Bk k}) := fun k =>
    (fixed_schedule_Bk_ge hs α C μU hI_meas hvalid hθ_tail hzero k).trans_eq
      (probExpect_congr_fun (unifBox r) fun _ =>
        congrArg (prodProb (replicateMeasure s r) μU).toFun (by ext q; rfl))
  have hlim_k : ENNReal.ofReal (1 - α) ≤
      Filter.limsup (fun k : ℕ => probExpect (unifBox r) (fun θ_head =>
        (prodProb (replicateMeasure s r) μU)
          {q | (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2) ∈ Bk k})) Filter.atTop := by
    rw [← limsup_const_ennreal (ENNReal.ofReal (1 - α))]
    exact limsup_le_limsup_ennreal hBk_ge
  refine (hlim_k.trans (limsup_probExpect_le (unifBox r) hP_m)).trans_eq
    (probExpect_congr_fun (unifBox r) fun θ_head => ?_)
  have hmap_θ :
    Measurable (fun q : ReplicateSpace s r × U => (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2)) :=
    measurable_base_add_W_mulVec_fixed hs C hbase_m θ_head
  have hanti_P : Antitone (fun k : ℕ =>
      (prodProb (replicateMeasure s r) μU) {q | (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head,
        q.2) ∈ Bk k}) :=
    fun k₁ k₂ hle =>
      (prodProb (replicateMeasure s r) μU).mono (hmap_θ (hBk_m k₂)) (hmap_θ (hBk_m k₁))
      fun q hq => hBk_anti hle hq
  rw [limsup_eq_iInf_of_antitone_ennreal hanti_P]
  have hinter :
    {q : ReplicateSpace s r × U | (rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail) q.1 +
    wMat hs C q.1 *ᵥ θ_head, q.2) ∈ infDiamEvent s r I} =
      ⋂ k : ℕ,
        {q : ReplicateSpace s r × U | (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2) ∈ Bk k} := by
    ext q; simp [infDiamEvent, Bk, baseVec]
  rw [hinter, (prodProb (replicateMeasure s r) μU).iInter_eq_iInf_of_antitone
    (fun k => {q | (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2) ∈ Bk k})
    (fun k => hmap_θ (hBk_m k)) (fun k₁ k₂ hle q hq => hBk_anti hle hq)]

/-! #### Infinite Parameter Space `InfThetaSpace`, Splitting, and Single-Witness Extraction -/

/-- Infinite Cantor space `(ℕ × ℕ) → ZMod 2` encoding all perturbation parameters `θ_k ∈ [-1/2,
1/2]`. -/
abbrev InfThetaSpace : Type := (ℕ × ℕ) → ZMod 2

/-- Fair coin-flip product measure on `InfThetaSpace`. -/
noncomputable def infThetaMeas : ProbMeas InfThetaSpace :=
  cantorProb fun _ : ℕ × ℕ => ProbMeas.uniformFintype (ZMod 2)

/-- `k`-th perturbation coordinate `θ_k(B) = dyadicReal (B (k, ·)) - 1/2 ∈ [-1/2, 1/2]`. -/
noncomputable def thetaSeq (B : InfThetaSpace) (k : ℕ) : ℝ :=
  dyadicReal (fun ℓ => B (k, ℓ)) - 1 / 2

lemma abs_thetaSeq_le (B : InfThetaSpace) (k : ℕ) : |thetaSeq B k| ≤ 1 / 2 := by
  rw [abs_le]
  have h0 := dyadicReal_nonneg (fun ℓ => B (k, ℓ))
  have h1 := dyadicReal_le_one (fun ℓ => B (k, ℓ))
  dsimp only [thetaSeq]; constructor <;> linarith

lemma measurable_thetaSeq (k : ℕ) : Measurable (fun B : InfThetaSpace => thetaSeq B k) :=
  (measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
    (measurable_dyadicReal.comp (measurable_pi_iff.mpr fun ℓ => measurable_pi_apply (k, ℓ)))

/-- Pointwise equality of probability measures for the `headMap` pushforward onto `unifBox r`. -/
lemma headMap_pushforward_apply (r : ℕ) {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    (cantorProb (fun _ : {q : ℕ × ℕ // q.1 < r} => ProbMeas.uniformFintype (ZMod 2))).map
      (fun (B : {q : ℕ × ℕ // q.1 < r} → ZMod 2) (i : Fin r) =>
        dyadicReal (fun ℓ => B ⟨(i.val, ℓ), i.isLt⟩) - 1 / 2)
      (measurable_pi_iff.mpr fun i =>
        (measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
          (measurable_dyadicReal.comp (measurable_pi_iff.mpr fun ℓ =>
            measurable_pi_apply (⟨(i.val, ℓ), i.isLt⟩ : {q : ℕ × ℕ // q.1 < r})))) E =
      unifBox r E := by
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  dsimp only
  unfold unifBox
  rw [finPiProb_univ_pi (fun _ : Fin r => unifHalf) (fun i => (S i).val) (fun i => (S i).property)]
  -- Induction on `r`
  have hbox : ∀ (m : ℕ) (T : Fin m → Set ℝ), (∀ i, MeasurableSet (T i)) →
      cantorProb (fun _ : {q : ℕ × ℕ // q.1 < m} => ProbMeas.uniformFintype (ZMod 2))
        ((fun (B : {q : ℕ × ℕ // q.1 < m} → ZMod 2) (i : Fin m) =>
          dyadicReal (fun ℓ => B ⟨(i.val, ℓ), i.isLt⟩) - 1 / 2) ⁻¹' Set.univ.pi T) =
      ∏ i : Fin m, unifHalf (T i) := by
    intro m
    induction m with
    | zero =>
      intro T _
      have heq : ((fun (B : {q : ℕ × ℕ // q.1 < 0} → ZMod 2) (i : Fin 0) =>
          dyadicReal (fun ℓ => B ⟨(i.val, ℓ), i.isLt⟩) - 1 / 2) ⁻¹' Set.univ.pi T) = Set.univ := by
        ext B; simp
      rw [heq, (cantorProb _).univ, Finset.univ_eq_empty, Finset.prod_empty]
    | succ m ih =>
      intro T hT
      let P_idx := {q : ℕ × ℕ // q.1 < m + 1}
      let p0 : P_idx → Prop := fun q => q.val.1 = 0
      let e_sp := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P_idx => ZMod 2) p0
      let hmap_m : Measurable (fun (B : P_idx → ZMod 2) (i : Fin (m + 1)) =>
          dyadicReal (fun ℓ => B ⟨(i.val, ℓ), i.isLt⟩) - 1 / 2) :=
        measurable_pi_iff.mpr fun i =>
          (measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
            (measurable_dyadicReal.comp (measurable_pi_iff.mpr fun ℓ =>
              measurable_pi_apply (⟨(i.val, ℓ), i.isLt⟩ : P_idx)))
      rw [cantorProb_split_pred (fun _ : P_idx => ProbMeas.uniformFintype (ZMod 2)) p0
        (hmap_m (MeasurableSet.univ_pi hT)), probMeas_map_apply]
      let e0 : ℕ ≃ {q : P_idx // p0 q} :=
        { toFun := fun ℓ => ⟨⟨(0, ℓ), Nat.zero_lt_succ m⟩, rfl⟩
          invFun := fun q => q.val.val.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨⟨k, ℓ⟩, hlt⟩, hk0⟩ => by
            dsimp only [p0] at hk0; subst hk0; rfl }
      let e1 : {q : ℕ × ℕ // q.1 < m} ≃ {q : P_idx // ¬ p0 q} :=
        { toFun :=
          fun q => ⟨⟨(q.val.1 + 1, q.val.2), Nat.succ_lt_succ q.property⟩, Nat.succ_ne_zero _⟩
          invFun := fun q => ⟨(q.val.val.1 - 1, q.val.val.2), by
            have h1 := q.val.property; have h2 : q.val.val.1 ≠ 0 := q.property; omega⟩
          left_inv := fun ⟨⟨k, ℓ⟩, hlt⟩ => by simp
          right_inv := fun ⟨⟨⟨k, ℓ⟩, hlt⟩, hk⟩ => by
            cases k with
            | zero => exact (hk rfl).elim
            | succ k => rfl }
      let A0 : Set ({q : P_idx // p0 q} → ZMod 2) :=
        (fun x0 => dyadicReal (fun ℓ => x0 (e0 ℓ)) - 1 / 2) ⁻¹' T 0
      let A1 : Set ({q : P_idx // ¬ p0 q} → ZMod 2) :=
        (fun x1 (i : Fin m) => dyadicReal (fun ℓ => x1 (e1 ⟨(i.val, ℓ), i.isLt⟩)) - 1 / 2) ⁻¹'
          Set.univ.pi (fun i => T i.succ)
      have hA0_m : MeasurableSet A0 :=
        ((measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
          (measurable_dyadicReal.comp (measurable_pi_iff.mpr fun ℓ =>
            measurable_pi_apply (e0 ℓ)))) (hT 0)
      have hA1_m : MeasurableSet A1 :=
        (measurable_pi_iff.mpr fun i =>
          (measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
            (measurable_dyadicReal.comp (measurable_pi_iff.mpr fun ℓ =>
              measurable_pi_apply (e1 ⟨(i.val, ℓ), i.isLt⟩))))
          (MeasurableSet.univ_pi fun i => hT i.succ)
      have hpre : e_sp.symm ⁻¹' ((fun (B : P_idx → ZMod 2) (i : Fin (m + 1)) =>
          dyadicReal (fun ℓ => B ⟨(i.val, ℓ), i.isLt⟩) - 1 / 2) ⁻¹' Set.univ.pi T) = A0 ×ˢ A1 := by
        ext ⟨x0, x1⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, A0, A1]
        constructor
        · intro h
          refine ⟨?_, fun i => ?_⟩
          · have h0 := h 0
            simpa [e_sp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
              Equiv.piEquivPiSubtypeProd,
              e0, p0] using h0
          · have hi := h i.succ
            simpa [e_sp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
              Equiv.piEquivPiSubtypeProd,
              e1, p0] using hi
        · rintro ⟨h0, h1⟩ i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [e_sp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
              Equiv.piEquivPiSubtypeProd,
              e0, p0] using h0
          · simpa [e_sp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
              Equiv.piEquivPiSubtypeProd,
              e1, p0] using h1 j
      rw [hpre, prodProb_prod _ _ hA0_m hA1_m,
        cantorProb_reindexing (fun _ : {q : P_idx // p0 q} =>
          ProbMeas.uniformFintype (ZMod 2)) e0 hA0_m,
        cantorProb_reindexing (fun _ : {q : P_idx // ¬ p0 q} =>
          ProbMeas.uniformFintype (ZMod 2)) e1 hA1_m,
        Fin.prod_univ_succ]
      congr 1
      have hsimp : ((fun f q => f (e1.symm q)) ⁻¹' A1) =
          (fun (B : {q : ℕ × ℕ // q.1 < m} → ZMod 2) (i : Fin m) =>
            dyadicReal (fun ℓ => B ⟨(i.val, ℓ), i.isLt⟩) -
              1 / 2) ⁻¹' Set.univ.pi (fun i => T i.succ) :=
              by
        ext B; simp [A1]
      rw [probMeas_map_apply, hsimp]
      exact ih (fun i => T i.succ) (fun i => hT i.succ)
  exact hbox r (fun i => (S i).val) (fun i => (S i).property)

/-- Witness extraction: if `c ≤ probExpect μ g`, then there exists a deterministic point `x` with
`c ≤ g x`. -/
lemma exists_le_of_le_probExpect {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {g : α → ℝ≥0∞} (hg : IsUnitMeasurable g) {c : ℝ≥0∞} (hc : c ≤ probExpect μ g) :
    ∃ x : α, c ≤ g x := by
  by_cases hc0 : c = 0
  · subst hc0
    have hne : (Set.univ : Set α).Nonempty := by
      by_contra hemp
      have h1 : (Set.univ : Set α) = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
      have := μ.univ; rw [h1, μ.empty] at this; exact zero_ne_one this
    obtain ⟨x, _⟩ := hne
    exact ⟨x, zero_le⟩
  · have hc_le1 : c ≤ 1 := hc.trans (probExpect_le_one μ hg)
    have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc_le1
    by_contra hall
    push Not at hall
    let A : ℕ → Set α := fun k => {x | c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < g x}ᶜ
    have hAm : ∀ k, MeasurableSet (A k) := fun k => (hg.2.2 _).compl
    have hcov : (⋃ k : ℕ, A k) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_univ,
        iff_true, A]
      have hpos : 0 < c - g x := tsub_pos_of_lt (hall x)
      have hne : c - g x ≠ ⊤ := ne_top_of_le_ne_top hc_ne_top tsub_le_self
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
      have hk' : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < c - g x := by
        have hcast : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1; norm_cast
        rw [hcast, ← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne)).mpr hk
      refine ⟨k, ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.mpr (by simp)) ?_⟩
      calc g x + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
          ≤ g x + (c - g x) := add_le_add_right hk'.le _
        _ = c := add_tsub_cancel_of_le (hall x).le
    have hpos_some : ∃ k₀ : ℕ, μ (A k₀) ≠ 0 := by
      by_contra h0
      push Not at h0
      have h1 := μ.iUnion_null A hAm h0
      rw [hcov, μ.univ] at h1
      exact one_ne_zero h1
    obtain ⟨k₀, hk₀⟩ := hpos_some
    let a : ℝ≥0∞ := c - ((k₀ + 1 : ℕ) : ℝ≥0∞)⁻¹
    have ha_lt_c : a < c :=
      ENNReal.sub_lt_self hc_ne_top hc0 (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    let f1 : α → ℝ≥0∞ := fun x => @ite ℝ≥0∞ (x ∈ A k₀) (Classical.propDecidable _) a 0
    let f2 : α → ℝ≥0∞ := fun x => @ite ℝ≥0∞ (x ∈ (A k₀)ᶜ) (Classical.propDecidable _) c 0
    let uFn : α → ℝ≥0∞ := fun x => f1 x + f2 x
    have hle_u : ∀ x, g x ≤ uFn x := by
      intro x
      dsimp only [uFn, f1, f2]
      by_cases hx : x ∈ A k₀
      · have hxc : x ∉ (A k₀)ᶜ := fun h => h hx
        rw [ite_eq_left hx, ite_eq_right hxc, add_zero]
        exact not_lt.mp hx
      · have hxc : x ∈ (A k₀)ᶜ := hx
        rw [ite_eq_right hx, ite_eq_left hxc, zero_add]
        exact (hall x).le
    have h1_m : IsUnitMeasurable f1 :=
      IsUnitMeasurable.of_indicator (hAm k₀) a (ha_lt_c.le.trans hc_le1)
    have h2_m : IsUnitMeasurable f2 :=
      IsUnitMeasurable.of_indicator (hAm k₀).compl c hc_le1
    have hu_le1 : ∀ x, f1 x + f2 x ≤ 1 := by
      intro x
      dsimp only [f1, f2]
      by_cases hx : x ∈ A k₀
      · have hxc : x ∉ (A k₀)ᶜ := fun h => h hx
        rw [ite_eq_left hx, ite_eq_right hxc, add_zero]; exact ha_lt_c.le.trans hc_le1
      · have hxc : x ∈ (A k₀)ᶜ := hx
        rw [ite_eq_right hx, ite_eq_left hxc, zero_add]; exact hc_le1
    have hEu : probExpect μ g ≤ a * μ (A k₀) + c * μ (A k₀)ᶜ := by
      calc probExpect μ g
          ≤ probExpect μ uFn := probExpect_mono μ hg (h1_m.add_of_le_one h2_m hu_le1) hle_u
        _ = probExpect μ f1 + probExpect μ f2 := probExpect_add_of_le_one μ h1_m h2_m hu_le1
        _ = a * μ (A k₀) + c * μ (A k₀)ᶜ := by
            rw [probExpect_indicator μ (hAm k₀) a (ha_lt_c.le.trans hc_le1),
              probExpect_indicator μ (hAm k₀).compl c hc_le1]
    have hlt_mul : a * μ (A k₀) < c * μ (A k₀) := by
      rw [mul_comm a, mul_comm c]
      exact ENNReal.mul_lt_mul_right hk₀
        (ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hAm k₀))) ha_lt_c
    have hlt_c : a * μ (A k₀) + c * μ (A k₀)ᶜ < c := by
      have hne_rhs : c * μ (A k₀)ᶜ ≠ ⊤ :=
        ENNReal.mul_ne_top hc_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hAm k₀).compl))
      calc a * μ (A k₀) + c * μ (A k₀)ᶜ
          < c * μ (A k₀) + c * μ (A k₀)ᶜ := ENNReal.add_lt_add_right hne_rhs hlt_mul
        _ = c * (μ (A k₀) + μ (A k₀)ᶜ) := (mul_add _ _ _).symm
        _ = c := by rw [μ.add_compl (hAm k₀), mul_one]
    exact not_lt_of_ge (hc.trans hEu) hlt_c

/-- Joint measurability of `(B, Ω) ↦ rqmcEstimatorVec C (witnessFn s hs 0 0 (thetaSeq B)) Ω`. -/
lemma measurable_joint_witness_rqmcEstimatorVec {s M r : ℕ} (hs : 1 ≤ s)
    (C : Fin s → ℕ → Fin M → ZMod 2) :
    Measurable (fun p : InfThetaSpace × ReplicateSpace s r =>
      rqmcEstimatorVec C (witnessFn s hs 0 0 (thetaSeq p.1)) p.2) := by
  let b₀ : Fin s := ⟨0, hs⟩
  refine measurable_pi_iff.mpr fun j => ?_
  change Measurable (fun p : InfThetaSpace × ReplicateSpace s r =>
    ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
      witnessFn s hs 0 0 (thetaSeq p.1) (netPoint C (p.2 j) i))
  refine measurable_const_mul_real _ (measurable_finset_sum_real Finset.univ _ fun i _ => ?_)
  have hpoint_m : Measurable (fun p : InfThetaSpace × ReplicateSpace s r => netPoint C (p.2 j) i) :=
    (measurable_netPoint C i).comp ((measurable_pi_apply j).comp measurable_snd)
  have hcoord0_m :
    Measurable (fun p : InfThetaSpace × ReplicateSpace s r => netPoint C (p.2 j) i b₀) :=
    (measurable_pi_apply b₀).comp hpoint_m
  have hexp_m : Measurable (fun p : InfThetaSpace × ReplicateSpace s r =>
      ∏ b : Fin s, expReal (netPoint C (p.2 j) i b)) :=
    (measurable_pi_of_continuous
      (continuousOn_univ.mp (analyticOnNhd_expProd s).continuousOn)).comp hpoint_m
  have hpert_m : Measurable (fun p : InfThetaSpace × ReplicateSpace s r =>
      perturbFn (thetaSeq p.1) (netPoint C (p.2 j) i b₀)) := by
    let partSum : ℕ → InfThetaSpace × ReplicateSpace s r → ℝ := fun K p =>
      ∑ k ∈ Finset.range K,
        (thetaSeq p.1 k / ((k + 1).factorial : ℝ)) *
          ((netPoint C (p.2 j) i b₀) ^ (k + 1) - 1 / ((k + 2 : ℕ) : ℝ))
    refine measurable_of_tendsto_real (f_seq := partSum) ?_ ?_
    · intro K
      exact measurable_finset_sum_real (Finset.range K) _ fun k _ =>
        measurable_mul_real
          (measurable_div_const_real _ ((measurable_thetaSeq k).comp measurable_fst))
          (measurable_sub_real (measurable_pow_real hcoord0_m (k + 1)) measurable_const)
    · intro p
      exact (summable_perturbFn_term (abs_thetaSeq_le p.1)
        (netPoint C (p.2 j) i b₀)).hasSum.tendsto_sum_nat
  have heq_w : (fun p : InfThetaSpace × ReplicateSpace s r =>
        witnessFn s hs 0 0 (thetaSeq p.1) (netPoint C (p.2 j) i)) =
      fun p => ((∏ b : Fin s, expReal (netPoint C (p.2 j) i b)) +
        0 * ((0 + 1 : ℕ) : ℝ) * (netPoint C (p.2 j) i b₀) ^ 0) +
        perturbFn (thetaSeq p.1) (netPoint C (p.2 j) i b₀) := rfl
  rw [heq_w]
  refine measurable_add_real (measurable_add_real hexp_m ?_) hpert_m
  simp [measurable_const]


end SolveAll.QMCConfidenceIntervalsNoEnvelope

end

end Papers.qmc_ci_bounds
