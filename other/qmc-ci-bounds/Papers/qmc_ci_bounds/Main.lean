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

public import Papers.qmc_ci_bounds.Part08

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Main Theorems)

Part 9 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

/-- Single-schedule integration over `InfThetaSpace`: for any fixed `(M, r, C, U, μU, I)`,
    the `infThetaMeas`-average probability of `infDiamEvent` is at least
    `ENNReal.ofReal (1 - α)`. -/
lemma infTheta_infDiam_ge {s M r : ℕ} (hs : 1 ≤ s) (α : ℝ)
    (C : Fin s → ℕ → Fin M → ZMod 2)
    {U : Type*} [MeasurableSpace U] (μU : ProbMeas U)
    {I : (Fin r → ℝ) → U → Set ℝ}
    (hI_meas : ∀ μ₀ : ℝ, MeasurableSet {p : (Fin r → ℝ) × U | μ₀ ∈ I p.1 p.2})
    (hvalid : ∀ f : (Fin s → ℝ) → ℝ, PanSmoothClass s f →
      ENNReal.ofReal (1 - α) ≤
        (prodProb (replicateMeasure s r) μU)
          {q | unitCubeIntegral s f ∈ I (rqmcEstimatorVec C f q.1) q.2}) :
    ENNReal.ofReal (1 - α) ≤
      probExpect infThetaMeas (fun B : InfThetaSpace =>
        (prodProb (replicateMeasure s r) μU)
          {q | (rqmcEstimatorVec C (witnessFn s hs 0 0 (thetaSeq B)) q.1, q.2) ∈
            infDiamEvent s r I}) := by
  let P_fn : InfThetaSpace → ℝ≥0∞ := fun B =>
    (prodProb (replicateMeasure s r) μU)
      {q | (rqmcEstimatorVec C (witnessFn s hs 0 0 (thetaSeq B)) q.1, q.2) ∈ infDiamEvent s r I}
  have hjoint_m : MeasurableSet
      {z : InfThetaSpace × (ReplicateSpace s r × U) |
        (rqmcEstimatorVec C (witnessFn s hs 0 0 (thetaSeq z.1)) z.2.1,
          z.2.2) ∈ infDiamEvent s r I} := by
    have hm1 : Measurable (fun z : InfThetaSpace × (ReplicateSpace s r × U) => (z.1, z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hmap : Measurable (fun z : InfThetaSpace × (ReplicateSpace s r × U) =>
        (rqmcEstimatorVec C (witnessFn s hs 0 0 (thetaSeq z.1)) z.2.1, z.2.2)) :=
      ((measurable_joint_witness_rqmcEstimatorVec hs C).comp hm1).prodMk
        (measurable_snd.comp measurable_snd)
    exact hmap (measurableSet_infDiamEvent s r hI_meas)
  have hP_m : IsUnitMeasurable P_fn :=
    (isUnitMeasurable_slice (prodProb (replicateMeasure s r) μU) hjoint_m).congr_eq
      fun _ => congrArg (prodProb (replicateMeasure s r) μU).toFun (by ext q; rfl)
  let p_r : ℕ × ℕ → Prop := fun q => q.1 < r
  let e_sp := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ × ℕ => ZMod 2) p_r
  let μH : ProbMeas ({q : ℕ × ℕ // p_r q} → ZMod 2) :=
    cantorProb fun _ => ProbMeas.uniformFintype (ZMod 2)
  let μT : ProbMeas ({q : ℕ × ℕ // ¬ p_r q} → ZMod 2) :=
    cantorProb fun _ => ProbMeas.uniformFintype (ZMod 2)
  have hinf_eq : probExpect infThetaMeas P_fn =
      probExpect (prodProb μH μT) (fun p => P_fn (e_sp.symm p)) := by
    have hmeas_eq : ∀ E : Set InfThetaSpace, MeasurableSet E →
        infThetaMeas E = (prodProb μH μT).map e_sp.symm e_sp.symm.measurable E :=
      fun E hE => cantorProb_split_pred (fun _ : ℕ × ℕ => ProbMeas.uniformFintype (ZMod 2)) p_r hE
    have hdy : ∀ n : ℕ, dyadicL n infThetaMeas P_fn =
        dyadicL n ((prodProb μH μT).map e_sp.symm e_sp.symm.measurable) P_fn := by
      intro n; unfold dyadicL; congr 1
      refine Finset.sum_congr rfl fun k _ => hmeas_eq _ (hP_m.2.1 _)
    have h1 : probExpect infThetaMeas P_fn =
        probExpect ((prodProb μH μT).map e_sp.symm e_sp.symm.measurable) P_fn := iSup_congr hdy
    rw [h1, probExpect_map]
  have hgoal_eq : probExpect infThetaMeas P_fn =
      probExpect infThetaMeas (fun B : InfThetaSpace =>
        (prodProb (replicateMeasure s r) μU)
          {q | (rqmcEstimatorVec C (witnessFn s hs 0 0 (thetaSeq B)) q.1,
            q.2) ∈ infDiamEvent s r I}) :=
    probExpect_congr_fun infThetaMeas fun _ =>
      congrArg (prodProb (replicateMeasure s r) μU).toFun (by ext q; rfl)
  rw [← hgoal_eq, hinf_eq, probExpect_prodProb_symm μH μT (hP_m.comp e_sp.symm.measurable)]
  have hinner_ge : ∀ B_t : {q : ℕ × ℕ // ¬ p_r q} → ZMod 2,
      ENNReal.ofReal (1 - α) ≤ probExpect μH (fun B_h => P_fn (e_sp.symm (B_h, B_t))) := by
    intro B_t
    let headMap : ({q : ℕ × ℕ // p_r q} → ZMod 2) → (Fin r → ℝ) :=
      fun B_h i => dyadicReal (fun ℓ => B_h ⟨(i.val, ℓ), i.isLt⟩) - 1 / 2
    have hheadMap_m : Measurable headMap :=
      measurable_pi_iff.mpr fun i =>
        (measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
          (measurable_dyadicReal.comp (measurable_pi_iff.mpr fun ℓ =>
            measurable_pi_apply (⟨(i.val, ℓ), i.isLt⟩ : {q : ℕ × ℕ // p_r q})))
    let θ_tail : ℕ → ℝ := fun k =>
      if h : k < r then 0 else dyadicReal (fun ℓ => B_t ⟨(k, ℓ), h⟩) - 1 / 2
    have hθ_tail : ∀ k, |θ_tail k| ≤ 1 / 2 := fun k => by
      dsimp only [θ_tail]; split_ifs with h
      · norm_num
      · rw [abs_le]
        have h0 := dyadicReal_nonneg (fun ℓ => B_t ⟨(k, ℓ), h⟩)
        have h1 := dyadicReal_le_one (fun ℓ => B_t ⟨(k, ℓ), h⟩)
        constructor <;> linarith
    have hzero : ∀ k < r, θ_tail k = 0 := fun k hk => dite_eq_left hk
    have htheta_eq : ∀ B_h : {q : ℕ × ℕ // p_r q} → ZMod 2,
        thetaSeq (e_sp.symm (B_h, B_t)) =
          fun k => if h : k < r then headMap B_h ⟨k, h⟩ else θ_tail k := by
      intro B_h; ext k
      by_cases hk : k < r
      · simp only [thetaSeq, headMap, dite_eq_left hk, e_sp,
          MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, p_r]
      · simp only [thetaSeq, θ_tail, dite_eq_right hk, e_sp,
          MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, p_r]
    let baseVec : ReplicateSpace s r → (Fin r → ℝ) := rqmcEstimatorVec C (witnessFn s hs 0 0 θ_tail)
    have hbase_m : Measurable baseVec :=
      measurable_rqmcEstimatorVec C (witnessFn_mem_PanSmoothClass s hs le_rfl 0 hθ_tail).measurable
    let ψ : (Fin r → ℝ) → ℝ≥0∞ := fun θ_head =>
      (prodProb (replicateMeasure s r) μU)
        {q | (baseVec q.1 + wMat hs C q.1 *ᵥ θ_head, q.2) ∈ infDiamEvent s r I}
    have hP_eq : ∀ B_h : {q : ℕ × ℕ // p_r q} → ZMod 2,
        P_fn (e_sp.symm (B_h, B_t)) = ψ (headMap B_h) := by
      intro B_h
      refine congrArg (prodProb (replicateMeasure s r) μU).toFun ?_
      ext q
      simp only [Set.mem_ofPred_eq, baseVec]
      rw [htheta_eq B_h, rqmcEstimatorVec_witnessFn_split hs C 0 0 (headMap B_h) hθ_tail hzero q.1]
      have hsp0 : rqmcEstimatorVec C (fun x => (0 : ℝ) * ((0 + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ 0) q.1 =
        0 := by
        ext j; simp [rqmcEstimatorVec, rqmcMean]
      rw [hsp0, add_zero]
    have hψ_m : IsUnitMeasurable ψ :=
      (isUnitMeasurable_slice (prodProb (replicateMeasure s r) μU)
        ((measurable_base_add_W_mulVec_prod hs C hbase_m)
          (measurableSet_infDiamEvent s r hI_meas))).congr_eq
        fun _ => congrArg (prodProb (replicateMeasure s r) μU).toFun (by ext q; rfl)
    have hpush : probExpect μH (fun B_h => ψ (headMap B_h)) = probExpect (unifBox r) ψ := by
      rw [← probExpect_map μH headMap hheadMap_m ψ]
      unfold probExpect
      refine iSup_congr fun n => ?_
      unfold dyadicL; congr 1
      refine Finset.sum_congr rfl fun k _ => headMap_pushforward_apply r (hψ_m.2.1 _)
    rw [probExpect_congr_fun μH hP_eq, hpush]
    exact (fixed_schedule_infDiam_ge hs α C μU hI_meas hvalid hθ_tail hzero).trans_eq
      (probExpect_congr_fun (unifBox r) fun _ =>
        congrArg (prodProb (replicateMeasure s r) μU).toFun (by ext q; rfl))
  have hc_le1 : ENNReal.ofReal (1 - α) ≤ 1 := by
    have h0pan :=
      witnessFn_mem_PanSmoothClass s hs le_rfl 0 (θ := fun _ => 0) (fun _ => by norm_num)
    have hv0 := hvalid (witnessFn s hs 0 0 (fun _ => 0)) h0pan
    have hm0 : Measurable (fun q : ReplicateSpace s r × U =>
        (rqmcEstimatorVec C (witnessFn s hs 0 0 (fun _ => 0)) q.1, q.2)) :=
      ((measurable_rqmcEstimatorVec C h0pan.measurable).comp measurable_fst).prodMk measurable_snd
    exact hv0.trans ((prodProb (replicateMeasure s r) μU).le_one (hm0 (hI_meas _)))
  calc ENNReal.ofReal (1 - α)
      = probExpect μT (fun _ => ENNReal.ofReal (1 - α)) := (probExpect_const μT _ hc_le1).symm
    _ ≤ probExpect μT (fun B_t => probExpect μH (fun B_h => P_fn (e_sp.symm (B_h, B_t)))) :=
        probExpect_mono μT (IsUnitMeasurable.of_const _ hc_le1)
          ((isUnitMeasurable_probExpect_right μH
            ((hP_m.comp e_sp.symm.measurable).comp measurable_swap)).congr_eq
            fun _ => probExpect_congr_fun μH fun _ => rfl)
          hinner_ge

end SolveAll.QMCConfidenceIntervalsNoEnvelope

section MainTheorem

open scoped BigOperators ENNReal NNReal Topology Matrix
open SolveAll.QMCConfidenceIntervalsNoEnvelope
open scoped SolveAll.QMCConfidenceIntervalsNoEnvelope

/-- **Main Unconditional Impossibility Theorem** refuting
`solveall:finite-sample-valid-fast-qmc-confidence-intervals-without-integrand-bounds`
(Zexin Pan, *The Annals of Statistics* 54(3):1622–1647, 2026, Sec. 6).

For any dimension `s ≥ 1`, any confidence parameter `α : ℝ`, any sequence of digital-net
schedules `(M t, r t)` with arbitrary base-2 generating matrices `C t`, and any sequence of
measurable (possibly randomized) confidence-set procedures `I t` acting on the `r t` scalar
RQMC replicate means that achieves finite-sample coverage `≥ 1 - α` over the entire real-analytic
class `PanSmoothClass s`, there exists a **single fixed** entire real-analytic function
`f ∈ PanSmoothClass s` and measurable events `E t` on which `I t` has **infinite diameter**
(`∀ W : ℝ, ∃ a, b ∈ I t, W < b - a`) satisfying
`ENNReal.ofReal (1 - α) ≤ limsup_{t → ∞} P(E t)`. -/
theorem SolveAll.QMCConfidenceIntervalsNoEnvelope
    (s : ℕ) (hs : 1 ≤ s) (α : ℝ)
    (M r : ℕ → ℕ)
    (C : ∀ t : ℕ, Fin s → ℕ → Fin (M t) → ZMod 2)
    (U : ℕ → Type*) [∀ t, MeasurableSpace (U t)] (μU : ∀ t, ProbMeas (U t))
    (I : ∀ t : ℕ, (Fin (r t) → ℝ) → U t → Set ℝ)
    (hI_meas : ∀ t : ℕ, ∀ μ₀ : ℝ,
      MeasurableSet {p : (Fin (r t) → ℝ) × U t | μ₀ ∈ I t p.1 p.2})
    (hvalid : ∀ t : ℕ, ∀ f : (Fin s → ℝ) → ℝ, PanSmoothClass s f →
      ENNReal.ofReal (1 - α) ≤
        (prodProb (replicateMeasure s (r t)) (μU t))
          {q | unitCubeIntegral s f ∈ I t (rqmcEstimatorVec (C t) f q.1) q.2}) :
    ∃ f : (Fin s → ℝ) → ℝ,
      PanSmoothClass s f ∧
      ∃ E : ∀ t : ℕ, Set (ReplicateSpace s (r t) × U t),
        (∀ t : ℕ, MeasurableSet (E t)) ∧
        (∀ t : ℕ, ∀ q ∈ E t, ∀ W : ℝ,
          ∃ a ∈ I t (rqmcEstimatorVec (C t) f q.1) q.2,
          ∃ b ∈ I t (rqmcEstimatorVec (C t) f q.1) q.2, W < b - a) ∧
        ENNReal.ofReal (1 - α) ≤
          Filter.limsup (fun t : ℕ =>
            (prodProb (replicateMeasure s (r t)) (μU t)) (E t)) Filter.atTop := by
  let E_of : ∀ (B : InfThetaSpace) (t : ℕ), Set (ReplicateSpace s (r t) × U t) :=
    fun B t =>
      {q | (rqmcEstimatorVec (C t) (witnessFn s hs 0 0 (thetaSeq B)) q.1, q.2) ∈
        infDiamEvent s (r t) (I t)}
  let P_of : ℕ → InfThetaSpace → ℝ≥0∞ :=
    fun t B => (prodProb (replicateMeasure s (r t)) (μU t)) (E_of B t)
  have hjoint_m : ∀ t : ℕ, MeasurableSet
      {z : InfThetaSpace × (ReplicateSpace s (r t) × U t) |
        (rqmcEstimatorVec (C t) (witnessFn s hs 0 0 (thetaSeq z.1)) z.2.1, z.2.2) ∈
          infDiamEvent s (r t) (I t)} := by
    intro t
    have hm1 : Measurable (fun z : InfThetaSpace × (ReplicateSpace s (r t) × U t) =>
        (z.1, z.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hmap : Measurable (fun z : InfThetaSpace × (ReplicateSpace s (r t) × U t) =>
        (rqmcEstimatorVec (C t) (witnessFn s hs 0 0 (thetaSeq z.1)) z.2.1, z.2.2)) :=
      ((measurable_joint_witness_rqmcEstimatorVec hs (C t)).comp hm1).prodMk
        (measurable_snd.comp measurable_snd)
    exact hmap (measurableSet_infDiamEvent s (r t) (hI_meas t))
  have hP_m : ∀ t : ℕ, IsUnitMeasurable (P_of t) := fun t =>
    (isUnitMeasurable_slice (prodProb (replicateMeasure s (r t)) (μU t)) (hjoint_m t)).congr_eq
      fun _ => congrArg (prodProb (replicateMeasure s (r t)) (μU t)).toFun (by ext q; rfl)
  have hEP_ge : ∀ t : ℕ, ENNReal.ofReal (1 - α) ≤ probExpect infThetaMeas (P_of t) := fun t =>
    (infTheta_infDiam_ge hs α (C t) (μU t) (hI_meas t) (hvalid t)).trans_eq
      (probExpect_congr_fun infThetaMeas fun _ =>
        congrArg (prodProb (replicateMeasure s (r t)) (μU t)).toFun (by ext q; rfl))
  -- Reverse Fatou over `t : ℕ` and deterministic witness extraction
  have hlim_E : ENNReal.ofReal (1 - α) ≤
      probExpect infThetaMeas (fun B : InfThetaSpace =>
        Filter.limsup (fun t => P_of t B) Filter.atTop) := by
    have h1 : ENNReal.ofReal (1 - α) ≤
      Filter.limsup (fun t => probExpect infThetaMeas (P_of t)) Filter.atTop := by
      rw [← limsup_const_ennreal (ENNReal.ofReal (1 - α))]
      exact limsup_le_limsup_ennreal hEP_ge
    exact h1.trans (limsup_probExpect_le infThetaMeas hP_m)
  have hlim_m :
    IsUnitMeasurable (fun B : InfThetaSpace => Filter.limsup (fun t => P_of t B) Filter.atTop) := by
    have heq : (fun B : InfThetaSpace => Filter.limsup (fun t => P_of t B) Filter.atTop) =
        fun B => ⨅ M : ℕ, ⨆ k : ℕ, P_of (M + k) B := by
      ext B; rw [Filter.limsup_eq_iInf_iSup_of_nat]
      refine iInf_congr fun M => le_antisymm ?_ ?_
      · exact iSup₂_le fun n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          exact le_iSup (fun k => P_of (M + k) B) k
      · exact iSup_le fun k => le_iSup₂_of_le (M + k) (Nat.le_add_right M k) le_rfl
    rw [heq]
    exact IsUnitMeasurable.iInf fun M => IsUnitMeasurable.iSup fun k => hP_m (M + k)
  obtain ⟨B_star, hB_star⟩ := exists_le_of_le_probExpect infThetaMeas hlim_m hlim_E
  refine ⟨witnessFn s hs 0 0 (thetaSeq B_star),
    witnessFn_mem_PanSmoothClass s hs le_rfl 0 (abs_thetaSeq_le B_star),
    E_of B_star, ?_, ?_, hB_star.trans_eq (limsup_congr_fun fun t =>
      congrArg (prodProb (replicateMeasure s (r t)) (μU t)).toFun (by ext q; rfl))⟩
  · intro t
    have hpre : E_of B_star t = Prod.mk B_star ⁻¹'
        {z : InfThetaSpace × (ReplicateSpace s (r t) × U t) |
          (rqmcEstimatorVec (C t) (witnessFn s hs 0 0 (thetaSeq z.1)) z.2.1, z.2.2) ∈
            infDiamEvent s (r t) (I t)} := by ext q; rfl
    rw [hpre]
    exact (hjoint_m t).preimage measurable_prodMk_left
  · intro t q hq W
    exact infDiamEvent_unbounded hq W

end MainTheorem

namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

/-- **Corollary 1 (Nonexistence of finite-endpoint finite-sample valid RQMC confidence intervals):**
For any `s ≥ 1`, `α < 1`, and any fixed schedule `(M, r, C)`, there does NOT exist a measurable
finite-real-endpoint confidence interval `[L(μ̂, u), U(μ̂, u)]` achieving finite-sample coverage
`≥ 1 - α` over `PanSmoothClass s`. -/
theorem no_finite_width_confidence_interval
    (s : ℕ) (hs : 1 ≤ s) {α : ℝ} (hα : α < 1)
    (M r : ℕ) (C : Fin s → ℕ → Fin M → ZMod 2)
    (U_aux : Type*) [MeasurableSpace U_aux] (μU : ProbMeas U_aux)
    (L U_end : (Fin r → ℝ) → U_aux → ℝ)
    (hL_m : Measurable fun p : (Fin r → ℝ) × U_aux => L p.1 p.2)
    (hU_m : Measurable fun p : (Fin r → ℝ) × U_aux => U_end p.1 p.2)
    (hvalid : ∀ f : (Fin s → ℝ) → ℝ, PanSmoothClass s f →
      ENNReal.ofReal (1 - α) ≤
        (prodProb (replicateMeasure s r) μU)
          {q | unitCubeIntegral s f ∈ Set.Icc (L (rqmcEstimatorVec C f q.1) q.2)
            (U_end (rqmcEstimatorVec C f q.1) q.2)}) :
    False := by
  have hI_meas : ∀ (_t : ℕ) (μ₀ : ℝ),
      MeasurableSet {p : (Fin r → ℝ) × U_aux | μ₀ ∈ Set.Icc (L p.1 p.2) (U_end p.1 p.2)} := by
    intro _ μ₀
    have heq : {p : (Fin r → ℝ) × U_aux | μ₀ ∈ Set.Icc (L p.1 p.2) (U_end p.1 p.2)} =
        ((fun p : (Fin r → ℝ) × U_aux => L p.1 p.2) ⁻¹' Set.Iic μ₀) ∩
        ((fun p : (Fin r → ℝ) × U_aux => U_end p.1 p.2) ⁻¹' Set.Ici μ₀) := by
      ext p; simp [Set.mem_Icc]
    rw [heq]; exact (hL_m (measurableSet_Iic_real μ₀)).inter (hU_m (measurableSet_Ici_real μ₀))
  obtain ⟨f, _, E, _, hE_unbdd, hlim⟩ := SolveAll.QMCConfidenceIntervalsNoEnvelope
    s hs α (fun _ => M) (fun _ => r) (fun _ => C) (fun _ => U_aux) (fun _ => μU)
    (fun _ y u => Set.Icc (L y u) (U_end y u)) hI_meas (fun _ => hvalid)
  have hE_empty : ∀ t : ℕ, E t = ∅ := by
    intro t
    ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨a, ha, b, hb, hlt⟩ := hE_unbdd t q hq (U_end (rqmcEstimatorVec C f q.1) q.2 -
      L (rqmcEstimatorVec C f q.1) q.2)
    linarith [ha.1, hb.2]
  have hlim0 :
    Filter.limsup (fun t : ℕ => (prodProb (replicateMeasure s r) μU) (E t)) Filter.atTop = 0 := by
    simp_rw [hE_empty, (prodProb (replicateMeasure s r) μU).empty]
    exact limsup_const_ennreal 0
  rw [hlim0] at hlim
  exact not_lt_of_ge hlim (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα))

/-- **Corollary 2 (Nonexistence of fast-shrinking or even finite-width-in-probability RQMC
confidence sets):**
For any `s ≥ 1`, `α < 1`, any schedule sequence `(M t, r t, C t)`, and ANY sequence of deterministic
width bounds `W_seq : ℕ → ℝ` (in particular any QMC rate `W_seq t = o((2^{M t})^{-1/2})`), there is
no measurable finite-sample valid confidence-set sequence `I t` whose width is bounded by `W_seq t`
with probability tending to `1` for every `f ∈ PanSmoothClass s`. -/
theorem no_fast_qmc_confidence_interval
    (s : ℕ) (hs : 1 ≤ s) {α : ℝ} (hα : α < 1)
    (M r : ℕ → ℕ) (C : ∀ t : ℕ, Fin s → ℕ → Fin (M t) → ZMod 2)
    (U : ℕ → Type*) [∀ t, MeasurableSpace (U t)] (μU : ∀ t, ProbMeas (U t))
    (I : ∀ t : ℕ, (Fin (r t) → ℝ) → U t → Set ℝ)
    (hI_meas : ∀ t : ℕ, ∀ μ₀ : ℝ,
      MeasurableSet {p : (Fin (r t) → ℝ) × U t | μ₀ ∈ I t p.1 p.2})
    (hvalid : ∀ t : ℕ, ∀ f : (Fin s → ℝ) → ℝ, PanSmoothClass s f →
      ENNReal.ofReal (1 - α) ≤
        (prodProb (replicateMeasure s (r t)) (μU t))
          {q | unitCubeIntegral s f ∈ I t (rqmcEstimatorVec (C t) f q.1) q.2})
    (W_seq : ℕ → ℝ)
    (hwidth : ∀ f : (Fin s → ℝ) → ℝ, PanSmoothClass s f →
      ∃ F : ∀ t : ℕ, Set (ReplicateSpace s (r t) × U t),
        (∀ t : ℕ, MeasurableSet (F t)) ∧
        (∀ t : ℕ, ∀ q ∈ F t,
          ∀ a ∈ I t (rqmcEstimatorVec (C t) f q.1) q.2,
          ∀ b ∈ I t (rqmcEstimatorVec (C t) f q.1) q.2, b - a ≤ W_seq t) ∧
        Tendsto (fun t : ℕ => (prodProb (replicateMeasure s (r t)) (μU t)) (F t)) atTop (𝓝 1)) :
    False := by
  obtain ⟨f, hf_pan, E, hE_m, hE_unbdd, hlim⟩ := SolveAll.QMCConfidenceIntervalsNoEnvelope
    s hs α M r C U μU I hI_meas hvalid
  obtain ⟨F, hF_m, hF_bdd, hF_tend⟩ := hwidth f hf_pan
  have hsub : ∀ t : ℕ, E t ⊆ (F t)ᶜ := by
    intro t q hq hqF
    obtain ⟨a, ha, b, hb, hgt⟩ := hE_unbdd t q hq (W_seq t)
    exact not_le_of_gt hgt (hF_bdd t q hqF a ha b hb)
  have hP_le : ∀ t : ℕ,
      (prodProb (replicateMeasure s (r t)) (μU t)) (E t) ≤
        1 - (prodProb (replicateMeasure s (r t)) (μU t)) (F t) := by
    intro t
    calc (prodProb (replicateMeasure s (r t)) (μU t)) (E t)
        ≤ (prodProb (replicateMeasure s (r t)) (μU t)) (F t)ᶜ :=
          (prodProb (replicateMeasure s (r t)) (μU t)).mono (hE_m t) (hF_m t).compl (hsub t)
      _ = 1 - (prodProb (replicateMeasure s (r t)) (μU t)) (F t) :=
          (prodProb (replicateMeasure s (r t)) (μU t)).compl_eq (hF_m t)
  have hlim0 :
    Filter.limsup (fun t : ℕ => (prodProb (replicateMeasure s (r t)) (μU t)) (E t)) Filter.atTop =
    0 := by
    refine limsup_eq_zero_of_eventually_le fun ε hε => ?_
    have hlt1 : 1 - ENNReal.ofReal ε < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hF_tend.eventually (isOpen_Ioi.mem_nhds hlt1))
    refine ⟨t₀, fun t ht => ?_⟩
    have hFt_gt : 1 - ENNReal.ofReal ε < (prodProb (replicateMeasure s (r t)) (μU t)) (F t) :=
      ht₀ t ht
    refine (hP_le t).trans ?_
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞)
        ≤ (1 - ENNReal.ofReal ε) + ENNReal.ofReal ε := le_tsub_add
      _ ≤ (prodProb (replicateMeasure s (r t)) (μU t)) (F t) + ENNReal.ofReal ε :=
          add_le_add_left hFt_gt.le _
      _ = ENNReal.ofReal ε + (prodProb (replicateMeasure s (r t)) (μU t)) (F t) := add_comm _ _
  rw [hlim0] at hlim
  exact not_lt_of_ge hlim (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα))

end SolveAll.QMCConfidenceIntervalsNoEnvelope



end

end Papers.qmc_ci_bounds
