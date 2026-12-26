module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker
Manifolds",
Hexagon 2612.01057v1 (30 November 2026), https://hexagonmath.org/2612.01057v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060
-/

public import Papers.tucker_crlb.Part09

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
10)

Part 10 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section ObservationModel

/-- Every globally unbiased estimator on `M_r` is locally unbiased at every `T₀ ∈ M_r`. -/
lemma isUnbiased_imp_locallyUnbiased {m : ℕ} {d : Fin m → ℕ} {r : Fin m → ℕ}
    {T₀ I : Tensor d} (_hT₀ : T₀ ∈ tuckerManifold r) {n : ℕ} {σ : ℝ} {g : Sample d n → ℝ}
    (hunb : IsUnbiased r I n σ g) :
    IsLocallyUnbiased r T₀ I n σ g := by
  intro γ hγ
  have hev : (fun s => expect (γ s) σ g) =ᶠ[𝓝 0] (fun s => frobInner (γ s) I) := by
    filter_upwards [hγ.2.2] with s hs
    exact hunb (γ s) hs
  have hderiv_lin : HasDerivAt (fun s => frobInner (γ s) I) (frobInner (deriv γ 0) I) 0 := by
    have hcoord : ∀ idx : TensorIdx d,
        HasDerivAt (fun s => γ s idx * I idx) (deriv γ 0 idx * I idx) 0 := by
      intro idx
      have hdγ : HasDerivAt γ (deriv γ 0) 0 :=
        (hγ.1.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) 0).hasDerivAt
      have hd_idx : HasDerivAt (fun s => γ s idx) (deriv γ 0 idx) 0 :=
        (hasDerivAt_pi'.mp hdγ) idx
      simpa using hasDerivAt_mul' hd_idx (hasDerivAt_const (0 : ℝ) (I idx))
    simpa [frobInner] using hasDerivAt_finset_sum' Finset.univ (fun idx _ => hcoord idx)
  exact hderiv_lin.congr_of_eventuallyEq hev

end ObservationModel

/-! ## Section 3B (Part 2): Exact First-Order CRLB, Exact Attainment, and Curvature-Tightened
Bhattacharyya CRLB -/

section IntrinsicCRLB

open Filter Topology

/-- Helper: `(1 + u)^n - 1 = u * ∑ k ∈ range n, (1 + u)^k`. -/
lemma one_add_pow_sub_one (n : ℕ) (u : ℝ) :
    (1 + u) ^ n - 1 = u * ∑ k ∈ Finset.range n, (1 + u) ^ k := by
  have h := geom_sum_mul (1 + u) n
  have hsub : 1 + u - 1 = u := by ring
  rw [hsub] at h
  linarith

/-- Helper: exact variance of a likelihood ratio `L_{T/T₀}`. -/
lemma var_likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (hd : ∀ j, 0 < d j) (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    var T₀ σ (likelihoodRatio (n := n) T T₀ σ) =
      expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z) -
        1 := by
  have hL := likelihoodRatio_isL2 n T T₀ hσ
  have hL1 := expect_likelihoodRatio_eq_one n hd T T₀ hσ
  have hLsq := isL2_isLebInt_mul hσ hL hL
  have hL1int := isL2_isLebInt hσ hL
  have h1int := isL2_isLebInt hσ (isL2_const n T₀ hσ 1)
  have h2Lint : ∀ ω,
    IsLebInt (fun y =>
    (2 * likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul 2 (hL1int ω)) fun y => (mul_assoc 2 _ _).symm
  have hsub_int : ∀ ω, IsLebInt (fun y => (likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t)) *
      likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t)) -
      2 * likelihoodRatio (n := n) T T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_sub (hLsq ω) (h2Lint ω)) fun y => by rw [sub_mul]
  have halg : ∀ a : ℝ, (a - 1) ^ 2 = (a * a - 2 * a) + 1 := fun a => by ring
  calc var T₀ σ (likelihoodRatio (n := n) T T₀ σ)
      = expect T₀ σ (fun z : Sample d n => (likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z -
          2 * likelihoodRatio T T₀ σ z) + 1) :=
        expect_congr T₀ σ fun z => by rw [hL1]; exact halg _
    _ = expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z -
          2 * likelihoodRatio T T₀ σ z) + expect T₀ σ (fun _ : Sample d n => (1 : ℝ)) :=
        expect_add T₀ σ
          (f := fun z : Sample d n =>
            likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z - 2 * likelihoodRatio T T₀ σ z)
          (h := fun _ : Sample d n => (1 : ℝ)) hsub_int h1int
    _ = (expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z) -
          expect T₀ σ (fun z : Sample d n => 2 * likelihoodRatio T T₀ σ z)) + 1 := by
        rw [expect_sub T₀ σ
          (f := fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z)
          (h := fun z : Sample d n => 2 * likelihoodRatio T T₀ σ z) hLsq h2Lint,
          expect_const n hd T₀ hσ 1]
    _ = expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z * likelihoodRatio T T₀ σ z) -
      1 := by
        rw [expect_smul T₀ σ 2 (f := likelihoodRatio (n := n) T T₀ σ) hL1int, hL1]; ring

/-- Helper: right-sided slope limit from `HasDerivAt` at `0`. -/
lemma hasDerivAt_tendsto_div_right {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    Tendsto (fun h : ℝ => (f h - f 0) / h) (𝓝[>] 0) (𝓝 f') := by
  have h0 : Tendsto (fun h : ℝ => ‖h - 0‖⁻¹ * ‖f h - f 0 - (h - 0) • f'‖) (𝓝[>] 0) (𝓝 0) :=
    (hasDerivAt_iff_tendsto.mp hf).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp h0) ε hε
  filter_upwards [self_mem_nhdsWithin, hev] with h (hh : 0 < h) hdist
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))] at hdist
  rw [Real.dist_eq]
  have heq : |(f h - f 0) / h - f'| = ‖h - 0‖⁻¹ * ‖f h - f 0 - (h - 0) • f'‖ := by
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hh]
    have h1 : (f h - f 0) / h - f' = h⁻¹ * (f h - f 0 - h * f') := by field_simp [hh.ne']
    rw [h1, abs_mul, abs_inv, abs_of_pos hh]
  rwa [heq]

/-- **Part I — Exact Nonasymptotic First-Order Constrained CRLB on General-Rank Tucker Manifolds:**
For every `m ≥ 2`, arbitrary ambient dimensions `d`, arbitrary feasible multilinear rank
`1 ≤ r_j ≤ d_j`, every `T₀ ∈ M_r`, every linear functional query `I`, every sample size `n ≥ 1`,
every noise level `σ > 0`, and every `L²(P_{T₀})` locally unbiased scalar estimator `g`,
`Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F²`
with zero `(1 - o(1))` curvature discount and zero incoherence or SNR assumptions. -/
theorem firstOrder_crlb_locallyUnbiased {m : ℕ} {d r : Fin m → ℕ}
    (hm : 2 ≤ m) (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (I : Tensor d)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hgL2 : IsL2 T₀ σ g)
    (hloc : IsLocallyUnbiased r T₀ I n σ g) :
    (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) ≤ var T₀ σ g := by
  have hm0 : 0 < m := by omega
  have hd : ∀ j, 0 < d j := fun j => lt_of_lt_of_le (hr1 j) (hr2 j)
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set V : Tensor d := projTangent r T₀ I
  by_cases hV0 : frobNormSq V = 0
  · rw [hV0, mul_zero]; exact var_nonneg hσ hgL2
  have hV_pos : 0 < frobNormSq V := lt_of_le_of_ne (frobNormSq_nonneg V) (Ne.symm hV0)
  have hV_mem : V ∈ tangentSpace r T₀ := projSubspace_mem (tangentSpace r T₀) I
  have hVI : frobInner V I = frobNormSq V := by
    have horth := projSubspace_orth (tangentSpace r T₀) I hV_mem
    rw [frobInner_sub_left] at horth
    change frobInner I V - frobInner V V = 0 at horth
    rw [frobInner_comm, frobNormSq]
    linarith
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  have hV_gauge : V ∈ tuckerTangentSubspace td := by
    rwa [← tangentSpace_eq_tuckerTangentSubspace hm0 hr1 hT₀ td]
  rcases hV_gauge with ⟨gV, hgV⟩
  let γ : ℝ → Tensor d := polyCurve td gV
  have hγ_smooth : IsSmoothCurveIn r T₀ γ := polyCurve_isSmoothCurveIn hm0 hr1 hT₀ td gV
  have hγ_deriv : HasDerivAt γ V 0 := hgV ▸ polyCurve_hasDerivAt td gV
  have hγ_d0 : deriv γ 0 = V := hγ_deriv.deriv
  have hE_deriv : HasDerivAt (fun s => expect (γ s) σ g) (frobNormSq V) 0 := by
    have h := hloc γ hγ_smooth
    rwa [hγ_d0, hVI] at h
  -- LHS limit: ((E_{γ(h)}[g] - E_{T₀}[g]) / h)^2 → ‖V‖_F^4
  have hLHS_lim : Tendsto (fun h : ℝ => ((expect (γ h) σ g - expect T₀ σ g) / h) ^ 2)
      (𝓝[>] 0) (𝓝 (frobNormSq V ^ 2)) := by
    have hslope : Tendsto (fun h : ℝ => (expect (γ h) σ g - expect (γ 0) σ g) / h)
        (𝓝[>] 0) (𝓝 (frobNormSq V)) := hasDerivAt_tendsto_div_right hE_deriv
    have h0 : γ 0 = T₀ := polyCurve_zero td gV
    simp only [h0] at hslope
    exact hslope.pow 2
  -- RHS limit: (E_{T₀}[L_{γ(h)}^2] - 1) / h^2 → (n / (σ^2 d*)) ‖V‖_F^2
  let u : ℝ → ℝ := fun h =>
    (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, (realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2) - 1)
  have hcoord_slope : ∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => (γ h idx - T₀ idx) / h) (𝓝[>] 0) (𝓝 (V idx)) := by
    intro idx
    have hd_idx : HasDerivAt (fun s => γ s idx) (V idx) 0 := (hasDerivAt_pi'.mp hγ_deriv) idx
    have h0 : γ 0 idx = T₀ idx := congrFun (polyCurve_zero td gV) idx
    simpa [h0] using hasDerivAt_tendsto_div_right hd_idx
  have hterm_lim : ∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => (realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2) - 1) / h ^ 2)
        (𝓝[>] 0) (𝓝 ((V idx) ^ 2 / σ ^ 2)) := by
    intro idx
    let q : ℝ → ℝ := fun h => (γ h idx - T₀ idx) / h
    let x : ℝ → ℝ := fun h => (γ h idx - T₀ idx) ^ 2 / σ ^ 2
    have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 (V idx)) := hcoord_slope idx
    have hq2_lim : Tendsto (fun h => (q h) ^ 2 / σ ^ 2) (𝓝[>] 0) (𝓝 ((V idx) ^ 2 / σ ^ 2)) :=
      (hq_lim.pow 2).div_const (σ ^ 2)
    have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hx_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ), x h = h ^ 2 * ((q h) ^ 2 / σ ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [x, q]
      field_simp [hh.ne', hσ.ne']
    have hx_lim : Tendsto x (𝓝[>] 0) (𝓝 0) := by
      have h0 :
        Tendsto (fun h =>
        h ^ 2 * ((q h) ^ 2 / σ ^ 2)) (𝓝[>] 0) (𝓝 (0 ^ 2 * ((V idx) ^ 2 / σ ^ 2))) :=
        (hid_lim.pow 2).mul hq2_lim
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h0
      exact h0.congr' (hx_eq.mono fun _ hh => hh.symm)
    have hrem_lim : Tendsto (fun h : ℝ => (realExp (x h) - (1 + x h)) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), |x h| ≤ 1 := by
        have hlt : ∀ᶠ h in 𝓝[>] (0 : ℝ), x h ∈ Metric.ball (0 : ℝ) 1 :=
          hx_lim (Metric.ball_mem_nhds 0 one_pos)
        filter_upwards [hlt] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        exact hh.le
      have hbound_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ‖(realExp (x h) - (1 + x h)) / h ^ 2‖ ≤ 2 * h ^ 2 * ((q h) ^ 2 / σ ^ 2) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin, hx_eq, hsmall] with h (hh : 0 < h) hxh hxs
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hh)]
        have ht := realExp_taylor1_bound hxs
        have hx_nn : 0 ≤ x h := by dsimp only [x]; positivity
        rw [abs_of_nonneg hx_nn] at ht
        rw [div_le_iff₀ (sq_pos_of_pos hh)]
        calc |realExp (x h) - (1 + x h)|
            ≤ 2 * (x h) ^ 2 := ht
          _ = 2 * (h ^ 2 * ((q h) ^ 2 / σ ^ 2)) ^ 2 := by rw [hxh]
          _ = 2 * h ^ 2 * ((q h) ^ 2 / σ ^ 2) ^ 2 * h ^ 2 := by ring
      have hub_lim : Tendsto (fun h : ℝ => 2 * h ^ 2 * ((q h) ^ 2 / σ ^ 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hid_lim.pow 2)).mul (hq2_lim.pow 2)
        simpa using h
      exact squeeze_zero_norm' hbound_ev hub_lim
    have hsum_lim := hq2_lim.add hrem_lim
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hx_eq] with h (hh : 0 < h) hxh
    have hdiv : x h / h ^ 2 = (q h) ^ 2 / σ ^ 2 := by rw [hxh]; field_simp [hh.ne']
    have hsplit : (q h) ^ 2 / σ ^ 2 + (realExp (x h) - (1 + x h)) / h ^ 2 =
        (realExp (x h) - 1) / h ^ 2 := by
      rw [← hdiv]; ring
    exact hsplit
  have hu_div_lim : Tendsto (fun h : ℝ => u h / h ^ 2) (𝓝[>] 0)
      (𝓝 ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2))) := by
    have hsum := tendsto_finsetSum Finset.univ fun idx _ => hterm_lim idx
    have hmul := hsum.const_mul (dStar d : ℝ)⁻¹
    have hval : (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, (V idx) ^ 2 / σ ^ 2 =
        (dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2) := by
      rw [frobNormSq, frobInner]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      congr 2; refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hval] at hmul
    refine hmul.congr fun h => ?_
    simp only [u, div_eq_mul_inv, ← Finset.sum_mul]; ring
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hprod := (hid_lim.pow 2).mul hu_div_lim
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']
  have hRHS_lim :
    Tendsto (fun h : ℝ => var T₀ σ g * (var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2))
      (𝓝[>] 0) (𝓝 (var T₀ σ g * ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2))))) := by
    have hgeom_lim :
      Tendsto (fun h : ℝ => ∑ k ∈ Finset.range n, (1 + u h) ^ k) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
      have h1 : Tendsto (fun h : ℝ => 1 + u h) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.add hu_lim
      have hs := tendsto_finsetSum (Finset.range n) fun k _ => h1.pow k
      simpa using hs
    have hvar_lim : Tendsto (fun h : ℝ => var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2)
        (𝓝[>] 0) (𝓝 ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2)))) := by
      have hprod := hgeom_lim.mul hu_div_lim
      refine hprod.congr fun h => ?_
      rw [var_likelihoodRatio hd (γ h) T₀ hσ, expect_likelihoodRatio_mul n hσ T₀ (γ h) (γ h)]
      have h1u : (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d,
        realExp ((γ h idx - T₀ idx) * (γ h idx - T₀ idx) / σ ^ 2) =
          1 + u h := by
        simp only [u]
        have hsum_sub : ∑ idx : TensorIdx d, (realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2) - 1) =
            (∑ idx : TensorIdx d, realExp ((γ h idx - T₀ idx) ^ 2 / σ ^ 2)) - (dStar d : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_tensorIdx_eq_dStar,
            nsmul_eq_mul, mul_one]
        rw [hsum_sub, mul_sub, inv_mul_cancel₀ hdStar_pos.ne']
        have hsq : ∀ idx : TensorIdx d,
          (γ h idx - T₀ idx) * (γ h idx - T₀ idx) = (γ h idx - T₀ idx) ^ 2 :=
          fun idx => (sq _).symm
        simp_rw [hsq]; ring
      rw [h1u, one_add_pow_sub_one n (u h)]
      ring
    exact hvar_lim.const_mul (var T₀ σ g)
  -- Pointwise Cauchy–Schwarz inequality for every h > 0:
  have hpt_le : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ((expect (γ h) σ g - expect T₀ σ g) / h) ^ 2 ≤
        var T₀ σ g * (var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hcs := cov_sq_le_var_mul_var T₀ hσ hgL2 (likelihoodRatio_isL2 n (γ h) T₀ hσ)
    rw [cov_likelihoodRatio hd (γ h) T₀ hσ hgL2] at hcs
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
    have hdiv := div_le_div_of_nonneg_right hcs hh2.le
    have hL : ((expect (γ h) σ g - expect T₀ σ g) / h) ^ 2 =
      (expect (γ h) σ g - expect T₀ σ g) ^ 2 / h ^ 2 := by
      rw [div_pow]
    have hR : var T₀ σ g * var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2 =
        var T₀ σ g * (var T₀ σ (likelihoodRatio (n := n) (γ h) T₀ σ) / h ^ 2) := by ring
    rw [hL, ← hR]; exact hdiv
  have hlim_le : frobNormSq V ^ 2 ≤
    var T₀ σ g * ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2))) :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hpt_le
  -- Cancel frobNormSq V > 0 and solve for var T₀ σ g:
  have hcoef_pos : 0 < σ ^ 2 * (dStar d : ℝ) / (n : ℝ) := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left hlim_le hcoef_pos.le
  have hR_simp : (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) *
      (var T₀ σ g * ((n : ℝ) * ((dStar d : ℝ)⁻¹ * (frobNormSq V / σ ^ 2)))) =
      frobNormSq V * var T₀ σ g := by
    field_simp [hσ.ne', hdStar_pos.ne', hn_pos.ne']
  have hL_simp : (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq V ^ 2 =
      frobNormSq V * ((σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq V) := by ring
  rw [hL_simp, hR_simp] at hmul_le
  exact le_of_mul_le_mul_left hmul_le hV_pos

/-! ### Exact Attainment of Part I by the Explicit Locally Unbiased Affine Estimator -/

/-- Single-observation linear score term `(Y_t - (T₀)_{ω_t}) V_{ω_t}`. -/
def coordLinear {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ V : Tensor d) (t : Fin n) (z : Sample d n) : ℝ :=
  ((z t).2 - T₀ (z t).1) * V (z t).1

/-- Explicit oracle locally unbiased affine estimator attaining the exact Part I CRLB with equality:
`g_loc(ω, Y) = ⟨T₀, I⟩ + (d* / n) ∑_{t=1}^n (Y_t - (T₀)_{ω_t}) [P_{T₀}(I)]_{ω_t}`. -/
noncomputable def oracleEst {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (T₀ I : Tensor d) (n : ℕ) (z : Sample d n) : ℝ :=
  frobInner T₀ I + ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear T₀ (projTangent r T₀ I) t z

/-- Sum over all `n`-tuples of tensor indices of a function depending only on coordinate `t`. -/
lemma sum_fun_apply_eq {m : ℕ} {d : Fin m → ℕ} {n : ℕ} (_hn : 1 ≤ n)
    (t : Fin n) (F : TensorIdx d → ℝ) :
    ∑ ω : Fin n → TensorIdx d, F (ω t) =
      (dStar d : ℝ) ^ (n - 1) * ∑ idx : TensorIdx d, F idx := by
  let e : (Fin n → TensorIdx d) ≃ TensorIdx d × ({s : Fin n // s ≠ t} → TensorIdx d) :=
    { toFun := fun ω => (ω t, fun s => ω s.val)
      invFun := fun p s => if h : s = t then p.1 else p.2 ⟨s, h⟩
      left_inv := fun ω => by ext s; by_cases h : s = t <;> simp [h]
      right_inv := fun p => Prod.ext (by simp) (funext fun s => by simp [s.property]) }
  have hsum : ∑ ω : Fin n → TensorIdx d, F (ω t) =
      ∑ p : TensorIdx d × ({s : Fin n // s ≠ t} → TensorIdx d), F p.1 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_tensorIdx_eq_dStar,
    nsmul_eq_mul]
  have hcard : Fintype.card {s : Fin n // s ≠ t} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard, Nat.cast_pow, ← Finset.mul_sum]

lemma coordLinear_isL2 {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ V : Tensor d) {σ : ℝ} (hσ : 0 < σ) (t : Fin n) :
    IsL2 T₀ σ (coordLinear (n := n) T₀ V t) := by
  let φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ := fun ω s x =>
    if s = t then (x - T₀ (ω s)) * V (ω s) else 1
  have hprod : IsL2 T₀ σ (fun z : Sample d n => ∏ s : Fin n, φ (fun u => (z u).1) s (z s).2) := by
    refine isL2_of_prod_continuous_exp_growth T₀ hσ φ ?_ ?_
    · intro ω s
      dsimp only [φ]
      split_ifs
      · exact (continuous_id.sub continuous_const).mul continuous_const
      · exact continuous_const
    · intro ω s
      dsimp only [φ]
      split_ifs
      · let c1 := |V (ω s)|
        let c0 := |T₀ (ω s)| * |V (ω s)|
        refine ⟨c1 + c0, 1, by positivity, zero_le_one, fun x => ?_⟩
        have h1 : |(x - T₀ (ω s)) * V (ω s)| ≤ c1 * |x| + c0 := by
          rw [abs_mul]
          have hsub : |x - T₀ (ω s)| ≤ |x| + |T₀ (ω s)| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-T₀ (ω s))
          calc |x - T₀ (ω s)| * |V (ω s)|
              ≤ (|x| + |T₀ (ω s)|) * |V (ω s)| := mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
            _ = c1 * |x| + c0 := by dsimp only [c1, c0]; ring
        have hexp1 : 1 ≤ realExp |x| := realExp_ge_one_of_nonneg (abs_nonneg x)
        have hexp2 : |x| ≤ realExp |x| := by linarith [realExp_ge_one_add_of_nonneg (abs_nonneg x)]
        have hnn1 : 0 ≤ c1 := abs_nonneg _
        have hnn0 : 0 ≤ c0 := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [one_mul]
        calc |(x - T₀ (ω s)) * V (ω s)|
            ≤ c1 * |x| + c0 := h1
          _ ≤ c1 * realExp |x| + c0 * realExp |x| :=
              add_le_add (mul_le_mul_of_nonneg_left hexp2 hnn1) (by nlinarith only [hnn0, hexp1])
          _ = (c1 + c0) * realExp |x| := by ring
      · refine ⟨1, 0, zero_le_one, le_rfl, fun x => by simp [realExp_zero]⟩
  have heq : (fun z : Sample d n => ∏ s : Fin n, φ (fun u => (z u).1) s (z s).2) =
      coordLinear (n := n) T₀ V t := by
    ext z
    rw [Finset.prod_eq_single t]
    · simp [φ, coordLinear]
    · intro s _ hst; simp [φ, hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  rwa [heq] at hprod

lemma oracleEst_isL2 {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (T₀ I : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    IsL2 T₀ σ (oracleEst r T₀ I n) := by
  unfold oracleEst
  exact isL2_add hσ (isL2_const n T₀ hσ _)
    (isL2_smul hσ _ (isL2_finset_sum hσ Finset.univ _ fun t _ => coordLinear_isL2 T₀ _ hσ t))

lemma expect_coordLinear {m : ℕ} {d : Fin m → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 0 < d j) (T T₀ V : Tensor d) {σ : ℝ} (hσ : 0 < σ) (t : Fin n) :
    expect T σ (coordLinear (n := n) T₀ V t) = (dStar d : ℝ)⁻¹ * frobInner (T - T₀) V := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have h1d_int : ∀ idx : TensorIdx d,
      IsLebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T idx) σ x) := by
    intro idx
    have hm1 : IsLebInt1 (fun x => (x - T idx) * gaussDens (T idx) σ x) := by
      simpa using isLebInt1_pow_mul_gaussDens 1 (T idx) hσ
    have hm0 := isLebInt1_gaussDens (T idx) hσ
    have hcomb := isLebInt1_smul (V idx) (isLebInt1_add hm1 (isLebInt1_smul (T idx - T₀ idx) hm0))
    refine isLebInt_congr hcomb fun y => ?_; ring
  have h1d_val : ∀ idx : TensorIdx d,
      lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T idx) σ x) =
        (T idx - T₀ idx) * V idx := by
    intro idx
    have hm1 : IsLebInt1 (fun x => (x - T idx) * gaussDens (T idx) σ x) := by
      simpa using isLebInt1_pow_mul_gaussDens 1 (T idx) hσ
    have hm0 := isLebInt1_gaussDens (T idx) hσ
    have heq : lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T idx) σ x) =
        lebInt1 (fun x => V idx * ((x - T idx) * gaussDens (T idx) σ x +
          (T idx - T₀ idx) * gaussDens (T idx) σ x)) := lebInt_congr fun y => by ring
    rw [heq, lebInt1_smul (V idx) (isLebInt1_add hm1 (isLebInt1_smul (T idx - T₀ idx) hm0)),
      lebInt1_add hm1 (isLebInt1_smul (T idx - T₀ idx) hm0),
      lebInt1_smul (T idx - T₀ idx) hm0,
      lebInt1_gauss_mean (T idx) hσ, lebInt1_gaussDens (T idx) hσ]
    ring
  unfold expect
  have hω : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y : Fin n → ℝ =>
        coordLinear (n := n) T₀ V t (fun s => (ω s, y s)) * obsDens T σ ω y) =
        (T (ω t) - T₀ (ω t)) * V (ω t) := by
    intro ω
    let g1 : Fin n → ℝ → ℝ := fun s x =>
      if s = t then ((x - T₀ (ω s)) * V (ω s)) * gaussDens (T (ω s)) σ x
      else gaussDens (T (ω s)) σ x
    have hprod_eq : ∀ y : Fin n → ℝ,
        coordLinear (n := n) T₀ V t (fun s => (ω s, y s)) * obsDens T σ ω y =
        ∏ s : Fin n, g1 s (y s) := by
      intro y
      simp only [coordLinear, obsDens]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase Finset.univ (fun s => g1 s (y s)) (Finset.mem_univ t)]
      have hrest : ∏ s ∈ Finset.univ.erase t, gaussDens (T (ω s)) σ (y s) =
          ∏ s ∈ Finset.univ.erase t, g1 s (y s) :=
        Finset.prod_congr rfl fun s hs => by simp [g1, (Finset.mem_erase.mp hs).1]
      rw [hrest]; simp only [g1, ↓reduceIte]; ring
    rw [lebInt_congr hprod_eq, lebInt_prod g1 fun s => by
      dsimp only [g1]; split_ifs
      · exact h1d_int (ω s)
      · exact isLebInt1_gaussDens (T (ω s)) hσ]
    rw [Finset.prod_eq_single t]
    · simp only [g1, ↓reduceIte]; exact h1d_val (ω t)
    · intro s _ hst; simp only [g1, hst, ↓reduceIte]; exact lebInt1_gaussDens (T (ω s)) hσ
    · intro ht; exact absurd (Finset.mem_univ t) ht
  simp_rw [hω]
  rw [sum_fun_apply_eq hn t (fun idx => (T idx - T₀ idx) * V idx)]
  have hpow : (dStar d : ℝ) ^ n = (dStar d : ℝ) ^ (n - 1) * (dStar d : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow]
  have hp_ne : ((dStar d : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ hdStar_pos.ne'
  simp only [frobInner, Pi.sub_apply]
  field_simp [hp_ne, hdStar_pos.ne']

lemma expect_oracleEst {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 0 < d j) (T T₀ I : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    expect T σ (oracleEst r T₀ I n) = frobInner T₀ I + frobInner (T - T₀) (projTangent r T₀ I) := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoord_int : ∀ t : Fin n, ∀ ω : Fin n → TensorIdx d,
      IsLebInt (fun y =>
        coordLinear (n := n) T₀ (projTangent r T₀ I) t (fun s => (ω s, y s)) * obsDens T σ ω y) :=
        by
    intro t ω
    have hL2 : IsL2 T σ (coordLinear (n := n) T₀ (projTangent r T₀ I) t) := by
      -- coordLinear T₀ V t = coordLinear T V t + (T - T₀) * V (constant in y)
      have h1 := coordLinear_isL2 T (projTangent r T₀ I) hσ t
      let cfun : Sample d n → ℝ := fun z => (T (z t).1 - T₀ (z t).1) * projTangent r T₀ I (z t).1
      have h2 : IsL2 T σ cfun := by
        let φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ := fun ω s _ =>
          if s = t then (T (ω s) - T₀ (ω s)) * projTangent r T₀ I (ω s) else 1
        have hp := isL2_of_prod_continuous_exp_growth T hσ φ
          (fun _ _ => by dsimp only [φ]; split_ifs <;> exact continuous_const)
          (fun ω s => by
            dsimp only [φ]
            split_ifs
            · exact ⟨|(T (ω s) - T₀ (ω s)) * projTangent r T₀ I (ω s)|, 0, abs_nonneg _, le_rfl,
                fun _ => by simp [realExp_zero]⟩
            · exact ⟨1, 0, zero_le_one, le_rfl, fun _ => by simp [realExp_zero]⟩)
        have heq : (fun z : Sample d n => ∏ s : Fin n, φ (fun u => (z u).1) s (z s).2) = cfun := by
          ext z; rw [Finset.prod_eq_single t]
          · simp [φ, cfun]
          · intro s _ hst; simp [φ, hst]
          · intro ht; exact absurd (Finset.mem_univ t) ht
        rwa [heq] at hp
      have hadd := isL2_add hσ h1 h2
      have heq : (fun z : Sample d n => coordLinear (n := n) T (projTangent r T₀ I) t z + cfun z) =
          coordLinear (n := n) T₀ (projTangent r T₀ I) t := by
        ext z; simp only [coordLinear, cfun]; ring
      rwa [heq] at hadd
    exact isL2_isLebInt hσ hL2 ω
  have hsum_int : ∀ ω, IsLebInt (fun y =>
      (∑ t : Fin n, coordLinear (n := n) T₀ (projTangent r T₀ I) t (fun s => (ω s, y s))) *
        obsDens T σ ω y) := fun ω =>
    isLebInt_congr (isLebInt_finset_sum Finset.univ _ fun t _ => hcoord_int t ω) fun y =>
      (Finset.sum_mul _ _ _).symm
  have hsmul_int : ∀ ω, IsLebInt (fun y =>
      (((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n,
        coordLinear (n := n) T₀ (projTangent r T₀ I) t (fun s => (ω s, y s))) *
      obsDens T σ ω y) := fun ω =>
    isLebInt_congr (isLebInt_smul _ (hsum_int ω)) fun y => (mul_assoc _ _ _).symm
  have hconst_int := isL2_isLebInt hσ (isL2_const n T hσ (frobInner T₀ I))
  unfold oracleEst
  rw [expect_add T σ (f := fun _ => frobInner T₀ I)
      (h := fun z =>
        ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear (n := n) T₀ (projTangent r T₀ I) t z)
      hconst_int hsmul_int,
    expect_const n hd T hσ (frobInner T₀ I),
    expect_smul T σ ((dStar d : ℝ) / (n : ℝ))
      (f := fun z => ∑ t : Fin n, coordLinear (n := n) T₀ (projTangent r T₀ I) t z) hsum_int,
    expect_finset_sum T σ Finset.univ _ fun t _ => hcoord_int t]
  simp_rw [expect_coordLinear hn hd T T₀ (projTangent r T₀ I) hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hdStar_pos.ne', hn_pos.ne']

lemma expect_coordLinear_mul {m : ℕ} {d : Fin m → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 0 < d j) (T₀ V : Tensor d) {σ : ℝ} (hσ : 0 < σ) (t₁ t₂ : Fin n) :
    expect T₀ σ (fun z : Sample d n => coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) =
      if t₁ = t₂ then (dStar d : ℝ)⁻¹ * (σ ^ 2 * frobNormSq V) else 0 := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  by_cases ht : t₁ = t₂
  · subst ht
    rw [ite_eq_left rfl]
    have h1d_int : ∀ idx : TensorIdx d,
        IsLebInt1 (fun x =>
          (((x - T₀ idx) * V idx) * ((x - T₀ idx) * V idx)) * gaussDens (T₀ idx) σ x) := by
      intro idx
      have h2 := isLebInt1_pow_mul_gaussDens 2 (T₀ idx) hσ
      refine isLebInt_congr (isLebInt1_smul ((V idx) ^ 2) h2) fun y => ?_; ring
    have h1d_val : ∀ idx : TensorIdx d,
        lebInt1 (fun x =>
          (((x - T₀ idx) * V idx) * ((x - T₀ idx) * V idx)) * gaussDens (T₀ idx) σ x) =
          σ ^ 2 * (V idx) ^ 2 := by
      intro idx
      have h2 := isLebInt1_pow_mul_gaussDens 2 (T₀ idx) hσ
      have heq :
        lebInt1 (fun x =>
        (((x - T₀ idx) * V idx) * ((x - T₀ idx) * V idx)) * gaussDens (T₀ idx) σ x) =
          lebInt1 (fun x => (V idx) ^ 2 * ((x - T₀ idx) ^ 2 * gaussDens (T₀ idx) σ x)) :=
        lebInt_congr fun y => by ring
      rw [heq, lebInt1_smul ((V idx) ^ 2) h2, lebInt1_gauss_var (T₀ idx) hσ]; ring
    unfold expect
    have hω : ∀ ω : Fin n → TensorIdx d,
        lebInt (fun y : Fin n → ℝ =>
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s))) * obsDens T₀ σ ω y) =
        σ ^ 2 * (V (ω t₁)) ^ 2 := by
      intro ω
      let g1 : Fin n → ℝ → ℝ := fun s x =>
        if s = t₁ then (((x - T₀ (ω s)) * V (ω s)) * ((x - T₀ (ω s)) * V (ω s))) *
          gaussDens (T₀ (ω s)) σ x
        else gaussDens (T₀ (ω s)) σ x
      have hprod_eq : ∀ y : Fin n → ℝ,
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s))) * obsDens T₀ σ ω y =
          ∏ s : Fin n, g1 s (y s) := by
        intro y
        simp only [coordLinear, obsDens]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase Finset.univ (fun s => g1 s (y s)) (Finset.mem_univ t₁)]
        have hrest : ∏ s ∈ Finset.univ.erase t₁, gaussDens (T₀ (ω s)) σ (y s) =
            ∏ s ∈ Finset.univ.erase t₁, g1 s (y s) :=
          Finset.prod_congr rfl fun s hs => by simp [g1, (Finset.mem_erase.mp hs).1]
        rw [hrest]; simp only [g1, ↓reduceIte]; ring
      rw [lebInt_congr hprod_eq, lebInt_prod g1 fun s => by
        dsimp only [g1]; split_ifs
        · exact h1d_int (ω s)
        · exact isLebInt1_gaussDens (T₀ (ω s)) hσ]
      rw [Finset.prod_eq_single t₁]
      · simp only [g1, ↓reduceIte]; exact h1d_val (ω t₁)
      · intro s _ hst; simp only [g1, hst, ↓reduceIte]; exact lebInt1_gaussDens (T₀ (ω s)) hσ
      · intro ht; exact absurd (Finset.mem_univ t₁) ht
    simp_rw [hω]
    rw [sum_fun_apply_eq hn t₁ (fun idx => σ ^ 2 * (V idx) ^ 2), ← Finset.mul_sum]
    have hpow : (dStar d : ℝ) ^ n = (dStar d : ℝ) ^ (n - 1) * (dStar d : ℝ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hpow]
    have hp_ne : ((dStar d : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ hdStar_pos.ne'
    have hfn : ∑ idx : TensorIdx d, (V idx) ^ 2 = frobNormSq V := by
      simp only [frobNormSq, frobInner]; exact Finset.sum_congr rfl fun _ _ => sq _
    rw [hfn]
    field_simp [hp_ne, hdStar_pos.ne']
  · rw [ite_eq_right ht]
    have h1d_int : ∀ idx : TensorIdx d,
        IsLebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T₀ idx) σ x) := by
      intro idx
      have hm1 : IsLebInt1 (fun x => (x - T₀ idx) * gaussDens (T₀ idx) σ x) := by
        simpa using isLebInt1_pow_mul_gaussDens 1 (T₀ idx) hσ
      refine isLebInt_congr (isLebInt1_smul (V idx) hm1) fun y => ?_; ring
    have h1d_zero : ∀ idx : TensorIdx d,
        lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T₀ idx) σ x) = 0 := by
      intro idx
      have hm1 : IsLebInt1 (fun x => (x - T₀ idx) * gaussDens (T₀ idx) σ x) := by
        simpa using isLebInt1_pow_mul_gaussDens 1 (T₀ idx) hσ
      have heq : lebInt1 (fun x => ((x - T₀ idx) * V idx) * gaussDens (T₀ idx) σ x) =
          lebInt1 (fun x => V idx * ((x - T₀ idx) * gaussDens (T₀ idx) σ x)) :=
        lebInt_congr fun y => by ring
      rw [heq, lebInt1_smul (V idx) hm1, lebInt1_gauss_mean (T₀ idx) hσ, mul_zero]
    unfold expect
    have hω : ∀ ω : Fin n → TensorIdx d,
        lebInt (fun y : Fin n → ℝ =>
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s))) * obsDens T₀ σ ω y) = 0 := by
      intro ω
      let g1 : Fin n → ℝ → ℝ := fun s x =>
        if s = t₁ ∨ s = t₂ then ((x - T₀ (ω s)) * V (ω s)) * gaussDens (T₀ (ω s)) σ x
        else gaussDens (T₀ (ω s)) σ x
      have hprod_eq : ∀ y : Fin n → ℝ,
          (coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
           coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s))) * obsDens T₀ σ ω y =
          ∏ s : Fin n, g1 s (y s) := by
        intro y
        simp only [coordLinear, obsDens]
        have hmem2 : t₂ ∈ Finset.univ.erase t₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm ht, Finset.mem_univ t₂⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase (Finset.univ.erase t₁) _ hmem2,
          ← Finset.mul_prod_erase Finset.univ (fun s => g1 s (y s)) (Finset.mem_univ t₁),
          ← Finset.mul_prod_erase (Finset.univ.erase t₁) (fun s => g1 s (y s)) hmem2]
        have hrest : ∏ s ∈ (Finset.univ.erase t₁).erase t₂, gaussDens (T₀ (ω s)) σ (y s) =
            ∏ s ∈ (Finset.univ.erase t₁).erase t₂, g1 s (y s) :=
          Finset.prod_congr rfl fun s hs => by
            have hs2 := (Finset.mem_erase.mp hs).1
            have hs1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            simp [g1, hs1, hs2]
        rw [hrest]; simp only [g1, true_or, or_true, ↓reduceIte]; ring
      rw [lebInt_congr hprod_eq, lebInt_prod g1 fun s => by
        dsimp only [g1]; split_ifs
        · exact h1d_int (ω s)
        · exact isLebInt1_gaussDens (T₀ (ω s)) hσ]
      refine Finset.prod_eq_zero (Finset.mem_univ t₁) ?_
      simp only [g1, true_or, ↓reduceIte]; exact h1d_zero (ω t₁)
    simp_rw [hω, Finset.sum_const_zero, mul_zero]

/-- **Exact Sharpness / Attainment of Part I:**
The explicit locally unbiased affine estimator `oracleEst r T₀ I n` is `L²(P_{T₀})`, locally
unbiased
at `T₀`, and attains the exact nonasymptotic Part I CRLB with equality:
`Var_{T₀}(oracleEst) = (σ² d* / n) ‖P_{T₀}(I)‖_F²`. -/
theorem firstOrder_crlb_attained {m : ℕ} {d r : Fin m → ℕ}
    (hm : 2 ≤ m) (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (I : Tensor d)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    IsL2 T₀ σ (oracleEst r T₀ I n) ∧
    expect T₀ σ (oracleEst r T₀ I n) = frobInner T₀ I ∧
    IsLocallyUnbiased r T₀ I n σ (oracleEst r T₀ I n) ∧
    var T₀ σ (oracleEst r T₀ I n) =
      (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) := by
  have hm0 : 0 < m := by omega
  have hd : ∀ j, 0 < d j := fun j => lt_of_lt_of_le (hr1 j) (hr2 j)
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨oracleEst_isL2 r T₀ I n hσ,
    by rw [expect_oracleEst r hn hd T₀ T₀ I hσ, sub_self, frobInner_zero_left, add_zero], ?_, ?_⟩
  · -- Local unbiasedness
    intro γ hγ
    have hE_eq : (fun s => expect (γ s) σ (oracleEst r T₀ I n)) =
        (fun s => frobInner T₀ I + frobInner (γ s - T₀) (projTangent r T₀ I)) := by
      ext s; exact expect_oracleEst r hn hd (γ s) T₀ I hσ
    rw [hE_eq]
    have hdγ : HasDerivAt γ (deriv γ 0) 0 :=
      (hγ.1.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) 0).hasDerivAt
    have hV_mem : deriv γ 0 ∈ tangentSpace r T₀ := by
      rw [mem_tangentSpace_iff_geometric hm0 hr1 hT₀]
      exact ⟨γ, hγ, hdγ⟩
    have hproj_eq : frobInner (deriv γ 0) (projTangent r T₀ I) = frobInner (deriv γ 0) I := by
      have horth := projSubspace_orth (tangentSpace r T₀) I hV_mem
      rw [frobInner_sub_left] at horth
      change frobInner I (deriv γ 0) - frobInner (projTangent r T₀ I) (deriv γ 0) = 0 at horth
      rw [frobInner_comm (deriv γ 0) (projTangent r T₀ I), frobInner_comm (deriv γ 0) I]
      linarith
    have hlin : HasDerivAt (fun s => frobInner (γ s - T₀) (projTangent r T₀ I))
        (frobInner (deriv γ 0) (projTangent r T₀ I)) 0 := by
      have hcoord : ∀ idx : TensorIdx d,
          HasDerivAt (fun s => (γ s idx - T₀ idx) * projTangent r T₀ I idx)
            (deriv γ 0 idx * projTangent r T₀ I idx) 0 := by
        intro idx
        have h1 : HasDerivAt (fun s => γ s idx - T₀ idx) (deriv γ 0 idx) 0 := by
          simpa using hasDerivAt_sub' ((hasDerivAt_pi'.mp hdγ) idx) (hasDerivAt_const (0 :
            ℝ) (T₀ idx))
        simpa using hasDerivAt_mul' h1 (hasDerivAt_const (0 : ℝ) (projTangent r T₀ I idx))
      simpa [frobInner] using hasDerivAt_finset_sum' Finset.univ fun idx _ => hcoord idx
    rw [← hproj_eq]
    simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (frobInner T₀ I)) hlin
  · -- Exact variance
    set V := projTangent r T₀ I
    have hmean0 : expect T₀ σ (oracleEst r T₀ I n) = frobInner T₀ I := by
      rw [expect_oracleEst r hn hd T₀ T₀ I hσ, sub_self, frobInner_zero_left, add_zero]
    have hpair_int := fun t₁ t₂ : Fin n =>
      isL2_isLebInt_mul hσ (coordLinear_isL2 (n := n) T₀ V hσ t₁) (coordLinear_isL2 (n :=
        n) T₀ V hσ t₂)
    have hinner_int := fun (t₁ : Fin n) (ω : Fin n → TensorIdx d) =>
      isLebInt_congr (isLebInt_finset_sum Finset.univ
        (fun t₂ y => coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
          coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s)) * obsDens T₀ σ ω y)
        fun t₂ _ => hpair_int t₁ t₂ ω)
        fun y => (Finset.sum_mul _ _ _).symm
    have houter_int := fun (ω : Fin n → TensorIdx d) =>
      isLebInt_congr (isLebInt_finset_sum Finset.univ
        (fun t₁ y => (∑ t₂ : Fin n, coordLinear (n := n) T₀ V t₁ (fun s => (ω s, y s)) *
          coordLinear (n := n) T₀ V t₂ (fun s => (ω s, y s))) * obsDens T₀ σ ω y)
        fun t₁ _ => hinner_int t₁ ω)
        fun y => (Finset.sum_mul _ _ _).symm
    calc var T₀ σ (oracleEst r T₀ I n)
        = expect T₀ σ (fun z => ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n, ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) := by
          unfold var
          refine expect_congr T₀ σ fun z => ?_
          rw [hmean0]
          dsimp only [oracleEst]
          have hsub : frobInner T₀ I + ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n,
            coordLinear T₀ V t z - frobInner T₀ I =
              ((dStar d : ℝ) / (n : ℝ)) * ∑ t : Fin n, coordLinear T₀ V t z := by ring
          rw [hsub, mul_pow, sq (∑ t : Fin n, coordLinear T₀ V t z), Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun t₁ _ => Finset.mul_sum _ _ _
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            expect T₀ σ (fun z =>
              ∑ t₁ : Fin n, ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) :=
          expect_smul T₀ σ _
            (f := fun z =>
              ∑ t₁ : Fin n, ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) houter_int
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n,
              expect T₀ σ (fun z => ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) :=
              by
          rw [expect_finset_sum T₀ σ Finset.univ
            (fun t₁ z => ∑ t₂ : Fin n, coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z)
            fun t₁ _ => hinner_int t₁]
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n, ∑ t₂ : Fin n,
              expect T₀ σ (fun z => coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z) := by
          congr 1; refine Finset.sum_congr rfl fun t₁ _ => ?_
          exact expect_finset_sum T₀ σ Finset.univ
            (fun t₂ z => coordLinear T₀ V t₁ z * coordLinear T₀ V t₂ z)
            fun t₂ _ => hpair_int t₁ t₂
      _ = ((dStar d : ℝ) / (n : ℝ)) ^ 2 *
            ∑ t₁ : Fin n, ((dStar d : ℝ)⁻¹ * (σ ^ 2 * frobNormSq V)) := by
          congr 1; refine Finset.sum_congr rfl fun t₁ _ => ?_
          simp_rw [expect_coordLinear_mul hn hd T₀ V hσ]
          rw [Finset.sum_ite_eq Finset.univ t₁]
          simp
      _ = (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq V := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hdStar_pos.ne', hn_pos.ne']

/-! ### `ℤ/2 × ℤ/2` Parity-Jet Algebra, Corrected Polynomial Surface, and Part II
Curvature-Tightened Bhattacharyya CRLB -/

/-- Sign encoding of `Bool`: `true ↦ +1`, `false ↦ -1`. -/
def bSgn (b : Bool) : ℝ := if b then 1 else -1

lemma sum_bSgn : ∑ b : Bool, bSgn b = 0 := by simp [bSgn]

lemma sum_bSgn_sq : ∑ b : Bool, bSgn b ^ 2 = 2 := by simp [bSgn]

/-- Even-even `ℤ/2 × ℤ/2` parity average of `f` at step `h`. -/
noncomputable def p00 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h + f h (-h) + f (-h) h + f (-h) (-h)) / 4
/-- Odd-even `ℤ/2 × ℤ/2` parity average of `f` at step `h`. -/
noncomputable def p10 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h + f h (-h) - f (-h) h - f (-h) (-h)) / 4
/-- Even-odd `ℤ/2 × ℤ/2` parity average of `f` at step `h`. -/
noncomputable def p01 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h - f h (-h) + f (-h) h - f (-h) (-h)) / 4
/-- Odd-odd `ℤ/2 × ℤ/2` parity average of `f` at step `h`. -/
noncomputable def p11 (f : ℝ → ℝ → ℝ) (h : ℝ) : ℝ := (f h h - f h (-h) - f (-h) h + f (-h) (-h)) / 4

lemma parity_reconstruct (f : ℝ → ℝ → ℝ) (h : ℝ) (b₁ b₂ : Bool) :
    f (bSgn b₁ * h) (bSgn b₂ * h) =
      p00 f h + bSgn b₁ * p10 f h + bSgn b₂ * p01 f h + (bSgn b₁ * bSgn b₂) * p11 f h := by
  cases b₁ <;> cases b₂ <;> simp [bSgn, p00, p10, p01, p11] <;> ring

lemma p00_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p00 (fun s t => f s t * g s t) h =
      p00 f h * p00 g h + p10 f h * p10 g h + p01 f h * p01 g h + p11 f h * p11 g h := by
  unfold p00 p10 p01 p11; ring

lemma p10_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p10 (fun s t => f s t * g s t) h =
      p00 f h * p10 g h + p10 f h * p00 g h + p01 f h * p11 g h + p11 f h * p01 g h := by
  unfold p00 p10 p01 p11; ring

lemma p01_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p01 (fun s t => f s t * g s t) h =
      p00 f h * p01 g h + p01 f h * p00 g h + p10 f h * p11 g h + p11 f h * p10 g h := by
  unfold p00 p10 p01 p11; ring

lemma p11_mul (f g : ℝ → ℝ → ℝ) (h : ℝ) :
    p11 (fun s t => f s t * g s t) h =
      p00 f h * p11 g h + p11 f h * p00 g h + p10 f h * p01 g h + p01 f h * p10 g h := by
  unfold p00 p10 p01 p11; ring

/-- Exact parity-jet predicate for a 2-parameter function `f(s, t)` around `(0, 0)`. -/
def HasParityJet (f : ℝ → ℝ → ℝ) (c₀ c₁₀ c₀₁ c₁₁ : ℝ) : Prop :=
  ∃ M ≥ 0, ∀ h : ℝ, |h| ≤ 1 →
    |p00 f h - c₀| ≤ M * h ^ 2 ∧
    |p10 f h - h * c₁₀| ≤ M * |h| ^ 3 ∧
    |p01 f h - h * c₀₁| ≤ M * |h| ^ 3 ∧
    |p11 f h - h ^ 2 * c₁₁| ≤ M * h ^ 4

lemma hasParityJet_affine_bilinear (a b c e : ℝ) :
    HasParityJet (fun s t => a + s * b + t * c + s * t * e) a b c e := by
  refine ⟨0, le_rfl, fun h _ => ?_⟩
  have h00 : p00 (fun s t => a + s * b + t * c + s * t * e) h - a = 0 := by unfold p00; ring
  have h10 : p10 (fun s t => a + s * b + t * c + s * t * e) h - h * b = 0 := by unfold p10; ring
  have h01 : p01 (fun s t => a + s * b + t * c + s * t * e) h - h * c = 0 := by unfold p01; ring
  have h11 : p11 (fun s t => a + s * b + t * c + s * t * e) h - h ^ 2 * e = 0 := by unfold p11; ring
  rw [h00, h10, h01, h11]; simp

lemma hasParityJet_add {f g : ℝ → ℝ → ℝ} {a₀ a₁₀ a₀₁ a₁₁ b₀ b₁₀ b₀₁ b₁₁ : ℝ}
    (hf : HasParityJet f a₀ a₁₀ a₀₁ a₁₁) (hg : HasParityJet g b₀ b₁₀ b₀₁ b₁₁) :
    HasParityJet (fun s t => f s t + g s t) (a₀ + b₀) (a₁₀ + b₁₀) (a₀₁ + b₀₁) (a₁₁ + b₁₁) := by
  rcases hf with ⟨Mf, hMf, hfb⟩
  rcases hg with ⟨Mg, hMg, hgb⟩
  refine ⟨Mf + Mg, by linarith, fun h hh => ?_⟩
  rcases hfb h hh with ⟨hf00, hf10, hf01, hf11⟩
  rcases hgb h hh with ⟨hg00, hg10, hg01, hg11⟩
  have h00 : p00 (fun s t => f s t + g s t) h - (a₀ + b₀) = (p00 f h - a₀) + (p00 g h - b₀) := by
    unfold p00; ring
  have h10 : p10 (fun s t => f s t + g s t) h - h * (a₁₀ + b₁₀) =
      (p10 f h - h * a₁₀) + (p10 g h - h * b₁₀) := by unfold p10; ring
  have h01 : p01 (fun s t => f s t + g s t) h - h * (a₀₁ + b₀₁) =
      (p01 f h - h * a₀₁) + (p01 g h - h * b₀₁) := by unfold p01; ring
  have h11 : p11 (fun s t => f s t + g s t) h - h ^ 2 * (a₁₁ + b₁₁) =
      (p11 f h - h ^ 2 * a₁₁) + (p11 g h - h ^ 2 * b₁₁) := by unfold p11; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00]
    calc |(p00 f h - a₀) + (p00 g h - b₀)|
        ≤ |p00 f h - a₀| + |p00 g h - b₀| := abs_add_le _ _
      _ ≤ (Mf + Mg) * h ^ 2 := by linarith
  · rw [h10]
    calc |(p10 f h - h * a₁₀) + (p10 g h - h * b₁₀)|
        ≤ |p10 f h - h * a₁₀| + |p10 g h - h * b₁₀| := abs_add_le _ _
      _ ≤ (Mf + Mg) * |h| ^ 3 := by linarith
  · rw [h01]
    calc |(p01 f h - h * a₀₁) + (p01 g h - h * b₀₁)|
        ≤ |p01 f h - h * a₀₁| + |p01 g h - h * b₀₁| := abs_add_le _ _
      _ ≤ (Mf + Mg) * |h| ^ 3 := by linarith
  · rw [h11]
    calc |(p11 f h - h ^ 2 * a₁₁) + (p11 g h - h ^ 2 * b₁₁)|
        ≤ |p11 f h - h ^ 2 * a₁₁| + |p11 g h - h ^ 2 * b₁₁| := abs_add_le _ _
      _ ≤ (Mf + Mg) * h ^ 4 := by linarith

lemma hasParityJet_mul {f g : ℝ → ℝ → ℝ} {a₀ a₁₀ a₀₁ a₁₁ b₀ b₁₀ b₀₁ b₁₁ : ℝ}
    (hf : HasParityJet f a₀ a₁₀ a₀₁ a₁₁) (hg : HasParityJet g b₀ b₁₀ b₀₁ b₁₁) :
    HasParityJet (fun s t => f s t * g s t)
      (a₀ * b₀)
      (a₀ * b₁₀ + a₁₀ * b₀)
      (a₀ * b₀₁ + a₀₁ * b₀)
      (a₀ * b₁₁ + a₁₁ * b₀ + a₁₀ * b₀₁ + a₀₁ * b₁₀) := by
  rcases hf with ⟨Mf, hMf, hfb⟩
  rcases hg with ⟨Mg, hMg, hgb⟩
  let A0 := |a₀| + Mf
  let A10 := |a₁₀| + Mf
  let A01 := |a₀₁| + Mf
  let A11 := |a₁₁| + Mf
  let B0 := |b₀| + Mg
  let B10 := |b₁₀| + Mg
  let B01 := |b₀₁| + Mg
  let B11 := |b₁₁| + Mg
  let M1 : ℝ := Mf * B0 + |a₀| * Mg + A10 * B10 + A01 * B01 + A11 * B11
  let M2 : ℝ := Mf * B10 + |a₀| * Mg + Mf * B0 + |a₁₀| * Mg + A01 * B11 + A11 * B01
  let M3 : ℝ := Mf * B01 + |a₀| * Mg + Mf * B0 + |a₀₁| * Mg + A10 * B11 + A11 * B10
  let M4 : ℝ :=
    Mf * B11 + |a₀| * Mg + Mf * B0 + |a₁₁| * Mg + Mf * B01 + |a₁₀| * Mg + Mf * B10 + |a₀₁| * Mg
  let M : ℝ := M1 + M2 + M3 + M4
  have hM1_nn : 0 ≤ M1 := by positivity
  have hM2_nn : 0 ≤ M2 := by positivity
  have hM3_nn : 0 ≤ M3 := by positivity
  have hM4_nn : 0 ≤ M4 := by positivity
  have hM_nn : 0 ≤ M := by dsimp only [M]; linarith
  refine ⟨M, hM_nn, fun h hh => ?_⟩
  rcases hfb h hh with ⟨hf00, hf10, hf01, hf11⟩
  rcases hgb h hh with ⟨hg00, hg10, hg01, hg11⟩
  have hh_nn : 0 ≤ |h| := abs_nonneg h
  have hh2_le1 : h ^ 2 ≤ 1 := by
    have h1 : |h| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hh_nn hh 2
    simpa [sq_abs] using h1
  have hh2_eq : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
  have hh4_eq : h ^ 4 = |h| ^ 4 := by
    have : h ^ 4 = (h ^ 2) ^ 2 := by ring
    rw [this, hh2_eq]; ring
  have hpow3_le1 : |h| ^ 3 ≤ |h| := by
    calc |h| ^ 3 = |h| * h ^ 2 := by rw [hh2_eq]; ring
      _ ≤ |h| * 1 := mul_le_mul_of_nonneg_left hh2_le1 hh_nn
      _ = |h| := mul_one _
  have hpow4_le2 : h ^ 4 ≤ h ^ 2 := by
    calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
      _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hh2_le1 (sq_nonneg h)
      _ = h ^ 2 := mul_one _
  have hA0_b : |p00 f h| ≤ A0 := by
    have htri := abs_add_le (p00 f h - a₀) a₀
    rw [sub_add_cancel] at htri
    calc |p00 f h| ≤ Mf * h ^ 2 + |a₀| := by linarith
      _ ≤ Mf * 1 + |a₀| := add_le_add (mul_le_mul_of_nonneg_left hh2_le1 hMf) le_rfl
      _ = A0 := by dsimp only [A0]; ring
  have hB0_b : |p00 g h| ≤ B0 := by
    have htri := abs_add_le (p00 g h - b₀) b₀
    rw [sub_add_cancel] at htri
    calc |p00 g h| ≤ Mg * h ^ 2 + |b₀| := by linarith
      _ ≤ Mg * 1 + |b₀| := add_le_add (mul_le_mul_of_nonneg_left hh2_le1 hMg) le_rfl
      _ = B0 := by dsimp only [B0]; ring
  have hA10_b : |p10 f h| ≤ A10 * |h| := by
    have htri := abs_add_le (p10 f h - h * a₁₀) (h * a₁₀)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p10 f h| ≤ Mf * |h| ^ 3 + |h| * |a₁₀| := by linarith
      _ ≤ Mf * |h| + |h| * |a₁₀| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMf) le_rfl
      _ = A10 * |h| := by dsimp only [A10]; ring
  have hB10_b : |p10 g h| ≤ B10 * |h| := by
    have htri := abs_add_le (p10 g h - h * b₁₀) (h * b₁₀)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p10 g h| ≤ Mg * |h| ^ 3 + |h| * |b₁₀| := by linarith
      _ ≤ Mg * |h| + |h| * |b₁₀| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMg) le_rfl
      _ = B10 * |h| := by dsimp only [B10]; ring
  have hA01_b : |p01 f h| ≤ A01 * |h| := by
    have htri := abs_add_le (p01 f h - h * a₀₁) (h * a₀₁)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p01 f h| ≤ Mf * |h| ^ 3 + |h| * |a₀₁| := by linarith
      _ ≤ Mf * |h| + |h| * |a₀₁| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMf) le_rfl
      _ = A01 * |h| := by dsimp only [A01]; ring
  have hB01_b : |p01 g h| ≤ B01 * |h| := by
    have htri := abs_add_le (p01 g h - h * b₀₁) (h * b₀₁)
    rw [sub_add_cancel, abs_mul] at htri
    calc |p01 g h| ≤ Mg * |h| ^ 3 + |h| * |b₀₁| := by linarith
      _ ≤ Mg * |h| + |h| * |b₀₁| := add_le_add (mul_le_mul_of_nonneg_left hpow3_le1 hMg) le_rfl
      _ = B01 * |h| := by dsimp only [B01]; ring
  have hA11_b : |p11 f h| ≤ A11 * h ^ 2 := by
    have htri := abs_add_le (p11 f h - h ^ 2 * a₁₁) (h ^ 2 * a₁₁)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (sq_nonneg h)] at htri
    calc |p11 f h| ≤ Mf * h ^ 4 + h ^ 2 * |a₁₁| := by linarith
      _ ≤ Mf * h ^ 2 + h ^ 2 * |a₁₁| := add_le_add (mul_le_mul_of_nonneg_left hpow4_le2 hMf) le_rfl
      _ = A11 * h ^ 2 := by dsimp only [A11]; ring
  have hB11_b : |p11 g h| ≤ B11 * h ^ 2 := by
    have htri := abs_add_le (p11 g h - h ^ 2 * b₁₁) (h ^ 2 * b₁₁)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (sq_nonneg h)] at htri
    calc |p11 g h| ≤ Mg * h ^ 4 + h ^ 2 * |b₁₁| := by linarith
      _ ≤ Mg * h ^ 2 + h ^ 2 * |b₁₁| := add_le_add (mul_le_mul_of_nonneg_left hpow4_le2 hMg) le_rfl
      _ = B11 * h ^ 2 := by dsimp only [B11]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- p00
    rw [p00_mul]
    have hsplit : p00 f h * p00 g h + p10 f h * p10 g h + p01 f h * p01 g h +
      p11 f h * p11 g h - a₀ * b₀ =
        (p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) +
        p10 f h * p10 g h + p01 f h * p01 g h + p11 f h * p11 g h := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p00 g h| ≤ Mf * B0 * h ^ 2 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p00 g h| ≤ (Mf * h ^ 2) * B0 :=
            mul_le_mul hf00 hB0_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B0 * h ^ 2 := by ring
    have ht2 : |a₀ * (p00 g h - b₀)| ≤ |a₀| * Mg * h ^ 2 := by
      rw [abs_mul]
      calc |a₀| * |p00 g h - b₀| ≤ |a₀| * (Mg * h ^ 2) :=
        mul_le_mul_of_nonneg_left hg00 (abs_nonneg a₀)
        _ = |a₀| * Mg * h ^ 2 := by ring
    have ht3 : |p10 f h * p10 g h| ≤ A10 * B10 * h ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul hA10_b hB10_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
      calc |p10 f h| * |p10 g h| ≤ (A10 * |h|) * (B10 * |h|) := this
        _ = A10 * B10 * h ^ 2 := by rw [hh2_eq]; ring
    have ht4 : |p01 f h * p01 g h| ≤ A01 * B01 * h ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul hA01_b hB01_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
      calc |p01 f h| * |p01 g h| ≤ (A01 * |h|) * (B01 * |h|) := this
        _ = A01 * B01 * h ^ 2 := by rw [hh2_eq]; ring
    have ht5 : |p11 f h * p11 g h| ≤ A11 * B11 * h ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul hA11_b hB11_b (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg h))
      calc |p11 f h| * |p11 g h| ≤ (A11 * h ^ 2) * (B11 * h ^ 2) := this
        _ = A11 * B11 * h ^ 4 := by ring
        _ ≤ A11 * B11 * h ^ 2 := mul_le_mul_of_nonneg_left hpow4_le2 (by positivity)
    have htri : |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) +
        p10 f h * p10 g h + p01 f h * p01 g h + p11 f h * p11 g h| ≤
        |(p00 f h - a₀) * p00 g h| + |a₀ * (p00 g h - b₀)| +
        |p10 f h * p10 g h| + |p01 f h * p01 g h| + |p11 f h * p11 g h| := by
      calc _ ≤
        |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) + p10 f h * p10 g h + p01 f h * p01 g h| +
              |p11 f h * p11 g h| := abs_add_le _ _
        _ ≤ |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) + p10 f h * p10 g h| +
              |p01 f h * p01 g h| + |p11 f h * p11 g h| := by
                linarith [abs_add_le ((p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀) +
                p10 f h * p10 g h) (p01 f h * p01 g h)]
        _ ≤ |(p00 f h - a₀) * p00 g h + a₀ * (p00 g h - b₀)| + |p10 f h * p10 g h| +
              |p01 f h * p01 g h| + |p11 f h * p11 g h| := by
                linarith [abs_add_le ((p00 f h - a₀) * p00 g h +
                a₀ * (p00 g h - b₀)) (p10 f h * p10 g h)]
        _ ≤ _ := by linarith [abs_add_le ((p00 f h - a₀) * p00 g h) (a₀ * (p00 g h - b₀))]
    have hM1 : Mf * B0 + |a₀| * Mg + A10 * B10 + A01 * B01 + A11 * B11 ≤ M := by
      change M1 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM1 (sq_nonneg h)
    linarith
  · -- p10
    rw [p10_mul]
    have hsplit : p00 f h * p10 g h + p10 f h * p00 g h + p01 f h * p11 g h + p11 f h * p01 g h -
        h * (a₀ * b₁₀ + a₁₀ * b₀) =
        (p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) +
        (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀) +
        p01 f h * p11 g h + p11 f h * p01 g h := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p10 g h| ≤ Mf * B10 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p10 g h| ≤ (Mf * h ^ 2) * (B10 * |h|) :=
            mul_le_mul hf00 hB10_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B10 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht2 : |a₀ * (p10 g h - h * b₁₀)| ≤ |a₀| * Mg * |h| ^ 3 := by
      rw [abs_mul]
      calc |a₀| * |p10 g h - h * b₁₀| ≤ |a₀| * (Mg * |h| ^ 3) :=
        mul_le_mul_of_nonneg_left hg10 (abs_nonneg a₀)
        _ = |a₀| * Mg * |h| ^ 3 := by ring
    have ht3 : |(p10 f h - h * a₁₀) * p00 g h| ≤ Mf * B0 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p10 f h - h * a₁₀| * |p00 g h| ≤ (Mf * |h| ^ 3) * B0 :=
            mul_le_mul hf10 hB0_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B0 * |h| ^ 3 := by ring
    have ht4 : |(h * a₁₀) * (p00 g h - b₀)| ≤ |a₁₀| * Mg * |h| ^ 3 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₁₀| * |p00 g h - b₀| ≤ (|h| * |a₁₀|) * (Mg * h ^ 2) :=
            mul_le_mul_of_nonneg_left hg00 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₁₀| * Mg * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht5 : |p01 f h * p11 g h| ≤ A01 * B11 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p01 f h| * |p11 g h| ≤ (A01 * |h|) * (B11 * h ^ 2) :=
            mul_le_mul hA01_b hB11_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
        _ = A01 * B11 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht6 : |p11 f h * p01 g h| ≤ A11 * B01 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p11 f h| * |p01 g h| ≤ (A11 * h ^ 2) * (B01 * |h|) :=
            mul_le_mul hA11_b hB01_b (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg h))
        _ = A11 * B01 * |h| ^ 3 := by rw [hh2_eq]; ring
    have htri : |(p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) +
        (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀) +
        p01 f h * p11 g h + p11 f h * p01 g h| ≤
        |(p00 f h - a₀) * p10 g h| + |a₀ * (p10 g h - h * b₁₀)| +
        |(p10 f h - h * a₁₀) * p00 g h| + |(h * a₁₀) * (p00 g h - b₀)| +
        |p01 f h * p11 g h| + |p11 f h * p01 g h| := by
      linarith [abs_add_le ((p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) +
        (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀) +
        p01 f h * p11 g h) (p11 f h * p01 g h),
        abs_add_le ((p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) +
          (p10 f h - h * a₁₀) * p00 g h + (h * a₁₀) * (p00 g h - b₀)) (p01 f h * p11 g h),
        abs_add_le ((p00 f h - a₀) * p10 g h + a₀ * (p10 g h - h * b₁₀) +
          (p10 f h - h * a₁₀) * p00 g h) ((h * a₁₀) * (p00 g h - b₀)),
        abs_add_le ((p00 f h - a₀) * p10 g h +
          a₀ * (p10 g h - h * b₁₀)) ((p10 f h - h * a₁₀) * p00 g h),
        abs_add_le ((p00 f h - a₀) * p10 g h) (a₀ * (p10 g h - h * b₁₀))]
    have hM2 : Mf * B10 + |a₀| * Mg + Mf * B0 + |a₁₀| * Mg + A01 * B11 + A11 * B01 ≤ M := by
      change M2 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM2 (pow_nonneg hh_nn 3)
    linarith
  · -- p01
    rw [p01_mul]
    have hsplit : p00 f h * p01 g h + p01 f h * p00 g h + p10 f h * p11 g h + p11 f h * p10 g h -
        h * (a₀ * b₀₁ + a₀₁ * b₀) =
        (p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀) +
        p10 f h * p11 g h + p11 f h * p10 g h := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p01 g h| ≤ Mf * B01 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p01 g h| ≤ (Mf * h ^ 2) * (B01 * |h|) :=
            mul_le_mul hf00 hB01_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B01 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht2 : |a₀ * (p01 g h - h * b₀₁)| ≤ |a₀| * Mg * |h| ^ 3 := by
      rw [abs_mul]
      calc |a₀| * |p01 g h - h * b₀₁| ≤ |a₀| * (Mg * |h| ^ 3) :=
        mul_le_mul_of_nonneg_left hg01 (abs_nonneg a₀)
        _ = |a₀| * Mg * |h| ^ 3 := by ring
    have ht3 : |(p01 f h - h * a₀₁) * p00 g h| ≤ Mf * B0 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p01 f h - h * a₀₁| * |p00 g h| ≤ (Mf * |h| ^ 3) * B0 :=
            mul_le_mul hf01 hB0_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B0 * |h| ^ 3 := by ring
    have ht4 : |(h * a₀₁) * (p00 g h - b₀)| ≤ |a₀₁| * Mg * |h| ^ 3 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₀₁| * |p00 g h - b₀| ≤ (|h| * |a₀₁|) * (Mg * h ^ 2) :=
            mul_le_mul_of_nonneg_left hg00 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₀₁| * Mg * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht5 : |p10 f h * p11 g h| ≤ A10 * B11 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p10 f h| * |p11 g h| ≤ (A10 * |h|) * (B11 * h ^ 2) :=
            mul_le_mul hA10_b hB11_b (abs_nonneg _) (mul_nonneg (by positivity) hh_nn)
        _ = A10 * B11 * |h| ^ 3 := by rw [hh2_eq]; ring
    have ht6 : |p11 f h * p10 g h| ≤ A11 * B10 * |h| ^ 3 := by
      rw [abs_mul]
      calc |p11 f h| * |p10 g h| ≤ (A11 * h ^ 2) * (B10 * |h|) :=
            mul_le_mul hA11_b hB10_b (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg h))
        _ = A11 * B10 * |h| ^ 3 := by rw [hh2_eq]; ring
    have htri : |(p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀) +
        p10 f h * p11 g h + p11 f h * p10 g h| ≤
        |(p00 f h - a₀) * p01 g h| + |a₀ * (p01 g h - h * b₀₁)| +
        |(p01 f h - h * a₀₁) * p00 g h| + |(h * a₀₁) * (p00 g h - b₀)| +
        |p10 f h * p11 g h| + |p11 f h * p10 g h| := by
      linarith [abs_add_le ((p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀) +
        p10 f h * p11 g h) (p11 f h * p10 g h),
        abs_add_le ((p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) +
          (p01 f h - h * a₀₁) * p00 g h + (h * a₀₁) * (p00 g h - b₀)) (p10 f h * p11 g h),
        abs_add_le ((p00 f h - a₀) * p01 g h + a₀ * (p01 g h - h * b₀₁) +
          (p01 f h - h * a₀₁) * p00 g h) ((h * a₀₁) * (p00 g h - b₀)),
        abs_add_le ((p00 f h - a₀) * p01 g h +
          a₀ * (p01 g h - h * b₀₁)) ((p01 f h - h * a₀₁) * p00 g h),
        abs_add_le ((p00 f h - a₀) * p01 g h) (a₀ * (p01 g h - h * b₀₁))]
    have hM3 : Mf * B01 + |a₀| * Mg + Mf * B0 + |a₀₁| * Mg + A10 * B11 + A11 * B10 ≤ M := by
      change M3 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM3 (pow_nonneg hh_nn 3)
    linarith
  · -- p11
    rw [p11_mul]
    have hsplit : p00 f h * p11 g h + p11 f h * p00 g h + p10 f h * p01 g h + p01 f h * p10 g h -
        h ^ 2 * (a₀ * b₁₁ + a₁₁ * b₀ + a₁₀ * b₀₁ + a₀₁ * b₁₀) =
        (p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
        (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) +
        (p10 f h - h * a₁₀) * p01 g h + (h * a₁₀) * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p10 g h + (h * a₀₁) * (p10 g h - h * b₁₀) := by ring
    rw [hsplit]
    have ht1 : |(p00 f h - a₀) * p11 g h| ≤ Mf * B11 * h ^ 4 := by
      rw [abs_mul]
      calc |p00 f h - a₀| * |p11 g h| ≤ (Mf * h ^ 2) * (B11 * h ^ 2) :=
            mul_le_mul hf00 hB11_b (abs_nonneg _) (mul_nonneg hMf (sq_nonneg h))
        _ = Mf * B11 * h ^ 4 := by ring
    have ht2 : |a₀ * (p11 g h - h ^ 2 * b₁₁)| ≤ |a₀| * Mg * h ^ 4 := by
      rw [abs_mul]
      calc |a₀| * |p11 g h - h ^ 2 * b₁₁| ≤ |a₀| * (Mg * h ^ 4) :=
        mul_le_mul_of_nonneg_left hg11 (abs_nonneg a₀)
        _ = |a₀| * Mg * h ^ 4 := by ring
    have ht3 : |(p11 f h - h ^ 2 * a₁₁) * p00 g h| ≤ Mf * B0 * h ^ 4 := by
      rw [abs_mul]
      calc |p11 f h - h ^ 2 * a₁₁| * |p00 g h| ≤ (Mf * h ^ 4) * B0 :=
            mul_le_mul hf11 hB0_b (abs_nonneg _) (mul_nonneg hMf (by positivity))
        _ = Mf * B0 * h ^ 4 := by ring
    have ht4 : |(h ^ 2 * a₁₁) * (p00 g h - b₀)| ≤ |a₁₁| * Mg * h ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
      calc h ^ 2 * |a₁₁| * |p00 g h - b₀| ≤ (h ^ 2 * |a₁₁|) * (Mg * h ^ 2) :=
            mul_le_mul_of_nonneg_left hg00 (mul_nonneg (sq_nonneg h) (abs_nonneg _))
        _ = |a₁₁| * Mg * h ^ 4 := by ring
    have ht5 : |(p10 f h - h * a₁₀) * p01 g h| ≤ Mf * B01 * h ^ 4 := by
      rw [abs_mul]
      calc |p10 f h - h * a₁₀| * |p01 g h| ≤ (Mf * |h| ^ 3) * (B01 * |h|) :=
            mul_le_mul hf10 hB01_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B01 * h ^ 4 := by rw [hh4_eq]; ring
    have ht6 : |(h * a₁₀) * (p01 g h - h * b₀₁)| ≤ |a₁₀| * Mg * h ^ 4 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₁₀| * |p01 g h - h * b₀₁| ≤ (|h| * |a₁₀|) * (Mg * |h| ^ 3) :=
            mul_le_mul_of_nonneg_left hg01 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₁₀| * Mg * h ^ 4 := by rw [hh4_eq]; ring
    have ht7 : |(p01 f h - h * a₀₁) * p10 g h| ≤ Mf * B10 * h ^ 4 := by
      rw [abs_mul]
      calc |p01 f h - h * a₀₁| * |p10 g h| ≤ (Mf * |h| ^ 3) * (B10 * |h|) :=
            mul_le_mul hf01 hB10_b (abs_nonneg _) (mul_nonneg hMf (pow_nonneg hh_nn 3))
        _ = Mf * B10 * h ^ 4 := by rw [hh4_eq]; ring
    have ht8 : |(h * a₀₁) * (p10 g h - h * b₁₀)| ≤ |a₀₁| * Mg * h ^ 4 := by
      rw [abs_mul, abs_mul]
      calc |h| * |a₀₁| * |p10 g h - h * b₁₀| ≤ (|h| * |a₀₁|) * (Mg * |h| ^ 3) :=
            mul_le_mul_of_nonneg_left hg10 (mul_nonneg hh_nn (abs_nonneg _))
        _ = |a₀₁| * Mg * h ^ 4 := by rw [hh4_eq]; ring
    have htri : |(p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
        (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) +
        (p10 f h - h * a₁₀) * p01 g h + (h * a₁₀) * (p01 g h - h * b₀₁) +
        (p01 f h - h * a₀₁) * p10 g h + (h * a₀₁) * (p10 g h - h * b₁₀)| ≤
        |(p00 f h - a₀) * p11 g h| + |a₀ * (p11 g h - h ^ 2 * b₁₁)| +
        |(p11 f h - h ^ 2 * a₁₁) * p00 g h| + |(h ^ 2 * a₁₁) * (p00 g h - b₀)| +
        |(p10 f h - h * a₁₀) * p01 g h| + |(h * a₁₀) * (p01 g h - h * b₀₁)| +
        |(p01 f h - h * a₀₁) * p10 g h| + |(h * a₀₁) * (p10 g h - h * b₁₀)| := by
      linarith [
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
          (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) +
          (p10 f h - h * a₁₀) * p01 g h + (h * a₁₀) * (p01 g h - h * b₀₁) +
          (p01 f h - h * a₀₁) * p10 g h) ((h * a₀₁) * (p10 g h - h * b₁₀)),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
          (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) +
          (p10 f h - h * a₁₀) * p01 g h +
          (h * a₁₀) * (p01 g h - h * b₀₁)) ((p01 f h - h * a₀₁) * p10 g h),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
          (p11 f h - h ^ 2 * a₁₁) * p00 g h + (h ^ 2 * a₁₁) * (p00 g h - b₀) +
          (p10 f h - h * a₁₀) * p01 g h) ((h * a₁₀) * (p01 g h - h * b₀₁)),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
          (p11 f h - h ^ 2 * a₁₁) * p00 g h +
          (h ^ 2 * a₁₁) * (p00 g h - b₀)) ((p10 f h - h * a₁₀) * p01 g h),
        abs_add_le ((p00 f h - a₀) * p11 g h + a₀ * (p11 g h - h ^ 2 * b₁₁) +
          (p11 f h - h ^ 2 * a₁₁) * p00 g h) ((h ^ 2 * a₁₁) * (p00 g h - b₀)),
        abs_add_le ((p00 f h - a₀) * p11 g h +
          a₀ * (p11 g h - h ^ 2 * b₁₁)) ((p11 f h - h ^ 2 * a₁₁) * p00 g h),
        abs_add_le ((p00 f h - a₀) * p11 g h) (a₀ * (p11 g h - h ^ 2 * b₁₁))]
    have hM4 : Mf * B11 + |a₀| * Mg + Mf * B0 + |a₁₁| * Mg + Mf * B01 + |a₁₀| * Mg + Mf * B10 +
      |a₀₁| * Mg ≤ M := by
      change M4 ≤ M1 + M2 + M3 + M4; linarith
    have hle := mul_le_mul_of_nonneg_right hM4 (by positivity : 0 ≤ h ^ 4)
    linarith


end IntrinsicCRLB
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
