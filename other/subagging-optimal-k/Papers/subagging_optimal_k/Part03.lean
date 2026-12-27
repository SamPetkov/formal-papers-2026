module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator
Subagging",
Hexagon 2612.01042v1 (9 December 2026), https://hexagonmath.org/2612.01042v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subagging-optimal-k-lean/tree/fbb1cfba74831159484aba0ef6ad7c68fb8976ab
-/

public import Papers.subagging_optimal_k.Part02

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 3)

Part 3 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

/-- Helper for `rInt_swap`: diagonal double Riemann sum converges to the iterated `rInt`. -/
lemma tendsto_diagSum_rInt {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    Tendsto (fun N : ℕ =>
      ((b - a) / (N : ℝ)) * ((d - c) / (N : ℝ)) *
        ∑ i : Fin N, ∑ j : Fin N,
          F (a + (((i : ℝ) + 1 / 2) / (N : ℝ)) * (b - a),
             c + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (d - c)))
      atTop (𝓝 (rInt a b (fun x => rInt c d (fun y => F (x, y))))) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hF)
  have hc1 : ContinuousOn (fun x => rInt c d (fun y => F (x, y))) (Set.Icc a b) :=
    continuousOn_rInt_param hab hcd hF
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdc0 : 0 ≤ d - c := sub_nonneg.mpr hcd
  have harea_pos : 0 < (b - a) * (d - c) + 1 := by
    have : 0 ≤ (b - a) * (d - c) := mul_nonneg hba0 hdc0
    linarith
  let S : ℕ → ℝ := fun N =>
    ((b - a) / (N : ℝ)) * ((d - c) / (N : ℝ)) *
      ∑ i : Fin N, ∑ j : Fin N,
        F (a + (((i : ℝ) + 1 / 2) / (N : ℝ)) * (b - a),
           c + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (d - c))
  have hdiff : Tendsto (fun N => unifSum (fun x => rInt c d (fun y => F (x, y))) a b N - S N)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := huc (ε / (2 * ((b - a) * (d - c) + 1))) (by positivity)
    let N₀ := Nat.ceil ((d - c) / (δ / 2)) + 1
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_le : (d - c) / (N : ℝ) ≤ δ / 2 := by
      have h1 : (d - c) / (δ / 2) ≤ (N : ℝ) := by
        have := Nat.le_ceil ((d - c) / (δ / 2))
        have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        dsimp [N₀] at hN'; push_cast at hN'; linarith
      rw [div_le_iff₀ hNpos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp h1
      linarith
    have hinner : ∀ x ∈ Set.Icc a b,
        |rInt c d (fun y => F (x, y)) - unifSum (fun y => F (x, y)) c d N|
          ≤ (ε / (2 * ((b - a) * (d - c) + 1))) * (d - c) := by
      intro x hx
      have hfx : ContinuousOn (fun y => F (x, y)) (Set.Icc c d) :=
        hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
      have hucx : ∀ y₁ ∈ Set.Icc c d, ∀ y₂ ∈ Set.Icc c d,
          |y₁ - y₂| ≤ δ / 2 → |F (x, y₁) - F (x, y₂)| ≤ ε / (2 * ((b - a) * (d - c) + 1)) := by
        intro y₁ hy₁ y₂ hy₂ hy12
        have hpair : dist (x, y₁) (x, y₂) < δ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδpos (by linarith)
        exact le_of_lt (by simpa [Real.dist_eq] using hδ (x, y₁) ⟨hx, hy₁⟩ (x, y₂) ⟨hx, hy₂⟩ hpair)
      have hmul_tendsto : Tendsto (fun M : ℕ => N * M) atTop atTop :=
        tendsto_atTop_atTop.mpr fun B =>
          ⟨B, fun M hM => le_trans hM (Nat.le_mul_of_pos_left M (by omega))⟩
      have hlim : Tendsto (fun M : ℕ =>
          |unifSum (fun y => F (x, y)) c d (N * M) - unifSum (fun y => F (x, y)) c d N|)
          atTop (𝓝 |rInt c d (fun y => F (x, y)) - unifSum (fun y => F (x, y)) c d N|) := by
        have hsub : Tendsto (fun M : ℕ => unifSum (fun y => F (x, y)) c d (N * M)) atTop
            (𝓝 (rInt c d (fun y => F (x, y)))) :=
          (tendsto_unifSum_rInt hcd hfx).comp hmul_tendsto
        exact (hsub.sub tendsto_const_nhds).abs
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [abs_sub_comm]
      exact unifSum_refinement_diff hcd (by positivity) (by positivity) hucx (by omega) hM hstep_le
    rw [Real.dist_eq, sub_zero]
    have heq : unifSum (fun x => rInt c d (fun y => F (x, y))) a b N - S N =
        ((b - a) / (N : ℝ)) * ∑ i : Fin N,
          (rInt c d (fun y => F (a + (((i : ℝ) + 1 / 2) / (N : ℝ)) * (b - a), y))
            - unifSum (fun y => F (a + (((i : ℝ) + 1 / 2) / (N : ℝ)) * (b - a), y)) c d N) := by
      unfold unifSum S
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_assoc]
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg hba0 (le_of_lt hNpos))]
    calc
      (b - a) / (N : ℝ) * |∑ i : Fin N, _|
          ≤ (b - a) / (N : ℝ) * ∑ i : Fin N, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (div_nonneg hba0 (le_of_lt hNpos))
      _ ≤ (b - a) / (N : ℝ) * ∑ _i : Fin N, ((ε / (2 * ((b - a) * (d - c) + 1))) * (d - c)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hinner _ ?_)
              (div_nonneg hba0 (le_of_lt hNpos))
            have hi1 : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
            have hlo : 0 ≤ ((i : ℝ) + 1 / 2) / (N : ℝ) := by positivity
            have hhi : ((i : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; linarith
            exact ⟨le_add_of_nonneg_right (mul_nonneg hlo hba0), by
              have := mul_le_mul_of_nonneg_right hhi hba0; linarith⟩
      _ = (ε / (2 * ((b - a) * (d - c) + 1))) * ((b - a) * (d - c)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
      _ < ε := by
            have hpos : 0 < 2 * ((b - a) * (d - c) + 1) := by linarith
            rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
            have hlt : (b - a) * (d - c) < 2 * ((b - a) * (d - c) + 1) := by
              have : 0 ≤ (b - a) * (d - c) := mul_nonneg hba0 hdc0
              linarith
            exact mul_lt_mul_of_pos_left hlt hε
  have hlim := (tendsto_unifSum_rInt hab hc1).sub hdiff
  simpa [S] using hlim

/-- 2D Fubini theorem for `rInt` on a compact rectangle `[a, b] × [c, d]`. -/
lemma rInt_swap {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    rInt a b (fun x => rInt c d (fun y => F (x, y)))
      = rInt c d (fun y => rInt a b (fun x => F (x, y))) := by
  have h1 := tendsto_diagSum_rInt hab hcd hF
  have hFswap : ContinuousOn (fun p : ℝ × ℝ => F (p.2, p.1)) (Set.Icc c d ×ˢ Set.Icc a b) :=
    hF.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp => ⟨hp.2, hp.1⟩
  have h2 := tendsto_diagSum_rInt hcd hab hFswap
  have h2' : Tendsto (fun N : ℕ =>
      ((b - a) / (N : ℝ)) * ((d - c) / (N : ℝ)) *
        ∑ i : Fin N, ∑ j : Fin N,
          F (a + (((i : ℝ) + 1 / 2) / (N : ℝ)) * (b - a),
             c + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (d - c)))
      atTop (𝓝 (rInt c d (fun y => rInt a b (fun x => F (x, y))))) := by
    refine h2.congr fun N => ?_
    rw [Finset.sum_comm]
    ring
  exact tendsto_nhds_unique h1 h2'

/-! ### Improper 1D Integrals on `ℝ` and 2D Fubini -/

/-- Predicate for a continuous function with convergent symmetric improper Riemann integral. -/
def HasImpInt (f : ℝ → ℝ) (I : ℝ) : Prop :=
  Continuous f ∧ Tendsto (fun R : ℝ => rInt (-R) R f) atTop (𝓝 I)

/-- Auxiliary definition `ImpIntegrable`. -/
def ImpIntegrable (f : ℝ → ℝ) : Prop := ∃ I : ℝ, HasImpInt f I

/-- Auxiliary definition `impInt`. -/
def impInt (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : ImpIntegrable f then Classical.choose h else 0

lemma hasImpInt_unique {f : ℝ → ℝ} {I J : ℝ} (hI : HasImpInt f I) (hJ : HasImpInt f J) :
    I = J :=
  tendsto_nhds_unique hI.2 hJ.2

lemma hasImpInt_impInt {f : ℝ → ℝ} (h : ImpIntegrable f) : HasImpInt f (impInt f) := by
  classical
  simp only [impInt, dite_eq_left h]
  exact Classical.choose_spec h

lemma impInt_eq_of_hasImpInt {f : ℝ → ℝ} {I : ℝ} (h : HasImpInt f I) : impInt f = I :=
  hasImpInt_unique (hasImpInt_impInt ⟨I, h⟩) h

lemma hasImpInt_add {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J) :
    HasImpInt (fun x => f x + g x) (I + J) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (rInt_add (by linarith) hf.1.continuousOn hg.1.continuousOn).symm

lemma hasImpInt_sub {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J) :
    HasImpInt (fun x => f x - g x) (I - J) := by
  refine ⟨hf.1.sub hg.1, (hf.2.sub hg.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (rInt_sub (by linarith) hf.1.continuousOn hg.1.continuousOn).symm

lemma hasImpInt_const_mul {f : ℝ → ℝ} {I : ℝ} (c : ℝ) (hf : HasImpInt f I) :
    HasImpInt (fun x => c * f x) (c * I) := by
  refine ⟨continuous_const.mul hf.1, (hf.2.const_mul c).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (rInt_const_mul c (by linarith) hf.1.continuousOn).symm

lemma hasImpInt_mono {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J)
    (hle : ∀ x, f x ≤ g x) : I ≤ J := by
  refine le_of_tendsto_of_tendsto hf.2 hg.2 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact rInt_mono (by linarith) hf.1.continuousOn hg.1.continuousOn (fun x _ => hle x)

lemma hasImpInt_neg_arg {f : ℝ → ℝ} {I : ℝ} (hf : HasImpInt f I) :
    HasImpInt (fun x => f (-x)) I := by
  refine ⟨hf.1.comp continuous_neg, hf.2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have h := rInt_neg_arg (a := -R) (b := R) (by linarith) hf.1.continuousOn
  simpa using h.symm

lemma hasImpInt_mul_const {f : ℝ → ℝ} {I s : ℝ} (hs : 0 < s) (hf : HasImpInt f I) :
    HasImpInt (fun x => s * f (s * x)) I := by
  refine ⟨continuous_const.mul (hf.1.comp (continuous_const.mul continuous_id)), ?_⟩
  have hlim : Tendsto (fun R : ℝ => rInt (-(s * R)) (s * R) f) atTop (𝓝 I) :=
    hf.2.comp (tendsto_id.const_mul_atTop hs)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have h1 := rInt_mul_const (f := f) (a := -R) (b := R) (s := s) (by linarith) hs hf.1.continuousOn
  have hfc : Continuous (fun x => f (s * x)) := hf.1.comp (continuous_const.mul continuous_id)
  have h2 := rInt_const_mul (f := fun x => f (s * x)) s (a := -R) (b := R) (by
    linarith) hfc.continuousOn
  have hneg : s * (-R) = -(s * R) := by ring
  rw [hneg] at h1
  linarith

/-- Elementary tail integral bound: for `0 < a ≤ b`, `rInt a b (fun x => 1 / x ^ 2) = 1/a - 1/b`. -/
lemma rInt_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rInt a b (fun x => 1 / x ^ 2) = 1 / a - 1 / b := by
  have hfc : ContinuousOn (fun x : ℝ => -(1 / x)) (Set.Icc a b) := by
    refine ContinuousOn.neg (continuousOn_const.div continuousOn_id fun x hx => ?_)
    linarith [hx.1]
  have hf'c : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.Icc a b) := by
    refine continuousOn_const.div (continuousOn_id.pow 2) fun x hx => ?_
    have : 0 < x := lt_of_lt_of_le ha hx.1
    positivity
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / x ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := lt_trans ha hx.1
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let δ := min (x / 2) (c * x ^ 3 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [Metric.ball_mem_nhds x hδ] with t ht
    have htd : |t - x| < δ := by simpa [Real.dist_eq] using ht
    have htx : x / 2 < t := by
      have : |t - x| < x / 2 := lt_of_lt_of_le htd (min_le_left _ _)
      linarith [(abs_lt.mp this).1]
    have htpos : 0 < t := by linarith
    have hid : -(1 / t) - -(1 / x) - (t - x) • (1 / x ^ 2)
        = -(t - x) ^ 2 / (t * x ^ 2) := by
      simp only [smul_eq_mul]; field_simp [htpos.ne', hxpos.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_div, abs_neg, abs_pow,
      abs_of_pos (mul_pos htpos (sq_pos_of_pos hxpos))]
    have hden : x ^ 3 / 2 ≤ t * x ^ 2 := by nlinarith [sq_pos_of_pos hxpos]
    have h2 : |t - x| ≤ c * x ^ 3 / 2 := le_of_lt (lt_of_lt_of_le htd (min_le_right _ _))
    calc
      |t - x| ^ 2 / (t * x ^ 2)
          ≤ |t - x| ^ 2 / (x ^ 3 / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ = (|t - x| / (x ^ 3 / 2)) * |t - x| := by ring
      _ ≤ c * |t - x| := by
            have hq : |t - x| / (x ^ 3 / 2) ≤ c := by
              rw [div_le_iff₀ (by positivity)]; linarith
            exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have h := rInt_eq_sub_of_hasDerivAt hab hfc hf'c hd
  linarith

lemma rInt_tail_le_of_inv_sq {f : ℝ → ℝ} {M a b : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ M / (1 + x ^ 2)) :
    |rInt a b f| ≤ M / a := by
  have h1 : |rInt a b f| ≤ rInt a b (fun x => |f x|) := abs_rInt_le hab hf.continuousOn
  have h2 : rInt a b (fun x => |f x|) ≤ rInt a b (fun x => M * (1 / x ^ 2)) := by
    refine rInt_mono hab (continuous_abs.comp hf).continuousOn ?_ fun x hx => ?_
    · refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun x hx => ?_)
      have : 0 < x := lt_of_lt_of_le ha hx.1; positivity
    · have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      calc
        |f x| ≤ M / (1 + x ^ 2) := hbound x
        _ ≤ M / x ^ 2 := div_le_div_of_nonneg_left hM (sq_pos_of_pos hxpos) (by linarith)
        _ = M * (1 / x ^ 2) := by ring
  have hinv_cont : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.Icc a b) := by
    refine continuousOn_const.div (continuousOn_id.pow 2) fun x hx => ?_
    have : 0 < x := lt_of_lt_of_le ha hx.1; positivity
  rw [rInt_const_mul M hab hinv_cont, rInt_inv_sq ha hab] at h2
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have h3 : M * (1 / a - 1 / b) ≤ M / a := by
    have : 0 ≤ M / b := by positivity
    have : M * (1 / a - 1 / b) = M / a - M / b := by ring
    linarith
  linarith

lemma impIntegrable_of_tail_inv_sq {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ M / (1 + x ^ 2)) :
    ImpIntegrable f := by
  have hdiff_AB : ∀ A B : ℝ, 0 < A → A ≤ B → |rInt (-B) B f - rInt (-A) A f| ≤ 2 * M / A := by
    intro A B hA hAB
    have hsp1 := rInt_add_adjacent (f := f) (a := -B) (c := -A) (b := B)
      (by linarith) (by linarith) hf.continuousOn
    have hsp2 := rInt_add_adjacent (f := f) (a := -A) (c := A) (b := B)
      (by linarith) (by linarith) hf.continuousOn
    have hsub : rInt (-B) B f - rInt (-A) A f = rInt (-B) (-A) f + rInt A B f := by linarith
    rw [hsub]
    have hR_right : |rInt A B f| ≤ M / A := rInt_tail_le_of_inv_sq hM hA hAB hf hbound
    have hR_left : |rInt (-B) (-A) f| ≤ M / A := by
      have hneg : rInt (-B) (-A) f = rInt A B (fun x => f (-x)) := by
        have := rInt_neg_arg (f := fun x => f (-x)) (a := A) (b := B) hAB
          (hf.comp continuous_neg).continuousOn
        simpa using this
      rw [hneg]
      refine rInt_tail_le_of_inv_sq hM hA hAB (hf.comp continuous_neg) fun x => ?_
      simpa [neg_sq] using hbound (-x)
    calc
      |rInt (-B) (-A) f + rInt A B f| ≤ |rInt (-B) (-A) f| + |rInt A B f| := abs_add_le _ _
      _ ≤ M / A + M / A := add_le_add hR_left hR_right
      _ = 2 * M / A := by ring
  have hcauchy : CauchySeq (fun n : ℕ => rInt (-(n : ℝ)) (n : ℝ) f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let N₀ : ℕ := max 1 (Nat.ceil (4 * M / ε) + 1)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by
      have := le_trans (le_max_left 1 _) hm; omega)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
      have := le_trans (le_max_left 1 _) hn; omega)
    have hlt_eps : ∀ k : ℕ, N₀ ≤ k → 2 * M / (k : ℝ) < ε := by
      intro k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by
        have := le_trans (le_max_left 1 _) hk; omega)
      have h1 : 4 * M / ε < (k : ℝ) := by
        have hc := Nat.le_ceil (4 * M / ε)
        have hk2 : Nat.ceil (4 * M / ε) + 1 ≤ k := le_trans (le_max_right _ _) hk
        have hk2' : (Nat.ceil (4 * M / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [div_lt_iff₀ hkpos]
      have := (div_lt_iff₀ hε).mp h1
      linarith [mul_nonneg hM (by positivity : (0 : ℝ) ≤ 2)]
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (hdiff_AB m n hmpos (by exact_mod_cast hmn)) (hlt_eps m hm)
    · exact lt_of_le_of_lt (hdiff_AB n m hnpos (by exact_mod_cast hnm)) (hlt_eps n hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hf, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
  let R₀ : ℝ := max (max (N1 : ℝ) 1) (4 * M / ε + 1)
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have hR1 : 1 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRN1 : (N1 : ℝ) ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRbig : 4 * M / ε + 1 ≤ R := le_trans (le_max_right _ _) hR
  let n : ℕ := Nat.floor R
  have hn_le : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hn_gt : R - 1 < (n : ℝ) := by have := Nat.lt_floor_add_one R; linarith
  have hn_ge_N1 : N1 ≤ n := Nat.le_floor hRN1
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := Nat.le_floor (by simpa using hR1)
    exact_mod_cast (by omega : 0 < n)
  have hd1 : |rInt (-R) R f - rInt (-(n : ℝ)) (n : ℝ) f| ≤ 2 * M / (n : ℝ) :=
    hdiff_AB (n : ℝ) R hnpos hn_le
  have hd2 : |rInt (-(n : ℝ)) (n : ℝ) f - L| < ε / 2 := by
    simpa [Real.dist_eq] using hN1 n hn_ge_N1
  have hd1_lt : 2 * M / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hnpos]
    have h1 : 4 * M / ε < (n : ℝ) := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  rw [Real.dist_eq]
  have htri : |rInt (-R) R f - L| ≤ |rInt (-R) R f - rInt (-(n : ℝ)) (n : ℝ) f|
      + |rInt (-(n : ℝ)) (n : ℝ) f - L| := by
    have : rInt (-R) R f - L = (rInt (-R) R f - rInt (-(n : ℝ)) (n : ℝ) f)
      + (rInt (-(n : ℝ)) (n : ℝ) f - L) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

lemma abs_impInt_sub_rInt_le {f : ℝ → ℝ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ M / (1 + x ^ 2)) :
    |impInt f - rInt (-R) R f| ≤ 2 * M / R := by
  have hint := hasImpInt_impInt (impIntegrable_of_tail_inv_sq hM hf hbound)
  have hlim : Tendsto (fun B : ℝ => |rInt (-B) B f - rInt (-R) R f|) atTop
      (𝓝 |impInt f - rInt (-R) R f|) := (hint.2.sub tendsto_const_nhds).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop R] with B hB
  have hsp1 := rInt_add_adjacent (f := f) (a := -B) (c := -R) (b := B)
    (by linarith) (by linarith) hf.continuousOn
  have hsp2 := rInt_add_adjacent (f := f) (a := -R) (c := R) (b := B)
    (by linarith) (by linarith) hf.continuousOn
  have hsub : rInt (-B) B f - rInt (-R) R f = rInt (-B) (-R) f + rInt R B f := by linarith
  rw [hsub]
  have hR1 : |rInt R B f| ≤ M / R := rInt_tail_le_of_inv_sq hM hR hB hf hbound
  have hR2 : |rInt (-B) (-R) f| ≤ M / R := by
    have hneg : rInt (-B) (-R) f = rInt R B (fun x => f (-x)) := by
      have := rInt_neg_arg (f := fun x => f (-x)) (a := R) (b := B) hB
        (hf.comp continuous_neg).continuousOn
      simpa using this
    rw [hneg]
    refine rInt_tail_le_of_inv_sq hM hR hB (hf.comp continuous_neg) fun x => ?_
    simpa [neg_sq] using hbound (-x)
  calc
    |rInt (-B) (-R) f + rInt R B f| ≤ |rInt (-B) (-R) f| + |rInt R B f| := abs_add_le _ _
    _ ≤ M / R + M / R := add_le_add hR2 hR1
    _ = 2 * M / R := by ring

lemma impInt_add_const_of_tail {f : ℝ → ℝ} {M : ℝ} (c : ℝ) (hM : 0 ≤ M)
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ M / (1 + x ^ 2)) :
    impInt (fun x => f (x + c)) = impInt f := by
  have hint := hasImpInt_impInt (impIntegrable_of_tail_inv_sq hM hf hbound)
  refine impInt_eq_of_hasImpInt ⟨hf.comp (continuous_id.add continuous_const), ?_⟩
  have hdiff : Tendsto (fun R : ℝ => rInt (-R) R (fun x => f (x + c)) - rInt (-R) R f)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let R₀ : ℝ := max (|c| + 1) (4 * M / ε + |c| + 1)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hRc : |c| + 1 ≤ R := le_trans (le_max_left _ _) hR
    have hRbig : 4 * M / ε + |c| + 1 ≤ R := le_trans (le_max_right _ _) hR
    have hshift : rInt (-R) R (fun x => f (x + c)) = rInt (-R + c) (R + c) f :=
      rInt_add_const c (by linarith [abs_nonneg c]) hf.continuousOn
    rw [Real.dist_eq, sub_zero, hshift]
    rcases le_total 0 c with hc | hc
    · have hc_abs : |c| = c := abs_of_nonneg hc
      have h1 := rInt_add_adjacent (f := f) (a := -R) (c := -R + c) (b := R + c)
        (by linarith) (by linarith) hf.continuousOn
      have h2 := rInt_add_adjacent (f := f) (a := -R) (c := R) (b := R + c)
        (by linarith) (by linarith) hf.continuousOn
      have hsub : rInt (-R + c) (R + c) f - rInt (-R) R f =
        rInt R (R + c) f - rInt (-R) (-R + c) f := by
        linarith
      rw [hsub]
      have hb1 : |rInt R (R + c) f| ≤ M / R :=
        rInt_tail_le_of_inv_sq hM (by linarith) (by linarith) hf hbound
      have hb2 : |rInt (-R) (-R + c) f| ≤ M / (R - c) := by
        have hneg : rInt (-R) (-R + c) f = rInt (R - c) R (fun x => f (-x)) := by
          have := rInt_neg_arg (f := fun x => f (-x)) (a := R - c) (b := R) (by linarith)
            (hf.comp continuous_neg).continuousOn
          have h1' : -(R - c) = -R + c := by ring
          rw [h1'] at this; simpa using this
        rw [hneg]
        refine rInt_tail_le_of_inv_sq hM (by linarith) (by
          linarith) (hf.comp continuous_neg) fun x => ?_
        simpa [neg_sq] using hbound (-x)
      have hRmc : 0 < R - c := by linarith
      have hRpos : 0 < R := by linarith
      have hMle : M / R ≤ M / (R - c) := div_le_div_of_nonneg_left hM hRmc (by linarith)
      have h2M : 2 * M / (R - c) < ε := by
        rw [div_lt_iff₀ hRmc]
        have : 4 * M / ε < R - c := by linarith
        have := (div_lt_iff₀ hε).mp this
        nlinarith
      calc
        |rInt R (R + c) f - rInt (-R) (-R + c) f|
            ≤ |rInt R (R + c) f| + |rInt (-R) (-R + c) f| := abs_sub _ _
        _ ≤ M / R + M / (R - c) := add_le_add hb1 hb2
        _ ≤ M / (R - c) + M / (R - c) := add_le_add hMle le_rfl
        _ = 2 * M / (R - c) := by ring
        _ < ε := h2M
    · have hc_abs : |c| = -c := abs_of_nonpos hc
      have h1 := rInt_add_adjacent (f := f) (a := -R + c) (c := -R) (b := R)
        (by linarith) (by linarith) hf.continuousOn
      have h2 := rInt_add_adjacent (f := f) (a := -R + c) (c := R + c) (b := R)
        (by linarith) (by linarith) hf.continuousOn
      have hsub : rInt (-R + c) (R + c) f - rInt (-R) R f =
        rInt (-R + c) (-R) f - rInt (R + c) R f := by
        linarith
      rw [hsub]
      have hb1 : |rInt (R + c) R f| ≤ M / (R + c) :=
        rInt_tail_le_of_inv_sq hM (by linarith) (by linarith) hf hbound
      have hb2 : |rInt (-R + c) (-R) f| ≤ M / R := by
        have hneg : rInt (-R + c) (-R) f = rInt R (R - c) (fun x => f (-x)) := by
          have := rInt_neg_arg (f := fun x => f (-x)) (a := R) (b := R - c) (by linarith)
            (hf.comp continuous_neg).continuousOn
          have h1' : -(R - c) = -R + c := by ring
          rw [h1'] at this; simpa using this
        rw [hneg]
        refine rInt_tail_le_of_inv_sq hM (by linarith) (by
          linarith) (hf.comp continuous_neg) fun x => ?_
        simpa [neg_sq] using hbound (-x)
      have hRpc : 0 < R + c := by linarith
      have hMle : M / R ≤ M / (R + c) := div_le_div_of_nonneg_left hM hRpc (by linarith)
      have h2M : 2 * M / (R + c) < ε := by
        rw [div_lt_iff₀ hRpc]
        have : 4 * M / ε < R + c := by linarith
        have := (div_lt_iff₀ hε).mp this
        nlinarith
      calc
        |rInt (-R + c) (-R) f - rInt (R + c) R f|
            ≤ |rInt (-R + c) (-R) f| + |rInt (R + c) R f| := abs_sub _ _
        _ ≤ M / R + M / (R + c) := add_le_add hb2 hb1
        _ ≤ M / (R + c) + M / (R + c) := add_le_add hMle le_rfl
        _ = 2 * M / (R + c) := by ring
        _ < ε := h2M
  have h := hdiff.add hint.2
  simpa using h

lemma rInt_inv_one_add_sq_le (R : ℝ) (hR : 0 ≤ R) :
    rInt (-R) R (fun x => 1 / (1 + x ^ 2)) ≤ 4 := by
  have hc : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
  by_cases hR1 : R ≤ 1
  · calc
      rInt (-R) R (fun x => 1 / (1 + x ^ 2))
          ≤ rInt (-R) R (fun _ => (1 : ℝ)) :=
            rInt_mono (by linarith) hc.continuousOn continuousOn_const fun x _ =>
              (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x])
      _ = 1 * (R - -R) := rInt_const _ _ _
      _ ≤ 4 := by linarith
  · push Not at hR1
    have hsp1 := rInt_add_adjacent (f := fun x => 1 / (1 + x ^ 2)) (a := -R) (c := -1) (b := R)
      (by linarith) (by linarith) hc.continuousOn
    have hsp2 := rInt_add_adjacent (f := fun x => 1 / (1 + x ^ 2)) (a := -1) (c := 1) (b := R)
      (by linarith) (by linarith) hc.continuousOn
    have hmid : rInt (-1) 1 (fun x => 1 / (1 + x ^ 2)) ≤ 2 := by
      calc
        rInt (-1) 1 (fun x => 1 / (1 + x ^ 2))
            ≤ rInt (-1) 1 (fun _ => (1 : ℝ)) :=
              rInt_mono (by norm_num) hc.continuousOn continuousOn_const fun x _ =>
                (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x])
        _ = 2 := by rw [rInt_const]; norm_num
    have hright : rInt 1 R (fun x => 1 / (1 + x ^ 2)) ≤ 1 := by
      have h := rInt_tail_le_of_inv_sq (f := fun x => 1 / (1 + x ^ 2)) (M := 1) (a := 1) (b := R)
        zero_le_one zero_lt_one (le_of_lt hR1) hc (fun x => by
          rw [abs_of_pos (by positivity)])
      linarith [(abs_le.mp h).2]
    have hleft : rInt (-R) (-1) (fun x => 1 / (1 + x ^ 2)) ≤ 1 := by
      have hneg : rInt (-R) (-1) (fun x => 1 / (1 + x ^ 2))
          = rInt 1 R (fun x => 1 / (1 + x ^ 2)) := by
        have := rInt_neg_arg (f := fun x => 1 / (1 + x ^ 2)) (a := 1) (b := R)
          (le_of_lt hR1) hc.continuousOn
        simpa [neg_sq] using this
      linarith
    linarith

lemma impInt_inv_one_add_sq_le : impInt (fun x => 1 / (1 + x ^ 2)) ≤ 4 := by
  have hc : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
  have hint := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (M := 1) zero_le_one hc
    (fun x => by rw [abs_of_pos (by positivity)]))
  refine le_of_tendsto hint.2 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact rInt_inv_one_add_sq_le R hR

/-- Continuity and tail bound for the 1D improper integral of a separable-tail 2D kernel. -/
lemma continuous_impInt_param_of_sep_tail {K : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hK : Continuous K) (hbound : ∀ x y, |K (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) :
    Continuous (fun x => impInt (fun y => K (x, y))) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let R : ℝ := max 1 (8 * M / ε + 1)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail : 2 * M / R < ε / 3 := by
    have h1 : 8 * M / ε < R := by linarith [le_max_right (1 : ℝ) (8 * M / ε + 1)]
    rw [div_lt_iff₀ hRpos]
    have := (div_lt_iff₀ hε).mp h1
    nlinarith
  have hcR : ContinuousOn (fun x => rInt (-R) R (fun y => K (x, y))) (Set.Icc (x₀ - 1) (x₀ + 1)) :=
    continuousOn_rInt_param (by linarith) (by linarith) hK.continuousOn
  have hcAt : ContinuousAt (fun x => rInt (-R) R (fun y => K (x, y))) x₀ :=
    hcR.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcAt (ε / 3) (by positivity)
  refine ⟨δ, hδpos, fun x hx => ?_⟩
  have h1 : |impInt (fun y => K (x, y)) - rInt (-R) R (fun y => K (x, y))| ≤ 2 * M / R := by
    refine abs_impInt_sub_rInt_le hM hRpos (hK.comp (continuous_const.prodMk continuous_id)) fun
      y => ?_
    calc
      |K (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2)) := hbound x y
      _ ≤ M / (1 + y ^ 2) := by
            refine div_le_div_of_nonneg_left hM (by positivity) ?_
            nlinarith [sq_nonneg x, sq_nonneg y]
  have h2 : |impInt (fun y => K (x₀, y)) - rInt (-R) R (fun y => K (x₀, y))| ≤ 2 * M / R := by
    refine abs_impInt_sub_rInt_le hM hRpos (hK.comp (continuous_const.prodMk continuous_id)) fun
      y => ?_
    calc
      |K (x₀, y)| ≤ M / ((1 + x₀ ^ 2) * (1 + y ^ 2)) := hbound x₀ y
      _ ≤ M / (1 + y ^ 2) := by
            refine div_le_div_of_nonneg_left hM (by positivity) ?_
            nlinarith [sq_nonneg x₀, sq_nonneg y]
  have h3 : |rInt (-R) R (fun y => K (x, y)) - rInt (-R) R (fun y => K (x₀, y))| < ε / 3 := by
    simpa [Real.dist_eq] using hδ hx
  rw [Real.dist_eq]
  have hid : impInt (fun y => K (x, y)) - impInt (fun y => K (x₀, y))
      = (impInt (fun y => K (x, y)) - rInt (-R) R (fun y => K (x, y)))
        + (rInt (-R) R (fun y => K (x, y)) - rInt (-R) R (fun y => K (x₀, y)))
        - (impInt (fun y => K (x₀, y)) - rInt (-R) R (fun y => K (x₀, y))) := by ring
  rw [hid]
  have htri := abs_sub
    ((impInt (fun y => K (x, y)) - rInt (-R) R (fun y => K (x, y)))
      + (rInt (-R) R (fun y => K (x, y)) - rInt (-R) R (fun y => K (x₀, y))))
    (impInt (fun y => K (x₀, y)) - rInt (-R) R (fun y => K (x₀, y)))
  have htri2 := abs_add_le
    (impInt (fun y => K (x, y)) - rInt (-R) R (fun y => K (x, y)))
    (rInt (-R) R (fun y => K (x, y)) - rInt (-R) R (fun y => K (x₀, y)))
  linarith

/-- Helper for `impInt_swap_of_sep_tail`: diagonal `rInt (-R) R` double integral tends to iterated
`impInt`. -/
lemma tendsto_diagRInt_impInt {K : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hK : Continuous K) (hbound : ∀ x y, |K (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) :
    Tendsto (fun R : ℝ => rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))))
      atTop (𝓝 (impInt (fun x => impInt (fun y => K (x, y))))) := by
  have hc_x : Continuous (fun x => impInt (fun y => K (x, y))) :=
    continuous_impInt_param_of_sep_tail hM hK hbound
  have hinv_cont : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
  have hinv_imp := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (M := 1) zero_le_one hinv_cont
    (fun t => by rw [abs_of_pos (by positivity)]))
  have htail_x : ∀ x, |impInt (fun y => K (x, y))| ≤ (4 * M) / (1 + x ^ 2) := by
    intro x
    have hcy : Continuous (fun y => K (x, y)) := hK.comp (continuous_const.prodMk continuous_id)
    have hM' : 0 ≤ M / (1 + x ^ 2) := by positivity
    have hby : ∀ y, |K (x, y)| ≤ (M / (1 + x ^ 2)) / (1 + y ^ 2) := fun y => by
      rw [div_div]; exact hbound x y
    have h1 := hasImpInt_impInt (impIntegrable_of_tail_inv_sq hM' hcy hby)
    have h2 := hasImpInt_const_mul (M / (1 + x ^ 2)) hinv_imp
    have hle_pos : impInt (fun y => K (x, y)) ≤
      (M / (1 + x ^ 2)) * impInt (fun y => 1 / (1 + y ^ 2)) :=
      hasImpInt_mono h1 h2 fun y => by
        have := (abs_le.mp (hby y)).2
        have heq : (M / (1 + x ^ 2)) / (1 + y ^ 2) = (M / (1 + x ^ 2)) * (1 / (1 + y ^ 2)) := by
          ring
        linarith
    have hle_neg : -impInt (fun y => K (x, y)) ≤
      (M / (1 + x ^ 2)) * impInt (fun y => 1 / (1 + y ^ 2)) := by
      have hneg := hasImpInt_const_mul (-1) h1
      have hle := hasImpInt_mono hneg h2 fun y => by
        have := (abs_le.mp (hby y)).1
        have heq : (M / (1 + x ^ 2)) / (1 + y ^ 2) = (M / (1 + x ^ 2)) * (1 / (1 + y ^ 2)) := by
          ring
        simp only [neg_one_mul]; linarith
      linarith
    have habs : |impInt (fun y => K (x, y))| ≤
      (M / (1 + x ^ 2)) * impInt (fun y => 1 / (1 + y ^ 2)) :=
      abs_le.mpr ⟨by linarith, hle_pos⟩
    calc
      |impInt (fun y => K (x, y))|
          ≤ (M / (1 + x ^ 2)) * 4 :=
            le_trans habs (mul_le_mul_of_nonneg_left impInt_inv_one_add_sq_le hM')
      _ = (4 * M) / (1 + x ^ 2) := by ring
  have hI1 := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (by positivity) hc_x htail_x)
  have hdiff : Tendsto (fun R : ℝ =>
      rInt (-R) R (fun x => impInt (fun y => K (x, y)))
        - rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let R₀ := max 1 (16 * M / ε + 1)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
    have hcR : ContinuousOn (fun x => rInt (-R) R (fun y => K (x, y))) (Set.Icc (-R) R) :=
      continuousOn_rInt_param (by linarith) (by linarith) hK.continuousOn
    rw [Real.dist_eq, sub_zero, ← rInt_sub (by linarith) hc_x.continuousOn hcR]
    have hlt_eps : 8 * M / R < ε := by
      have h1 : 16 * M / ε < R := by linarith [le_trans (le_max_right (1 : ℝ) _) hR]
      rw [div_lt_iff₀ hRpos]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    calc
      |rInt (-R) R (fun x => impInt (fun y => K (x, y)) - rInt (-R) R (fun y => K (x, y)))|
          ≤ rInt (-R) R (fun x => |impInt (fun y => K (x, y)) - rInt (-R) R (fun y => K (x, y))|) :=
            abs_rInt_le (by linarith) (hc_x.continuousOn.sub hcR)
      _ ≤ rInt (-R) R (fun x => (2 * M / R) * (1 / (1 + x ^ 2))) := by
            refine rInt_mono (by linarith)
              (continuous_abs.comp_continuousOn (hc_x.continuousOn.sub hcR))
              (continuousOn_const.mul hinv_cont.continuousOn) fun x _ => ?_
            have h := abs_impInt_sub_rInt_le (M := M / (1 + x ^ 2)) (by positivity) hRpos
              (hK.comp (continuous_const.prodMk continuous_id)) fun y => by
                rw [div_div]; exact hbound x y
            calc
              |impInt (fun y => K (x, y)) - rInt (-R) R (fun y => K (x, y))|
                  ≤ 2 * (M / (1 + x ^ 2)) / R := h
              _ = 2 * M / R * (1 / (1 + x ^ 2)) := by ring
      _ = (2 * M / R) * rInt (-R) R (fun x => 1 / (1 + x ^ 2)) :=
            rInt_const_mul _ (by linarith) hinv_cont.continuousOn
      _ ≤ (2 * M / R) * 4 :=
            mul_le_mul_of_nonneg_left (rInt_inv_one_add_sq_le R (le_of_lt hRpos)) (by positivity)
      _ = 8 * M / R := by ring
      _ < ε := hlt_eps
  have h := hI1.2.sub hdiff
  simpa using h

/-- 2D Fubini theorem for improper Riemann integrals with separable inverse-quadratic tails. -/
lemma impInt_swap_of_sep_tail {K : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hK : Continuous K) (hbound : ∀ x y, |K (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) :
    impInt (fun x => impInt (fun y => K (x, y)))
      = impInt (fun y => impInt (fun x => K (x, y))) := by
  have h1 := tendsto_diagRInt_impInt hM hK hbound
  have hKswap : Continuous (fun p : ℝ × ℝ => K (p.2, p.1)) :=
    hK.comp (continuous_snd.prodMk continuous_fst)
  have hbound_swap : ∀ y x, |K (x, y)| ≤ M / ((1 + y ^ 2) * (1 + x ^ 2)) := fun y x => by
    rw [mul_comm (1 + y ^ 2)]; exact hbound x y
  have h2 := tendsto_diagRInt_impInt hM hKswap hbound_swap
  have h2' : Tendsto (fun R : ℝ => rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))))
      atTop (𝓝 (impInt (fun y => impInt (fun x => K (x, y))))) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (rInt_swap (by linarith) (by linarith) hK.continuousOn).symm
  exact tendsto_nhds_unique h1 h2'

/-! ## Section 3: Exact 1D & Multivariate Gaussian / GMM Expectations, Orthogonal Invariance, and
Laplace Bound -/

/-- Unnormalized standard Gaussian weight `exp(-x^2 / 2)`. -/
def gaussWeight (x : ℝ) : ℝ := expR (-(x ^ 2 / 2))

lemma continuous_gaussWeight : Continuous gaussWeight := by
  unfold gaussWeight
  exact continuous_expR.comp ((continuous_id.pow 2).div_const 2).neg

lemma gaussWeight_pos (x : ℝ) : 0 < gaussWeight x := expR_pos _

lemma gaussWeight_neg (x : ℝ) : gaussWeight (-x) = gaussWeight x := by
  simp [gaussWeight]

lemma gaussWeight_le_one (x : ℝ) : gaussWeight x ≤ 1 := by
  unfold gaussWeight
  have h : -(x ^ 2 / 2) ≤ 0 := by nlinarith [sq_nonneg x]
  simpa [expR_zero] using monotone_expR h

/-- Super-polynomial tail decay: `(1 + |x|)^m * exp(-x^2 / 2) ≤ C / (1 + x^2)`. -/
lemma exists_tail_mul_gaussWeight (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1 + |x|) ^ m * gaussWeight x ≤ C / (1 + x ^ 2) := by
  let k : ℕ := m + 2
  let C : ℝ := 2 * (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k * (k.factorial : ℝ))
  refine ⟨C, by positivity, fun x => ?_⟩
  have h1x : 1 + x ^ 2 ≤ 2 * (1 + |x|) ^ 2 := by
    have := sq_abs x; nlinarith [abs_nonneg x]
  by_cases hx1 : |x| ≤ 1
  · have hpow : (1 + |x|) ^ m ≤ (2 : ℝ) ^ m := by
      gcongr; linarith
    have hsq : 1 + x ^ 2 ≤ 2 := by
      have := sq_abs x; nlinarith [abs_nonneg x]
    have hgw : gaussWeight x ≤ 1 := gaussWeight_le_one x
    have hnum : (1 + |x|) ^ m * gaussWeight x * (1 + x ^ 2) ≤ C := by
      have hprod : (1 + |x|) ^ m * gaussWeight x * (1 + x ^ 2) ≤ (2 : ℝ) ^ m * 1 * 2 := by
        have h1 : (1 + |x|) ^ m * gaussWeight x ≤ (2 : ℝ) ^ m * 1 :=
          mul_le_mul hpow hgw (le_of_lt (gaussWeight_pos x)) (by positivity)
        exact mul_le_mul h1 hsq (by positivity) (by positivity)
      have h2 : (2 : ℝ) ^ m * 1 * 2 ≤ 2 * (2 : ℝ) ^ k := by
        dsimp [k]
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 2) := by
          rw [pow_add]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
        linarith
      have h3 : 2 * (2 : ℝ) ^ k ≤ C := by
        dsimp [C]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
        nlinarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ k by positivity]
      linarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)).mpr hnum
  · push Not at hx1
    have hxpos : 0 < x ^ 2 / 2 := by
      have := sq_abs x; nlinarith
    have hexp := expR_neg_le_div_pow hxpos k
    have h1x_le : 1 + |x| ≤ 2 * |x| := by linarith
    have hpow : (1 + |x|) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) * |x| ^ (m + 2) := by
      calc
        (1 + |x|) ^ (m + 2) ≤ (2 * |x|) ^ (m + 2) := by gcongr
        _ = (2 : ℝ) ^ (m + 2) * |x| ^ (m + 2) := mul_pow 2 |x| (m + 2)
    have hpow_le : |x| ^ k ≤ (x ^ 2) ^ k := by
      have hle : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
      exact pow_le_pow_left₀ (abs_nonneg x) hle k
    have hdiv : |x| ^ k * (k.factorial : ℝ) / (x ^ 2 / 2) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) :=
      by
      have hden : (x ^ 2 / 2) ^ k = (x ^ 2) ^ k / (2 : ℝ) ^ k := div_pow (x ^ 2) 2 k
      rw [hden]
      have hx2k_pos : 0 < (x ^ 2) ^ k := by
        have : 0 < x ^ 2 := by linarith
        positivity
      rw [div_div_eq_mul_div, div_le_iff₀ hx2k_pos]
      have : |x| ^ k * ((k.factorial : ℝ) * (2 : ℝ) ^ k) ≤
        (x ^ 2) ^ k * ((k.factorial : ℝ) * (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
      linarith
    have hnum : (1 + |x|) ^ m * gaussWeight x * (1 + x ^ 2) ≤ C := by
      have hmul1 : (1 + |x|) ^ m * (1 + x ^ 2) ≤ 2 * (1 + |x|) ^ (m + 2) := by
        have := mul_le_mul_of_nonneg_left h1x (by positivity : (0 : ℝ) ≤ (1 + |x|) ^ m)
        rw [pow_add]
        linarith
      have hmul2 : (1 + |x|) ^ m * gaussWeight x * (1 + x ^ 2)
          ≤ 2 * (2 : ℝ) ^ k * (|x| ^ k * ((k.factorial : ℝ) / (x ^ 2 / 2) ^ k)) := by
        have ha : (1 + |x|) ^ m * (1 + x ^ 2) ≤ 2 * (2 : ℝ) ^ k * |x| ^ k := by
          dsimp [k]; linarith
        have hb := mul_le_mul ha hexp (le_of_lt (gaussWeight_pos x)) (by positivity)
        have hl : (1 + |x|) ^ m * gaussWeight x * (1 + x ^ 2)
            = (1 + |x|) ^ m * (1 + x ^ 2) * gaussWeight x := by ring
        rw [hl]
        unfold gaussWeight
        linarith
      have hmul3 : |x| ^ k * ((k.factorial : ℝ) / (x ^ 2 / 2) ^ k)
          ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
        rw [← mul_div_assoc]; exact hdiv
      have hmul4 : 2 * (2 : ℝ) ^ k * (|x| ^ k * ((k.factorial : ℝ) / (x ^ 2 / 2) ^ k))
          ≤ 2 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul3 (by positivity)
      have hC_ge : 2 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ C := by
        dsimp [C]
        nlinarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ k by positivity]
      linarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)).mpr hnum

/-- Normalization constant `∫_{-∞}^∞ exp(-x^2 / 2) dx` (`= √(2π)`). -/
def gaussNorm : ℝ := impInt gaussWeight

lemma impIntegrable_gaussWeight : ImpIntegrable gaussWeight := by
  obtain ⟨C, hC, hbd⟩ := exists_tail_mul_gaussWeight 0
  refine impIntegrable_of_tail_inv_sq (le_of_lt hC) continuous_gaussWeight fun x => ?_
  rw [abs_of_pos (gaussWeight_pos x)]
  simpa using hbd x

/-- Elementary lower bound `gaussNorm ≥ 2` via 4-term alternating series on `[-7/5, 7/5]`. -/
lemma gaussNorm_ge_two : (2 : ℝ) ≤ gaussNorm := by
  have h1 := hasImpInt_impInt impIntegrable_gaussWeight
  -- First show `rInt (-7/5) (7/5) gaussWeight ≥ 2`
  let a : ℝ := 7 / 5
  have hpoly : ∀ x ∈ Set.Icc (-a) a,
      1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48 ≤ gaussWeight x := by
    intro x hx
    have hxa : |x| ≤ a := abs_le.mpr hx
    have hu0 : 0 ≤ x ^ 2 / 2 := by positivity
    have hu5 : x ^ 2 / 2 ≤ 5 := by
      have : x ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      dsimp [a] at this; linarith
    have hc := expR_neg_ge_cubic hu0 hu5
    unfold gaussWeight
    linarith [show (x ^ 2 / 2) ^ 2 / 2 = x ^ 4 / 8 by ring,
              show (x ^ 2 / 2) ^ 3 / 6 = x ^ 6 / 48 by ring]
  let F : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336
  let f' : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f' x) x := by
    intro x
    have h1' : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h3' : HasDerivAt (fun t : ℝ => (-(1 / 6 : ℝ)) * t ^ 3) (-(x ^ 2 / 2)) x := by
      have := hasDerivAt_const_mul' (-(1 / 6 : ℝ)) (hasDerivAt_pow 3 x)
      convert this using 1; ring
    have h5' : HasDerivAt (fun t : ℝ => (1 / 40 : ℝ) * t ^ 5) (x ^ 4 / 8) x := by
      have := hasDerivAt_const_mul' ((1 / 40 : ℝ)) (hasDerivAt_pow 5 x)
      convert this using 1; ring
    have h7' : HasDerivAt (fun t : ℝ => (-(1 / 336 : ℝ)) * t ^ 7) (-(x ^ 6 / 48)) x := by
      have := hasDerivAt_const_mul' (-(1 / 336 : ℝ)) (hasDerivAt_pow 7 x)
      convert this using 1; ring
    have hsum := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' h1' h3') h5') h7'
    have hfeq :
      (fun t : ℝ => t + -(1 / 6 : ℝ) * t ^ 3 + (1 / 40 : ℝ) * t ^ 5 + -(1 / 336 : ℝ) * t ^ 7) =
      F := by
      ext t; dsimp [F]; ring
    rw [hfeq] at hsum
    have hdeq : 1 + -(x ^ 2 / 2) + x ^ 4 / 8 + -(x ^ 6 / 48) = f' x := by dsimp [f']; ring
    rwa [hdeq] at hsum
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hf'c : Continuous f' := by dsimp [f']; fun_prop
  have hftc : rInt (-a) a f' = F a - F (-a) :=
    rInt_eq_sub_of_hasDerivAt (by dsimp [a]; norm_num) hFc.continuousOn hf'c.continuousOn
      (fun x _ => hF_deriv x)
  have hval : (2 : ℝ) ≤ rInt (-a) a gaussWeight := by
    have hmon := rInt_mono (by dsimp [a]; norm_num) hf'c.continuousOn
      continuous_gaussWeight.continuousOn hpoly
    rw [hftc] at hmon
    have hnum : (2 : ℝ) ≤ F a - F (-a) := by dsimp [F, a]; norm_num
    linarith
  have hle_R : ∀ R : ℝ, a ≤ R → rInt (-a) a gaussWeight ≤ rInt (-R) R gaussWeight := by
    intro R hR
    have hsp1 := rInt_add_adjacent (f := gaussWeight) (a := -R) (c := -a) (b := R)
      (by linarith) (by dsimp [a] at *; linarith) continuous_gaussWeight.continuousOn
    have hsp2 := rInt_add_adjacent (f := gaussWeight) (a := -a) (c := a) (b := R)
      (by dsimp [a]; norm_num) hR continuous_gaussWeight.continuousOn
    have hnn1 : 0 ≤ rInt (-R) (-a) gaussWeight := by
      have := rInt_mono (a := -R) (b := -a) (by linarith) continuousOn_const
        continuous_gaussWeight.continuousOn (fun x _ => le_of_lt (gaussWeight_pos x))
      rw [rInt_const] at this; linarith
    have hnn2 : 0 ≤ rInt a R gaussWeight := by
      have := rInt_mono (a := a) (b := R) hR continuousOn_const
        continuous_gaussWeight.continuousOn (fun x _ => le_of_lt (gaussWeight_pos x))
      rw [rInt_const] at this; linarith
    linarith
  refine ge_of_tendsto h1.2 ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  exact le_trans hval (hle_R R hR)

lemma gaussNorm_pos : 0 < gaussNorm := by linarith [gaussNorm_ge_two]

/-- 1D polynomial growth predicate for continuous functions `f : ℝ → ℝ`. -/
def PolyGrowth1 (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * (1 + |x|) ^ m

lemma polyGrowth1_const (c : ℝ) : PolyGrowth1 (fun _ => c) :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun _ => by simp⟩

lemma polyGrowth1_id : PolyGrowth1 (fun x => x) :=
  ⟨continuous_id, 1, 1, zero_le_one, fun x => by simp⟩

lemma polyGrowth1_abs : PolyGrowth1 (fun x => |x|) :=
  ⟨continuous_abs, 1, 1, zero_le_one, fun x => by simp⟩

lemma polyGrowth1_add {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    PolyGrowth1 (fun x => f x + g x) := by
  rcases hf with ⟨hfc, Cf, mf, hCf, hbf⟩
  rcases hg with ⟨hgc, Cg, mg, hCg, hbg⟩
  refine ⟨hfc.add hgc, Cf + Cg, max mf mg, add_nonneg hCf hCg, fun x => ?_⟩
  have h1 : (1 + |x|) ^ mf ≤ (1 + |x|) ^ max mf mg :=
    pow_le_pow_right₀ (by linarith [abs_nonneg x]) (le_max_left _ _)
  have h2 : (1 + |x|) ^ mg ≤ (1 + |x|) ^ max mf mg :=
    pow_le_pow_right₀ (by linarith [abs_nonneg x]) (le_max_right _ _)
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Cf * (1 + |x|) ^ mf + Cg * (1 + |x|) ^ mg := add_le_add (hbf x) (hbg x)
    _ ≤ Cf * (1 + |x|) ^ max mf mg + Cg * (1 + |x|) ^ max mf mg :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hCf) (mul_le_mul_of_nonneg_left h2 hCg)
    _ = (Cf + Cg) * (1 + |x|) ^ max mf mg := by ring

lemma polyGrowth1_mul {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    PolyGrowth1 (fun x => f x * g x) := by
  rcases hf with ⟨hfc, Cf, mf, hCf, hbf⟩
  rcases hg with ⟨hgc, Cg, mg, hCg, hbg⟩
  refine ⟨hfc.mul hgc, Cf * Cg, mf + mg, mul_nonneg hCf hCg, fun x => ?_⟩
  rw [abs_mul, pow_add]
  have := mul_le_mul (hbf x) (hbg x) (abs_nonneg _) (by positivity)
  linarith [show Cf * (1 + |x|) ^ mf * (Cg * (1 + |x|) ^ mg)
    = Cf * Cg * ((1 + |x|) ^ mf * (1 + |x|) ^ mg) by ring]

lemma polyGrowth1_const_mul {f : ℝ → ℝ} (c : ℝ) (hf : PolyGrowth1 f) :
    PolyGrowth1 (fun x => c * f x) :=
  polyGrowth1_mul (polyGrowth1_const c) hf

lemma polyGrowth1_sub {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    PolyGrowth1 (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using polyGrowth1_add hf (polyGrowth1_const_mul (-1) hg)

lemma polyGrowth1_pow {f : ℝ → ℝ} (hf : PolyGrowth1 f) (k : ℕ) :
    PolyGrowth1 (fun x => (f x) ^ k) := by
  induction k with
  | zero => simpa using polyGrowth1_const 1
  | succ k ih =>
    simpa [pow_succ] using polyGrowth1_mul ih hf

lemma polyGrowth1_comp_affine {f : ℝ → ℝ} (a b : ℝ) (hf : PolyGrowth1 f) :
    PolyGrowth1 (fun x => f (a * x + b)) := by
  rcases hf with ⟨hfc, C, m, hC, hbf⟩
  refine ⟨hfc.comp ((continuous_const.mul continuous_id).add continuous_const),
    C * (1 + |a| + |b|) ^ m, m, by positivity, fun x => ?_⟩
  have h1 : 1 + |a * x + b| ≤ (1 + |a| + |b|) * (1 + |x|) := by
    have htri : |a * x + b| ≤ |a| * |x| + |b| := by
      rw [← abs_mul]; exact abs_add_le (a * x) b
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg x]
  have hpow : (1 + |a * x + b|) ^ m ≤ (1 + |a| + |b|) ^ m * (1 + |x|) ^ m := by
    calc
      (1 + |a * x + b|) ^ m ≤ ((1 + |a| + |b|) * (1 + |x|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg (a * x + b)]) h1 m
      _ = (1 + |a| + |b|) ^ m * (1 + |x|) ^ m := mul_pow _ _ m
  calc
    |f (a * x + b)| ≤ C * (1 + |a * x + b|) ^ m := hbf (a * x + b)
    _ ≤ C * ((1 + |a| + |b|) ^ m * (1 + |x|) ^ m) := mul_le_mul_of_nonneg_left hpow hC
    _ = C * (1 + |a| + |b|) ^ m * (1 + |x|) ^ m := by ring

lemma impIntegrable_mul_gaussWeight {f : ℝ → ℝ} (hf : PolyGrowth1 f) :
    ImpIntegrable (fun x => f x * gaussWeight x) := by
  rcases hf with ⟨hfc, C, m, hC, hbf⟩
  obtain ⟨Cw, hCw, hbw⟩ := exists_tail_mul_gaussWeight m
  refine impIntegrable_of_tail_inv_sq (M := C * Cw) (mul_nonneg hC (le_of_lt hCw))
    (hfc.mul continuous_gaussWeight) fun x => ?_
  rw [abs_mul, abs_of_pos (gaussWeight_pos x)]
  calc
    |f x| * gaussWeight x ≤ (C * (1 + |x|) ^ m) * gaussWeight x :=
      mul_le_mul_of_nonneg_right (hbf x) (le_of_lt (gaussWeight_pos x))
    _ = C * ((1 + |x|) ^ m * gaussWeight x) := by ring
    _ ≤ C * (Cw / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left (hbw x) hC
    _ = (C * Cw) / (1 + x ^ 2) := by ring

/-- Exact 1D standard normal expectation `E_{G ~ N(0, 1)}[f(G)]`. -/
def g1E (f : ℝ → ℝ) : ℝ :=
  gaussNorm⁻¹ * impInt (fun x => f x * gaussWeight x)

lemma g1E_const (c : ℝ) : g1E (fun _ => c) = c := by
  unfold g1E
  have h := hasImpInt_const_mul c (hasImpInt_impInt impIntegrable_gaussWeight)
  rw [impInt_eq_of_hasImpInt h]
  change gaussNorm⁻¹ * (c * gaussNorm) = c
  field_simp [gaussNorm_pos.ne']

lemma g1E_add {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    g1E (fun x => f x + g x) = g1E f + g1E g := by
  unfold g1E
  have h1 := hasImpInt_impInt (impIntegrable_mul_gaussWeight hf)
  have h2 := hasImpInt_impInt (impIntegrable_mul_gaussWeight hg)
  have hsum : HasImpInt (fun x => (f x + g x) * gaussWeight x)
      (impInt (fun x => f x * gaussWeight x) + impInt (fun x => g x * gaussWeight x)) := by
    have := hasImpInt_add h1 h2
    convert this using 1; ext x; ring
  rw [impInt_eq_of_hasImpInt hsum]; ring

lemma g1E_const_mul {f : ℝ → ℝ} (c : ℝ) (hf : PolyGrowth1 f) :
    g1E (fun x => c * f x) = c * g1E f := by
  unfold g1E
  have h1 := hasImpInt_const_mul c (hasImpInt_impInt (impIntegrable_mul_gaussWeight hf))
  have h2 :
    HasImpInt (fun x => c * f x * gaussWeight x) (c * impInt (fun x => f x * gaussWeight x)) := by
    convert h1 using 1; ext x; ring
  rw [impInt_eq_of_hasImpInt h2]; ring

lemma g1E_sub {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    g1E (fun x => f x - g x) = g1E f - g1E g := by
  have h := g1E_add hf (polyGrowth1_const_mul (-1) hg)
  rw [g1E_const_mul (-1) hg] at h
  have heq : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by ext x; ring
  rw [heq, h]; ring

lemma g1E_mono {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) (hle : ∀ x, f x ≤ g x) :
    g1E f ≤ g1E g := by
  unfold g1E
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt gaussNorm_pos))
  exact hasImpInt_mono (hasImpInt_impInt (impIntegrable_mul_gaussWeight hf))
    (hasImpInt_impInt (impIntegrable_mul_gaussWeight hg))
    (fun x => mul_le_mul_of_nonneg_right (hle x) (le_of_lt (gaussWeight_pos x)))

lemma g1E_nonneg {f : ℝ → ℝ} (hf : PolyGrowth1 f) (hnn : ∀ x, 0 ≤ f x) : 0 ≤ g1E f := by
  simpa [g1E_const] using g1E_mono (polyGrowth1_const 0) hf hnn

lemma g1E_neg_arg {f : ℝ → ℝ} (hf : PolyGrowth1 f) : g1E (fun x => f (-x)) = g1E f := by
  unfold g1E
  have h := hasImpInt_neg_arg (hasImpInt_impInt (impIntegrable_mul_gaussWeight hf))
  have heq : (fun x => f (-x) * gaussWeight (-x)) = (fun x => f (-x) * gaussWeight x) := by
    ext x; rw [gaussWeight_neg]
  rw [heq] at h
  rw [impInt_eq_of_hasImpInt h]

lemma g1E_cauchy_schwarz {f g : ℝ → ℝ} (hf : PolyGrowth1 f) (hg : PolyGrowth1 g) :
    (g1E (fun x => f x * g x)) ^ 2 ≤ g1E (fun x => (f x) ^ 2) * g1E (fun x => (g x) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * g1E (fun x => (f x) ^ 2)
      - 2 * t * g1E (fun x => f x * g x) + g1E (fun x => (g x) ^ 2) := by
    intro t
    have hnn : 0 ≤ g1E (fun x => (t * f x - g x) ^ 2) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_sub (polyGrowth1_const_mul t hf) hg) 2)
        (fun x => sq_nonneg _)
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2) := by ext x; ring
    rw [hexp,
      g1E_add (polyGrowth1_sub (polyGrowth1_const_mul (t ^ 2) (polyGrowth1_pow hf 2))
        (polyGrowth1_const_mul (2 * t) (polyGrowth1_mul hf hg))) (polyGrowth1_pow hg 2),
      g1E_sub (polyGrowth1_const_mul (t ^ 2) (polyGrowth1_pow hf 2))
        (polyGrowth1_const_mul (2 * t) (polyGrowth1_mul hf hg)),
      g1E_const_mul _ (polyGrowth1_pow hf 2),
      g1E_const_mul _ (polyGrowth1_mul hf hg)] at hnn
    exact hnn
  set A := g1E (fun x => (f x) ^ 2)
  set B := g1E (fun x => f x * g x)
  set C := g1E (fun x => (g x) ^ 2)
  have hA0 : 0 ≤ A := g1E_nonneg (polyGrowth1_pow hf 2) (fun x => sq_nonneg _)
  by_cases hA : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * B + C := fun t => by
      have := hquad t; rw [hA, mul_zero, zero_sub] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin ((C + 1) / (2 * B))
      have hcalc : -2 * ((C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    rw [hB0, hA]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have ht := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at ht
    have := (div_nonneg_iff.mp ht).resolve_right (fun h => by linarith [h.2])
    linarith [this.1]

/-- Exact Gaussian moments: `E[G] = 0`, `E[G^2] = 1`, `E[G^4] = 3`. -/
lemma g1E_id : g1E (fun x => x) = 0 := by
  have h := g1E_neg_arg polyGrowth1_id
  have h2 : g1E (fun x => -x) = -g1E (fun x => x) := by
    have := g1E_const_mul (-1) polyGrowth1_id
    simpa using this
  linarith

lemma hasDerivAt_gaussWeight (x : ℝ) : HasDerivAt gaussWeight (-x * gaussWeight x) x := by
  unfold gaussWeight
  have hinner : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
    have heq : (fun t : ℝ => -(t ^ 2 / 2)) = (fun t : ℝ => (-(1 / 2 : ℝ)) * t ^ 2) := by ext t; ring
    rw [heq]
    have := hasDerivAt_const_mul' (-(1 / 2 : ℝ)) (hasDerivAt_pow 2 x)
    convert this using 1; ring
  have hc := (hasDerivAt_expR (-(x ^ 2 / 2))).comp x hinner
  exact hc.congr_deriv (by ring)

lemma tendsto_pow_mul_gaussWeight_zero (k : ℕ) :
    Tendsto (fun R : ℝ => R ^ k * gaussWeight R) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_tail_mul_gaussWeight k
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R₀ := max 1 (C / ε + 1)
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRbig : C / ε + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : 0 < R := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (pow_pos hRpos k) (gaussWeight_pos R))]
  have hpow : R ^ k ≤ (1 + |R|) ^ k :=
    pow_le_pow_left₀ (le_of_lt hRpos) (by rw [abs_of_pos hRpos]; linarith) k
  have h1 : R ^ k * gaussWeight R ≤ C / (1 + R ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_right hpow (le_of_lt (gaussWeight_pos R))) (hbd R)
  have h2 : C / (1 + R ^ 2) ≤ C / R :=
    div_le_div_of_nonneg_left (le_of_lt hC) hRpos (by nlinarith)
  have h3 : C / R < ε := by
    rw [div_lt_iff₀ hRpos]
    have := (div_lt_iff₀ hε).mp (show C / ε < R by linarith)
    linarith
  linarith

lemma g1E_sq : g1E (fun x => x ^ 2) = 1 := by
  -- Integration by parts: `d/dx (-x * gaussWeight x) = (x^2 - 1) * gaussWeight x`
  have hderiv : ∀ x : ℝ,
    HasDerivAt (fun t => -t * gaussWeight t) ((x ^ 2 - 1) * gaussWeight x) x := by
    intro x
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := by
      simpa using hasDerivAt_const_mul' (-1 : ℝ) (hasDerivAt_id x)
    have hmul := hasDerivAt_mul' hneg (hasDerivAt_gaussWeight x)
    convert hmul using 1; ring
  have hfc : Continuous (fun t => -t * gaussWeight t) := continuous_neg.mul continuous_gaussWeight
  have hf'c : Continuous (fun t => (t ^ 2 - 1) * gaussWeight t) :=
    ((continuous_id.pow 2).sub continuous_const).mul continuous_gaussWeight
  have himp : HasImpInt (fun t => (t ^ 2 - 1) * gaussWeight t) 0 := by
    refine ⟨hf'c, ?_⟩
    have hlim :
      Tendsto (fun R : ℝ => (-R * gaussWeight R) - (-(-R) * gaussWeight (-R))) atTop (𝓝 0) := by
      have h1 := tendsto_pow_mul_gaussWeight_zero 1
      have h2 : (fun R : ℝ => (-R * gaussWeight R) - (-(-R) * gaussWeight (-R))) =
          (fun R : ℝ => (-2 : ℝ) * (R ^ 1 * gaussWeight R)) := by
        ext R; rw [gaussWeight_neg]; ring
      rw [h2]
      simpa using h1.const_mul (-2 : ℝ)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (rInt_eq_sub_of_hasDerivAt (by linarith) hfc.continuousOn hf'c.continuousOn
      (fun x _ => hderiv x)).symm
  have h0 : g1E (fun x => x ^ 2 - 1) = 0 := by
    unfold g1E
    rw [impInt_eq_of_hasImpInt himp, mul_zero]
  rw [g1E_sub (polyGrowth1_pow polyGrowth1_id 2) (polyGrowth1_const 1), g1E_const] at h0
  linarith


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
