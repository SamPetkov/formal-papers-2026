module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Unconditional Impossibility of Consistent and Everywhere-Nontrivial
Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction",
Hexagon 2612.00918v1 (1 December 2026), https://hexagonmath.org/2612.00918v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hr-gof-lean/tree/db7115ccf2bdbad16c307770f93df95fb476e4e5
-/

public import Papers.hr_gof.Part01

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 2)

Part 2 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section RiemannAndNormal

/-- Continuity of a parameter-dependent Riemann integral `x ↦ riemannInt (fun y => F (x, y)) c d`.
-/
lemma continuousOn_riemannInt_param {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hcd : c ≤ d)
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x => riemannInt (fun y => F (x, y)) c d) (Set.Icc a b) := by
  have huc : UniformContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  by_cases hdc : d = c
  · refine ⟨1, one_pos, fun x' _ _ => ?_⟩
    simp [hdc, riemannInt_self, hε]
  · have hdc_pos : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd (Ne.symm hdc))
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (d - c))) (by
      positivity)
    refine ⟨δ, hδ, fun x' hx' hxx' => ?_⟩
    have hfx : ContinuousOn (fun y => F (x, y)) (Set.Icc c d) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
    have hfx' : ContinuousOn (fun y => F (x', y)) (Set.Icc c d) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx', hy⟩)
    rw [Real.dist_eq, ← riemannInt_sub hcd hfx' hfx]
    calc |riemannInt (fun y => F (x', y) - F (x, y)) c d|
        ≤ riemannInt (fun y => |F (x', y) - F (x, y)|) c d := riemannInt_abs_le hcd (hfx'.sub hfx)
      _ ≤ riemannInt (fun _ => ε / (2 * (d - c))) c d := by
          refine riemannInt_mono hcd (continuous_abs.comp_continuousOn (hfx'.sub hfx))
            continuousOn_const fun y hy => le_of_lt ?_
          have hdist : dist (x', y) (x, y) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hxx'
          simpa [Real.dist_eq] using hδ_uc (x', y) ⟨hx', hy⟩ (x, y) ⟨hx, hy⟩ hdist
      _ = (ε / (2 * (d - c))) * (d - c) := riemannInt_const _ c d
      _ = ε / 2 := by field_simp [hdc_pos.ne']
      _ < ε := by linarith

/-- 2D Fubini theorem for continuous functions on compact rectangles `[a, b] × [c, d]`. -/
lemma riemannInt_fubini {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    riemannInt (fun x => riemannInt (fun y => F (x, y)) c d) a b =
      riemannInt (fun y => riemannInt (fun x => F (x, y)) a b) c d := by
  have huc : UniformContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  -- Double uniform sum S₂(N) = ((b-a)/N)((d-c)/N) ∑_i ∑_j F(x_i, y_j).
  let S₂ : ℕ → ℝ := fun N =>
    unifSum (fun x => unifSum (fun y => F (x, y)) c d N) a b N
  have hS₂_symm : ∀ N, S₂ N = unifSum (fun y => unifSum (fun x => F (x, y)) a b N) c d N := by
    intro N
    simp only [S₂, unifSum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  -- Show S₂(N) → LHS (by uniform approximation of inner unifSum to inner riemannInt).
  have hLHS : Tendsto S₂ atTop
      (𝓝 (riemannInt (fun x => riemannInt (fun y => F (x, y)) c d) a b)) := by
    have hcont := continuousOn_riemannInt_param hcd hF
    have hmain := unifSum_tendsto hab hcont
    have hdiff : Tendsto (fun N =>
        S₂ N - unifSum (fun x => riemannInt (fun y => F (x, y)) c d) a b N) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_cases hzero : b = a ∨ d = c
      · refine ⟨1, fun N _ => ?_⟩
        rcases hzero with hba | hdc
        · simp [S₂, unifSum, hba, hε]
        · simp [S₂, unifSum, hdc, riemannInt_self, hε]
      · push Not at hzero
        have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hzero.1))
        have hdc_pos : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd (Ne.symm hzero.2))
        have hε' : 0 < ε / (2 * (b - a) * (d - c)) := by positivity
        obtain ⟨δ, hδ, hδ_uc⟩ :=
          Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a) * (d - c))) hε'
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((d - c) / δ)
        refine ⟨max N₀ 1, fun N hN => ?_⟩
        have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
        have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
        have hmesh : (d - c) / (N : ℝ) < δ := by
          rw [div_lt_iff₀ hNr]
          have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
          linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₀ hN0_le)]
        -- For every x ∈ [a, b], |unifSum (F (x, ·)) c d N - riemannInt (F (x, ·)) c d| ≤ (d-c) * ε'
        have hinner : ∀ x ∈ Set.Icc a b,
            |unifSum (fun y => F (x, y)) c d N - riemannInt (fun y => F (x, y)) c d| ≤
              (d - c) * (ε / (2 * (b - a) * (d - c))) := by
          intro x hx
          have hfx : ContinuousOn (fun y => F (x, y)) (Set.Icc c d) :=
            hF.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
          have hseq := (unifSum_tendsto hcd hfx).comp
            (tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ N * M) tendsto_id)
          have hle_M : ∀ M ≥ 1,
              |unifSum (fun y => F (x, y)) c d N - unifSum (fun y => F (x, y)) c d (N * M)| ≤
                (d - c) * (ε / (2 * (b - a) * (d - c))) := by
            intro M hM
            refine unifSum_refinement_bound hcd ?_ hN0 (by omega) hmesh
            intro y₁ hy₁ y₂ hy₂ hyy
            have hdist : dist (x, y₁) (x, y₂) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              simpa [Real.dist_eq] using hyy
            exact le_of_lt (by
              simpa [Real.dist_eq] using hδ_uc (x, y₁) ⟨hx, hy₁⟩ (x, y₂) ⟨hx, hy₂⟩ hdist)
          have hlim : Tendsto (fun M => |unifSum (fun y => F (x, y)) c d N -
              unifSum (fun y => F (x, y)) c d (N * M)|) atTop
              (𝓝 |unifSum (fun y => F (x, y)) c d N - riemannInt (fun y => F (x, y)) c d|) :=
            continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hseq)
          exact le_of_tendsto hlim (eventually_atTop.mpr ⟨1, hle_M⟩)
        rw [Real.dist_eq, sub_zero]
        simp only [S₂, unifSum, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [abs_mul, abs_of_pos (div_pos hba_pos hNr)]
        calc (b - a) / (N : ℝ) * |∑ k ∈ Finset.range N, _|
            ≤ (b - a) / (N : ℝ) * ∑ k ∈ Finset.range N,
                |unifSum (fun y => F (a + (k : ℝ) * (b - a) / (N : ℝ), y)) c d N -
                  riemannInt (fun y => F (a + (k : ℝ) * (b - a) / (N : ℝ), y)) c d| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (div_nonneg hba_pos.le hNr.le)
          _ ≤ (b - a) / (N : ℝ) * ∑ _k ∈ Finset.range N,
                ((d - c) * (ε / (2 * (b - a) * (d - c)))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
                (div_nonneg hba_pos.le hNr.le)
              exact hinner _ (unifSum_grid_mem hab (Finset.mem_range.mp hk))
          _ = ε / 2 := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hNr.ne', hba_pos.ne', hdc_pos.ne']
          _ < ε := by linarith
    have := hmain.add hdiff
    simpa using this
  -- Symmetrically, S₂(N) → RHS!
  have hRHS : Tendsto S₂ atTop
      (𝓝 (riemannInt (fun y => riemannInt (fun x => F (x, y)) a b) c d)) := by
    have hF' : ContinuousOn (fun p : ℝ × ℝ => F (p.2, p.1)) (Set.Icc c d ×ˢ Set.Icc a b) :=
      hF.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
    -- Apply exact same argument to F' with swapped arguments
    have hcont := continuousOn_riemannInt_param hab hF'
    have hmain := unifSum_tendsto hcd hcont
    have hdiff : Tendsto (fun N =>
        S₂ N - unifSum (fun y => riemannInt (fun x => F (x, y)) a b) c d N) atTop (𝓝 0) := by
      simp_rw [hS₂_symm]
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_cases hzero : b = a ∨ d = c
      · refine ⟨1, fun N _ => ?_⟩
        rcases hzero with hba | hdc
        · simp [unifSum, hba, riemannInt_self, hε]
        · simp [unifSum, hdc, hε]
      · push Not at hzero
        have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hzero.1))
        have hdc_pos : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd (Ne.symm hzero.2))
        have hε' : 0 < ε / (2 * (b - a) * (d - c)) := by positivity
        obtain ⟨δ, hδ, hδ_uc⟩ :=
          Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a) * (d - c))) hε'
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
        refine ⟨max N₀ 1, fun N hN => ?_⟩
        have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
        have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
        have hmesh : (b - a) / (N : ℝ) < δ := by
          rw [div_lt_iff₀ hNr]
          have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
          linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₀ hN0_le)]
        have hinner : ∀ y ∈ Set.Icc c d,
            |unifSum (fun x => F (x, y)) a b N - riemannInt (fun x => F (x, y)) a b| ≤
              (b - a) * (ε / (2 * (b - a) * (d - c))) := by
          intro y hy
          have hfy : ContinuousOn (fun x => F (x, y)) (Set.Icc a b) :=
            hF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)
          have hseq := (unifSum_tendsto hab hfy).comp
            (tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ N * M) tendsto_id)
          have hle_M : ∀ M ≥ 1,
              |unifSum (fun x => F (x, y)) a b N - unifSum (fun x => F (x, y)) a b (N * M)| ≤
                (b - a) * (ε / (2 * (b - a) * (d - c))) := by
            intro M hM
            refine unifSum_refinement_bound hab ?_ hN0 (by omega) hmesh
            intro x₁ hx₁ x₂ hx₂ hxx
            have hdist : dist (x₁, y) (x₂, y) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              simpa [Real.dist_eq] using hxx
            exact le_of_lt (by
              simpa [Real.dist_eq] using hδ_uc (x₁, y) ⟨hx₁, hy⟩ (x₂, y) ⟨hx₂, hy⟩ hdist)
          have hlim : Tendsto (fun M => |unifSum (fun x => F (x, y)) a b N -
              unifSum (fun x => F (x, y)) a b (N * M)|) atTop
              (𝓝 |unifSum (fun x => F (x, y)) a b N - riemannInt (fun x => F (x, y)) a b|) :=
            continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hseq)
          exact le_of_tendsto hlim (eventually_atTop.mpr ⟨1, hle_M⟩)
        rw [Real.dist_eq, sub_zero]
        simp only [unifSum, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [abs_mul, abs_of_pos (div_pos hdc_pos hNr)]
        calc (d - c) / (N : ℝ) * |∑ k ∈ Finset.range N, _|
            ≤ (d - c) / (N : ℝ) * ∑ k ∈ Finset.range N,
                |unifSum (fun x => F (x, c + (k : ℝ) * (d - c) / (N : ℝ))) a b N -
                  riemannInt (fun x => F (x, c + (k : ℝ) * (d - c) / (N : ℝ))) a b| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (div_nonneg hdc_pos.le hNr.le)
          _ ≤ (d - c) / (N : ℝ) * ∑ _k ∈ Finset.range N,
                ((b - a) * (ε / (2 * (b - a) * (d - c)))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
                (div_nonneg hdc_pos.le hNr.le)
              exact hinner _ (unifSum_grid_mem hcd (Finset.mem_range.mp hk))
          _ = ε / 2 := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hNr.ne', hba_pos.ne', hdc_pos.ne']
          _ < ε := by linarith
    have := hmain.add hdiff
    simpa using this
  exact tendsto_nhds_unique hLHS hRHS

/-- Exact evaluation `∫_a^b rexp x dx = rexp b - rexp a` via geometric summation. -/
lemma riemannInt_rexp {a b : ℝ} (hab : a ≤ b) :
    riemannInt rexp a b = rexp b - rexp a := by
  by_cases hba : b = a
  · subst hba; simp [riemannInt_self]
  have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))
  have ht : Tendsto (unifSum rexp a b) atTop (𝓝 (rexp b - rexp a)) := by
    have hh0 : Tendsto (fun N : ℕ => (b - a) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (b - a)
    have hratio : Tendsto (fun N : ℕ => ((b - a) / (N : ℝ)) / (rexp ((b - a) / (N : ℝ)) - 1))
        atTop (𝓝 1) := by
      have hlow : Tendsto (fun N : ℕ => 1 - (b - a) / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh0
      have hhigh : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hh0).2 (1 / 2) (by
          norm_num)] with N hN hh_lt
        have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos hba_pos (Nat.cast_pos.mpr (by omega))
        have h1 : 1 - (b - a) / (N : ℝ) ≤ rexp (-((b - a) / (N : ℝ))) := by
          simpa [sub_eq_add_neg] using one_add_le_rexp (-((b - a) / (N : ℝ)))
        have hden_pos : 0 < rexp ((b - a) / (N : ℝ)) - 1 := by
          linarith [one_add_le_rexp ((b - a) / (N : ℝ))]
        -- From 1 - h ≤ exp(-h) = 1 / exp(h), (1 - h) * exp(h) ≤ 1, so (1 - h)*(exp(h) - 1) ≤ h!
        have hmul : (1 - (b - a) / (N : ℝ)) * rexp ((b - a) / (N : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right h1 (rexp_pos ((b - a) / (N : ℝ))).le
          rwa [rexp_neg, inv_mul_cancel₀ (rexp_pos _).ne'] at this
        rw [le_div_iff₀ hden_pos]
        linarith
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos hba_pos (Nat.cast_pos.mpr (by omega))
        have hden_pos : 0 < rexp ((b - a) / (N : ℝ)) - 1 := by
          linarith [one_add_le_rexp ((b - a) / (N : ℝ))]
        rw [div_le_one hden_pos]
        linarith [one_add_le_rexp ((b - a) / (N : ℝ))]
    have hmul := hratio.mul_const (rexp b - rexp a)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let h := (b - a) / (N : ℝ)
    have hh_pos : 0 < h := div_pos hba_pos hNr
    have hr_ne : rexp h - 1 ≠ 0 := by linarith [one_add_le_rexp h]
    have hgeom : ∑ k ∈ Finset.range N, rexp (a + (k : ℝ) * (b - a) / (N : ℝ)) =
        rexp a * ((rexp h ^ N - 1) / (rexp h - 1)) := by
      have hterm : ∀ k : ℕ, rexp (a + (k : ℝ) * (b - a) / (N : ℝ)) = rexp a * (rexp h) ^ k := by
        intro k
        rw [rexp_pow_nat, ← rexp_add]
        congr 1; simp only [h]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have := geom_sum_mul (rexp h) N
      exact eq_div_of_mul_eq hr_ne this
    have hpow : rexp h ^ N = rexp (b - a) := by
      rw [rexp_pow_nat]; congr 1; simp only [h]; field_simp [hNr.ne']
    unfold unifSum
    rw [hgeom, hpow]
    have hba_exp : rexp a * (rexp (b - a) - 1) = rexp b - rexp a := by
      rw [mul_sub, mul_one, ← rexp_add]; congr 2; ring
    change h / (rexp h - 1) * (rexp b - rexp a) = h * (rexp a * ((rexp (b - a) - 1) / (rexp h - 1)))
    rw [← hba_exp]
    ring
  exact ht.limUnder_eq

lemma riemannInt_rexp_neg {a b : ℝ} (hab : a ≤ b) :
    riemannInt (fun x => rexp (-x)) a b = rexp (-a) - rexp (-b) := by
  have h := riemannInt_neg (f := rexp) (a := -b) (b := -a) (by
    linarith) rexp_continuous.continuousOn
  simp only [neg_neg] at h
  rw [h, riemannInt_rexp (by linarith)]

/-- Unnormalized standard Gaussian density `exp(-x^2 / 2)`. -/
noncomputable def gaussWeight (x : ℝ) : ℝ := rexp (-(x ^ 2) / 2)

lemma gaussWeight_continuous : Continuous gaussWeight :=
  rexp_continuous.comp (((continuous_pow 2).neg).div_const 2)

lemma gaussWeight_pos (x : ℝ) : 0 < gaussWeight x := rexp_pos _

lemma gaussWeight_neg (x : ℝ) : gaussWeight (-x) = gaussWeight x := by
  simp [gaussWeight]

lemma gaussWeight_le_rexp_abs (x : ℝ) : gaussWeight x ≤ rexp (1 / 2 - |x|) := by
  unfold gaussWeight
  apply rexp_strictMono.monotone
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (|x| - 1)]

lemma riemannInt_gaussWeight_tail_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    riemannInt gaussWeight a b ≤ rexp (1 / 2) * rexp (-a) := by
  have hle : ∀ x ∈ Set.Icc a b, gaussWeight x ≤ rexp (1 / 2) * rexp (-x) := fun x hx => by
    have h1 := gaussWeight_le_rexp_abs x
    rw [abs_of_nonneg (le_trans ha hx.1), sub_eq_add_neg, rexp_add] at h1
    exact h1
  have hcont_neg : ContinuousOn (fun x : ℝ => rexp (-x)) (Set.Icc a b) :=
    (rexp_continuous.comp continuous_neg).continuousOn
  calc riemannInt gaussWeight a b
      ≤ riemannInt (fun x => rexp (1 / 2) * rexp (-x)) a b :=
        riemannInt_mono hab gaussWeight_continuous.continuousOn
          (continuousOn_const.mul hcont_neg) hle
    _ = rexp (1 / 2) * (rexp (-a) - rexp (-b)) := by
        rw [riemannInt_const_mul (rexp (1 / 2)) hab hcont_neg, riemannInt_rexp_neg hab]
    _ ≤ rexp (1 / 2) * rexp (-a) := by
        nlinarith [rexp_pos (1 / 2), rexp_pos (-b)]

/-- Normalization constant `Z = ∫_{-∞}^∞ exp(-x^2 / 2) dx`. -/
noncomputable def gaussZ : ℝ :=
  ⨆ R : ℕ, riemannInt gaussWeight (-(R : ℝ)) (R : ℝ)

lemma gaussWeight_symm_bddAbove :
    BddAbove (Set.range (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) (R : ℝ))) := by
  refine ⟨2 * rexp (1 / 2), ?_⟩
  rintro _ ⟨R, rfl⟩
  dsimp only
  have h0 : -(R : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h1 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  rw [← riemannInt_split h0 h1 gaussWeight_continuous.continuousOn]
  have hneg : riemannInt gaussWeight (-(R : ℝ)) 0 = riemannInt gaussWeight 0 (R : ℝ) := by
    have := riemannInt_neg (f := gaussWeight) h1 gaussWeight_continuous.continuousOn
    simpa [gaussWeight_neg] using this
  rw [hneg]
  have hb := riemannInt_gaussWeight_tail_le le_rfl h1
  rw [neg_zero, rexp_zero, mul_one] at hb
  linarith

lemma gaussWeight_symm_mono :
    Monotone (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) (R : ℝ)) := by
  intro m n hmn
  dsimp only
  have hm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have h1 : -(n : ℝ) ≤ -(m : ℝ) := by linarith
  have h2 : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : (m : ℝ) ≤ (n : ℝ) := hm
  rw [← riemannInt_split h1 (le_trans h2 h3) gaussWeight_continuous.continuousOn,
    ← riemannInt_split h2 h3 gaussWeight_continuous.continuousOn]
  have hp1 :=
    riemannInt_nonneg h1 gaussWeight_continuous.continuousOn (fun x _ => (gaussWeight_pos x).le)
  have hp2 :=
    riemannInt_nonneg h3 gaussWeight_continuous.continuousOn (fun x _ => (gaussWeight_pos x).le)
  linarith

lemma tendsto_gaussZ :
    Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) (R : ℝ)) atTop (𝓝 gaussZ) :=
  tendsto_atTop_ciSup gaussWeight_symm_mono gaussWeight_symm_bddAbove

lemma gaussZ_pos : 0 < gaussZ := by
  have hle : riemannInt gaussWeight (-1) 1 ≤ gaussZ := by
    simpa [gaussZ] using le_ciSup gaussWeight_symm_bddAbove 1
  have hlow : riemannInt (fun _ => rexp (-1 / 2)) (-1) 1 ≤ riemannInt gaussWeight (-1) 1 := by
    refine riemannInt_mono (by
      norm_num) continuousOn_const gaussWeight_continuous.continuousOn fun x hx => ?_
    unfold gaussWeight
    apply rexp_strictMono.monotone
    have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith
  rw [riemannInt_const] at hlow
  linarith [rexp_pos (-1 / 2)]

/-- Unnormalized Gaussian CDF `∫_{-∞}^x exp(-t^2 / 2) dt`. -/
noncomputable def gaussCumul (x : ℝ) : ℝ :=
  limUnder atTop (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x)

lemma tendsto_gaussCumul (x : ℝ) :
    Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x) atTop (𝓝 (gaussCumul x)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|
  have hN₀_le : ∀ R ≥ N₀, -(R : ℝ) ≤ x := fun R hR => by
    have : |x| < (R : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hR)
    linarith [(abs_lt.mp this).1]
  -- Shifted sequence R ↦ riemannInt gaussWeight (-(N₀ + R)) x is monotone and bounded above!
  let seq : ℕ → ℝ := fun k => riemannInt gaussWeight (-((N₀ + k : ℕ) : ℝ)) x
  have hmono : Monotone seq := by
    intro i j hij
    have h1 : -((N₀ + j : ℕ) : ℝ) ≤ -((N₀ + i : ℕ) : ℝ) := by
      have : (N₀ + i : ℝ) ≤ (N₀ + j : ℝ) := by exact_mod_cast Nat.add_le_add_left hij N₀
      push_cast; linarith
    have h2 : -((N₀ + i : ℕ) : ℝ) ≤ x := hN₀_le (N₀ + i) (Nat.le_add_right N₀ i)
    simp only [seq]
    rw [← riemannInt_split h1 h2 gaussWeight_continuous.continuousOn]
    linarith [riemannInt_nonneg h1 gaussWeight_continuous.continuousOn (fun t _ =>
      (gaussWeight_pos t).le)]
  have hbdd : BddAbove (Set.range seq) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max |x| (N₀ : ℝ))
    refine ⟨gaussZ + riemannInt gaussWeight (-(M : ℝ)) (M : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [seq]
    have hle : x ≤ ((N₀ + k + M : ℕ) : ℝ) := by
      have h1 : |x| < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
      have h2 : (M : ℝ) ≤ ((N₀ + k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ N₀ + k + M)
      linarith [(abs_lt.mp h1).2]
    have hlow : -((N₀ + k + M : ℕ) : ℝ) ≤ -((N₀ + k : ℕ) : ℝ) := by
      have : ((N₀ + k : ℕ) : ℝ) ≤ ((N₀ + k + M : ℕ) : ℝ) := by exact_mod_cast (by
        omega : N₀ + k ≤ N₀ + k + M)
      linarith
    have hmid : -((N₀ + k : ℕ) : ℝ) ≤ x := hN₀_le (N₀ + k) (Nat.le_add_right N₀ k)
    have hbig : riemannInt gaussWeight (-((N₀ + k : ℕ) : ℝ)) x ≤
        riemannInt gaussWeight (-((N₀ + k + M : ℕ) : ℝ)) ((N₀ + k + M : ℕ) : ℝ) := by
      rw [← riemannInt_split hlow (le_trans hmid hle) gaussWeight_continuous.continuousOn,
        ← riemannInt_split hmid hle gaussWeight_continuous.continuousOn]
      have hp1 :=
        riemannInt_nonneg hlow gaussWeight_continuous.continuousOn (fun t _ =>
        (gaussWeight_pos t).le)
      have hp2 :=
        riemannInt_nonneg hle gaussWeight_continuous.continuousOn (fun t _ =>
        (gaussWeight_pos t).le)
      linarith
    have hZ : riemannInt gaussWeight (-((N₀ + k + M : ℕ) : ℝ)) ((N₀ + k + M : ℕ) : ℝ) ≤ gaussZ :=
      le_ciSup gaussWeight_symm_bddAbove (N₀ + k + M)
    have hpM := riemannInt_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M] : -(M : ℝ) ≤ (M : ℝ))
      gaussWeight_continuous.continuousOn (fun t _ => (gaussWeight_pos t).le)
    linarith
  have ht_shift : Tendsto seq atTop (𝓝 (⨆ k : ℕ, seq k)) := tendsto_atTop_ciSup hmono hbdd
  have ht :
    Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x) atTop (𝓝 (⨆ k : ℕ, seq k)) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    simpa [seq, Nat.add_comm] using ht_shift
  have heq : gaussCumul x = ⨆ k : ℕ, seq k := ht.limUnder_eq
  rwa [heq]

/-- Exact standard normal CDF `Φ(x) = (1 / Z) ∫_{-∞}^x exp(-t^2 / 2) dt`. -/
noncomputable def normalCDF (x : ℝ) : ℝ := gaussCumul x / gaussZ

lemma normalCDF_sub {a b : ℝ} (hab : a ≤ b) :
    normalCDF b - normalCDF a = riemannInt gaussWeight a b / gaussZ := by
  unfold normalCDF
  rw [← sub_div]
  congr 1
  have h1 := tendsto_gaussCumul b
  have h2 := tendsto_gaussCumul a
  have hsub := h1.sub h2
  have hconst : Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) b -
      riemannInt gaussWeight (-(R : ℝ)) a) atTop (𝓝 (riemannInt gaussWeight a b)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt |a|
    filter_upwards [eventually_ge_atTop N₀] with R hR
    have hRa : -(R : ℝ) ≤ a := by
      have : |a| < (R : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hR)
      linarith [(abs_lt.mp this).1]
    have hs := riemannInt_split hRa hab gaussWeight_continuous.continuousOn
    linarith
  exact tendsto_nhds_unique hsub hconst

lemma normalCDF_strictMono : StrictMono normalCDF := by
  intro a b hab
  have hsub := normalCDF_sub hab.le
  have hpos : 0 < riemannInt gaussWeight a b := by
    let c := min (gaussWeight a) (gaussWeight b)
    have hm : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Set.Icc a b, m ≤ gaussWeight x := by
      refine ⟨rexp (-((max |a| |b|) ^ 2) / 2), rexp_pos _, fun x hx => ?_⟩
      unfold gaussWeight
      apply rexp_strictMono.monotone
      have hxabs : |x| ≤ max |a| |b| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le a, le_max_left |a| |b|, hx.1]
        · linarith [le_abs_self b, le_max_right |a| |b|, hx.2]
      have hsq : x ^ 2 ≤ (max |a| |b|) ^ 2 := by
        rw [← sq_abs x]
        exact sq_le_sq' (by linarith [abs_nonneg x, le_max_left |a| |b|]) hxabs
      linarith
    obtain ⟨m, hm_pos, hm_le⟩ := hm
    have hlow := riemannInt_mono hab.le continuousOn_const gaussWeight_continuous.continuousOn hm_le
    rw [riemannInt_const] at hlow
    have hbm : 0 < m * (b - a) := mul_pos hm_pos (sub_pos.mpr hab)
    linarith
  have hdiv : 0 < riemannInt gaussWeight a b / gaussZ := div_pos hpos gaussZ_pos
  linarith

lemma normalCDF_continuous : Continuous normalCDF := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * gaussZ / 2, by positivity [gaussZ_pos], fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hle : ∀ a b : ℝ, a ≤ b → normalCDF b - normalCDF a ≤ (b - a) / gaussZ := fun a b hab => by
    rw [normalCDF_sub hab]
    apply div_le_div_of_nonneg_right _ gaussZ_pos.le
    have h1 := riemannInt_mono (g := fun _ => (1 : ℝ)) hab gaussWeight_continuous.continuousOn
      continuousOn_const (fun t _ => by
        unfold gaussWeight
        rw [← rexp_zero]
        exact rexp_strictMono.monotone (by nlinarith [sq_nonneg t]))
    rw [riemannInt_const, one_mul] at h1
    exact h1
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone hxy))]
    have h1 := hle x y hxy
    have h2 : y - x < ε * gaussZ / 2 := (abs_lt.mp hy).2
    calc normalCDF y - normalCDF x ≤ (y - x) / gaussZ := h1
      _ < (ε * gaussZ / 2) / gaussZ := div_lt_div_of_pos_right h2 gaussZ_pos
      _ = ε / 2 := by field_simp [gaussZ_pos.ne']
      _ < ε := by linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone hyx))]
    have h1 := hle y x hyx
    have h2 : x - y < ε * gaussZ / 2 := by linarith [(abs_lt.mp hy).1]
    calc normalCDF x - normalCDF y ≤ (x - y) / gaussZ := h1
      _ < (ε * gaussZ / 2) / gaussZ := div_lt_div_of_pos_right h2 gaussZ_pos
      _ = ε / 2 := by field_simp [gaussZ_pos.ne']
      _ < ε := by linarith

lemma normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  unfold normalCDF
  have hsum : gaussCumul x + gaussCumul (-x) = gaussZ := by
    have h1 := (tendsto_gaussCumul x).add (tendsto_gaussCumul (-x))
    have h2 : Tendsto (fun R : ℕ => riemannInt gaussWeight (-(R : ℝ)) x +
        riemannInt gaussWeight (-(R : ℝ)) (-x)) atTop (𝓝 gaussZ) := by
      refine tendsto_gaussZ.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hRx : -(R : ℝ) ≤ x ∧ x ≤ (R : ℝ) :=
        abs_le.mp (le_of_lt (lt_of_lt_of_le hN₀ (by exact_mod_cast hR)))
      have hneg : riemannInt gaussWeight (-(R : ℝ)) (-x) = riemannInt gaussWeight x (R : ℝ) := by
        have := riemannInt_neg (f := gaussWeight) hRx.2 gaussWeight_continuous.continuousOn
        simpa [gaussWeight_neg] using this
      rw [hneg, riemannInt_split hRx.1 hRx.2 gaussWeight_continuous.continuousOn]
    exact tendsto_nhds_unique h1 h2
  field_simp [gaussZ_pos.ne']
  linarith

lemma normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have := normalCDF_neg 0
  rw [neg_zero] at this
  linarith

lemma normalCDF_tendsto_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atBot]
  -- For x ≤ 0, gaussCumul x ≤ rexp (1/2) * rexp x
  have hbound : ∀ x : ℝ, x ≤ 0 → 0 ≤ normalCDF x ∧ normalCDF x ≤ rexp (1 / 2) * rexp x / gaussZ :=
    by
    intro x hx
    have ht := tendsto_gaussCumul x
    have h0 : 0 ≤ gaussCumul x := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-x)
      refine ge_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hle : -(R : ℝ) ≤ x := by
        have : -x < (R : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hR)
        linarith
      exact riemannInt_nonneg hle gaussWeight_continuous.continuousOn (fun t _ =>
        (gaussWeight_pos t).le)
    have hup : gaussCumul x ≤ rexp (1 / 2) * rexp x := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-x)
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hle : -x ≤ (R : ℝ) := le_of_lt (lt_of_lt_of_le hN₀ (by exact_mod_cast hR))
      have hneg : riemannInt gaussWeight (-(R : ℝ)) x = riemannInt gaussWeight (-x) (R : ℝ) := by
        have := riemannInt_neg (f := gaussWeight) hle gaussWeight_continuous.continuousOn
        simpa [gaussWeight_neg] using this
      rw [hneg]
      have hb := riemannInt_gaussWeight_tail_le (by linarith : 0 ≤ -x) hle
      simpa using hb
    exact ⟨div_nonneg h0 gaussZ_pos.le, div_le_div_of_nonneg_right hup gaussZ_pos.le⟩
  have htail : Tendsto (fun x : ℝ => rexp (1 / 2) * rexp x / gaussZ) atBot (𝓝 0) := by
    simpa using (rexp_tendsto_atBot.const_mul (rexp (1 / 2))).div_const gaussZ
  obtain ⟨M, hM⟩ := (tendsto_order.mp htail).2 ε hε |> eventually_atBot.mp
  refine ⟨min M 0, fun x hx => ?_⟩
  have hx0 : x ≤ 0 := le_trans hx (min_le_right _ _)
  have hxM : x ≤ M := le_trans hx (min_le_left _ _)
  have hb := hbound x hx0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb.1]
  exact lt_of_le_of_lt hb.2 (hM x hxM)

lemma normalCDF_tendsto_atTop : Tendsto normalCDF atTop (𝓝 1) := by
  have h : normalCDF = fun x => 1 - normalCDF (-x) := by
    ext x; have := normalCDF_neg x; linarith
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (normalCDF_tendsto_atBot.comp tendsto_neg_atTop_atBot)

lemma normalCDF_pos (x : ℝ) : 0 < normalCDF x := by
  have h0 : 0 ≤ normalCDF (x - 1) := by
    have hbot := normalCDF_tendsto_atBot
    have : ∀ y ≤ x - 1, normalCDF y ≤ normalCDF (x - 1) :=
      fun y hy => normalCDF_strictMono.monotone hy
    exact le_of_tendsto hbot (eventually_atBot.mpr ⟨x - 1, this⟩)
  exact lt_of_le_of_lt h0 (normalCDF_strictMono (by linarith))

lemma normalCDF_lt_one (x : ℝ) : normalCDF x < 1 := by
  have := normalCDF_pos (-x)
  rw [normalCDF_neg] at this
  linarith

end RiemannAndNormal

/-! ### Section 3A: Borel σ-Algebra, Probability Measures, Lebesgue Expectation & Products -/

section BorelAndProb

/-- Standard Borel σ-algebra on `ℝ`, generated by open sets. -/
instance borelReal : MeasurableSpace ℝ :=
  MeasurableSpace.generateFrom {s : Set ℝ | IsOpen s}

lemma rat_countable : Countable ℚ :=
  Function.Injective.countable (f := fun q : ℚ => (q.num, q.den)) fun _ _ h =>
    Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

attribute [scoped instance] rat_countable

lemma measurableSet_of_isOpen {s : Set ℝ} (hs : IsOpen s) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

lemma measurableSet_of_isClosed {s : Set ℝ} (hs : IsClosed s) : MeasurableSet s := by
  rw [← compl_compl s]
  exact (measurableSet_of_isOpen hs.isOpen_compl).compl

lemma measurableSet_Ioi_real (c : ℝ) : MeasurableSet (Set.Ioi c) :=
  measurableSet_of_isOpen isOpen_Ioi

lemma measurableSet_Iio_real (c : ℝ) : MeasurableSet (Set.Iio c) :=
  measurableSet_of_isOpen isOpen_Iio

lemma measurableSet_Iic_real (c : ℝ) : MeasurableSet (Set.Iic c) :=
  measurableSet_of_isClosed isClosed_Iic

lemma measurableSet_Ici_real (c : ℝ) : MeasurableSet (Set.Ici c) :=
  measurableSet_of_isClosed isClosed_Ici

lemma measurableSet_Ioc_real (a b : ℝ) : MeasurableSet (Set.Ioc a b) :=
  (measurableSet_Ioi_real a).inter (measurableSet_Iic_real b)

lemma measurableSet_Ioo_real (a b : ℝ) : MeasurableSet (Set.Ioo a b) :=
  measurableSet_of_isOpen isOpen_Ioo

lemma measurableSet_Icc_real (a b : ℝ) : MeasurableSet (Set.Icc a b) :=
  measurableSet_of_isClosed isClosed_Icc

lemma measurableSet_singleton_real (x : ℝ) : MeasurableSet ({x} : Set ℝ) :=
  measurableSet_of_isClosed isClosed_singleton

lemma borelReal_eq_generateFrom_Ioi :
    borelReal = MeasurableSpace.generateFrom {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c} := by
  classical
  apply le_antisymm
  · rw [borelReal, MeasurableSpace.generateFrom_le_iff]
    intro U hU
    change IsOpen U at hU
    -- Every open set in ℝ is a countable union of rational open intervals (p, q).
    have hUeq : U = ⋃ pq : ℚ × ℚ, if Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U
        then Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) else ∅ := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (by linarith : x - ε < x)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x < x + ε)
        refine ⟨(p, q), ?_⟩
        have hsub : Set.Ioo (p : ℝ) (q : ℝ) ⊆ U := fun y hy => by
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [ite_eq_left hsub]
        exact ⟨hp2, hq1⟩
      · rintro ⟨pq, hmem⟩
        by_cases hsub : Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U
        · rw [ite_eq_left hsub] at hmem; exact hsub hmem
        · rw [ite_eq_right hsub] at hmem; exact hmem.elim
    let mIoi : MeasurableSpace ℝ :=
      MeasurableSpace.generateFrom {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c}
    change @MeasurableSet ℝ mIoi U
    rw [hUeq]
    refine @MeasurableSet.iUnion _ _ mIoi _ _ (fun pq : ℚ × ℚ => ?_)
    by_cases hsub : Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U
    · rw [ite_eq_left hsub]
      have hIoo : Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) =
          Set.Ioi (pq.1 : ℝ) ∩ ⋃ n : ℕ, (Set.Ioi ((pq.2 : ℝ) - 1 / ((n : ℝ) + 1)))ᶜ := by
        ext x
        simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_iUnion, Set.mem_compl_iff,
          not_lt]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((pq.2 : ℝ) - x))
          refine ⟨n, ?_⟩
          have hpos : 0 < (pq.2 : ℝ) - x := by linarith
          have hn1 : 1 / ((pq.2 : ℝ) - x) < (n : ℝ) + 1 := by linarith
          have hinv : 1 / ((n : ℝ) + 1) < (pq.2 : ℝ) - x := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hpos).mp hn1
            linarith
          linarith
        · rintro ⟨h1, n, hn⟩
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨h1, by linarith⟩
      rw [hIoo]
      refine @MeasurableSet.inter _ mIoi _ _
        (MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c})
          ⟨(pq.1 : ℝ), rfl⟩)
        (@MeasurableSet.iUnion _ _ mIoi _ _ (fun n : ℕ =>
          @MeasurableSet.compl ℝ _ mIoi
            (MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c})
              ⟨(pq.2 : ℝ) - 1 / ((n : ℝ) + 1), rfl⟩)))
    · rw [ite_eq_right hsub]; exact @MeasurableSet.empty _ mIoi
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    exact measurableSet_Ioi_real c

lemma borelReal_eq_generateFrom_Iic :
    borelReal = MeasurableSpace.generateFrom {s : Set ℝ | ∃ c : ℝ, s = Set.Iic c} := by
  rw [borelReal_eq_generateFrom_Ioi]
  apply le_antisymm
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    have h : Set.Ioi c = (Set.Iic c)ᶜ := by ext x; simp
    rw [h]
    exact (MeasurableSpace.measurableSet_generateFrom (s :=
      {s : Set ℝ | ∃ c : ℝ, s = Set.Iic c}) ⟨c, rfl⟩).compl
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    have h : Set.Iic c = (Set.Ioi c)ᶜ := by ext x; simp
    rw [h]
    exact (MeasurableSpace.measurableSet_generateFrom (s :=
      {s : Set ℝ | ∃ c : ℝ, s = Set.Ioi c}) ⟨c, rfl⟩).compl

lemma borelReal_eq_generateFrom_Ioo :
    borelReal = MeasurableSpace.generateFrom {s : Set ℝ | ∃ a b : ℝ, s = Set.Ioo a b} := by
  rw [borelReal_eq_generateFrom_Ioi]
  apply le_antisymm
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨c, rfl⟩
    have h : Set.Ioi c = ⋃ n : ℕ, Set.Ioo c (c + (n : ℝ) + 1) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (x - c)
        exact ⟨n, hx, by linarith⟩
      · rintro ⟨n, h1, _⟩; exact h1
    rw [h]
    refine MeasurableSet.iUnion (f := fun n : ℕ => Set.Ioo c (c + (n : ℝ) + 1)) fun n =>
      MeasurableSpace.measurableSet_generateFrom (s := {s : Set ℝ | ∃ a b : ℝ, s = Set.Ioo a b})
        ⟨c, c + (n : ℝ) + 1, rfl⟩
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨a, b, rfl⟩
    rw [← borelReal_eq_generateFrom_Ioi]
    exact measurableSet_Ioo_real a b

lemma measurable_real_iff {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} :
    Measurable f ↔ ∀ c : ℝ, MeasurableSet {ω | c < f ω} := by
  constructor
  · intro hf c
    exact hf (measurableSet_Ioi_real c)
  · intro hf
    rw [Measurable, borelReal_eq_generateFrom_Ioi]
    intro s hs
    induction hs with
    | basic u hu =>
      rcases hu with ⟨c, rfl⟩
      exact hf c
    | empty => exact MeasurableSet.empty
    | compl u _ ih => exact ih.compl
    | iUnion g _ ih =>
      rw [Set.preimage_iUnion]
      exact MeasurableSet.iUnion ih

lemma measurable_of_continuous_real {f : ℝ → ℝ} (hf : Continuous f) : Measurable f := by
  rw [measurable_real_iff]
  intro c
  exact measurableSet_of_isOpen (isOpen_Ioi.preimage hf)

lemma measurable_add_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω + g ω) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < f ω + g ω} = ⋃ q : ℚ, ({ω | (q : ℝ) < f ω} ∩ {ω | c - (q : ℝ) < g ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : c - g ω < f ω)
      exact ⟨q, hq2, by linarith⟩
    · rintro ⟨q, h1, h2⟩; linarith
  rw [h]
  exact MeasurableSet.iUnion fun q =>
    (measurable_real_iff.mp hf q).inter (measurable_real_iff.mp hg (c - q))

lemma measurable_neg_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => -f ω) :=
  (measurable_of_continuous_real continuous_neg).comp hf

lemma measurable_sub_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω - g ω) := by
  simpa [sub_eq_add_neg] using measurable_add_real hf (measurable_neg_real hg)

lemma measurable_const_mul_real {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => c * f ω) :=
  (measurable_of_continuous_real (continuous_const.mul continuous_id)).comp hf

lemma measurable_mul_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω * g ω) := by
  have hsq : ∀ h : Ω → ℝ, Measurable h → Measurable (fun ω => (h ω) ^ 2) := fun h hh =>
    (measurable_of_continuous_real (continuous_pow 2)).comp hh
  have heq : (fun ω => f ω * g ω) = fun ω => (1 / 4 : ℝ) * ((f ω + g ω) ^ 2 - (f ω - g ω) ^ 2) := by
    ext ω; ring
  rw [heq]
  exact measurable_const_mul_real (1 / 4)
    (measurable_sub_real (hsq _ (measurable_add_real hf hg)) (hsq _ (measurable_sub_real hf hg)))

lemma measurable_max_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => max (f ω) (g ω)) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < max (f ω) (g ω)} = {ω | c < f ω} ∪ {ω | c < g ω} := by
    ext ω; simp
  rw [h]
  exact (measurable_real_iff.mp hf c).union (measurable_real_iff.mp hg c)

lemma measurable_min_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => min (f ω) (g ω)) := by
  have h : (fun ω => min (f ω) (g ω)) = fun ω => -max (-f ω) (-g ω) := by
    ext ω
    rcases le_total (f ω) (g ω) with hle | hle
    · rw [min_eq_left hle, max_eq_left (neg_le_neg hle), neg_neg]
    · rw [min_eq_right hle, max_eq_right (neg_le_neg hle), neg_neg]
  rw [h]
  exact measurable_neg_real (measurable_max_real (measurable_neg_real hf) (measurable_neg_real hg))

lemma measurable_ite_real {Ω : Type*} [MeasurableSpace Ω] {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => if ω ∈ s then f ω else g ω) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < if ω ∈ s then f ω else g ω} =
      (s ∩ {ω | c < f ω}) ∪ (sᶜ ∩ {ω | c < g ω}) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [h]
  exact (hs.inter (measurable_real_iff.mp hf c)).union
    (hs.compl.inter (measurable_real_iff.mp hg c))

lemma measurable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact measurable_add_real (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma measurable_iSup_monotone_real {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hbdd : ∀ ω, BddAbove (Set.range (fun n => f n ω))) :
    Measurable (fun ω => ⨆ n, f n ω) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < ⨆ n, f n ω} = ⋃ n : ℕ, {ω | c < f n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact lt_ciSup_iff (hbdd ω)
  rw [h]
  exact MeasurableSet.iUnion fun n => measurable_real_iff.mp (hf n) c

lemma measurable_of_continuous_prod_real {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Measurable F := by
  classical
  rw [measurable_real_iff]
  intro c
  -- Any open set in ℝ × ℝ is a countable union of rational open rectangles (p₁, q₁) × (p₂, q₂).
  let U := F ⁻¹' Set.Ioi c
  have hU : IsOpen U := isOpen_Ioi.preimage hF
  have hUeq : U = ⋃ pq : (ℚ × ℚ) × (ℚ × ℚ),
      if Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) ⊆ U
      then Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) else ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion]
    constructor
    · intro hxy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (x, y) hxy
      obtain ⟨p₁, hp₁1, hp₁2⟩ := exists_rat_btwn (by linarith : x - ε < x)
      obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (by linarith : x < x + ε)
      obtain ⟨p₂, hp₂1, hp₂2⟩ := exists_rat_btwn (by linarith : y - ε < y)
      obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (by linarith : y < y + ε)
      refine ⟨((p₁, q₁), (p₂, q₂)), ?_⟩
      have hsub : Set.Ioo (p₁ : ℝ) (q₁ : ℝ) ×ˢ Set.Ioo (p₂ : ℝ) (q₂ : ℝ) ⊆ U := by
        rintro ⟨x', y'⟩ ⟨hx', hy'⟩
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
          ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩
      rw [ite_eq_left hsub]
      exact ⟨⟨hp₁2, hq₁1⟩, ⟨hp₂2, hq₂1⟩⟩
    · rintro ⟨pq, hmem⟩
      by_cases hsub : Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) ⊆ U
      · rw [ite_eq_left hsub] at hmem; exact hsub hmem
      · rw [ite_eq_right hsub] at hmem; exact hmem.elim
  change MeasurableSet U
  rw [hUeq]
  refine MeasurableSet.iUnion fun pq => ?_
  by_cases hsub : Set.Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) ×ˢ Set.Ioo (pq.2.1 : ℝ) (pq.2.2 : ℝ) ⊆ U
  · rw [ite_eq_left hsub]
    exact (measurableSet_Ioo_real _ _).prod (measurableSet_Ioo_real _ _)
  · rw [ite_eq_right hsub]; exact MeasurableSet.empty

/-- A countably additive sub-probability measure (`prob Set.univ ≤ 1`) on a measurable space `Ω`. -/
structure SubProbMeasure (Ω : Type*) [MeasurableSpace Ω] where
  /-- Measure assigned to a set. -/
  prob : Set Ω → ℝ
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_univ_le_one : prob Set.univ ≤ 1
  prob_empty : prob ∅ = 0
  prob_mono : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → s ⊆ t → prob s ≤ prob t
  prob_iUnion : ∀ f : ℕ → Set Ω, (∀ n, MeasurableSet (f n)) →
    Pairwise (Disjoint on f) → HasSum (fun n => prob (f n)) (prob (⋃ n, f n))

/-- A countably additive probability measure (`prob Set.univ = 1`) on a measurable space `Ω`. -/
structure ProbMeasure (Ω : Type*) [MeasurableSpace Ω] extends SubProbMeasure Ω where
  prob_univ : prob Set.univ = 1

/-- Equality of two sub-probability measures on all measurable sets. -/
def SubProbEq {Ω : Type*} [MeasurableSpace Ω] (μ ν : SubProbMeasure Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet s → μ.prob s = ν.prob s

namespace SubProbMeasure

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

lemma prob_le_univ (μ : SubProbMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    μ.prob s ≤ μ.prob Set.univ :=
  μ.prob_mono hs MeasurableSet.univ (Set.subset_univ s)

lemma prob_le_one (μ : SubProbMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    μ.prob s ≤ 1 :=
  le_trans (μ.prob_le_univ hs) μ.prob_univ_le_one

lemma prob_union (μ : SubProbMeasure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    μ.prob (s ∪ t) = μ.prob s + μ.prob t := by
  let f : ℕ → Set Ω := fun n => match n with | 0 => s | 1 => t | _ => ∅
  have hf_meas : ∀ n, MeasurableSet (f n) := by
    intro n
    cases n with
    | zero => exact hs
    | succ n =>
      cases n with
      | zero => exact ht
      | succ _ => exact MeasurableSet.empty
  have hf_disj : Pairwise (Disjoint on f) := by
    intro i j hij
    change Disjoint (f i) (f j)
    cases i with
    | zero => cases j with
      | zero => exact (hij rfl).elim
      | succ j => cases j with | zero => exact hdisj | succ _ => simp [f]
    | succ i => cases i with
      | zero => cases j with
        | zero => exact hdisj.symm
        | succ j => cases j with | zero => exact (hij rfl).elim | succ _ => simp [f]
      | succ _ => simp [f]
  have hsum := μ.prob_iUnion f hf_meas hf_disj
  have hunion : (⋃ n, f n) = s ∪ t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact Or.inl hn
      | succ n => cases n with | zero => exact Or.inr hn | succ _ => exact hn.elim
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  rw [hunion] at hsum
  have hfin : HasSum (fun n => μ.prob (f n)) (∑ n ∈ Finset.range 2, μ.prob (f n)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hge : 2 ≤ n := by have := Finset.mem_range.not.mp hn; omega
    cases n with
    | zero => omega
    | succ n => cases n with | zero => omega | succ _ => exact μ.prob_empty
  have heq := hsum.unique hfin
  simpa [Finset.sum_range_succ, f] using heq

lemma prob_compl (μ : SubProbMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    μ.prob sᶜ = μ.prob Set.univ - μ.prob s := by
  have h := μ.prob_union hs hs.compl disjoint_compl_right
  rw [Set.union_compl_self] at h
  linarith

lemma prob_diff (μ : SubProbMeasure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : t ⊆ s) :
    μ.prob (s \ t) = μ.prob s - μ.prob t := by
  have h := μ.prob_union ht (hs.diff ht) disjoint_sdiff_self_right
  rw [Set.union_sdiff_cancel hst] at h
  linarith

lemma prob_finset_biUnion (μ : SubProbMeasure Ω) {ι : Type*} (I : Finset ι)
    {f : ι → Set Ω} (hf : ∀ i ∈ I, MeasurableSet (f i))
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    μ.prob (⋃ i ∈ I, f i) = ∑ i ∈ I, μ.prob (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.prob_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_m : MeasurableSet (f a) := hf a (Finset.mem_insert_self a s)
    have hs_m : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hda : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [μ.prob_union ha_m hs_m hda, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (hdisj.subset (Finset.subset_insert a s))]

lemma prob_union_le (μ : SubProbMeasure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.prob (s ∪ t) ≤ μ.prob s + μ.prob t := by
  have h := μ.prob_union hs (ht.diff hs) disjoint_sdiff_self_right
  rw [Set.union_sdiff_self] at h
  rw [h]
  linarith [μ.prob_mono (ht.diff hs) ht Set.sdiff_subset]

lemma prob_finset_biUnion_le (μ : SubProbMeasure Ω) {ι : Type*} (I : Finset ι)
    {f : ι → Set Ω} (hf : ∀ i ∈ I, MeasurableSet (f i)) :
    μ.prob (⋃ i ∈ I, f i) ≤ ∑ i ∈ I, μ.prob (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.prob_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_m : MeasurableSet (f a) := hf a (Finset.mem_insert_self a s)
    have hs_m : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact le_trans (μ.prob_union_le ha_m hs_m)
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma prob_tendsto_iUnion_mono (μ : SubProbMeasure Ω) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s) :
    Tendsto (fun n => μ.prob (s n)) atTop (𝓝 (μ.prob (⋃ n, s n))) := by
  let d : ℕ → Set Ω := fun n => match n with | 0 => s 0 | k + 1 => s (k + 1) \ s k
  have hd_meas : ∀ n, MeasurableSet (d n) := fun n => by
    cases n with | zero => exact hs 0 | succ k => exact (hs (k + 1)).diff (hs k)
  have hd_disj : Pairwise (Disjoint on d) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    cases j with
    | zero => omega
    | succ k =>
      have hsub : d i ⊆ s k := by
        cases i with
        | zero => exact hmono (Nat.zero_le k)
        | succ i' => exact Set.Subset.trans Set.sdiff_subset (hmono (by omega))
      exact Set.disjoint_of_subset_left hsub disjoint_sdiff_self_right
  have hunion : (⋃ n, d n) = ⋃ n, s n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      cases n with | zero => exact ⟨0, hn⟩ | succ k => exact ⟨k + 1, hn.1⟩
    · intro h
      classical
      have hk : x ∈ s (Nat.find h) := Nat.find_spec h
      have hmin : ∀ m < Nat.find h, x ∉ s m := fun m hm => Nat.find_min h hm
      generalize Nat.find h = k at hk hmin
      cases k with
      | zero => exact ⟨0, hk⟩
      | succ k' => exact ⟨k' + 1, hk, hmin k' (Nat.lt_succ_self k')⟩
  have hsum := μ.prob_iUnion d hd_meas hd_disj
  rw [hunion] at hsum
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), μ.prob (d k) = μ.prob (s N) := by
    intro N
    induction N with
    | zero => simp [d]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hdiff := μ.prob_diff (hs (N + 1)) (hs N) (hmono (Nat.le_succ N))
      simp only [d]
      linarith
  have ht := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun N => ?_
  simpa [Function.comp_apply] using hpart N

lemma prob_tendsto_iInter_anti (μ : SubProbMeasure Ω) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) :
    Tendsto (fun n => μ.prob (s n)) atTop (𝓝 (μ.prob (⋂ n, s n))) := by
  have hcomp := μ.prob_tendsto_iUnion_mono (fun n => (hs n).compl)
    (fun i j hij => Set.compl_subset_compl.mpr (hanti hij))
  rw [← Set.compl_iInter, μ.prob_compl (MeasurableSet.iInter hs)] at hcomp
  have hsub := (tendsto_const_nhds (x := μ.prob Set.univ)).sub hcomp
  rw [sub_sub_cancel] at hsub
  refine hsub.congr fun n => ?_
  rw [μ.prob_compl (hs n), sub_sub_cancel]

/-- Pushforward of a sub-probability measure along a measurable map. -/
def map (μ : SubProbMeasure Ω) (g : Ω → Ω') (hg : Measurable g) : SubProbMeasure Ω' where
  prob s := μ.prob (g ⁻¹' s)
  prob_nonneg s := μ.prob_nonneg _
  prob_univ_le_one := by simpa using μ.prob_univ_le_one
  prob_empty := by simpa using μ.prob_empty
  prob_mono s t hs ht hst := μ.prob_mono (hg hs) (hg ht) (Set.preimage_mono hst)
  prob_iUnion f hf hdisj := by
    rw [Set.preimage_iUnion]
    exact μ.prob_iUnion (fun n => g ⁻¹' f n) (fun n => hg (hf n))
      (fun i j hij => (hdisj hij).preimage g)

/-- Exact dyadic layer-cake partial sum for a `[0, 1]`-valued function `f`. -/
noncomputable def expectApprox (μ : SubProbMeasure Ω) (f : Ω → ℝ) (m : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}

/-- Exact Lebesgue expectation `∫ f dμ` for measurable `f : Ω → [0, 1]`,
defined as the supremum of dyadic layer-cake approximations `expectApprox μ f m`. -/
noncomputable def expect (μ : SubProbMeasure Ω) (f : Ω → ℝ) : ℝ :=
  ⨆ m : ℕ, expectApprox μ f m

lemma expectApprox_nonneg (μ : SubProbMeasure Ω) (f : Ω → ℝ) (m : ℕ) :
    0 ≤ expectApprox μ f m := by
  unfold expectApprox
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => μ.prob_nonneg _)

lemma expectApprox_le_univ (μ : SubProbMeasure Ω) {f : Ω → ℝ} (hf : Measurable f) (m : ℕ) :
    expectApprox μ f m ≤ μ.prob Set.univ := by
  unfold expectApprox
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
    μ.prob {ω | (k : ℝ) / (2 : ℝ) ^ m < f ω}
      ≤ (1 / (2 : ℝ) ^ m) * ∑ _k ∈ Finset.Icc (1 : ℕ) (2 ^ m), μ.prob Set.univ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        exact μ.prob_le_univ (measurable_real_iff.mp hf _)
    _ = μ.prob Set.univ := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        field_simp [h2m.ne']


end SubProbMeasure
end BorelAndProb
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
