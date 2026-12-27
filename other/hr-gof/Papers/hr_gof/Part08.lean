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

public import Papers.hr_gof.Part07

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 8)

Part 8 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section HuslerReissDefinitions
open SubProbMeasure

/-- Key Pareto-margin affine-to-tail theorem: if `P` has exact `pareto1` univariate margins,
lies in `InAffineMDA P (huslerReissCDF Γ hΓ)`, and along a diverging sequence `m k → ∞` has
asymptotic tail exponent `m k * P {∃ j, m k * z j < v j} → L z` (homogeneous of degree `-1`),
then `L z = huslerReissExponent Γ hΓ z` at every positive injective `z`! -/
theorem pareto_margins_affine_to_tail {d : ℕ} {P : SubProbMeasure (Fin d → ℝ)}
    (hP_marg : ∀ j : Fin d, SubProbEq (P.map (fun v => v j) (measurable_pi_apply j)) pareto1)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogramMatrix Γ)
    (hMDA : InAffineMDA P (huslerReissCDF Γ hΓ))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {L : (Fin d → ℝ) → ℝ}
    (hL_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k : ℕ =>
        (m k : ℝ) * P.prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j}) atTop (𝓝 (L z)))
    (hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c) :
    ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → Function.Injective z →
      L z = huslerReissExponent Γ hΓ z := by
  cases d with
  | zero =>
    intro z _ _
    have h0 : ∀ k : ℕ,
      (m k : ℝ) * P.prob {v : Fin 0 → ℝ | ∃ j : Fin 0, (m k : ℝ) * z j < v j} = 0 := fun k => by
      have hemp : {v : Fin 0 → ℝ | ∃ j : Fin 0, (m k : ℝ) * z j < v j} = ∅ := by ext v; simp
      rw [hemp, P.prob_empty, mul_zero]
    have hL0 : L z = 0 :=
      tendsto_nhds_unique (hL_lim z (fun j => j.elim0)) (tendsto_const_nhds.congr fun k =>
      (h0 k).symm)
    simp [hL0, huslerReissExponent]
  | succ d' =>
    obtain ⟨a, b, ha_pos, hconv⟩ := hMDA
    have hP1 : P.prob Set.univ = 1 := by
      have h := hP_marg 0 Set.univ MeasurableSet.univ
      simpa [SubProbMeasure.map, pareto1_univ] using h
    have hconv_pow : ∀ x : Fin (d' + 1) → ℝ, (∀ k, 0 < x k) → Function.Injective x →
        Tendsto (fun n : ℕ => (P.prob {v | ∀ k, v k ≤ a n k * x k + b n k}) ^ n)
          atTop (𝓝 (rexp (-(huslerReissExponent Γ hΓ x)))) := fun x hx_pos hx_inj => by
      have hc := hconv x (huslerReissCDF_continuousAt_of_injective hΓ hx_pos hx_inj)
      have hG : huslerReissCDF Γ hΓ x = rexp (-(huslerReissExponent Γ hΓ x)) := by
        classical simp [huslerReissCDF, hx_pos]
      rw [hG] at hc
      exact hc.congr fun n => iidSubProb_max_prob_eq_pow P n (a n) (b n) x (ha_pos n)
    -- Step 1: Lower bound on marginal CDF power for every j and every y > 0
    have hmarg_low : ∀ (j : Fin (d' + 1)) (y : ℝ), 0 < y →
        ∀ ε > 0, ∀ᶠ n in atTop, rexp (-1 / y) - ε < (P.prob {v | v j ≤ a n j * y + b n j}) ^ n := by
      intro j y hy ε hε
      have hG_lim : Tendsto (fun M : ℝ => rexp (-(huslerReissExponent Γ hΓ (margVec j y M))))
          atTop (𝓝 (rexp (-1 / y))) := by
        have h :=
          rexp_continuous.continuousAt.tendsto.comp
          (huslerReissExponent_marginal_tendsto hΓ j hy).neg
        rw [← neg_div] at h
        exact h.congr fun _ => rfl
      obtain ⟨M₀, hM₀⟩ :=
        eventually_atTop.mp ((tendsto_order.mp hG_lim).1 (rexp (-1 / y) - ε / 2) (by linarith))
      let M := max M₀ (y + 1)
      have hM_gt : y < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hM_val : rexp (-1 / y) - ε / 2 < rexp (-(huslerReissExponent Γ hΓ (margVec j y M))) :=
        hM₀ M (le_max_left _ _)
      obtain ⟨hpos, hinj⟩ := margVec_pos_inj j hy hM_gt
      have ht := hconv_pow (margVec j y M) hpos hinj
      filter_upwards [(tendsto_order.mp ht).1 (rexp (-1 / y) - ε) (by linarith)] with n hn
      have hA_m :
        MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} := by
        have : {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} =
            ⋂ k, (fun v : Fin (d' + 1) → ℝ => v k) ⁻¹' Set.Iic (a n k * margVec j y M k + b n k) :=
              by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun k =>
          (measurable_pi_apply k) (measurableSet_Iic_real _)
      have hB_m : MeasurableSet {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} := by
        change MeasurableSet ((fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a n j * y + b n j))
        exact (measurable_pi_apply j) (measurableSet_Iic_real _)
      have hsub : {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} ⊆
          {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} := fun v hv => by
        simpa [margVec] using hv j
      have hle := pow_le_pow_left₀ (P.prob_nonneg _) (P.prob_mono hA_m hB_m hsub) n
      linarith
    -- Step 2: Full marginal convergence (P {v j ≤ a n j * y + b n j})^n → rexp (-1 / y)
    have hmarg_lim : ∀ (j : Fin (d' + 1)) (y : ℝ), 0 < y →
        Tendsto (fun n : ℕ =>
          (P.prob {v | v j ≤ a n j * y + b n j}) ^ n) atTop (𝓝 (rexp (-1 / y))) := by
      intro j y hy
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hG_lim : Tendsto (fun M : ℝ => rexp (-(huslerReissExponent Γ hΓ (margVec j y M))))
          atTop (𝓝 (rexp (-1 / y))) := by
        have h :=
          rexp_continuous.continuousAt.tendsto.comp
          (huslerReissExponent_marginal_tendsto hΓ j hy).neg
        rw [← neg_div] at h
        exact h.congr fun _ => rfl
      obtain ⟨M₁, hM₁⟩ :=
        eventually_atTop.mp ((tendsto_order.mp hG_lim).2 (rexp (-1 / y) + ε / 3) (by linarith))
      let M := max (max M₁ (y + 1)) (6 * ((d' + 1 : ℕ) : ℝ) / ε + 1)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hM_gt_y : y < M := lt_of_lt_of_le (by
        linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hM_val : rexp (-(huslerReissExponent Γ hΓ (margVec j y M))) < rexp (-1 / y) + ε / 3 :=
        hM₁ M (le_trans (le_max_left _ _) (le_max_left _ _))
      have hM_err : 2 * ((d' + 1 : ℕ) : ℝ) / M < ε / 3 := by
        have hM_gt : 6 * ((d' + 1 : ℕ) : ℝ) / ε < M := lt_of_lt_of_le (by
          linarith) (le_max_right _ _)
        rw [div_lt_iff₀ hM_pos]
        have := (div_lt_iff₀ hε).mp hM_gt
        linarith
      -- For every k ≠ j, eventually n * P(v k > a n k * (M + k) + b n k) ≤ 2 / M!
      have htail_k : ∀ k : Fin (d' + 1), k ≠ j →
          ∀ᶠ (n : ℕ) in atTop,
            (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} ≤ 2 / M := by
        intro k _
        have hMk_pos : 0 < M + (k.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
        have hexp_gap : rexp (-2 / M) < rexp (-1 / (M + (k.val : ℝ))) := by
          apply rexp_strictMono
          have h1 : 1 / (M + (k.val : ℝ)) ≤ 1 / M :=
            one_div_le_one_div_of_le hM_pos (by linarith [Nat.cast_nonneg (α := ℝ) k.val])
          have h2 : 1 / M < 2 / M := by
            rw [div_lt_div_iff_of_pos_right hM_pos]; norm_num
          rw [neg_div, neg_div]
          linarith
        have hlow_k := hmarg_low k (M + (k.val : ℝ)) hMk_pos
          (rexp (-1 / (M + (k.val : ℝ))) - rexp (-2 / M)) (sub_pos.mpr hexp_gap)
        filter_upwards [hlow_k] with n hn
        have hn' : rexp (-2 / M) < (P.prob {v | v k ≤ a n k * (M + (k.val : ℝ)) + b n k}) ^ n := by
          linarith
        let q := P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k}
        have hpq : P.prob {v | v k ≤ a n k * (M + (k.val : ℝ)) + b n k} = 1 - q := by
          have hcompl : {v : Fin (d' + 1) → ℝ | a n k * (M + (k.val : ℝ)) + b n k < v k} =
              ({v : Fin (d' + 1) → ℝ | v k ≤ a n k * (M + (k.val : ℝ)) + b n k})ᶜ := by ext v; simp
          have hm_k :
            MeasurableSet {v : Fin (d' + 1) → ℝ | v k ≤ a n k * (M + (k.val : ℝ)) + b n k} := by
            change MeasurableSet ((fun v : Fin (d' + 1) → ℝ =>
              v k) ⁻¹' Set.Iic (a n k * (M + (k.val : ℝ)) + b n k))
            exact (measurable_pi_apply k) (measurableSet_Iic_real _)
          have h := P.prob_compl hm_k
          rw [← hcompl, hP1] at h
          simp only [q]; linarith
        rw [hpq] at hn'
        have h1q_le : 1 - q ≤ rexp (-q) := by simpa [sub_eq_add_neg] using one_add_le_rexp (-q)
        have h1q_nn : 0 ≤ 1 - q := by rw [← hpq]; exact P.prob_nonneg _
        have hpow_le : (1 - q) ^ n ≤ rexp (-((n : ℝ) * q)) := by
          calc (1 - q) ^ n ≤ (rexp (-q)) ^ n := pow_le_pow_left₀ h1q_nn h1q_le n
            _ = rexp ((n : ℝ) * (-q)) := rexp_pow_nat (-q) n
            _ = rexp (-((n : ℝ) * q)) := by ring_nf
        have hrexp_lt : rexp (-2 / M) < rexp (-((n : ℝ) * q)) := lt_of_lt_of_le hn' hpow_le
        have harg : -2 / M < -((n : ℝ) * q) := by
          by_contra hle; push Not at hle
          exact not_lt.mpr (rexp_strictMono.monotone hle) hrexp_lt
        rw [neg_div] at harg
        linarith
      have htail_all : ∀ᶠ (n : ℕ) in atTop, ∀ k ∈ Finset.univ.erase j,
          (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} ≤ 2 / M :=
        (eventually_all_finset (Finset.univ.erase j)).mpr fun k hk =>
          htail_k k (Finset.mem_erase.mp hk).1
      obtain ⟨hpos, hinj⟩ := margVec_pos_inj j hy hM_gt_y
      have hconvM := hconv_pow (margVec j y M) hpos hinj
      have hev_all : ∀ᶠ (n : ℕ) in atTop,
          rexp (-1 / y) - ε < (P.prob {v | v j ≤ a n j * y + b n j}) ^ n ∧
          (P.prob {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}) ^ n <
            rexp (-1 / y) + 2 * ε / 3 ∧
          ∀ k ∈ Finset.univ.erase j,
            (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} ≤ 2 / M :=
        (hmarg_low j y hy ε hε).and
          (((tendsto_order.mp hconvM).2 (rexp (-1 / y) + 2 * ε / 3) (by linarith)).and htail_all)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hlow_n, hA_lt, htail_n⟩ := hN n hn
      let A := P.prob {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}
      let p := P.prob {v | v j ≤ a n j * y + b n j}
      have hA_m :
        MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} := by
        have : {v : Fin (d' + 1) → ℝ | ∀ k, v k ≤ a n k * margVec j y M k + b n k} =
            ⋂ k, (fun v : Fin (d' + 1) → ℝ => v k) ⁻¹' Set.Iic (a n k * margVec j y M k + b n k) :=
              by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun k =>
          (measurable_pi_apply k) (measurableSet_Iic_real _)
      have hp_m : MeasurableSet {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} := by
        change MeasurableSet ((fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a n j * y + b n j))
        exact (measurable_pi_apply j) (measurableSet_Iic_real _)
      have hAp : A ≤ p := P.prob_mono hA_m hp_m (fun v hv => by simpa [margVec] using hv j)
      have hdiff_sub : {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} \
          {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k} ⊆
          ⋃ k ∈ Finset.univ.erase j, {v | a n k * (M + (k.val : ℝ)) + b n k < v k} := by
        rintro v ⟨hvj, hnot⟩
        simp only [Set.mem_ofPred_eq, not_forall, not_le] at hnot
        obtain ⟨k, hk⟩ := hnot
        have hkj : k ≠ j := by
          rintro rfl; simp only [margVec, ↓reduceIte] at hk; exact not_lt.mpr hvj hk
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, ?_⟩
        simpa [margVec, hkj] using hk
      have hU_m :
        MeasurableSet (⋃ k ∈ Finset.univ.erase j,
        {v : Fin (d' + 1) → ℝ | a n k * (M + (k.val : ℝ)) + b n k < v k}) :=
        MeasurableSet.biUnion (Finset.univ.erase j).countable_toSet fun k _ => by
          change MeasurableSet ((fun v : Fin (d' + 1) → ℝ => v k) ⁻¹' Set.Ioi _)
          exact (measurable_pi_apply k) (measurableSet_Ioi_real _)
      have hpA_le : p - A ≤ ∑ k ∈ Finset.univ.erase j,
        P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} := by
        have hsub : {v : Fin (d' + 1) → ℝ | v j ≤ a n j * y + b n j} ⊆
            {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k} ∪
            ({v | v j ≤ a n j * y + b n j} \ {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}) :=
              fun v hv => by
          by_cases h : v ∈ {v | ∀ k, v k ≤ a n k * margVec j y M k + b n k}
          · exact Or.inl h
          · exact Or.inr ⟨hv, h⟩
        have h1 := le_trans (P.prob_mono hp_m (hA_m.union (hp_m.diff hA_m)) hsub)
          (P.prob_union_le hA_m (hp_m.diff hA_m))
        have h2 := le_trans (P.prob_mono (hp_m.diff hA_m) hU_m hdiff_sub)
          (P.prob_finset_biUnion_le (Finset.univ.erase j) fun k _ => by
            change MeasurableSet ((fun v : Fin (d' + 1) → ℝ => v k) ⁻¹' Set.Ioi _)
            exact (measurable_pi_apply k) (measurableSet_Ioi_real _))
        linarith
      have hnpA : (n : ℝ) * (p - A) ≤ 2 * ((d' + 1 : ℕ) : ℝ) / M := by
        calc (n : ℝ) * (p - A)
            ≤ (n : ℝ) * ∑ k ∈ Finset.univ.erase j,
              P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} :=
              mul_le_mul_of_nonneg_left hpA_le (Nat.cast_nonneg n)
          _ = ∑ k ∈ Finset.univ.erase j,
            (n : ℝ) * P.prob {v | a n k * (M + (k.val : ℝ)) + b n k < v k} :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _k ∈ Finset.univ.erase j, (2 / M) := Finset.sum_le_sum fun k hk => htail_n k hk
          _ = ((Finset.univ.erase j).card : ℝ) * (2 / M) := by simp
          _ ≤ ((d' + 1 : ℕ) : ℝ) * (2 / M) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast le_trans (Finset.card_erase_le) (by simp)
          _ = 2 * ((d' + 1 : ℕ) : ℝ) / M := by ring
      have hpow_diff := pow_sub_pow_le_mul (P.prob_nonneg _) hAp (P.prob_le_one hp_m) n
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    -- Step 3: Deduce (a n j * y + b n j) / n → y for every j and every y > 0!
    have hlin_lim : ∀ (j : Fin (d' + 1)) (y : ℝ), 0 < y →
        Tendsto (fun n : ℕ => (a n j * y + b n j) / (n : ℝ)) atTop (𝓝 y) := by
      intro j y hy
      let u : ℕ → ℝ := fun n => 1 / max 1 (a n j * y + b n j)
      have hprob_u : ∀ n : ℕ, P.prob {v | v j ≤ a n j * y + b n j} = 1 - u n := fun n => by
        have h := hP_marg j (Set.Iic (a n j * y + b n j)) (measurableSet_Iic_real _)
        change P.prob {v | v j ≤ a n j * y + b n j} =
          pareto1.prob (Set.Iic (a n j * y + b n j)) at h
        rw [h, pareto1_Iic, paretoCDF_eq_max]
      have hpow_u : Tendsto (fun n : ℕ => (1 - u n) ^ n) atTop (𝓝 (rexp (-(1 / y)))) := by
        have h := hmarg_lim j y hy
        rw [neg_div] at h
        simpa [hprob_u] using h
      have hu_01 : ∀ n : ℕ, 0 ≤ u n ∧ u n ≤ 1 := fun n => by
        have hpos : (0 : ℝ) < max 1 (a n j * y + b n j) := lt_of_lt_of_le one_pos (le_max_left _ _)
        exact ⟨div_nonneg zero_le_one hpos.le, div_le_one_of_le₀ (le_max_left _ _) hpos.le⟩
      have hnu_lim : Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 (1 / y)) :=
        tendsto_mul_of_one_sub_pow hu_01 hpow_u
      -- Invert n * u n → 1 / y to get max 1 (a n j * y + b n j) / n → y!
      have hmax_lim : Tendsto (fun n : ℕ => max 1 (a n j * y + b n j) / (n : ℝ)) atTop (𝓝 y) := by
        have hinv := hnu_lim.inv₀ (div_pos one_pos hy).ne'
        rw [one_div, inv_inv] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n h1
        have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmax_pos : (0 : ℝ) < max 1 (a n j * y + b n j) :=
          lt_of_lt_of_le one_pos (le_max_left _ _)
        simp only [u]
        field_simp [hnr.ne', hmax_pos.ne']
      refine hmax_lim.congr' ?_
      filter_upwards [(tendsto_order.mp hmax_lim).1 (y / 2) (by
        linarith), eventually_gt_atTop (Nat.ceil (2 / y))] with n hn hnc
      have hgt1 : 1 < max 1 (a n j * y + b n j) := by
        have hnr : 2 / y < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (2 / y)) (by exact_mod_cast hnc)
        have hnr_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hnr
        have h1 : (y / 2) * (n : ℝ) < max 1 (a n j * y + b n j) := (lt_div_iff₀ hnr_pos).mp hn
        have h2 : 1 < (y / 2) * (n : ℝ) := by
          have := (div_lt_iff₀ hy).mp hnr
          linarith
        linarith
      have hge1 : 1 ≤ a n j * y + b n j := by
        by_contra hlt; push Not at hlt
        rw [max_eq_left hlt.le] at hgt1; exact lt_irrefl 1 hgt1
      rw [max_eq_right hge1]
    -- Step 4: Sandwich (P {∀ j, v j ≤ a(m k) j * z j + b(m k) j})^(m k) via homogeneity of L!
    intro z hz_pos hz_inj
    have hL_nn : 0 ≤ L z :=
      ge_of_tendsto (hL_lim z hz_pos)
        (Eventually.of_forall fun k => mul_nonneg (Nat.cast_nonneg _) (P.prob_nonneg _))
    have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        L z / (1 + ε) ≤ huslerReissExponent Γ hΓ z ∧ huslerReissExponent Γ hΓ z ≤ L z / (1 - ε) :=
          by
      intro ε hε hε_half
      have h1m : 0 < 1 - ε := by linarith
      have h1p : 0 < 1 + ε := by linarith
      have hlin_z : ∀ j : Fin (d' + 1),
          Tendsto (fun k : ℕ => (a (m k) j * z j + b (m k) j) / (m k : ℝ)) atTop (𝓝 (z j)) :=
            fun j =>
        (hlin_lim j (z j) (hz_pos j)).comp hm
      have hsand : ∀ j : Fin (d' + 1), ∀ᶠ k in atTop,
          (1 - ε) * (m k : ℝ) * z j ≤ a (m k) j * z j + b (m k) j ∧
          a (m k) j * z j + b (m k) j ≤ (1 + ε) * (m k : ℝ) * z j := fun j => by
        have hlo := (tendsto_order.mp (hlin_z j)).1 ((1 - ε) * z j) (by nlinarith [hz_pos j])
        have hhi := (tendsto_order.mp (hlin_z j)).2 ((1 + ε) * z j) (by nlinarith [hz_pos j])
        filter_upwards [hlo, hhi, (tendsto_atTop.mp hm) 1] with k hklo hkhi hmk
        have hmpos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by omega)
        exact ⟨by have := (lt_div_iff₀ hmpos).mp hklo; linarith,
               by have := (div_lt_iff₀ hmpos).mp hkhi; linarith⟩
      have hsand_all : ∀ᶠ k in atTop, ∀ j : Fin (d' + 1),
          (1 - ε) * (m k : ℝ) * z j ≤ a (m k) j * z j + b (m k) j ∧
          a (m k) j * z j + b (m k) j ≤ (1 + ε) * (m k : ℝ) * z j :=
        ((eventually_all_finset Finset.univ).mpr fun j _ => hsand j).mono fun k hk j =>
          hk j (Finset.mem_univ j)
      have hmid_lim :
        Tendsto (fun k : ℕ => (P.prob {v | ∀ j, v j ≤ a (m k) j * z j + b (m k) j}) ^ (m k))
          atTop (𝓝 (rexp (-(huslerReissExponent Γ hΓ z)))) :=
        (hconv_pow z hz_pos hz_inj).comp hm
      have hlow_lim : Tendsto (fun k : ℕ =>
          (1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 - ε) * z j) < v j}) ^ (m k))
          atTop (𝓝 (rexp (-(L z / (1 - ε))))) := by
        have hL1 := hL_lim (fun j => (1 - ε) * z j) (fun j => mul_pos h1m (hz_pos j))
        rw [hL_hom (1 - ε) h1m z hz_pos] at hL1
        exact tendsto_one_sub_pow_subseq hm hL1
      have hhi_lim : Tendsto (fun k : ℕ =>
          (1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 + ε) * z j) < v j}) ^ (m k))
          atTop (𝓝 (rexp (-(L z / (1 + ε))))) := by
        have hL2 := hL_lim (fun j => (1 + ε) * z j) (fun j => mul_pos h1p (hz_pos j))
        rw [hL_hom (1 + ε) h1p z hz_pos] at hL2
        exact tendsto_one_sub_pow_subseq hm hL2
      have hle_left : rexp (-(L z / (1 - ε))) ≤ rexp (-(huslerReissExponent Γ hΓ z)) := by
        refine le_of_tendsto_of_tendsto hlow_lim hmid_lim ?_
        filter_upwards [hsand_all] with k hk
        have hA_m :
          MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic ((m k : ℝ) * ((1 - ε) * z j)) :=
                by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j =>
            (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hB_m :
          MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a (m k) j * z j + b (m k) j) :=
                by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j =>
            (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hcompl : 1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 - ε) * z j) < v j} =
            P.prob {v | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)} := by
          have hc : {v : Fin (d' + 1) → ℝ | ∃ j, (m k : ℝ) * ((1 - ε) * z j) < v j} =
              ({v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 - ε) * z j)})ᶜ := by
            ext v; simp [not_le]
          rw [hc, P.prob_compl hA_m, hP1]; ring
        rw [hcompl]
        refine pow_le_pow_left₀ (P.prob_nonneg _) (P.prob_mono hA_m hB_m fun v hv j => ?_) (m k)
        have h1 : (m k : ℝ) * ((1 - ε) * z j) = (1 - ε) * (m k : ℝ) * z j := by ring
        linarith [hv j, (hk j).1]
      have hle_right : rexp (-(huslerReissExponent Γ hΓ z)) ≤ rexp (-(L z / (1 + ε))) := by
        refine le_of_tendsto_of_tendsto hmid_lim hhi_lim ?_
        filter_upwards [hsand_all] with k hk
        have hA_m :
          MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ a (m k) j * z j + b (m k) j} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic (a (m k) j * z j + b (m k) j) :=
                by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j =>
            (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hB_m :
          MeasurableSet {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)} := by
          have : {v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)} =
              ⋂ j, (fun v : Fin (d' + 1) → ℝ => v j) ⁻¹' Set.Iic ((m k : ℝ) * ((1 + ε) * z j)) :=
                by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j =>
            (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hcompl : 1 - P.prob {v | ∃ j, (m k : ℝ) * ((1 + ε) * z j) < v j} =
            P.prob {v | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)} := by
          have hc : {v : Fin (d' + 1) → ℝ | ∃ j, (m k : ℝ) * ((1 + ε) * z j) < v j} =
              ({v : Fin (d' + 1) → ℝ | ∀ j, v j ≤ (m k : ℝ) * ((1 + ε) * z j)})ᶜ := by
            ext v; simp [not_le]
          rw [hc, P.prob_compl hB_m, hP1]; ring
        rw [hcompl]
        refine pow_le_pow_left₀ (P.prob_nonneg _) (P.prob_mono hA_m hB_m fun v hv j => ?_) (m k)
        have h1 : (m k : ℝ) * ((1 + ε) * z j) = (1 + ε) * (m k : ℝ) * z j := by ring
        linarith [hv j, (hk j).2]
      constructor
      · by_contra hgt; push Not at hgt
        exact not_lt.mpr hle_right (rexp_strictMono (by linarith))
      · by_contra hgt; push Not at hgt
        exact not_lt.mpr hle_left (rexp_strictMono (by linarith))
    -- Let ε = 1 / (k + 3) → 0+!
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 3)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
        fun k => (one_div ((k : ℝ) + 3)).symm
    have ht1 : Tendsto (fun k : ℕ => L z / (1 + 1 / ((k : ℝ) + 3))) atTop (𝓝 (L z)) := by
      have h1 := tendsto_const_nhds (x := L z) |>.div
        ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
      rw [add_zero, div_one] at h1
      exact h1.congr fun _ => rfl
    have ht2 : Tendsto (fun k : ℕ => L z / (1 - 1 / ((k : ℝ) + 3))) atTop (𝓝 (L z)) := by
      have h2 := tendsto_const_nhds (x := L z) |>.div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h0) (by norm_num)
      rw [sub_zero, div_one] at h2
      exact h2.congr fun _ => rfl
    have h1 := le_of_tendsto ht1 (Eventually.of_forall fun k =>
      (hbound_eps (1 / ((k : ℝ) + 3)) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [Nat.cast_nonneg (α := ℝ) k])).1)
    have h2 := ge_of_tendsto ht2 (Eventually.of_forall fun k =>
      (hbound_eps (1 / ((k : ℝ) + 3)) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [Nat.cast_nonneg (α := ℝ) k])).2)
    linarith

end HuslerReissDefinitions

/-! ### Section 5A: Spectral Laws `nu0`, `nu1`, Gaussian Tilting & General Tail Exponent `tailExp`
-/

section SpectralLawsAndTilting

lemma measurable_div_const_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) (c : ℝ) : Measurable (fun ω => f ω / c) := by
  have heq : (fun ω => f ω / c) = fun ω => (1 / c) * f ω := by ext ω; ring
  rw [heq]
  exact measurable_const_mul_real (1 / c) hf

lemma measurable_finset_sup'_real {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι) (hS : S.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun ω => S.sup' hS (fun i => f i ω)) := by
  rw [measurable_real_iff]
  intro c
  have h : {ω | c < S.sup' hS (fun i => f i ω)} = ⋃ i ∈ S, {ω | c < f i ω} := by
    ext ω; simp [Finset.lt_sup'_iff]
  rw [h]
  exact MeasurableSet.biUnion S.countable_toSet fun i hi => measurable_real_iff.mp (hf i hi) c

/-- Coordinate marginal of `stdNormalPi N` at any coordinate `k` is `stdNormal`. -/
lemma stdNormalPi_coord (N : ℕ) (k : Fin N) :
    SubProbEq ((stdNormalPi N).map (fun z : Fin N → ℝ => z k) (measurable_pi_apply k)) stdNormal :=
      by
  refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
  · exact (stdNormalPi_univ N).trans stdNormal_univ.symm
  · change (stdNormalPi N).prob {z : Fin N → ℝ | z k ∈ Set.Iic c} = stdNormal.prob (Set.Iic c)
    let s : Fin N → Set ℝ := fun i => if i = k then Set.Iic c else Set.univ
    have hs : ∀ i, MeasurableSet (s i) := fun i => by
      dsimp only [s]; split_ifs
      · exact measurableSet_Iic_real c
      · exact MeasurableSet.univ
    have hbox : {z : Fin N → ℝ | z k ∈ Set.Iic c} = {z : Fin N → ℝ | ∀ i, z i ∈ s i} := by
      ext z; simp only [Set.mem_ofPred_eq, s]
      constructor
      · intro h i; split_ifs with hik
        · subst hik; exact h
        · trivial
      · intro h; simpa using h k
    rw [hbox, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal hs]
    have hprod : ∏ i : Fin N, stdNormal.prob (s i) = stdNormal.prob (Set.Iic c) := by
      have hterm : ∀ i : Fin N,
        stdNormal.prob (s i) = if i = k then stdNormal.prob (Set.Iic c) else 1 := fun i => by
        dsimp only [s]; split_ifs
        · rfl
        · exact stdNormal_univ
      simp_rw [hterm, Finset.prod_ite_eq']
      simp
    exact hprod

/-- Pair marginal `(Z a, Z b)` of `stdNormalPi N` for distinct `a ≠ b` is `stdNormal.prod
stdNormal`. -/
lemma stdNormalPi_pair {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    SubProbEq ((stdNormalPi N).map (fun z : Fin N → ℝ => (z a, z b))
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))
      (stdNormal.prod stdNormal) := by
  refine SubProbMeasure.ext_of_prod fun A hA B hB => ?_
  change (stdNormalPi N).prob ((fun z : Fin N → ℝ => (z a, z b)) ⁻¹' (A ×ˢ B)) =
    (stdNormal.prod stdNormal).prob (A ×ˢ B)
  let s : Fin N → Set ℝ := fun i => if i = a then A else if i = b then B else Set.univ
  have hs : ∀ i, MeasurableSet (s i) := fun i => by
    dsimp only [s]; split_ifs
    · exact hA
    · exact hB
    · exact MeasurableSet.univ
  have hpre : (fun z : Fin N → ℝ => (z a, z b)) ⁻¹' (A ×ˢ B) = {z | ∀ i, z i ∈ s i} := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, s]
    constructor
    · rintro ⟨ha, hb⟩ i; split_ifs with h1 h2
      · subst h1; exact ha
      · subst h2; exact hb
      · trivial
    · intro h
      have h1 := h a; simp only [↓reduceIte] at h1
      have h2 := h b; simp only [hab.symm, ↓reduceIte] at h2
      exact ⟨h1, h2⟩
  rw [hpre, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal hs,
    SubProbMeasure.prod_rect stdNormal stdNormal hA hB]
  have hterm : ∀ i : Fin N, stdNormal.prob (s i) =
      (if i = a then stdNormal.prob A else 1) * (if i = b then stdNormal.prob B else 1) :=
        fun i => by
    dsimp only [s]
    by_cases h1 : i = a
    · subst h1; simp [hab]
    · by_cases h2 : i = b
      · subst h2; simp [hab.symm]
      · simp [h1, h2, stdNormal_univ]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- Ties `{Z a - Z b = c}` (`a ≠ b`) have probability `0` under `stdNormalPi N`. -/
lemma stdNormalPi_diff_eq_zero {N : ℕ} {a b : Fin N} (hab : a ≠ b) (c : ℝ) :
    (stdNormalPi N).prob {z : Fin N → ℝ | z a - z b = c} = 0 := by
  have hE_m : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = c} :=
    (measurable_sub_real measurable_fst measurable_snd) (measurableSet_singleton_real c)
  have h1 := stdNormalPi_pair hab {p : ℝ × ℝ | p.1 - p.2 = c} hE_m
  change (stdNormalPi N).prob {z : Fin N → ℝ | z a - z b = c} =
    (stdNormal.prod stdNormal).prob {p : ℝ × ℝ | p.1 - p.2 = c} at h1
  rw [h1]
  change stdNormal.expect (fun x => stdNormal.prob {y : ℝ | x - y = c}) = 0
  have hslice : ∀ x : ℝ, stdNormal.prob {y : ℝ | x - y = c} = 0 := fun x => by
    have hset : {y : ℝ | x - y = c} = {x - c} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset, stdNormal_singleton]
  rw [stdNormal.expect_congr hslice]
  simpa using stdNormal.expect_const (c := 0) le_rfl zero_le_one

/-- Standard unit-mean log-normal law `W = exp(Z - 1/2)` with `Z ~ N(0, 1)`. -/
noncomputable def logNormal1 : SubProbMeasure ℝ :=
  stdNormal.map (fun x : ℝ => rexp (x - 1 / 2))
    (measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const)))

lemma logNormal1_univ : logNormal1.prob Set.univ = 1 :=
  stdNormal_univ

/-- Baseline isotropic Hüsler–Reiss spectral law `ν₀ = (exp(Z₁ - 1/2), ..., exp(Z_d - 1/2))`. -/
noncomputable def nu0 (d : ℕ) : SubProbMeasure (Fin d → ℝ) :=
  (stdNormalPi d).map (fun z j => rexp (z j - 1 / 2))
    (measurable_pi_iff.mpr fun j =>
      (measurable_of_continuous_real
        (rexp_continuous.comp (continuous_id.sub continuous_const))).comp
        (measurable_pi_apply j))

lemma nu0_univ (d : ℕ) : (nu0 d).prob Set.univ = 1 :=
  stdNormalPi_univ d

lemma nu0_marginal (d : ℕ) (j : Fin d) :
    SubProbEq ((nu0 d).map (fun w => w j) (measurable_pi_apply j)) logNormal1 := by
  let g : ℝ → ℝ := fun x => rexp (x - 1 / 2)
  have hg : Measurable g :=
    measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))
  refine (SubProbMeasure.map_comp (stdNormalPi d) _ (measurable_pi_apply j)).trans ?_
  refine (SubProbMeasure.map_congr (stdNormalPi d) _ (hg.comp (measurable_pi_apply j)) fun z =>
    rfl).trans ?_
  exact (SubProbMeasure.map_comp (stdNormalPi d) (measurable_pi_apply j) hg).symm.trans
    ((stdNormalPi_coord d j).map hg)

/-- Asymmetric spectral map `ℝ^{d+1} → ℝ^d` replacing coordinate `1` by `max(Z₁, Z_d)` if `Z₀ ≥ 0`
and `min(Z₁, Z_d)` if `Z₀ < 0`, then applying `x ↦ exp(x - 1/2)` coordinatewise. -/
noncomputable def asymMap {d : ℕ} (hd : 2 ≤ d) (z : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun j => rexp ((if j = ⟨1, by omega⟩ then
      (if 0 ≤ z ⟨0, by omega⟩ then max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
       else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩))
    else z ⟨j.val, by omega⟩) - 1 / 2)

lemma measurable_asymMap {d : ℕ} (hd : 2 ≤ d) : Measurable (asymMap hd) := by
  rw [measurable_pi_iff]
  intro j
  have h1 : Measurable (fun x : ℝ => rexp (x - 1 / 2)) :=
    measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))
  refine h1.comp ?_
  by_cases hj : j = ⟨1, by omega⟩
  · have heq : (fun z : Fin (d + 1) → ℝ =>
        if j = ⟨1, by omega⟩ then
          (if 0 ≤ z ⟨0, by omega⟩ then max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
           else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩))
        else z ⟨j.val, by omega⟩) =
        fun z => if z ∈ {w : Fin (d + 1) → ℝ | 0 ≤ w ⟨0, by omega⟩} then
          max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
        else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩) := by
      ext z; simp [hj]
    rw [heq]
    have hset : MeasurableSet {w : Fin (d + 1) → ℝ | 0 ≤ w ⟨0, by omega⟩} := by
      change MeasurableSet ((fun w : Fin (d + 1) → ℝ => w ⟨0, by omega⟩) ⁻¹' Set.Ici 0)
      exact (measurable_pi_apply (⟨0, by omega⟩ : Fin (d + 1))) (measurableSet_Ici_real 0)
    exact measurable_ite_real hset
      (measurable_max_real (measurable_pi_apply (⟨1, by omega⟩ : Fin (d + 1)))
        (measurable_pi_apply (⟨d, by omega⟩ : Fin (d + 1))))
      (measurable_min_real (measurable_pi_apply (⟨1, by omega⟩ : Fin (d + 1)))
        (measurable_pi_apply (⟨d, by omega⟩ : Fin (d + 1))))
  · have heq : (fun z : Fin (d + 1) → ℝ =>
        if j = ⟨1, by omega⟩ then
          (if 0 ≤ z ⟨0, by omega⟩ then max (z ⟨1, by omega⟩) (z ⟨d, by omega⟩)
           else min (z ⟨1, by omega⟩) (z ⟨d, by omega⟩))
        else z ⟨j.val, by omega⟩) = fun z => z ⟨j.val, by omega⟩ := by
      ext z; simp [hj]
    rw [heq]
    exact measurable_pi_apply (⟨j.val, by omega⟩ : Fin (d + 1))

/-- Asymmetric spectral law `ν₁` on `ℝ^d` (`d ≥ 2`) with EXACT `logNormal1` univariate marginals. -/
noncomputable def nu1 {d : ℕ} (hd : 2 ≤ d) : SubProbMeasure (Fin d → ℝ) :=
  (stdNormalPi (d + 1)).map (asymMap hd) (measurable_asymMap hd)

lemma nu1_univ {d : ℕ} (hd : 2 ≤ d) : (nu1 hd).prob Set.univ = 1 :=
  stdNormalPi_univ (d + 1)

lemma nu1_marginal {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    SubProbEq ((nu1 hd).map (fun w => w j) (measurable_pi_apply j)) logNormal1 := by
  let g : ℝ → ℝ := fun x => rexp (x - 1 / 2)
  have hg : Measurable g :=
    measurable_of_continuous_real (rexp_continuous.comp (continuous_id.sub continuous_const))
  by_cases hj : j = ⟨1, by omega⟩
  · -- Coordinate 1: Y₁ = if 0 ≤ Z₀ then max Z₁ Z_d else min Z₁ Z_d has EXACT stdNormal law!
    let k₀ : Fin (d + 1) := ⟨0, by omega⟩
    let k₁ : Fin (d + 1) := ⟨1, by omega⟩
    let kd : Fin (d + 1) := ⟨d, by omega⟩
    have h01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
    have h0d : k₀ ≠ kd := Fin.ne_of_val_ne (by simp [k₀, kd]; omega)
    have h1d : k₁ ≠ kd := Fin.ne_of_val_ne (by simp [k₁, kd]; omega)
    let Y1 : (Fin (d + 1) → ℝ) → ℝ := fun z =>
      if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd)
    have hY1_m : Measurable Y1 := by
      have hset : MeasurableSet {w : Fin (d + 1) → ℝ | 0 ≤ w k₀} := by
        change MeasurableSet ((fun w : Fin (d + 1) → ℝ => w k₀) ⁻¹' Set.Ici 0)
        exact (measurable_pi_apply k₀) (measurableSet_Ici_real 0)
      exact measurable_ite_real hset
        (measurable_max_real (measurable_pi_apply k₁) (measurable_pi_apply kd))
        (measurable_min_real (measurable_pi_apply k₁) (measurable_pi_apply kd))
    have hY1_std : SubProbEq ((stdNormalPi (d + 1)).map Y1 hY1_m) stdNormal := by
      refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
      · exact (stdNormalPi_univ (d + 1)).trans stdNormal_univ.symm
      · change (stdNormalPi (d + 1)).prob {z | Y1 z ≤ c} = stdNormal.prob (Set.Iic c)
        let A : Set (Fin (d + 1) → ℝ) := {z | 0 ≤ z k₀ ∧ z k₁ ≤ c ∧ z kd ≤ c}
        let B₁ : Set (Fin (d + 1) → ℝ) := {z | z k₀ < 0 ∧ z k₁ ≤ c}
        let B₂ : Set (Fin (d + 1) → ℝ) := {z | z k₀ < 0 ∧ c < z k₁ ∧ z kd ≤ c}
        have hboxA : A = {z | ∀ k : Fin (d + 1), z k ∈
            (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k =
              kd then Set.Iic c else Set.univ)} := by
          ext z; simp only [A, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h0, h1, hd'⟩ k; split_ifs with e0 e1 ed
            · subst e0; exact h0
            · subst e1; exact h1
            · subst ed; exact hd'
            · trivial
          · intro h
            have h0 := h k₀; simp only [↓reduceIte] at h0
            have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
            have hd' := h kd; simp only [h0d.symm, h1d.symm, ↓reduceIte] at hd'
            exact ⟨h0, h1, hd'⟩
        have hboxB1 : B₁ = {z | ∀ k : Fin (d + 1), z k ∈
            (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ)} := by
          ext z; simp only [B₁, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h0, h1⟩ k; split_ifs with e0 e1
            · subst e0; exact h0
            · subst e1; exact h1
            · trivial
          · intro h
            have h0 := h k₀; simp only [↓reduceIte] at h0
            have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
            exact ⟨h0, h1⟩
        have hboxB2 : B₂ = {z | ∀ k : Fin (d + 1), z k ∈
            (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k =
              kd then Set.Iic c else Set.univ)} := by
          ext z; simp only [B₂, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h0, h1, hd'⟩ k; split_ifs with e0 e1 ed
            · subst e0; exact h0
            · subst e1; exact h1
            · subst ed; exact hd'
            · trivial
          · intro h
            have h0 := h k₀; simp only [↓reduceIte] at h0
            have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
            have hd' := h kd; simp only [h0d.symm, h1d.symm, ↓reduceIte] at hd'
            exact ⟨h0, h1, hd'⟩
        have hA_m : MeasurableSet A := by
          rw [hboxA]
          have : {z : Fin (d + 1) → ℝ | ∀ k, z k ∈
              (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k =
                kd then Set.Iic c else Set.univ)} =
              ⋂ k, (fun z : Fin (d + 1) → ℝ => z k) ⁻¹'
                (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k =
                  kd then Set.Iic c else Set.univ) := by
            ext z; simp
          rw [this]
          refine MeasurableSet.iInter fun k => (measurable_pi_apply k) ?_
          split_ifs
          · exact measurableSet_Ici_real 0
          · exact measurableSet_Iic_real c
          · exact measurableSet_Iic_real c
          · exact MeasurableSet.univ
        have hB1_m : MeasurableSet B₁ := by
          rw [hboxB1]
          have : {z : Fin (d + 1) → ℝ | ∀ k, z k ∈
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ)} =
              ⋂ k, (fun z : Fin (d + 1) → ℝ => z k) ⁻¹'
                (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ) := by
            ext z; simp
          rw [this]
          refine MeasurableSet.iInter fun k => (measurable_pi_apply k) ?_
          split_ifs
          · exact measurableSet_Iio_real 0
          · exact measurableSet_Iic_real c
          · exact MeasurableSet.univ
        have hB2_m : MeasurableSet B₂ := by
          rw [hboxB2]
          have : {z : Fin (d + 1) → ℝ | ∀ k, z k ∈
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k =
                kd then Set.Iic c else Set.univ)} =
              ⋂ k, (fun z : Fin (d + 1) → ℝ => z k) ⁻¹'
                (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k =
                  kd then Set.Iic c else Set.univ) := by
            ext z; simp
          rw [this]
          refine MeasurableSet.iInter fun k => (measurable_pi_apply k) ?_
          split_ifs
          · exact measurableSet_Iio_real 0
          · exact measurableSet_Ioi_real c
          · exact measurableSet_Iic_real c
          · exact MeasurableSet.univ
        have hunion : {z : Fin (d + 1) → ℝ | Y1 z ≤ c} = A ∪ (B₁ ∪ B₂) := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Y1, A, B₁, B₂]
          by_cases h0 : 0 ≤ z k₀
          · simp only [h0, ↓reduceIte, max_le_iff, not_lt.mpr h0, false_and, or_false, true_and]
          · have hlt : z k₀ < 0 := lt_of_not_ge h0
            simp only [h0, ↓reduceIte, min_le_iff, hlt, false_and, false_or, true_and]
            by_cases h1 : z k₁ ≤ c
            · simp [h1]
            · simp [h1, lt_of_not_ge h1]
        have hdisj1 : Disjoint A (B₁ ∪ B₂) := by
          rw [Set.disjoint_left]; rintro z ⟨h0, _, _⟩ (⟨hlt, _⟩ | ⟨hlt, _, _⟩) <;> linarith
        have hdisj2 : Disjoint B₁ B₂ := by
          rw [Set.disjoint_left]; rintro z ⟨_, h1⟩ ⟨_, h2, _⟩; linarith
        rw [hunion, (stdNormalPi (d + 1)).prob_union hA_m (hB1_m.union hB2_m) hdisj1,
          (stdNormalPi (d + 1)).prob_union hB1_m hB2_m hdisj2]
        have hpA : (stdNormalPi (d + 1)).prob A = (1 / 2) * (normalCDF c) ^ 2 := by
          rw [hboxA, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun k => by
            split_ifs
            · exact measurableSet_Ici_real 0
            · exact measurableSet_Iic_real c
            · exact measurableSet_Iic_real c
            · exact MeasurableSet.univ)]
          have hterm : ∀ k : Fin (d + 1), stdNormal.prob
              (if k = k₀ then Set.Ici 0 else if k = k₁ then Set.Iic c else if k =
                kd then Set.Iic c else Set.univ) =
              (if k = k₀ then 1 / 2 else 1) * (if k = k₁ then normalCDF c else 1) *
              (if k = kd then normalCDF c else 1) := fun k => by
            by_cases e0 : k = k₀
            · subst e0; simp [h01, h0d, stdNormal, probMeasureOfCDF_Ici, normalCDF_zero]; norm_num
            · by_cases e1 : k = k₁
              · subst e1; simp [h01.symm, h1d, stdNormal_Iic]
              · by_cases ed : k = kd
                · subst ed; simp [h0d.symm, h1d.symm, stdNormal_Iic]
                · simp [e0, e1, ed, stdNormal_univ]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp [sq]; ring
        have hpB1 : (stdNormalPi (d + 1)).prob B₁ = (1 / 2) * normalCDF c := by
          rw [hboxB1, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun k => by
            split_ifs
            · exact measurableSet_Iio_real 0
            · exact measurableSet_Iic_real c
            · exact MeasurableSet.univ)]
          have hterm : ∀ k : Fin (d + 1), stdNormal.prob
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Iic c else Set.univ) =
              (if k = k₀ then 1 / 2 else 1) * (if k = k₁ then normalCDF c else 1) := fun k => by
            by_cases e0 : k = k₀
            · subst e0; simp [h01, stdNormal, probMeasureOfCDF_Iio, normalCDF_zero]
            · by_cases e1 : k = k₁
              · subst e1; simp [h01.symm, stdNormal_Iic]
              · simp [e0, e1, stdNormal_univ]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
        have hpB2 : (stdNormalPi (d + 1)).prob B₂ = (1 / 2) * (1 - normalCDF c) * normalCDF c := by
          rw [hboxB2, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun k => by
            split_ifs
            · exact measurableSet_Iio_real 0
            · exact measurableSet_Ioi_real c
            · exact measurableSet_Iic_real c
            · exact MeasurableSet.univ)]
          have hterm : ∀ k : Fin (d + 1), stdNormal.prob
              (if k = k₀ then Set.Iio 0 else if k = k₁ then Set.Ioi c else if k =
                kd then Set.Iic c else Set.univ) =
              (if k = k₀ then 1 / 2 else 1) * (if k = k₁ then 1 - normalCDF c else 1) *
              (if k = kd then normalCDF c else 1) := fun k => by
            by_cases e0 : k = k₀
            · subst e0; simp [h01, h0d, stdNormal, probMeasureOfCDF_Iio, normalCDF_zero]
            · by_cases e1 : k = k₁
              · subst e1; simp [h01.symm, h1d, stdNormal_Ioi]
              · by_cases ed : k = kd
                · subst ed; simp [h0d.symm, h1d.symm, stdNormal_Iic]
                · simp [e0, e1, ed, stdNormal_univ]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
        rw [hpA, hpB1, hpB2, stdNormal_Iic]
        ring
    refine (SubProbMeasure.map_comp (stdNormalPi (d +
      1)) (measurable_asymMap hd) (measurable_pi_apply j)).trans ?_
    refine (SubProbMeasure.map_congr (stdNormalPi (d + 1)) _ (hg.comp hY1_m) fun z => by
      simp [Function.comp_apply, asymMap, hj, g, Y1, k₀, k₁, kd]).trans ?_
    exact (SubProbMeasure.map_comp (stdNormalPi (d + 1)) hY1_m hg).symm.trans (hY1_std.map hg)
  · -- Coordinate j ≠ 1: directly g (z j)!
    let kj : Fin (d + 1) := ⟨j.val, by omega⟩
    refine (SubProbMeasure.map_comp (stdNormalPi (d +
      1)) (measurable_asymMap hd) (measurable_pi_apply j)).trans ?_
    refine (SubProbMeasure.map_congr (stdNormalPi (d +
      1)) _ (hg.comp (measurable_pi_apply kj)) fun z => by
      simp [Function.comp_apply, asymMap, hj, g, kj]).trans ?_
    exact (SubProbMeasure.map_comp (stdNormalPi (d + 1)) (measurable_pi_apply kj) hg).symm.trans
      ((stdNormalPi_coord (d + 1) kj).map hg)

/-! #### 1D Gaussian Tilting Lemma (`stdNormal_tilted_expect_tendsto`) -/

/-- Smooth-ramp compact cutoff equal to `1` on `[-R, R]` and `0` for `|x| ≥ R + 1`. -/
noncomputable def cutoff1D (R x : ℝ) : ℝ :=
  min 1 (max 0 (R + 1 - |x|))

lemma cutoff1D_continuous (R : ℝ) : Continuous (cutoff1D R) :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_abs))

lemma cutoff1D_nonneg (R x : ℝ) : 0 ≤ cutoff1D R x :=
  le_min zero_le_one (le_max_left _ _)

lemma cutoff1D_le_one (R x : ℝ) : cutoff1D R x ≤ 1 :=
  min_le_left _ _

lemma cutoff1D_eq_one {R x : ℝ} (hx : |x| ≤ R) : cutoff1D R x = 1 := by
  unfold cutoff1D
  have h1 : 1 ≤ R + 1 - |x| := by linarith
  rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]

lemma cutoff1D_eq_zero {R x : ℝ} (hx : R + 1 ≤ |x|) : cutoff1D R x = 0 := by
  unfold cutoff1D
  have h0 : R + 1 - |x| ≤ 0 := by linarith
  rw [max_eq_left h0, min_eq_right zero_le_one]

lemma cutoff1D_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (x : ℝ) : cutoff1D R₁ x ≤ cutoff1D R₂ x :=
  min_le_min_left 1 (max_le_max_left 0 (by linarith))

lemma rexp_mul_gaussWeight (x : ℝ) :
    rexp (x - 1 / 2) * gaussWeight x = gaussWeight (x - 1) := by
  unfold gaussWeight
  rw [← rexp_add]
  congr 1; ring

/-- Uniform tail bound for `t * E[(1 - cutoff1D R X) * min 1 (exp(X - 1/2) / (t * c))]`. -/
lemma stdNormal_tilted_tail_le {R c t : ℝ} (hR : 2 ≤ R) (hc : 0 < c) (ht : 0 < t) :
    t * stdNormal.expect (fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * c))) ≤
      (1 / c) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) := by
  let h : ℝ → ℝ := fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * c))
  have hh_cont : Continuous h :=
    (continuous_const.sub (cutoff1D_continuous R)).mul
      (continuous_const.min
        ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * c)))
  have hh0 : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R x))
      (le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht hc).le))
  have hh1 : ∀ x, h x ≤ 1 := fun x => by
    have h1 : 1 - cutoff1D R x ≤ 1 := by linarith [cutoff1D_nonneg R x]
    have h2 : 0 ≤ 1 - cutoff1D R x := sub_nonneg.mpr (cutoff1D_le_one R x)
    have h3 : 0 ≤ min 1 (rexp (x - 1 / 2) / (t * c)) :=
      le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht hc).le)
    have h4 : min 1 (rexp (x - 1 / 2) / (t * c)) ≤ 1 := min_le_left _ _
    dsimp only [h]; nlinarith
  let fK : ℕ → ℝ → ℝ := fun K x => cutoff1D (R + 1 + (K : ℝ)) x * h x
  have hfK_cont : ∀ K, Continuous (fK K) := fun K => (cutoff1D_continuous _).mul hh_cont
  have hfK_mono : ∀ x, Monotone (fun K => fK K x) := fun x i j hij =>
    mul_le_mul_of_nonneg_right (cutoff1D_mono (by
      linarith [Nat.cast_le (α := ℝ).mpr hij]) x) (hh0 x)
  have hfK_lim : ∀ x, Tendsto (fun K => fK K x) atTop (𝓝 (h x)) := fun x => by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hle : |x| ≤ R + 1 + (K : ℝ) := by
      have : |x| < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hK)
      linarith
    simp [fK, cutoff1D_eq_one hle]
  have hmct := stdNormal.expect_mct (fun K => measurable_of_continuous_real (hfK_cont K))
    (measurable_of_continuous_real hh_cont) hfK_mono hfK_lim
  refine le_of_tendsto (hmct.const_mul t) (Eventually.of_forall fun K => ?_)
  let M : ℝ := R + 2 + (K : ℝ)
  have hM_pos : 0 < M := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hM_le : -M ≤ M := by linarith
  have hsupp : ∀ x, M ≤ |x| → fK K x = 0 := fun x hx => by
    simp only [fK, cutoff1D_eq_zero (R := R + 1 + (K : ℝ)) (by
      linarith : R + 1 + (K : ℝ) + 1 ≤ |x|), zero_mul]
  rw [stdNormal_expect_continuous hM_pos (hfK_cont K)
    (fun x => mul_nonneg (cutoff1D_nonneg _ x) (hh0 x))
    (fun x => by
      nlinarith [cutoff1D_nonneg (R + 1 + (K : ℝ)) x, cutoff1D_le_one (R + 1 + (K : ℝ)) x,
        hh0 x, hh1 x]) hsupp]
  rw [← riemannInt_const_mul (f := fun x => fK K x * gaussWeight x / gaussZ) t hM_le
    ((hfK_cont K).mul gaussWeight_continuous |>.div_const gaussZ).continuousOn]
  have hdom_cont :
    Continuous (fun x => (1 / c) * ((1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ)) :=
    continuous_const.mul
      (((continuous_const.sub (cutoff1D_continuous R)).mul
        (gaussWeight_continuous.comp (continuous_id.sub continuous_const))).div_const gaussZ)
  have hstep1 : riemannInt (fun x => t * (fK K x * gaussWeight x / gaussZ)) (-M) M ≤
      riemannInt (fun x => (1 / c) * ((1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ)) (-M) M :=
        by
    refine riemannInt_mono hM_le
      (continuous_const.mul
        (((hfK_cont K).mul gaussWeight_continuous).div_const gaussZ)).continuousOn
      hdom_cont.continuousOn fun x _ => ?_
    have h1 : fK K x ≤ (1 - cutoff1D R x) * (rexp (x - 1 / 2) / (t * c)) := by
      have hcut : fK K x ≤ h x := by
        simpa [fK] using mul_le_mul_of_nonneg_right (cutoff1D_le_one (R + 1 + (K : ℝ)) x) (hh0 x)
      refine le_trans hcut ?_
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr (cutoff1D_le_one R x))
    have h2 : t * (fK K x * gaussWeight x / gaussZ) ≤
        t * (((1 - cutoff1D R x) * (rexp (x - 1 / 2) / (t * c))) * gaussWeight x / gaussZ) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (gaussWeight_pos x).le)
          gaussZ_pos.le) ht.le
    have h3 : t * (((1 - cutoff1D R x) * (rexp (x - 1 / 2) / (t * c))) * gaussWeight x / gaussZ) =
        (1 / c) * ((1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) := by
      rw [← rexp_mul_gaussWeight x]
      field_simp [ht.ne', hc.ne', gaussZ_pos.ne']
    linarith
  refine le_trans hstep1 ?_
  have hsub_cont :
    ContinuousOn (fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) (Set.Icc (-M) M) :=
    (((continuous_const.sub (cutoff1D_continuous R)).mul
      (gaussWeight_continuous.comp (continuous_id.sub continuous_const))).div_const
        gaussZ).continuousOn
  rw [riemannInt_const_mul (f :=
    fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) (1 / c) hM_le hsub_cont]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Translate y = x - 1!
  let F : ℝ → ℝ := fun y => (1 - cutoff1D R (y + 1)) * gaussWeight y / gaussZ
  have hF_cont : Continuous F :=
    (((continuous_const.sub ((cutoff1D_continuous R).comp (continuous_id.add continuous_const))).mul
      gaussWeight_continuous).div_const gaussZ)
  have htr : riemannInt (fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ) (-M) M =
      riemannInt F (-M - 1) (M - 1) := by
    have h := riemannInt_translate F (-M - 1) (M - 1) 1
    have h1 : -M - 1 + 1 = -M := by ring
    have h2 : M - 1 + 1 = M := by ring
    have h3 : (fun x => F (x - 1)) = fun x => (1 - cutoff1D R x) * gaussWeight (x - 1) / gaussZ :=
      by
      ext x; simp [F]
    rwa [h1, h2, h3] at h
  rw [htr]
  have hle1 : -M - 1 ≤ -(R - 1) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hle2 : -(R - 1) ≤ R - 1 := by linarith
  have hle3 : R - 1 ≤ M - 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  rw [← riemannInt_split hle1 (le_trans hle2 hle3) hF_cont.continuousOn,
    ← riemannInt_split hle2 hle3 hF_cont.continuousOn]
  have hmid : riemannInt F (-(R - 1)) (R - 1) = 0 := by
    refine riemannInt_eq_zero_of_eq_zero hle2 fun y hy => ?_
    have habs : |y + 1| ≤ R := by
      rw [abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp [F, cutoff1D_eq_one habs]
  have hleft : riemannInt F (-M - 1) (-(R - 1)) ≤ normalCDF (-(R - 1)) := by
    have hdom : riemannInt F (-M - 1) (-(R - 1)) ≤
        riemannInt (fun y => gaussWeight y / gaussZ) (-M - 1) (-(R - 1)) := by
      refine riemannInt_mono hle1 hF_cont.continuousOn
        (gaussWeight_continuous.div_const gaussZ).continuousOn fun y _ => ?_
      have hle : (1 - cutoff1D R (y + 1)) * gaussWeight y ≤ 1 * gaussWeight y :=
        mul_le_mul_of_nonneg_right (by linarith [cutoff1D_nonneg R (y + 1)]) (gaussWeight_pos y).le
      rw [one_mul] at hle
      exact div_le_div_of_nonneg_right hle gaussZ_pos.le
    have hval : riemannInt (fun y => gaussWeight y / gaussZ) (-M - 1) (-(R - 1)) =
        normalCDF (-(R - 1)) - normalCDF (-M - 1) := by
      rw [normalCDF_sub hle1, show (fun y => gaussWeight y / gaussZ) = fun y =>
        (1 / gaussZ) * gaussWeight y by
        ext y; ring, riemannInt_const_mul (1 / gaussZ) hle1 gaussWeight_continuous.continuousOn]
      ring
    linarith [normalCDF_pos (-M - 1)]
  have hright : riemannInt F (R - 1) (M - 1) ≤ 1 - normalCDF (R - 1) := by
    have hdom : riemannInt F (R - 1) (M - 1) ≤
        riemannInt (fun y => gaussWeight y / gaussZ) (R - 1) (M - 1) := by
      refine riemannInt_mono hle3 hF_cont.continuousOn
        (gaussWeight_continuous.div_const gaussZ).continuousOn fun y _ => ?_
      have hle : (1 - cutoff1D R (y + 1)) * gaussWeight y ≤ 1 * gaussWeight y :=
        mul_le_mul_of_nonneg_right (by linarith [cutoff1D_nonneg R (y + 1)]) (gaussWeight_pos y).le
      rw [one_mul] at hle
      exact div_le_div_of_nonneg_right hle gaussZ_pos.le
    have hval : riemannInt (fun y => gaussWeight y / gaussZ) (R - 1) (M - 1) =
        normalCDF (M - 1) - normalCDF (R - 1) := by
      rw [normalCDF_sub hle3, show (fun y => gaussWeight y / gaussZ) = fun y =>
        (1 / gaussZ) * gaussWeight y by
        ext y; ring, riemannInt_const_mul (1 / gaussZ) hle3 gaussWeight_continuous.continuousOn]
      ring
    linarith [normalCDF_lt_one (M - 1)]
  linarith

/-- Global upper bound: for every `t > 0` and `c > 0`,
`t * E_{Z ~ N(0,1)}[min 1 (exp(Z - 1/2) / (t * c))] ≤ 1 / c`. -/
lemma logNormal1_tail_expect_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    t * stdNormal.expect (fun x => min 1 (rexp (x - 1 / 2) / (t * c))) ≤ 1 / c := by
  let h : ℝ → ℝ := fun x => min 1 (rexp (x - 1 / 2) / (t * c))
  have hh_cont : Continuous h :=
    continuous_const.min
      ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * c))
  have hh0 : ∀ x, 0 ≤ h x :=
    fun x => le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht hc).le)
  have hh1 : ∀ x, h x ≤ 1 := fun x => min_le_left _ _
  let fK : ℕ → ℝ → ℝ := fun K x => cutoff1D ((K : ℝ) + 1) x * h x
  have hfK_cont : ∀ K, Continuous (fK K) := fun K => (cutoff1D_continuous _).mul hh_cont
  have hfK_mono : ∀ x, Monotone (fun K => fK K x) := fun x i j hij =>
    mul_le_mul_of_nonneg_right (cutoff1D_mono (by
      linarith [Nat.cast_le (α := ℝ).mpr hij]) x) (hh0 x)
  have hfK_lim : ∀ x, Tendsto (fun K => fK K x) atTop (𝓝 (h x)) := fun x => by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hle : |x| ≤ (K : ℝ) + 1 := by
      have : |x| < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hK)
      linarith
    simp [fK, cutoff1D_eq_one hle]
  have hmct := stdNormal.expect_mct (fun K => measurable_of_continuous_real (hfK_cont K))
    (measurable_of_continuous_real hh_cont) hfK_mono hfK_lim
  refine le_of_tendsto (hmct.const_mul t) (Eventually.of_forall fun K => ?_)
  let M : ℝ := (K : ℝ) + 2
  have hM_pos : 0 < M := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hM_le : -M ≤ M := by linarith
  have hsupp : ∀ x, M ≤ |x| → fK K x = 0 := fun x hx => by
    simp only [fK, cutoff1D_eq_zero (R := (K : ℝ) + 1) (by
      linarith : (K : ℝ) + 1 + 1 ≤ |x|), zero_mul]
  rw [stdNormal_expect_continuous hM_pos (hfK_cont K)
    (fun x => mul_nonneg (cutoff1D_nonneg _ x) (hh0 x))
    (fun x => by
      nlinarith [cutoff1D_nonneg ((K : ℝ) + 1) x, cutoff1D_le_one ((K : ℝ) + 1) x,
        hh0 x, hh1 x]) hsupp]
  rw [← riemannInt_const_mul (f := fun x => fK K x * gaussWeight x / gaussZ) t hM_le
    ((hfK_cont K).mul gaussWeight_continuous |>.div_const gaussZ).continuousOn]
  have hstep1 : riemannInt (fun x => t * (fK K x * gaussWeight x / gaussZ)) (-M) M ≤
      riemannInt (fun x => (1 / c) * (gaussWeight (x - 1) / gaussZ)) (-M) M := by
    refine riemannInt_mono hM_le
      (continuous_const.mul
        (((hfK_cont K).mul gaussWeight_continuous).div_const gaussZ)).continuousOn
      (continuous_const.mul
        ((gaussWeight_continuous.comp (continuous_id.sub continuous_const)).div_const
        gaussZ)).continuousOn
      fun x _ => ?_
    have h1 : fK K x ≤ rexp (x - 1 / 2) / (t * c) := by
      have hcut : fK K x ≤ h x := by
        have hm := mul_le_mul_of_nonneg_right (cutoff1D_le_one ((K : ℝ) + 1) x) (hh0 x)
        simpa [fK] using hm
      exact le_trans hcut (min_le_right _ _)
    have h2 : t * (fK K x * gaussWeight x / gaussZ) ≤
        t * ((rexp (x - 1 / 2) / (t * c)) * gaussWeight x / gaussZ) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (gaussWeight_pos x).le)
          gaussZ_pos.le) ht.le
    have h3 : t * ((rexp (x - 1 / 2) / (t * c)) * gaussWeight x / gaussZ) =
        (1 / c) * (gaussWeight (x - 1) / gaussZ) := by
      rw [← rexp_mul_gaussWeight x]
      field_simp [ht.ne', hc.ne', gaussZ_pos.ne']
    linarith
  refine le_trans hstep1 ?_
  have hgw_cont : ContinuousOn (fun x => gaussWeight (x - 1) / gaussZ) (Set.Icc (-M) M) :=
    ((gaussWeight_continuous.comp (continuous_id.sub continuous_const)).div_const
      gaussZ).continuousOn
  rw [riemannInt_const_mul (f := fun x => gaussWeight (x - 1) / gaussZ) (1 / c) hM_le hgw_cont]
  have htr : riemannInt (fun x => gaussWeight (x - 1) / gaussZ) (-M) M =
      riemannInt (fun y => gaussWeight y / gaussZ) (-M - 1) (M - 1) := by
    have h := riemannInt_translate (fun y => gaussWeight y / gaussZ) (-M - 1) (M - 1) 1
    have h1 : -M - 1 + 1 = -M := by ring
    have h2 : M - 1 + 1 = M := by ring
    rwa [h1, h2] at h
  rw [htr, show (fun y => gaussWeight y / gaussZ) = fun y =>
    (1 / gaussZ) * gaussWeight y by ext y; ring,
    riemannInt_const_mul (1 / gaussZ) (by
      linarith : -M - 1 ≤ M - 1) gaussWeight_continuous.continuousOn]
  have hval : 1 / gaussZ * riemannInt gaussWeight (-M - 1) (M - 1) =
      normalCDF (M - 1) - normalCDF (-M - 1) := by
    rw [normalCDF_sub (by linarith : -M - 1 ≤ M - 1)]; ring
  rw [hval]
  have hle1 : normalCDF (M - 1) - normalCDF (-M - 1) ≤ 1 := by
    linarith [normalCDF_lt_one (M - 1), normalCDF_pos (-M - 1)]
  calc 1 / c * (normalCDF (M - 1) - normalCDF (-M - 1)) ≤ 1 / c * 1 :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = 1 / c := mul_one _


end SpectralLawsAndTilting
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
