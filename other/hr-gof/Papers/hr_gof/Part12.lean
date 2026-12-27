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

public import Papers.hr_gof.Part11

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 12)

Part 12 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section QEtaEngine

/-- Tail transfer from `pEta` to `qEta = Ψ_* pEta` via `psi x / x → 1`: any `-1`-homogeneous
tail limit along a real-valued diverging sequence `s k → ∞` transfers identically from `pEta` to
`qEta`! -/
lemma Q_eta_tail_of_P_eta_tail {d : ℕ} (hd : 2 ≤ d)
    {P : SubProbMeasure (Fin d → ℝ)}
    {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l atTop)
    {L : (Fin d → ℝ) → ℝ}
    (hP_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k => s k * P.prob {v | ∃ j : Fin d, s k * z j < v j}) l (𝓝 (L z)))
    (hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c) :
    ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k =>
        s k * (P.map Psi measurable_Psi).prob {v | ∃ j : Fin d, s k * z j < v j}) l (𝓝 (L z)) := by
  intro z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Pick δ ∈ (0, 1/2) small enough so |L z / (1 + δ) - L z| < ε / 2 and |L z / (1 - δ) - L z| < ε
  -- / 2!
  have h1p_lim : Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have h1m_lim : Tendsto (fun δ : ℝ => 1 - δ) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hdiv_p : Tendsto (fun δ : ℝ => L z / (1 + δ)) (𝓝 0) (𝓝 (L z)) := by
    have h := (tendsto_const_nhds (x := L z)).div h1p_lim one_ne_zero
    rw [div_one] at h; exact h.congr fun _ => rfl
  have hdiv_m : Tendsto (fun δ : ℝ => L z / (1 - δ)) (𝓝 0) (𝓝 (L z)) := by
    have h := (tendsto_const_nhds (x := L z)).div h1m_lim one_ne_zero
    rw [div_one] at h; exact h.congr fun _ => rfl
  obtain ⟨r₁, hr₁, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hdiv_p (ε / 2) (by linarith)
  obtain ⟨r₂, hr₂, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hdiv_m (ε / 2) (by linarith)
  let δ : ℝ := min (1 / 4) (min (r₁ / 2) (r₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1m : 0 < 1 - δ := by linarith
  have h1p : 0 < 1 + δ := by linarith
  have hclose_p : |L z / (1 + δ) - L z| < ε / 2 := by
    have hd1 : dist δ 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have : δ ≤ r₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    simpa [Real.dist_eq] using hδ₁ hd1
  have hclose_m : |L z / (1 - δ) - L z| < ε / 2 := by
    have hd2 : dist δ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have : δ ≤ r₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    simpa [Real.dist_eq] using hδ₂ hd2
  -- Use psi x / x → 1 to find M > 0 so ∀ x ≥ M, (1 - δ) < psi x / x < (1 + δ) and 1 / (1 + δ) <
  -- psi x / x < 1 / (1 - δ)!
  have hlo_ratio : 1 / (1 + δ) < 1 := (div_lt_one h1p).mpr (by linarith)
  have hhi_ratio : 1 < 1 / (1 - δ) := (one_lt_div h1m).mpr (by linarith)
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atTop.mp ((tendsto_order.mp psi_div_id_tendsto_one).1 (1 / (1 + δ)) hlo_ratio)
  obtain ⟨M₂, hM₂⟩ :=
    eventually_atTop.mp ((tendsto_order.mp psi_div_id_tendsto_one).2 (1 / (1 - δ)) hhi_ratio)
  let M : ℝ := max (max M₁ M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let zmin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ z
  have hzmin_pos : 0 < zmin := (Finset.lt_inf'_iff _).mpr fun j _ => hz j
  let S₀ : ℝ := max (2 / zmin) (M / ((1 - δ) * zmin))
  have hev_s : ∀ᶠ k in l, S₀ < s k := (tendsto_atTop.mp hs) (S₀ + 1) |>.mono fun k hk => by linarith
  have hlim_lo := hP_lim (fun j => (1 + δ) * z j) (fun j => mul_pos h1p (hz j))
  have hlim_hi := hP_lim (fun j => (1 - δ) * z j) (fun j => mul_pos h1m (hz j))
  rw [hL_hom (1 + δ) h1p z hz] at hlim_lo
  rw [hL_hom (1 - δ) h1m z hz] at hlim_hi
  filter_upwards [hev_s, (tendsto_order.mp hlim_lo).1 (L z / (1 + δ) - ε / 2) (by linarith),
    (tendsto_order.mp hlim_hi).2 (L z / (1 - δ) + ε / 2) (by linarith)] with k hsk hlo_k hhi_k
  have hsk_pos : 0 < s k := lt_trans (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hsk
  -- Show set inclusions: {∃ j, s k * ((1 + δ) * z j) < v j} ⊆ Psi⁻¹ {∃ j, s k * z j < v j} ⊆ {∃
  -- j, s k * ((1 - δ) * z j) < v j}!
  have hsub1 : {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 + δ) * z j) < v j} ⊆
      Psi ⁻¹' {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} := by
    rintro v ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hzj : zmin ≤ z j := Finset.inf'_le z (Finset.mem_univ j)
    have hM_le : M ≤ s k * ((1 + δ) * z j) := by
      have h1 : M / ((1 - δ) * zmin) < s k := lt_of_le_of_lt (le_max_right _ _) hsk
      have h2 : M < s k * ((1 - δ) * zmin) := (div_lt_iff₀ (mul_pos h1m hzmin_pos)).mp h1
      have h3 : (1 - δ) * zmin ≤ (1 + δ) * z j :=
        mul_le_mul (by linarith) hzj hzmin_pos.le h1p.le
      have h4 : s k * ((1 - δ) * zmin) ≤ s k * ((1 + δ) * z j) :=
        mul_le_mul_of_nonneg_left h3 hsk_pos.le
      linarith
    have hv_gt : M < v j := lt_of_le_of_lt hM_le hj
    have hv_pos : 0 < v j := lt_trans hM_pos hv_gt
    have hrat : 1 / (1 + δ) < psi (v j) / v j :=
      hM₁ (v j) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hv_gt.le)
    have hpsi_gt : v j / (1 + δ) < psi (v j) := by
      have h1 := (lt_div_iff₀ hv_pos).mp hrat
      have h2 : 1 / (1 + δ) * v j = v j / (1 + δ) := by ring
      linarith
    have hsz_lt : s k * z j < v j / (1 + δ) := by
      rw [lt_div_iff₀ h1p]; linarith
    exact lt_trans hsz_lt hpsi_gt
  have hsub2 : Psi ⁻¹' {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} ⊆
      {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 - δ) * z j) < v j} := by
    rintro v ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hzj : zmin ≤ z j := Finset.inf'_le z (Finset.mem_univ j)
    have hsz_gt1 : 1 < s k * z j := by
      have h1 : 2 / zmin < s k := lt_of_le_of_lt (le_max_left _ _) hsk
      have h2 : 2 < s k * zmin := (div_lt_iff₀ hzmin_pos).mp h1
      have h3 : s k * zmin ≤ s k * z j := mul_le_mul_of_nonneg_left hzj hsk_pos.le
      linarith
    have hv_pos : 0 < v j := by
      by_contra hle; push Not at hle
      change s k * z j < psi (v j) at hj
      rw [psi_eq_one_of_nonpos hle] at hj; linarith
    -- Compare v j against x₀ := s k * ((1 - δ) * z j) ≥ M!
    let x₀ : ℝ := s k * ((1 - δ) * z j)
    have hx₀_ge : M ≤ x₀ := by
      have h1 : M / ((1 - δ) * zmin) < s k := lt_of_le_of_lt (le_max_right _ _) hsk
      have h2 : M < s k * ((1 - δ) * zmin) := (div_lt_iff₀ (mul_pos h1m hzmin_pos)).mp h1
      have h3 : (1 - δ) * zmin ≤ (1 - δ) * z j := mul_le_mul_of_nonneg_left hzj h1m.le
      have h4 : s k * ((1 - δ) * zmin) ≤ x₀ := mul_le_mul_of_nonneg_left h3 hsk_pos.le
      linarith
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hM_pos hx₀_ge
    have hrat : psi x₀ / x₀ < 1 / (1 - δ) :=
      hM₂ x₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx₀_ge)
    have hpsi_x₀ : psi x₀ < s k * z j := by
      have h1 : psi x₀ < (1 / (1 - δ)) * x₀ := (div_lt_iff₀ hx₀_pos).mp hrat
      have h2 : (1 / (1 - δ)) * x₀ = s k * z j := by simp only [x₀]; field_simp [h1m.ne']
      linarith
    by_contra hle; push Not at hle
    have hpsi_le : psi (v j) ≤ psi x₀ := psi_strictMonoOn.monotoneOn hv_pos hx₀_pos hle
    change s k * z j < psi (v j) at hj
    linarith
  have hm1 : MeasurableSet {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 + δ) * z j) < v j} := by
    have : {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 + δ) * z j) < v j} =
        ⋃ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi (s k * ((1 + δ) * z j)) := by
          ext v; simp
    rw [this]; exact MeasurableSet.iUnion fun j =>
      (measurable_pi_apply j) (measurableSet_Ioi_real _)
  have hm_mid : MeasurableSet {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} := by
    have : {v : Fin d → ℝ | ∃ j : Fin d, s k * z j < v j} =
        ⋃ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi (s k * z j) := by ext v; simp
    rw [this]; exact MeasurableSet.iUnion fun j =>
      (measurable_pi_apply j) (measurableSet_Ioi_real _)
  have hm2 : MeasurableSet {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 - δ) * z j) < v j} := by
    have : {v : Fin d → ℝ | ∃ j : Fin d, s k * ((1 - δ) * z j) < v j} =
        ⋃ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Ioi (s k * ((1 - δ) * z j)) := by
          ext v; simp
    rw [this]; exact MeasurableSet.iUnion fun j =>
      (measurable_pi_apply j) (measurableSet_Ioi_real _)
  have hprob1 : P.prob {v | ∃ j, s k * ((1 + δ) * z j) < v j} ≤
      (P.map Psi measurable_Psi).prob {v | ∃ j, s k * z j < v j} :=
    P.prob_mono hm1 (measurable_Psi hm_mid) hsub1
  have hprob2 : (P.map Psi measurable_Psi).prob {v | ∃ j, s k * z j < v j} ≤
      P.prob {v | ∃ j, s k * ((1 - δ) * z j) < v j} :=
    P.prob_mono (measurable_Psi hm_mid) hm2 hsub2
  have hs1 := mul_le_mul_of_nonneg_left hprob1 hsk_pos.le
  have hs2 := mul_le_mul_of_nonneg_left hprob2 hsk_pos.le
  rw [Real.dist_eq, abs_lt]
  have hp1 := (abs_lt.mp hclose_p).1
  have hm2' := (abs_lt.mp hclose_m).2
  exact ⟨by linarith, by linarith⟩

/-- Reusable non-membership criterion: any Pareto-margin law with standardized invariance whose
subsequence tail exponent `L` is `-1`-homogeneous and strictly asymmetric on `bivVec 2 1 M` vs
`bivVec 1 2 M` lies OUTSIDE both `InHuslerReissDomain` and `InHuslerReissDomainStd`! -/
lemma pareto_not_HR_of_biv_asym {d : ℕ} (hd : 2 ≤ d)
    {P : SubProbMeasure (Fin d → ℝ)}
    (hP_marg : ∀ j : Fin d, SubProbEq (P.map (fun v => v j) (measurable_pi_apply j)) pareto1)
    (hP_cont : HasContinuousMargins P)
    (hP_std : SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP_cont)) P)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {L : (Fin d → ℝ) → ℝ}
    (hL_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k : ℕ =>
        (m k : ℝ) * P.prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j}) atTop (𝓝 (L z)))
    (hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c)
    (hasym : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ M : ℝ in atTop, c₀ ≤ L (bivVec hd 2 1 M) - L (bivVec hd 1 2 M)) :
    ¬ InHuslerReissDomain P ∧ ¬ InHuslerReissDomainStd P := by
  have hnot_aff : ¬ InHuslerReissDomain P := by
    rintro ⟨Γ, hΓ, hMDA⟩
    have hL_eq := pareto_margins_affine_to_tail hP_marg hΓ hMDA hm hL_lim hL_hom
    obtain ⟨c₀, hc₀, hev⟩ := hasym
    have ht1 := huslerReissExponent_biv_tendsto hd hΓ two_pos one_pos
    have ht2 := huslerReissExponent_biv_tendsto hd hΓ one_pos two_pos
    have hdiff0 : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd 2 1 M) -
        huslerReissExponent Γ hΓ (bivVec hd 1 2 M)) atTop (𝓝 0) := by
      have h := ht1.sub ht2
      have h0 : ((1 / 2 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (1 / 2) +
              Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)) +
          1 / 1 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (2 / 1) +
              Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2))) -
          (1 / 1 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (2 / 1) +
              Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)) +
          1 / 2 * (stdNormal.map (fun z => √(Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (1 / 2) +
              Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)))) = 0 := by ring
      rwa [h0] at h
    have hc₀_le : c₀ ≤ 0 := by
      refine ge_of_tendsto hdiff0 ?_
      filter_upwards [hev, eventually_gt_atTop (2 : ℝ)] with M hM hM2
      obtain ⟨hp1, hi1⟩ := bivVec_pos_inj hd two_pos one_pos (by norm_num) (by
        rw [max_eq_left (by norm_num)]; exact hM2)
      obtain ⟨hp2, hi2⟩ := bivVec_pos_inj hd one_pos two_pos (by norm_num) (by
        rw [max_eq_right (by norm_num)]; exact hM2)
      rw [← hL_eq _ hp1 hi1, ← hL_eq _ hp2 hi2]
      exact hM
    linarith
  refine ⟨hnot_aff, ?_⟩
  rintro ⟨Γ, hΓ, hP', hMDA_std⟩
  apply hnot_aff
  refine ⟨Γ, hΓ, ?_⟩
  obtain ⟨a, b, ha, hconv⟩ := hMDA_std
  refine ⟨a, b, ha, fun x hx => ?_⟩
  refine (hconv x hx).congr fun n => ?_
  have hE_m : MeasurableSet {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} := by
    have : {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} =
        ⋂ i : Fin n, ⋂ j : Fin d,
          (fun X : Fin n → Fin d → ℝ => (X i j - b n j) / a n j) ⁻¹' Set.Iic (x j) := by
      ext X; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact (measurable_div_const_real
      (measurable_sub_real ((measurable_pi_apply j).comp (measurable_pi_apply i)) measurable_const)
      _)
      (measurableSet_Iic_real _)
  exact (hP_std.iidSubProb n) _ hE_m

/-- **Convergent Tail Limit for `qEta`:** if `η r → ε` as `r → ∞` (`0 ≤ ε ≤ 1`), then for every
`z ∈ (0, ∞)^d`, `t * (qEta η) {∃ j, t * z j < v j} → (1 - ε) * V₀(z) + ε * V₁(z)`. -/
theorem Q_eta_convergent_tail {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hlim : Tendsto η atTop (𝓝 ε)) :
    ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun t : ℝ => t * (qEta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, t * z j < v j})
        atTop (𝓝 ((1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z)) := by
  let L : (Fin d → ℝ) → ℝ := fun z => (1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z
  have hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c :=
    fun c hc z hz => by
      simp only [L, tailExp_hom (by omega) (nu0_marginal d) hc hz, tailExp_hom (by
        omega) (nu1_marginal hd) hc hz]
      ring
  refine Q_eta_tail_of_P_eta_tail hd tendsto_id ?_ hL_hom
  intro z hz
  -- Show t * (pEta η) {∃ j, t * z j < v j} → (1 - ε) * V₀(z) + ε * V₁(z)!
  rw [Metric.tendsto_nhds]
  intro γ hγ
  let S_z : ℝ := ∑ j : Fin d, 1 / z j
  have hSz_pos : 0 < S_z := by
    have h0 : 0 < 1 / z ⟨0, by omega⟩ := div_pos one_pos (hz ⟨0, by omega⟩)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j : Fin d => 1 / z j)
      (fun j _ => div_nonneg zero_le_one (hz j).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin d)))
  let δ : ℝ := min (1 / 4) (γ / (8 * S_z))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδSz : 2 * δ * S_z ≤ γ / 4 := by
    have h1 : δ ≤ γ / (8 * S_z) := min_le_right _ _
    have h2 : 8 * S_z * δ ≤ γ := by
      have := (le_div_iff₀ (by positivity : 0 < 8 * S_z)).mp h1; linarith
    linarith
  -- Pick A ≥ 1 so ∀ r ≥ A, |η r - ε| ≤ δ!
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ_pos)
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hA_bd : ∀ r : ℝ, A ≤ r → |η r - ε| ≤ δ := fun r hr =>
    le_of_lt (by simpa [Real.dist_eq] using hA₀ r (le_trans (le_max_left _ _) hr))
  -- Pick R ≥ 2 so S_z * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) < γ / 8!
  have htail_lim :
    Tendsto (fun R : ℝ => S_z * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => normalCDF (-(R - 1))) atTop (𝓝 0) :=
      normalCDF_tendsto_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun R : ℝ => 1 - normalCDF (R - 1)) atTop (𝓝 0) := by
      have h2' := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (normalCDF_tendsto_atTop.comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
      rw [sub_self] at h2'
      exact h2'.congr fun R => by simp [sub_eq_add_neg]
    simpa using (h1.add h2).const_mul S_z
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 (γ / 8) (by linarith))
  let R : ℝ := max R₀ 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR_err : S_z * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) < γ / 8 :=
    hR₀ R (le_max_left _ _)
  let zmin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ z
  have hzmin_pos : 0 < zmin := (Finset.lt_inf'_iff _).mpr fun j _ => hz j
  let T₁ : ℝ := max 1 (A * rexp (R + 1 / 2) / zmin)
  have ht0 := tailProb_tendsto_tailExp (by omega) (nu0_marginal d) hz
  have ht1 := tailProb_tendsto_tailExp (by omega) (nu1_marginal hd) hz
  filter_upwards [eventually_ge_atTop T₁,
    Metric.tendsto_nhds.mp ht0 (γ / 8) (by linarith),
    Metric.tendsto_nhds.mp ht1 (γ / 8) (by linarith)] with t ht hV0_close hV1_close
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) ht)
  have hRA : ∀ j : Fin d, R + 1 ≤ rlog ((t / A) * z j) + 1 / 2 := fun j => by
    have h1 : A * rexp (R + 1 / 2) / zmin ≤ t := le_trans (le_max_right _ _) ht
    have h2 : A * rexp (R + 1 / 2) ≤ t * zmin := (div_le_iff₀ hzmin_pos).mp h1
    have h3 : rexp (R + 1 / 2) ≤ (t / A) * zmin := by
      have := (le_div_iff₀ hA_pos).mpr (by linarith : rexp (R + 1 / 2) * A ≤ t * zmin)
      have heq : t * zmin / A = (t / A) * zmin := by ring
      linarith
    have h4 : (t / A) * zmin ≤ (t / A) * z j :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le z (Finset.mem_univ j)) (by positivity)
    have h5 : R + 1 / 2 ≤ rlog ((t / A) * z j) := by
      rw [← rlog_rexp (R + 1 / 2)]
      exact rlog_strictMonoOn.monotoneOn (rexp_pos _) (mul_pos (div_pos ht_pos hA_pos) (hz j))
        (le_trans h3 h4)
    linarith
  -- Split pEta tail probability on E = {p | ∃ j, t * z j < p.1 * p.2 j} into r < A and r ≥ A!
  classical
  let E : Set (ℝ × (Fin d → ℝ)) := {p | ∃ j : Fin d, t * z j < p.1 * p.2 j}
  have hE_m : MeasurableSet E := measurableSet_tailEvent t z
  let wA : ℝ → ℝ := fun r => if r ∈ Set.Iio A then (1 : ℝ) else 0
  let wAc : ℝ → ℝ := fun r => if r ∈ Set.Ici A then (1 : ℝ) else 0
  have hwA_m : Measurable wA :=
    measurable_ite_real (measurableSet_Iio_real A) measurable_const measurable_const
  have hwAc_m : Measurable wAc :=
    measurable_ite_real (measurableSet_Ici_real A) measurable_const measurable_const
  have hlow0 : t *
    ((pareto1.withDensity wA hwA_m (fun _ => by simp only [wA]; split_ifs <;> norm_num)
      (fun _ => by simp only [wA]; split_ifs <;> norm_num)).prod (nu0 d)).prob E ≤ γ / 8 :=
    le_trans (low_r_tail_le (nu0_marginal d) hA_pos ht_pos hR2 hz hRA) hR_err.le
  have hlow1 : t *
    ((pareto1.withDensity wA hwA_m (fun _ => by simp only [wA]; split_ifs <;> norm_num)
      (fun _ => by simp only [wA]; split_ifs <;> norm_num)).prod (nu1 hd)).prob E ≤ γ / 8 :=
    le_trans (low_r_tail_le (nu1_marginal hd) hA_pos ht_pos hR2 hz hRA) hR_err.le
  -- Helper: for any w ∈ [0, 1] and any ν, compare ((pareto1.withDensity w).prod ν).prob E against
  -- c * tailProb ν t z!
  have hcomp_w : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∀ r, w r ≤ 1)
      (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hclose : ∀ r, A ≤ r → |w r - c| ≤ δ)
      (ν : SubProbMeasure (Fin d → ℝ))
      (hlow_ν : t *
        ((pareto1.withDensity wA hwA_m (fun _ => by simp only [wA]; split_ifs <;> norm_num)
        (fun _ => by simp only [wA]; split_ifs <;> norm_num)).prod ν).prob E ≤ γ / 8)
      (hsum_ν : t * tailProb ν t z ≤ S_z),
      |t * ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E - c * (t * tailProb ν t z)| ≤
        γ / 8 + δ * S_z := by
    intro w hw hw0 hw1 c hc0 hc1 hclose ν hlow_ν hsum_ν
    let c_lo : ℝ := max 0 (c - δ)
    let c_hi : ℝ := min 1 (c + δ)
    have hclo0 : 0 ≤ c_lo := le_max_left _ _
    have hclo1 : c_lo ≤ 1 := max_le zero_le_one (by linarith)
    have hchi0 : 0 ≤ c_hi := le_min zero_le_one (by linarith)
    have hchi1 : c_hi ≤ 1 := min_le_left _ _
    have hwA_0 : ∀ r, 0 ≤ wA r := fun _ => by simp only [wA]; split_ifs <;> norm_num
    have hwA_1 : ∀ r, wA r ≤ 1 := fun _ => by simp only [wA]; split_ifs <;> norm_num
    have hwAc_0 : ∀ r, 0 ≤ wAc r := fun _ => by simp only [wAc]; split_ifs <;> norm_num
    have hwAc_1 : ∀ r, wAc r ≤ 1 := fun _ => by simp only [wAc]; split_ifs <;> norm_num
    have hsum_wAc : (pareto1.withDensity wA hwA_m hwA_0 hwA_1).prob Set.univ +
        (pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prob Set.univ ≤ 1 :=
      pareto1.withDensity_add_prob_univ_le hwA_m hwAc_m hwA_0 hwA_1 hwAc_0 hwAc_1 fun r => by
        simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici]
        rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
    have hsum_prod : ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob Set.univ +
        ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob Set.univ ≤ 1 := by
      rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ]
      have h1 : (pareto1.withDensity wA hwA_m hwA_0 hwA_1).prob Set.univ * ν.prob Set.univ ≤
          (pareto1.withDensity wA hwA_m hwA_0 hwA_1).prob Set.univ * 1 :=
        mul_le_mul_of_nonneg_left ν.prob_univ_le_one (SubProbMeasure.prob_nonneg _ _)
      have h2 : (pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prob Set.univ * ν.prob Set.univ ≤
          (pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prob Set.univ * 1 :=
        mul_le_mul_of_nonneg_left ν.prob_univ_le_one (SubProbMeasure.prob_nonneg _ _)
      linarith
    have hpart_1 : tailProb ν t z =
        ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E +
        ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E := by
      have hadd := (pareto1.withDensity_add hwA_m hwAc_m hwA_0 hwA_1 hwAc_0 hwAc_1 (fun r => by
        simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici]
        rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr]) hsum_wAc).trans
        ((pareto1.withDensity_congr _ measurable_const _ _ (fun _ => zero_le_one) (fun _ => le_rfl)
          (fun r => by simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici]
                       rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr])).trans
          pareto1.withDensity_one)
      have hp := ((SubProbMeasure.prod_congr hadd.symm (fun _ _ => rfl : SubProbEq ν ν)).trans
        (SubProbMeasure.add_prod _ _ ν hsum_wAc hsum_prod)) E hE_m
      exact hp
    -- Upper bound: w ≤ wA + c_hi * wAc!
    have hup : t * ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E ≤
        γ / 8 + c_hi * (t * tailProb ν t z) := by
      have hw_le : ∀ r : ℝ, w r ≤ wA r + c_hi * wAc r := fun r => by
        by_cases hr : r < A
        · simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici, hr, not_le.mpr hr, ↓reduceIte, mul_zero,
            add_zero]
          exact hw1 r
        · push Not at hr
          simp only [wA, wAc, Set.mem_Iio, Set.mem_Ici, not_lt.mpr hr, hr, ↓reduceIte, zero_add,
            mul_one]
          exact le_min (hw1 r) (by linarith [(abs_le.mp (hclose r hr)).2])
      -- Split w into (wA * w) + (wAc * w) ≤ wA + c_hi * wAc!
      let wl := fun r => if r ∈ Set.Iio A then w r else 0
      let wh := fun r => if r ∈ Set.Ici A then w r else 0
      have hwl_m : Measurable wl :=
        measurable_ite_real (measurableSet_Iio_real A) hw measurable_const
      have hwh_m : Measurable wh :=
        measurable_ite_real (measurableSet_Ici_real A) hw measurable_const
      have hwl_0 : ∀ r, 0 ≤ wl r :=
        fun r => by simp only [wl]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwl_1 : ∀ r, wl r ≤ 1 :=
        fun r => by simp only [wl]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hwh_0 : ∀ r, 0 ≤ wh r :=
        fun r => by simp only [wh]; split_ifs <;> [exact hw0 r; exact le_rfl]
      have hwh_1 : ∀ r, wh r ≤ 1 :=
        fun r => by simp only [wh]; split_ifs <;> [exact hw1 r; exact zero_le_one]
      have hsw : (pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob Set.univ +
          (pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob Set.univ ≤ 1 := by
        have h1 := pareto1.withDensity_le hwl_m hwA_m hwl_0 hwl_1 hwA_0 hwA_1 (fun r => by
          simp only [wl, wA]; split_ifs <;> [exact hw1 r; exact le_rfl]) MeasurableSet.univ
        have h2 := pareto1.withDensity_le hwh_m hwAc_m hwh_0 hwh_1 hwAc_0 hwAc_1 (fun r => by
          simp only [wh, wAc]; split_ifs <;> [exact hw1 r; exact le_rfl]) MeasurableSet.univ
        linarith
      have hsw_p : ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob Set.univ +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob Set.univ ≤ 1 := by
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ]
        have h1 :=
          mul_le_mul_of_nonneg_left ν.prob_univ_le_one
          ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob_nonneg Set.univ)
        have h2 :=
          mul_le_mul_of_nonneg_left ν.prob_univ_le_one
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob_nonneg Set.univ)
        linarith
      have hw_split : ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E =
          ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob E +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E := by
        have hwd := (pareto1.withDensity_add hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 (fun r => by
          simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
          rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr, hw1 r]) hsw).trans
          (pareto1.withDensity_congr _ hw _ _ hw0 hw1 fun r => by
            simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
            rcases lt_or_ge r A with h | h <;> simp [h, not_lt.mpr, not_le.mpr])
        exact ((SubProbMeasure.prod_congr hwd.symm (fun _ _ => rfl : SubProbEq ν ν)).trans
          (SubProbMeasure.add_prod _ _ ν hsw hsw_p)) E hE_m
      have hle_l := pareto1.withDensity_prod_le ν hwl_m hwA_m hwl_0 hwl_1 hwA_0 hwA_1 (fun r => by
        simp only [wl, wA]; split_ifs <;> [exact hw1 r; exact le_rfl]) hE_m
      have hle_h :=
        pareto1.withDensity_prod_le ν hwh_m (measurable_const_mul_real c_hi hwAc_m) hwh_0 hwh_1
        (fun r => mul_nonneg hchi0 (hwAc_0 r))
        (fun r => (mul_le_of_le_one_left (hwAc_0 r) hchi1).trans (hwAc_1 r))
        (fun r => by
          simp only [wh, wAc]
          split_ifs with hr
          · rw [mul_one]; exact le_min (hw1 r) (by linarith [(abs_le.mp (hclose r hr)).2])
          · rw [mul_zero]) hE_m
      rw [pareto1.withDensity_const_prod ν hchi0 hchi1 hwAc_m hwAc_0 hwAc_1 hE_m] at hle_h
      have hAc_le : ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E ≤
        tailProb ν t z := by
        rw [hpart_1]; linarith [((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob_nonneg E]
      rw [hw_split, mul_add]
      have h1 : t * ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob E ≤ γ / 8 :=
        le_trans (mul_le_mul_of_nonneg_left hle_l ht_pos.le) hlow_ν
      have h2 : t * ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E ≤
        c_hi * (t * tailProb ν t z) := by
        calc t * ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E
            ≤ t * (c_hi * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E) :=
              mul_le_mul_of_nonneg_left hle_h ht_pos.le
          _ = c_hi * (t * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E) := by ring
          _ ≤ c_hi * (t * tailProb ν t z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAc_le ht_pos.le) hchi0
      linarith
    -- Lower bound: c_lo * wAc ≤ w!
    have hlo : c_lo * (t * tailProb ν t z) - γ / 8 ≤
        t * ((pareto1.withDensity w hw hw0 hw1).prod ν).prob E := by
      have hle_lo := pareto1.withDensity_prod_le ν (measurable_const_mul_real c_lo hwAc_m) hw
        (fun r => mul_nonneg hclo0 (hwAc_0 r))
        (fun r => (mul_le_of_le_one_left (hwAc_0 r) hclo1).trans (hwAc_1 r))
        hw0 hw1 (fun r => by
          simp only [wAc]
          split_ifs with hr
          · rw [mul_one]; exact max_le (hw0 r) (by linarith [(abs_le.mp (hclose r hr)).1])
          · rw [mul_zero]; exact hw0 r) hE_m
      rw [pareto1.withDensity_const_prod ν hclo0 hclo1 hwAc_m hwAc_0 hwAc_1 hE_m] at hle_lo
      have hmul := mul_le_mul_of_nonneg_left hle_lo ht_pos.le
      have hpart_t : t * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E =
          t * tailProb ν t z - t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E := by
        rw [hpart_1]; ring
      have hc_err : c_lo * (t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E) ≤
        γ / 8 := by
        calc c_lo * (t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E)
            ≤ 1 * (γ / 8) :=
              mul_le_mul hclo1 hlow_ν
              (mul_nonneg ht_pos.le
              ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν |>.prob_nonneg E)) zero_le_one
          _ = γ / 8 := one_mul _
      have heq : t * (c_lo * ((pareto1.withDensity wAc hwAc_m hwAc_0 hwAc_1).prod ν).prob E) =
          c_lo * (t * tailProb ν t z) -
            c_lo * (t * ((pareto1.withDensity wA hwA_m hwA_0 hwA_1).prod ν).prob E) := by
        rw [← mul_sub, ← hpart_t]; ring
      linarith
    have ht_nn : 0 ≤ t * tailProb ν t z := mul_nonneg ht_pos.le ((pareto1.prod ν).prob_nonneg E)
    have hhi_gap : (c_hi - c) * (t * tailProb ν t z) ≤ δ * S_z :=
      mul_le_mul (by
        simp only [c_hi]; linarith [min_le_right (1 : ℝ) (c + δ)]) hsum_ν ht_nn hδ_pos.le
    have hlo_gap : (c - c_lo) * (t * tailProb ν t z) ≤ δ * S_z :=
      mul_le_mul (by
        simp only [c_lo]; linarith [le_max_right (0 : ℝ) (c - δ)]) hsum_ν ht_nn hδ_pos.le
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Apply hcomp_w to both components of pEta!
  have hb0 := hcomp_w (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
    (fun r => sub_nonneg.mpr (hη1 r)) (fun r => by linarith [hη0 r])
    (1 - ε) (sub_nonneg.mpr hε1) (by linarith)
    (fun r hr => by
      have hsub : (1 - η r) - (1 - ε) = -(η r - ε) := by ring
      rw [hsub, abs_neg]; exact hA_bd r hr)
    (nu0 d) hlow0 (tailProb_le_sum (nu0_marginal d) ht_pos hz)
  have hb1 :=
    hcomp_w η hη_m hη0 hη1 ε hε0 hε1 hA_bd (nu1 hd) hlow1
    (tailProb_le_sum (nu1_marginal hd) ht_pos hz)
  have hP_eq : t * (pEta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, t * z j < v j} =
      t * ((pareto1.withDensity (fun r => 1 - η r) (measurable_sub_real measurable_const hη_m)
        (fun r => sub_nonneg.mpr (hη1 r)) (fun r => by linarith [hη0 r])).prod (nu0 d)).prob E +
      t * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E := by
    change t * (((pareto1.withDensity (fun r => 1 - η r) _ _ _).prod (nu0 d)).prob E +
      ((pareto1.withDensity η _ _ _).prod (nu1 hd)).prob E) = _
    rw [mul_add]
  dsimp only [id]
  rw [Real.dist_eq, hP_eq]
  have hV0_err : |(1 - ε) * (t * tailProb (nu0 d) t z) - (1 - ε) * tailExp (nu0 d) z| < γ / 8 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1)]
    have h1 : |t * tailProb (nu0 d) t z - tailExp (nu0 d) z| < γ / 8 := by
      rwa [Real.dist_eq] at hV0_close
    calc (1 - ε) * |t * tailProb (nu0 d) t z - tailExp (nu0 d) z|
        ≤ 1 * |t * tailProb (nu0 d) t z - tailExp (nu0 d) z| := mul_le_mul_of_nonneg_right (by
          linarith) (abs_nonneg _)
      _ < γ / 8 := by rw [one_mul]; exact h1
  have hV1_err : |ε * (t * tailProb (nu1 hd) t z) - ε * tailExp (nu1 hd) z| < γ / 8 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hε0]
    have h1 : |t * tailProb (nu1 hd) t z - tailExp (nu1 hd) z| < γ / 8 := by
      rwa [Real.dist_eq] at hV1_close
    calc ε * |t * tailProb (nu1 hd) t z - tailExp (nu1 hd) z|
        ≤ 1 * |t * tailProb (nu1 hd) t z - tailExp (nu1 hd) z| :=
          mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)
      _ < γ / 8 := by rw [one_mul]; exact h1
  rw [abs_lt]
  have h0a := abs_le.mp hb0
  have h1a := abs_le.mp hb1
  have h2a := abs_lt.mp hV0_err
  have h3a := abs_lt.mp hV1_err
  exact ⟨by linarith, by linarith⟩

/-- Helper: any Pareto-margin probability law `P` whose tail satisfies `t * P {∃ j, t * z j < v j}
→ L z`
for all `z ∈ (0, ∞)^d` lies in BOTH `InAffineMDA P G` and `InStandardizedMDA P G` (with canonical
`a n j = n + 1, b n j = 0`), where `G z = if ∀ j, 0 < z j then rexp (-L z) else 0`! -/
lemma pareto_in_MDA_of_tail_tendsto {d : ℕ}
    {P : SubProbMeasure (Fin d → ℝ)}
    (hP_marg : ∀ j : Fin d, SubProbEq (P.map (fun v => v j) (measurable_pi_apply j)) pareto1)
    (hP_cont : HasContinuousMargins P)
    (hP_std : SubProbEq (P.map (standardizedVec P) (measurable_standardizedVec hP_cont)) P)
    {L : (Fin d → ℝ) → ℝ}
    (hL : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun t : ℝ => t * P.prob {v | ∃ j : Fin d, t * z j < v j}) atTop (𝓝 (L z))) :
    let G : (Fin d → ℝ) → ℝ := fun z => by classical exact if ∀ j, 0 < z j then rexp (-(L z)) else 0
    InAffineMDA P G ∧ InStandardizedMDA P G := by
  classical
  intro G
  have hAff : InAffineMDA P G := by
    refine ⟨fun n _ => (n : ℝ) + 1, fun _ _ => 0, fun n _ => by positivity, fun x _ => ?_⟩
    have hpow : ∀ n : ℕ, (SubProbMeasure.iidSubProb P n).prob
        {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - 0) / ((n : ℝ) + 1) ≤ x j} =
        (P.prob {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j}) ^ n := fun n => by
      simpa using iidSubProb_max_prob_eq_pow P n (fun _ => (n : ℝ) + 1) (fun _ => 0) x (fun _ =>
        by positivity)
    simp_rw [hpow]
    by_cases hx : ∀ j : Fin d, 0 < x j
    · simp only [G, ite_eq_left hx]
      have hcompl : ∀ n : ℕ, P.prob {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} =
          1 - P.prob {v : Fin d → ℝ | ∃ j, ((n : ℝ) + 1) * x j < v j} := fun n => by
        have hA_m : MeasurableSet {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} := by
          have : {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} =
              ⋂ j, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic (((n : ℝ) + 1) * x j) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j =>
            (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hc : {v : Fin d → ℝ | ∃ j, ((n : ℝ) + 1) * x j < v j} =
            ({v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j})ᶜ := by ext v; simp [not_le]
        rw [hc, P.prob_compl hA_m, hP_cont.1]; ring
      simp_rw [hcompl]
      refine tendsto_one_sub_pow ?_
      have ht_nat :
        Tendsto (fun n : ℕ =>
        ((n : ℝ) + 1) * P.prob {v | ∃ j, ((n : ℝ) + 1) * x j < v j}) atTop (𝓝 (L x)) :=
        (hL x hx).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrat : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x :=
            (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        refine h1.congr fun n => ?_
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']; ring
      have hmul := hrat.mul ht_nat
      rw [one_mul] at hmul
      refine hmul.congr fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    · simp only [G, ite_eq_right hx]
      push Not at hx
      obtain ⟨j₀, hj₀⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hprob0 : P.prob {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} = 0 := by
        have hA_m : MeasurableSet {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} := by
          have : {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} =
              ⋂ j, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic (((n : ℝ) + 1) * x j) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun j =>
            (measurable_pi_apply j) (measurableSet_Iic_real _)
        have hB_m : MeasurableSet {v : Fin d → ℝ | v j₀ ≤ 0} := by
          change MeasurableSet ((fun v : Fin d → ℝ => v j₀) ⁻¹' Set.Iic 0)
          exact (measurable_pi_apply j₀) (measurableSet_Iic_real 0)
        have hsub :
          {v : Fin d → ℝ | ∀ j, v j ≤ ((n : ℝ) + 1) * x j} ⊆ {v : Fin d → ℝ | v j₀ ≤ 0} :=
          fun v hv => by
          have hmul : ((n : ℝ) + 1) * x j₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hj₀
          exact le_trans (hv j₀) hmul
        have hB0 : P.prob {v : Fin d → ℝ | v j₀ ≤ 0} = 0 := by
          have h := hP_marg j₀ (Set.Iic 0) (measurableSet_Iic_real 0)
          change P.prob {v : Fin d → ℝ | v j₀ ≤ 0} = pareto1.prob (Set.Iic 0) at h
          rw [pareto1_Iic] at h; simpa [paretoCDF] using h
        exact le_antisymm (le_trans (P.prob_mono hA_m hB_m hsub) hB0.le) (P.prob_nonneg _)
      rw [hprob0, zero_pow (by omega : n ≠ 0)]
  refine ⟨hAff, ⟨hP_cont, ?_⟩⟩
  obtain ⟨a, b, ha, hconv⟩ := hAff
  refine ⟨a, b, ha, fun x hx => (hconv x hx).congr fun n => ?_⟩
  have hE_m : MeasurableSet {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} := by
    have : {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j} =
        ⋂ i : Fin n, ⋂ j : Fin d,
          (fun X : Fin n → Fin d → ℝ => (X i j - b n j) / a n j) ⁻¹' Set.Iic (x j) := by
      ext X; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact (measurable_div_const_real
      (measurable_sub_real ((measurable_pi_apply j).comp (measurable_pi_apply i)) measurable_const)
      _)
      (measurableSet_Iic_real _)
  exact (hP_std.iidSubProb n _ hE_m).symm

/-- **Convergent Null Theorem (`ε = 0`):** whenever `η r → 0`, `qEta η` lies in
`InStrictHuslerReissDomain`
(with `Γ = isoVariogram d`)! -/
theorem Q_eta_convergent_in_strictHR {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    (hlim : Tendsto η atTop (𝓝 0)) :
    InStrictHuslerReissDomain (qEta hd η hη_m hη0 hη1) := by
  have htail := Q_eta_convergent_tail hd hη_m hη0 hη1 le_rfl zero_le_one hlim
  have hL : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun t : ℝ => t * (qEta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, t * z j < v j})
        atTop (𝓝 (huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram z)) :=
          fun z hz => by
    have h := htail z hz
    simp only [sub_zero, one_mul, zero_mul, add_zero, tailExp_nu0_eq_huslerReissExponent (by
      omega) hz] at h
    exact h
  have hMDA := pareto_in_MDA_of_tail_tendsto
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1) hL
  exact ⟨Q_eta_hasContinuousMargins hd η hη_m hη0 hη1, isoVariogram d, isoVariogram_strict d,
    hMDA.1, hMDA.2⟩

/-- **Convergent Alternative Theorem (`0 < ε ≤ 1`):** whenever `η r → ε ∈ (0, 1]`, `qEta η` lies in
BOTH `InAffineMDA` and `InStandardizedMDA` of the genuine non-degenerate max-stable distribution
`G_ε`
(with unit Fréchet marginals), YET lies OUTSIDE both `InHuslerReissDomain` and
`InHuslerReissDomainStd`! -/
theorem Q_eta_convergent_in_MDA_not_HR {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlim : Tendsto η atTop (𝓝 ε)) :
    let G : (Fin d → ℝ) → ℝ := fun z => by
      classical
      exact if ∀ j, 0 < z j then
        rexp (-((1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z))
      else 0
    Continuous G ∧
    InAffineMDA (qEta hd η hη_m hη0 hη1) G ∧
    InStandardizedMDA (qEta hd η hη_m hη0 hη1) G ∧
    (∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z) ∧
    (∀ (j : Fin d) (y : ℝ), 0 < y →
      Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y)))) ∧
    ¬ InHuslerReissDomain (qEta hd η hη_m hη0 hη1) ∧
    ¬ InHuslerReissDomainStd (qEta hd η hη_m hη0 hη1) := by
  classical
  intro G
  let L : (Fin d → ℝ) → ℝ := fun z => (1 - ε) * tailExp (nu0 d) z + ε * tailExp (nu1 hd) z
  have htail := Q_eta_convergent_tail hd hη_m hη0 hη1 hε0.le hε1 hlim
  have hMDA := pareto_in_MDA_of_tail_tendsto
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1) htail
  have hL_hom : ∀ c : ℝ, 0 < c → ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → L (fun j => c * z j) = L z / c :=
    fun c hc z hz => by
      simp only [L, tailExp_hom (by omega) (nu0_marginal d) hc hz, tailExp_hom (by
        omega) (nu1_marginal hd) hc hz]
      ring
  have hmax_stable : ∀ k : ℕ, 1 ≤ k → ∀ z : Fin d → ℝ, (G (fun j => (k : ℝ) * z j)) ^ k = G z := by
    intro k hk z
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hz : ∀ j : Fin d, 0 < z j
    · have hkz : ∀ j : Fin d, 0 < (k : ℝ) * z j := fun j => mul_pos hk_pos (hz j)
      simp only [G, ite_eq_left hz, ite_eq_left hkz, rexp_pow_nat]
      congr 1
      have := hL_hom (k : ℝ) hk_pos z hz
      simp only [L] at this
      rw [this]; field_simp [hk_pos.ne']
    · have hnkz : ¬ ∀ j : Fin d, 0 < (k : ℝ) * z j :=
        fun h => hz fun j => (pos_iff_pos_of_mul_pos (h j)).mp hk_pos
      simp only [G, ite_eq_right hz, ite_eq_right hnkz, zero_pow (by omega : k ≠ 0)]
  have hmarg_frechet : ∀ (j : Fin d) (y : ℝ), 0 < y →
      Tendsto (fun M : ℝ => G (margVec j y M)) atTop (𝓝 (rexp (-1 / y))) := by
    intro j y hy
    have hV0_m : Tendsto (fun M : ℝ => tailExp (nu0 d) (margVec j y M)) atTop (𝓝 (1 / y)) := by
      refine (huslerReissExponent_marginal_tendsto (isoVariogram_strict d).toVariogram j hy).congr'
        ?_
      filter_upwards [eventually_gt_atTop y] with M hM
      exact (tailExp_nu0_eq_huslerReissExponent (by omega) (margVec_pos_inj j hy hM).1).symm
    have hV1_m : Tendsto (fun M : ℝ => tailExp (nu1 hd) (margVec j y M)) atTop (𝓝 (1 / y)) := by
      -- Squeeze 1 / y ≤ tailExp (nu1 hd) (margVec j y M) ≤ 1 / y + d / M!
      have hhi : Tendsto (fun M : ℝ => 1 / y + (d : ℝ) / M) atTop (𝓝 (1 / y)) := by
        have h0 : Tendsto (fun M : ℝ => (d : ℝ) / M) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (d : ℝ)
        simpa using (tendsto_const_nhds (x := 1 / y)).add h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop y] with M hM
        have hz_pos := (margVec_pos_inj j hy hM).1
        have hlo_t : ∀ t : ℝ, 0 < t →
            t * (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * y < q.1 * q.2} ≤
            t * tailProb (nu1 hd) t (margVec j y M) := fun t ht => by
          refine mul_le_mul_of_nonneg_left ?_ ht.le
          have hpm :=
            (SubProbMeasure.prod_map pareto1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
          have hc := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
            (fun _ _ => rfl) (nu1_marginal hd j)
          have hproj := (hpm.trans hc) {q : ℝ × ℝ | t * y < q.1 * q.2}
            (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
          change (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * y < q.1 * q.2} ≤
            tailProb (nu1 hd) t (margVec j y M)
          rw [← hproj]
          exact (pareto1.prod (nu1 hd)).prob_mono
            (measurable_real_iff.mp
              (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
            (measurableSet_tailEvent t _)
            (fun p hp => ⟨j, by simpa [margVec] using hp⟩)
        exact le_of_tendsto_of_tendsto (pareto_prod_logNormal1_tail_tendsto hy)
          (tailProb_tendsto_tailExp (by omega) (nu1_marginal hd) hz_pos)
          (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => hlo_t t ht)
      · filter_upwards [eventually_gt_atTop (max y 0)] with M hM
        have hMy : y < M := lt_of_le_of_lt (le_max_left _ _) hM
        have hM0 : 0 < M := lt_of_le_of_lt (le_max_right _ _) hM
        have hz_pos := (margVec_pos_inj j hy hMy).1
        refine le_trans (tailExp_le_sum (by omega) (nu1_marginal hd) hz_pos) ?_
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin d =>
          1 / margVec j y M k) (Finset.mem_univ j)]
        simp only [margVec, ↓reduceIte]
        have hsum_rest : ∑ k ∈ Finset.univ.erase j,
          1 / (if k = j then y else M + (k.val : ℝ)) ≤ (d : ℝ) / M := by
          calc ∑ k ∈ Finset.univ.erase j, 1 / (if k = j then y else M + (k.val : ℝ))
              ≤ ∑ _k ∈ Finset.univ.erase j, (1 / M) := Finset.sum_le_sum fun k hk => by
                rw [ite_eq_right (Finset.mem_erase.mp hk).1]
                exact one_div_le_one_div_of_le hM0 (by linarith [Nat.cast_nonneg (α := ℝ) k.val])
            _ = ((Finset.univ.erase j).card : ℝ) * (1 / M) := by simp
            _ ≤ (d : ℝ) * (1 / M) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast le_trans Finset.card_erase_le (by simp)
            _ = (d : ℝ) / M := by ring
        linarith
    have hL_m : Tendsto (fun M : ℝ => L (margVec j y M)) atTop (𝓝 (1 / y)) := by
      have h := (hV0_m.const_mul (1 - ε)).add (hV1_m.const_mul ε)
      have heq : (1 - ε) * (1 / y) + ε * (1 / y) = 1 / y := by ring
      rwa [heq] at h
    have hG_lim : Tendsto (fun M : ℝ => rexp (-(L (margVec j y M)))) atTop (𝓝 (rexp (-1 / y))) := by
      have h := rexp_continuous.continuousAt.tendsto.comp hL_m.neg
      rw [← neg_div] at h; exact h.congr fun _ => rfl
    refine hG_lim.congr' ?_
    filter_upwards [eventually_gt_atTop y] with M hM
    simp only [G, ite_eq_left (margVec_pos_inj j hy hM).1, L]
  -- Non-membership in D_HR ∪ D_HR^std via strict asymmetry of L = (1 - ε) V₀ + ε V₁!
  obtain ⟨c₁, hc₁, hc₁_bd⟩ := tailExp_nu1_biv_asym hd
  have hV0_sym :
    Tendsto (fun M : ℝ => tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M))
      atTop (𝓝 0) := by
    have ht1 :=
      huslerReissExponent_biv_tendsto hd (isoVariogram_strict d).toVariogram two_pos one_pos
    have ht2 :=
      huslerReissExponent_biv_tendsto hd (isoVariogram_strict d).toVariogram one_pos two_pos
    have h0 :
      Tendsto (fun M : ℝ =>
      huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram (bivVec hd 2 1 M) -
        huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram (bivVec hd 1 2 M))
          atTop (𝓝 0) := by
      have h := ht1.sub ht2
      have hzero : ∀ x y : ℝ, (1 / 2 * x + 1 / 1 * y) - (1 / 1 * y + 1 / 2 * x) = 0 :=
        fun _ _ => by ring
      rwa [hzero] at h
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with M hM
    rw [tailExp_nu0_eq_huslerReissExponent (by omega)
        (bivVec_pos_inj hd two_pos one_pos (by norm_num) (by
          rw [max_eq_left (by norm_num)]; exact hM)).1,
      tailExp_nu0_eq_huslerReissExponent (by omega)
        (bivVec_pos_inj hd one_pos two_pos (by norm_num) (by
          rw [max_eq_right (by norm_num)]; exact hM)).1]
  have hasym : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ᶠ M : ℝ in atTop, c₀ ≤ L (bivVec hd 2 1 M) - L (bivVec hd 1 2 M) := by
    refine ⟨ε * c₁ / 4, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (max 1 (2 * (d : ℝ) / c₁)),
      (tendsto_order.mp hV0_sym).1 (-(ε * c₁ / 4)) (by linarith [mul_pos hε0 hc₁])] with M hM hV0_M
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hM.le)
    have hM_gt : 2 * (d : ℝ) / c₁ < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hdM : (d : ℝ) / M < c₁ / 2 := by
      rw [div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hc₁).mp hM_gt
      linarith
    have hV1_ge : c₁ / 2 ≤
      tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) := by
      linarith [hc₁_bd M hM_pos]
    have hL_diff : L (bivVec hd 2 1 M) - L (bivVec hd 1 2 M) =
        (1 - ε) * (tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M)) +
        ε * (tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M)) := by
          simp only [L]; ring
    rw [hL_diff]
    have h1 : -(ε * c₁ / 4) ≤
      (1 - ε) * (tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M)) := by
      by_cases hsign : 0 ≤ tailExp (nu0 d) (bivVec hd 2 1 M) - tailExp (nu0 d) (bivVec hd 1 2 M)
      · exact le_trans (by linarith [mul_pos hε0 hc₁]) (mul_nonneg (sub_nonneg.mpr hε1) hsign)
      · push Not at hsign
        have hle := mul_le_mul_of_nonpos_right (by linarith : 1 - ε ≤ 1) hsign.le
        linarith
    have h2 : ε * (c₁ / 2) ≤
      ε * (tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M)) :=
      mul_le_mul_of_nonneg_left hV1_ge hε0.le
    linarith
  have hL_anti : ∀ z w : Fin d → ℝ, (∀ j, 0 < z j) → (∀ j, z j ≤ w j) → L w ≤ L z :=
    fun z w hz hzw => add_le_add
      (mul_le_mul_of_nonneg_left (tailExp_antitone (by omega) (nu0_marginal d) hz hzw) (by
        linarith))
      (mul_le_mul_of_nonneg_left (tailExp_antitone (by omega) (nu1_marginal hd) hz hzw) hε0.le)
  have hL_ge_coord : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) → ∀ j : Fin d, 1 / z j ≤ L z :=
    fun z hz j => by
      have h0 := tailExp_ge_inv_coord (by omega) (nu0_marginal d) hz j
      have h1 := tailExp_ge_inv_coord (by omega) (nu1_marginal hd) hz j
      dsimp only [L]
      nlinarith
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : ∀ j : Fin d, 0 < z j
    -- Interior `(0, ∞)^d`: `L` is continuous at `z` by antitonicity + homogeneity, and `G = rexp
    -- ∘ (-L)` near `z`.
    · have hLz_nn : 0 ≤ L z := add_nonneg
        (mul_nonneg (by linarith) (tailExp_nonneg (by omega) (nu0_marginal d) hz))
        (mul_nonneg hε0.le (tailExp_nonneg (by omega) (nu1_marginal hd) hz))
      have hL_contAt : ContinuousAt L z := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro γ hγ
        let δ : ℝ := min (1 / 2) (γ / (2 * (L z + 1)))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hγ (by linarith))
        have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
        have hδ_bd : δ ≤ γ / (2 * (L z + 1)) := min_le_right _ _
        have hev : ∀ᶠ w in 𝓝 z, ∀ j : Fin d, (1 - δ) * z j < w j ∧ w j < (1 + δ) * z j := by
          rw [Filter.eventually_all]
          intro j
          have hlo : (1 - δ) * z j < z j := by nlinarith [hz j]
          have hhi : z j < (1 + δ) * z j := by nlinarith [hz j]
          exact ((continuous_apply j).continuousAt.tendsto)
            (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)
        filter_upwards [hev] with w hw
        have h1m : 0 < 1 - δ := by linarith
        have h1p : 0 < 1 + δ := by linarith
        have hw_pos : ∀ j, 0 < w j := fun j => lt_trans (mul_pos h1m (hz j)) (hw j).1
        have hlo_L : L z / (1 + δ) ≤ L w := by
          rw [← hL_hom (1 + δ) h1p z hz]
          exact hL_anti w (fun j => (1 + δ) * z j) hw_pos (fun j => (hw j).2.le)
        have hhi_L : L w ≤ L z / (1 - δ) := by
          rw [← hL_hom (1 - δ) h1m z hz]
          exact hL_anti (fun j => (1 - δ) * z j) w (fun j => mul_pos h1m (hz j)) (fun j =>
            (hw j).1.le)
        have hdiff1 : L z / (1 - δ) - L z ≤ 2 * δ * L z := by
          rw [sub_le_iff_le_add, div_le_iff₀ h1m]
          have h1 : 0 ≤ δ * (1 - 2 * δ) * L z :=
            mul_nonneg (mul_nonneg hδ_pos.le (by linarith : 0 ≤ 1 - 2 * δ)) hLz_nn
          nlinarith
        have hdiff2 : L z - L z / (1 + δ) ≤ 2 * δ * L z := by
          have : L z / (1 + δ) ≥ L z - 2 * δ * L z := by
            rw [ge_iff_le, le_div_iff₀ h1p]
            have h1 : 0 ≤ δ * L z := mul_nonneg hδ_pos.le hLz_nn
            have h2 : 0 ≤ δ * δ * L z := mul_nonneg (mul_nonneg hδ_pos.le hδ_pos.le) hLz_nn
            nlinarith
          linarith
        have h2δL : 2 * δ * L z < γ := by
          have h1 : δ * (2 * (L z + 1)) ≤ γ :=
            (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (L z + 1))).mp hδ_bd
          nlinarith
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hpos_ev : ∀ᶠ w in 𝓝 z, ∀ j : Fin d, 0 < w j := by
        rw [Filter.eventually_all]
        intro j
        exact ((continuous_apply j).continuousAt.tendsto) (isOpen_Ioi.mem_nhds (hz j))
      have hrexp_cont : ContinuousAt (fun w => rexp (-(L w))) z :=
        rexp_continuous.continuousAt.comp hL_contAt.neg
      refine hrexp_cont.congr ?_
      filter_upwards [hpos_ev] with w hw
      simp only [G, ite_eq_left hw, L]
    -- Boundary / exterior `¬ ∀ j, 0 < z j`: `G z = 0` and `0 ≤ G w ≤ rexp (-1 / w j₀) < w j₀ <
    -- γ`.
    · push Not at hz
      obtain ⟨j₀, hj₀⟩ := hz
      have hGz : G z = 0 := by
        have hnot : ¬ ∀ j : Fin d, 0 < z j := fun h => not_lt.mpr hj₀ (h j₀)
        simp only [G, ite_eq_right hnot]
      rw [ContinuousAt, hGz, Metric.tendsto_nhds]
      intro γ hγ
      have hev : ∀ᶠ w in 𝓝 z, w j₀ < γ :=
        ((continuous_apply j₀).continuousAt.tendsto)
          (isOpen_Iio.mem_nhds (show z j₀ < γ by linarith))
      filter_upwards [hev] with w hw
      rw [Real.dist_eq, sub_zero]
      by_cases hw_pos : ∀ j : Fin d, 0 < w j
      · have hwj₀_pos : 0 < w j₀ := hw_pos j₀
        have hLw_ge : 1 / w j₀ ≤ L w := hL_ge_coord w hw_pos j₀
        have hGw_eq : G w = rexp (-(L w)) := by simp only [G, ite_eq_left hw_pos, L]
        have hGw_pos : 0 < G w := by rw [hGw_eq]; exact rexp_pos _
        have hGw_le : G w ≤ rexp (-(1 / w j₀)) := by
          rw [hGw_eq]
          exact rexp_strictMono.monotone (neg_le_neg hLw_ge)
        have hexp_lt : rexp (-(1 / w j₀)) < w j₀ := by
          rw [rexp_neg]
          have h1 : 1 / w j₀ < rexp (1 / w j₀) := by linarith [one_add_le_rexp (1 / w j₀)]
          have hinv := inv_strictAnti₀ (div_pos one_pos hwj₀_pos) h1
          simpa [one_div] using hinv
        rw [abs_of_pos hGw_pos]
        linarith
      · have hGw0 : G w = 0 := by simp only [G, ite_eq_right hw_pos]
        rw [hGw0, abs_zero]
        exact hγ
  have hnot := pareto_not_HR_of_biv_asym hd
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1)
    tendsto_id (fun z hz => (htail z hz).comp tendsto_natCast_atTop_atTop) hL_hom hasym
  exact ⟨hG_cont, hMDA.1, hMDA.2, hmax_stable, hmarg_frechet, hnot.1, hnot.2⟩

/-- **Oscillating Alternative Theorem:** if `η = 1` on radial windows `[S k, R k)` with `1 ≤ S k`,
`1 ≤ R k`, and along diverging `m k → ∞` we have `S k / m k → 0` and `m k / R k → 0`, then
`qEta η` lies OUTSIDE both `InHuslerReissDomain` and `InHuslerReissDomainStd`! -/
theorem Q_eta_oscillating_not_HR {d : ℕ} (hd : 2 ≤ d)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη0 : ∀ r, 0 ≤ η r) (hη1 : ∀ r, η r ≤ 1)
    {S R : ℕ → ℝ} {m : ℕ → ℕ}
    (hS1 : ∀ k, 1 ≤ S k) (hR1 : ∀ k, 1 ≤ R k)
    (hm : Tendsto m atTop atTop)
    (hSm : Tendsto (fun k : ℕ => S k / (m k : ℝ)) atTop (𝓝 0))
    (hmR : Tendsto (fun k : ℕ => (m k : ℝ) / R k) atTop (𝓝 0))
    (hwin : ∀ k : ℕ, ∀ r : ℝ, S k ≤ r → r < R k → η r = 1) :
    ¬ InHuslerReissDomain (qEta hd η hη_m hη0 hη1) ∧
    ¬ InHuslerReissDomainStd (qEta hd η hη_m hη0 hη1) := by
  -- Show (m k : ℝ) * (qEta η) {∃ j, (m k : ℝ) * z j < v j} → tailExp (nu1 hd) z!
  have hQ_lim : ∀ z : Fin d → ℝ, (∀ j, 0 < z j) →
      Tendsto (fun k : ℕ =>
        (m k : ℝ) * (qEta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j})
        atTop (𝓝 (tailExp (nu1 hd) z)) := by
    refine Q_eta_tail_of_P_eta_tail hd (tendsto_natCast_atTop_atTop.comp hm) ?_
      (fun c hc z hz => tailExp_hom (by omega) (nu1_marginal hd) hc hz)
    intro z hz
    rw [Metric.tendsto_nhds]
    intro γ hγ
    let S_z : ℝ := ∑ j : Fin d, 1 / z j
    have hSz_pos : 0 < S_z := by
      have h0 : 0 < 1 / z ⟨0, by omega⟩ := div_pos one_pos (hz ⟨0, by omega⟩)
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j : Fin d => 1 / z j)
        (fun j _ => div_nonneg zero_le_one (hz j).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin d)))
    have htail_lim :
      Tendsto (fun R_c : ℝ =>
      S_z * (normalCDF (-(R_c - 1)) + (1 - normalCDF (R_c - 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R_c : ℝ => normalCDF (-(R_c - 1))) atTop (𝓝 0) :=
        normalCDF_tendsto_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
      have h2 : Tendsto (fun R_c : ℝ => 1 - normalCDF (R_c - 1)) atTop (𝓝 0) := by
        have h2' := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (normalCDF_tendsto_atTop.comp
            (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
        rw [sub_self] at h2'
        exact h2'.congr fun R_c => by simp [sub_eq_add_neg]
      simpa using (h1.add h2).const_mul S_z
    obtain ⟨Rc₀, hRc₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 (γ / 5) (by linarith))
    let Rc : ℝ := max Rc₀ 2
    have hRc2 : 2 ≤ Rc := le_max_right _ _
    have hRc_err : S_z * (normalCDF (-(Rc - 1)) + (1 - normalCDF (Rc - 1))) < γ / 5 :=
      hRc₀ Rc (le_max_left _ _)
    let zmin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ z
    have hzmin_pos : 0 < zmin := (Finset.lt_inf'_iff _).mpr fun j _ => hz j
    have hV1_lim :=
      (tailProb_tendsto_tailExp (by
      omega) (nu1_marginal hd) hz).comp (tendsto_natCast_atTop_atTop.comp hm)
    filter_upwards [(tendsto_atTop.mp hm) 1,
      (tendsto_order.mp hSm).2 (zmin / rexp (Rc + 1 / 2)) (div_pos hzmin_pos (rexp_pos _)),
      (tendsto_order.mp hmR).2 (γ / 5) (by linarith),
      Metric.tendsto_nhds.mp hV1_lim (γ / 5) (by linarith)] with k hmk hSm_k hmR_k hV1_k
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSk_pos : 0 < S k := lt_of_lt_of_le one_pos (hS1 k)
    have hRA : ∀ j : Fin d, Rc + 1 ≤ rlog (((m k : ℝ) / S k) * z j) + 1 / 2 := fun j => by
      have h1 : S k / (m k : ℝ) < zmin / rexp (Rc + 1 / 2) := hSm_k
      have h2 : rexp (Rc + 1 / 2) < ((m k : ℝ) / S k) * zmin := by
        have hcross := (div_lt_div_iff₀ hmk_pos (rexp_pos (Rc + 1 / 2))).mp h1
        have h3 := (lt_div_iff₀ hSk_pos).mpr (by
          linarith : rexp (Rc + 1 / 2) * S k < (m k : ℝ) * zmin)
        have heq : (m k : ℝ) * zmin / S k = ((m k : ℝ) / S k) * zmin := by ring
        linarith
      have h3 : ((m k : ℝ) / S k) * zmin ≤ ((m k : ℝ) / S k) * z j :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le z (Finset.mem_univ j)) (by positivity)
      have h4 : Rc + 1 / 2 ≤ rlog (((m k : ℝ) / S k) * z j) := by
        rw [← rlog_rexp (Rc + 1 / 2)]
        exact rlog_strictMonoOn.monotoneOn (rexp_pos _) (mul_pos (div_pos hmk_pos hSk_pos) (hz j))
          (le_trans h2.le h3)
      linarith
    classical
    let E : Set (ℝ × (Fin d → ℝ)) := {p | ∃ j : Fin d, (m k : ℝ) * z j < p.1 * p.2 j}
    have hE_m : MeasurableSet E := measurableSet_tailEvent (m k : ℝ) z
    let wL : ℝ → ℝ := fun r => if r ∈ Set.Iio (S k) then (1 : ℝ) else 0
    let wH : ℝ → ℝ := fun r => if r ∈ Set.Ici (R k) then (1 : ℝ) else 0
    have hwL_m : Measurable wL :=
      measurable_ite_real (measurableSet_Iio_real (S k)) measurable_const measurable_const
    have hwH_m : Measurable wH :=
      measurable_ite_real (measurableSet_Ici_real (R k)) measurable_const measurable_const
    have hwL_0 : ∀ r, 0 ≤ wL r := fun _ => by simp only [wL]; split_ifs <;> norm_num
    have hwL_1 : ∀ r, wL r ≤ 1 := fun _ => by simp only [wL]; split_ifs <;> norm_num
    have hwH_0 : ∀ r, 0 ≤ wH r := fun _ => by simp only [wH]; split_ifs <;> norm_num
    have hwH_1 : ∀ r, wH r ≤ 1 := fun _ => by simp only [wH]; split_ifs <;> norm_num
    have hlow0 : (m k : ℝ) * ((pareto1.withDensity wL hwL_m hwL_0 hwL_1).prod (nu0 d)).prob E ≤
      γ / 5 :=
      le_trans (low_r_tail_le (nu0_marginal d) hSk_pos hmk_pos hRc2 hz hRA) hRc_err.le
    have hlow1 : (m k : ℝ) * ((pareto1.withDensity wL hwL_m hwL_0 hwL_1).prod (nu1 hd)).prob E ≤
      γ / 5 :=
      le_trans (low_r_tail_le (nu1_marginal hd) hSk_pos hmk_pos hRc2 hz hRA) hRc_err.le
    have hhi0 : (m k : ℝ) * ((pareto1.withDensity wH hwH_m hwH_0 hwH_1).prod (nu0 d)).prob E ≤
      γ / 5 :=
      le_trans (high_r_tail_le (nu0 d) (hR1 k) hmk_pos hE_m) hmR_k.le
    have hhi1 : (m k : ℝ) * ((pareto1.withDensity wH hwH_m hwH_0 hwH_1).prod (nu1 hd)).prob E ≤
      γ / 5 :=
      le_trans (high_r_tail_le (nu1 hd) (hR1 k) hmk_pos hE_m) hmR_k.le
    have hw1m_m : Measurable (fun r => 1 - η r) := measurable_sub_real measurable_const hη_m
    have hw1m_0 : ∀ r, 0 ≤ (fun r => 1 - η r) r := fun r => sub_nonneg.mpr (hη1 r)
    have hw1m_1 : ∀ r, (fun r => 1 - η r) r ≤ 1 := fun r => by dsimp only; linarith [hη0 r]
    -- Bound (m k) * ((pareto1.withDensity (1 - η)).prod ν).prob E ≤ 2 * γ / 5 for any ν with
    -- low/high bounds!
    have hrem_any : ∀ (ν : SubProbMeasure (Fin d → ℝ)), ν.prob Set.univ = 1 →
        (m k : ℝ) * ((pareto1.withDensity wL hwL_m hwL_0 hwL_1).prod ν).prob E ≤ γ / 5 →
        (m k : ℝ) * ((pareto1.withDensity wH hwH_m hwH_0 hwH_1).prod ν).prob E ≤ γ / 5 →
        (m k : ℝ) * ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod ν).prob E ≤
          2 * γ / 5 := by
      intro ν hν_u hlow_ν hhi_ν
      let wl := fun r => if r ∈ Set.Iio (S k) then 1 - η r else 0
      let wh := fun r => if r ∈ Set.Ici (S k) then 1 - η r else 0
      have hwl_m : Measurable wl :=
        measurable_ite_real (measurableSet_Iio_real (S k)) hw1m_m measurable_const
      have hwh_m : Measurable wh :=
        measurable_ite_real (measurableSet_Ici_real (S k)) hw1m_m measurable_const
      have hwl_0 : ∀ r, 0 ≤ wl r :=
        fun r => by simp only [wl]; split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl]
      have hwl_1 : ∀ r, wl r ≤ 1 :=
        fun r => by simp only [wl]; split_ifs <;> [linarith [hη0 r]; exact zero_le_one]
      have hwh_0 : ∀ r, 0 ≤ wh r :=
        fun r => by simp only [wh]; split_ifs <;> [exact sub_nonneg.mpr (hη1 r); exact le_rfl]
      have hwh_1 : ∀ r, wh r ≤ 1 :=
        fun r => by simp only [wh]; split_ifs <;> [linarith [hη0 r]; exact zero_le_one]
      have hsw : (pareto1.withDensity wl hwl_m hwl_0 hwl_1).prob Set.univ +
          (pareto1.withDensity wh hwh_m hwh_0 hwh_1).prob Set.univ ≤ 1 :=
        pareto1.withDensity_add_prob_univ_le hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 fun r => by
          simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
          rcases lt_or_ge r (S k) with h | h <;> simp [h, not_lt.mpr,
            not_le.mpr] <;> linarith [hη0 r]
      have hsw_p : ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob Set.univ +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob Set.univ ≤ 1 := by
        rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, hν_u, mul_one, mul_one]; exact hsw
      have hsp : ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod ν).prob E =
          ((pareto1.withDensity wl hwl_m hwl_0 hwl_1).prod ν).prob E +
          ((pareto1.withDensity wh hwh_m hwh_0 hwh_1).prod ν).prob E := by
        have hwd := (pareto1.withDensity_add hwl_m hwh_m hwl_0 hwl_1 hwh_0 hwh_1 (fun r => by
          simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
          rcases lt_or_ge r (S k) with h | h <;> simp [h, not_lt.mpr,
            not_le.mpr] <;> linarith [hη0 r]) hsw).trans
          (pareto1.withDensity_congr _ hw1m_m _ _ hw1m_0 hw1m_1 fun r => by
            simp only [wl, wh, Set.mem_Iio, Set.mem_Ici]
            rcases lt_or_ge r (S k) with h | h <;> simp [h, not_lt.mpr, not_le.mpr])
        exact ((SubProbMeasure.prod_congr hwd.symm (fun _ _ => rfl : SubProbEq ν ν)).trans
          (SubProbMeasure.add_prod _ _ ν hsw hsw_p)) E hE_m
      have hle_l := pareto1.withDensity_prod_le ν hwl_m hwL_m hwl_0 hwl_1 hwL_0 hwL_1 (fun r => by
        simp only [wl, wL]; split_ifs <;> [linarith [hη0 r]; exact le_rfl]) hE_m
      have hle_h := pareto1.withDensity_prod_le ν hwh_m hwH_m hwh_0 hwh_1 hwH_0 hwH_1 (fun r => by
        simp only [wh, wH, Set.mem_Ici]
        split_ifs with h1 h2
        · linarith [hη0 r]
        · push Not at h2; rw [hwin k r h1 h2, sub_self]
        · exact zero_le_one
        · exact le_rfl) hE_m
      rw [hsp, mul_add]
      have h1 := le_trans (mul_le_mul_of_nonneg_left hle_l hmk_pos.le) hlow_ν
      have h2 := le_trans (mul_le_mul_of_nonneg_left hle_h hmk_pos.le) hhi_ν
      linarith
    have h0_le : (m k : ℝ) *
      ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E ≤
      2 * γ / 5 :=
      hrem_any (nu0 d) (nu0_univ d) hlow0 hhi0
    -- Bound |m_k * ((pareto1.withDensity η).prod (nu1 hd)).prob E - m_k * tailProb (nu1 hd) m_k
    -- z| ≤ 2 * γ / 5!
    have h1_close : (m k : ℝ) * tailProb (nu1 hd) (m k : ℝ) z - 2 * γ / 5 ≤
        (m k : ℝ) * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E ∧
        (m k : ℝ) * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E ≤
        (m k : ℝ) * tailProb (nu1 hd) (m k : ℝ) z := by
      have hle_top : ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E ≤
        tailProb (nu1 hd) (m k : ℝ) z := by
        have h1 :=
          pareto1.withDensity_prod_le (nu1 hd) hη_m measurable_const hη0 hη1 (fun _ => zero_le_one)
          (fun _ => le_rfl) hη1 hE_m
        have h2 :=
          SubProbMeasure.prod_congr pareto1.withDensity_one (fun _ _ =>
          rfl : SubProbEq (nu1 hd) (nu1 hd)) E hE_m
        rwa [h2] at h1
      refine ⟨?_, mul_le_mul_of_nonneg_left hle_top hmk_pos.le⟩
      have hcompl_1 : tailProb (nu1 hd) (m k : ℝ) z =
          ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu1 hd)).prob E +
          ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E := by
        have hsw : (pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prob Set.univ +
            (pareto1.withDensity η hη_m hη0 hη1).prob Set.univ ≤ 1 :=
          pareto1.withDensity_add_prob_univ_le hw1m_m hη_m hw1m_0 hw1m_1 hη0 hη1 fun r =>
            by linarith
        have hsw_p :
          ((pareto1.withDensity (fun r =>
          1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu1 hd)).prob Set.univ +
            ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob Set.univ ≤ 1 := by
          rw [SubProbMeasure.prod_univ, SubProbMeasure.prod_univ, nu1_univ, mul_one, mul_one];
            exact hsw
        have hwd := (pareto1.withDensity_add hw1m_m hη_m hw1m_0 hw1m_1 hη0 hη1
          (fun r => by linarith) hsw).trans
          ((pareto1.withDensity_congr _ measurable_const _ _ (fun _ => zero_le_one) (fun _ =>
            le_rfl)
            (fun r => by ring)).trans pareto1.withDensity_one)
        exact ((SubProbMeasure.prod_congr hwd.symm (fun _ _ =>
          rfl : SubProbEq (nu1 hd) (nu1 hd))).trans
          (SubProbMeasure.add_prod _ _ (nu1 hd) hsw hsw_p)) E hE_m
      have hrem_le := hrem_any (nu1 hd) (nu1_univ hd) hlow1 hhi1
      have hmul_c := congrArg ((m k : ℝ) * ·) hcompl_1
      rw [mul_add] at hmul_c
      linarith
    have hP_eq : (m k : ℝ) *
      (pEta hd η hη_m hη0 hη1).prob {v | ∃ j : Fin d, (m k : ℝ) * z j < v j} =
        (m k : ℝ) *
          ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E +
        (m k : ℝ) * ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E := by
      change (m k : ℝ) *
        (((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E +
        ((pareto1.withDensity η hη_m hη0 hη1).prod (nu1 hd)).prob E) = _
      rw [mul_add]
    have h0_nn : 0 ≤
      (m k : ℝ) *
      ((pareto1.withDensity (fun r => 1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob E :=
      mul_nonneg hmk_pos.le (((pareto1.withDensity (fun r =>
        1 - η r) hw1m_m hw1m_0 hw1m_1).prod (nu0 d)).prob_nonneg E)
    have hV1_abs := abs_lt.mp (by simpa [Real.dist_eq] using hV1_k)
    dsimp only [Function.comp_apply]
    rw [Real.dist_eq, hP_eq, abs_lt]
    exact ⟨by linarith [h1_close.1], by linarith [h1_close.2]⟩
  -- Deduce non-membership via strict asymmetry of tailExp (nu1 hd)!
  obtain ⟨c₁, hc₁, hc₁_bd⟩ := tailExp_nu1_biv_asym hd
  have hasym : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ M : ℝ in atTop,
      c₀ ≤ tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) := by
    refine ⟨c₁ / 2, by linarith, ?_⟩
    filter_upwards [eventually_gt_atTop (max 1 (2 * (d : ℝ) / c₁))] with M hM
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hM.le)
    have hM_gt : 2 * (d : ℝ) / c₁ < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hdM : (d : ℝ) / M < c₁ / 2 := by
      rw [div_lt_iff₀ hM_pos]; have := (div_lt_iff₀ hc₁).mp hM_gt; linarith
    linarith [hc₁_bd M hM_pos]
  exact pareto_not_HR_of_biv_asym hd
    (Q_eta_marginal_pareto1 hd η hη_m hη0 hη1)
    (Q_eta_hasContinuousMargins hd η hη_m hη0 hη1)
    (Q_eta_standardized_eq hd η hη_m hη0 hη1)
    hm hQ_lim (fun c hc z hz => tailExp_hom (by omega) (nu1_marginal hd) hc hz) hasym

end QEtaEngine

/-! ### Section 6: Dual Diagonalization Constructions and Main Impossibility Theorem -/

section DiagonalImpossibility

/-! #### 6.1 Bounded `limsup` / `liminf` Helpers -/

lemma bounded_isBoundedUnder_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    atTop.IsBoundedUnder (· ≤ ·) u :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => (hu n).2)⟩

lemma bounded_isBoundedUnder_ge {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    atTop.IsBoundedUnder (· ≥ ·) u :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => (hu n).1)⟩

lemma bounded_isCoboundedUnder_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    atTop.IsCoboundedUnder (· ≤ ·) u :=
  ⟨0, fun _ ha => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha
    exact le_trans (hu N).1 (hN N le_rfl)⟩

lemma exists_ge_le_of_limsup_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {α ε : ℝ} (hlim : limsup u atTop ≤ α) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ u n ≤ α + ε := by
  have hev := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (by linarith : α < α + ε))
    (bounded_isBoundedUnder_le hu)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  exact ⟨max N M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩

lemma exists_ge_gt_of_le_limsup {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {β ε : ℝ} (hlim : β ≤ limsup u atTop) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ β - ε < u n := by
  have hfreq := frequently_lt_of_lt_limsup (bounded_isCoboundedUnder_le hu)
    (by linarith : β - ε < limsup u atTop)
  obtain ⟨n, hn, hlt⟩ := frequently_atTop.mp hfreq N
  exact ⟨n, hn, hlt⟩

lemma le_limsup_of_subseq {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {nseq : ℕ → ℕ} (hge : ∀ k, k ≤ nseq k) {β : ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, β - ε ≤ u (nseq k)) :
    β ≤ limsup u atTop := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (β - limsup u atTop) / 2 with hε_def
  have hε : 0 < ε := by linarith [hε_def]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev ε hε)
  have hfreq : ∃ᶠ n : ℕ in atTop, β - ε ≤ u n :=
    frequently_atTop.mpr fun N =>
      ⟨nseq (max N K), le_trans (le_max_left N K) (hge _), hK _ (le_max_right N K)⟩
  have hle := le_limsup_of_frequently_le hfreq (bounded_isBoundedUnder_le hu)
  linarith [hε_def]

lemma liminf_le_of_subseq {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    {nseq : ℕ → ℕ} (hge : ∀ k, k ≤ nseq k) {α : ℝ}
    (hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, u (nseq k) ≤ α + ε) :
    liminf u atTop ≤ α := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (liminf u atTop - α) / 2 with hε_def
  have hε : 0 < ε := by linarith [hε_def]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev ε hε)
  have hfreq : ∃ᶠ n : ℕ in atTop, u n ≤ α + ε :=
    frequently_atTop.mpr fun N =>
      ⟨nseq (max N K), le_trans (le_max_left N K) (hge _), hK _ (le_max_right N K)⟩
  have hle := liminf_le_of_frequently_le hfreq (bounded_isBoundedUnder_ge hu)
  linarith [hε_def]

lemma iidExpect_mem_Icc {d : ℕ} (P : SubProbMeasure (Fin d → ℝ))
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (hφ_m : ∀ n, Measurable (φ n)) (n : ℕ) :
    0 ≤ (SubProbMeasure.iidSubProb P n).expect (φ n) ∧
    (SubProbMeasure.iidSubProb P n).expect (φ n) ≤ 1 :=
  ⟨(SubProbMeasure.iidSubProb P n).expect_nonneg (hφ_m n),
   le_trans ((SubProbMeasure.iidSubProb P n).expect_le_univ (hφ_m n))
     (SubProbMeasure.iidSubProb P n).prob_univ_le_one⟩

/-! #### 6.2 Route B: No Consistency / No Uniformly Nontrivial `limsup` Power Even on `H₁^MDA` -/

/-- Diagonalization state at stage `k` for Route B. -/
structure StateB (k : ℕ) where
  /-- Cutoff radius above which `η` is constant. -/
  R : ℝ
  hR1 : (k : ℝ) + 1 ≤ R
  /-- Mixing weight function `η : ℝ → [0, 1]`. -/
  η : ℝ → ℝ
  hη_m : Measurable η
  hη0 : ∀ r, 0 ≤ η r
  hη1 : ∀ r, η r ≤ 1
  hconst : ∀ r, R ≤ r → η r = 1 / ((k : ℝ) + 1)

/-- Output of one Route B diagonalization step from stage `k` to `k + 1`. -/
structure StepBOut {d : ℕ} (hd : 2 ≤ d)
    (φ : ∀ n : ℕ, (Fin n → Fin d → ℝ) → ℝ) (β : ℝ) {k : ℕ} (s : StateB k) where
  /-- Sample size witnessing high power at stage `k`. -/
  n : ℕ
  /-- Updated diagonalization state at stage `k + 1`. -/
  next : StateB (k + 1)
  hn : k + 1 ≤ n
  hR_step : s.R + 1 ≤ next.R
  hR_n : ((k : ℝ) + 2) * (n : ℝ) ≤ next.R
  hagree : ∀ r < next.R, next.η r = s.η r
  hanti : ∀ r, next.η r ≤ s.η r
  hpow : β - 1 / ((k : ℝ) + 2) <
    (SubProbMeasure.iidSubProb (qEta hd s.η s.hη_m s.hη0 s.hη1) n).expect (φ n)


end DiagonalImpossibility
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
