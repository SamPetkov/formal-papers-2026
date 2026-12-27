module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional
Mixture Models",
Hexagon 2612.01055v1 (30 November 2026), https://hexagonmath.org/2612.01055v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/small-snr-monotonicity-lean/tree/e3628960cc343105228fad220a247d0ea617bd0f
-/

public import Papers.small_snr_monotonicity.Part12

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 13)

Part 13 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section EffectiveBulkTheory

/-- Existence of a compactly supported `ProbLaw` whose Stieltjes transform equals `bulkS` on `ℂ⁺`.
-/
lemma exists_bulkLaw_of_weight {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    ∃ F : ProbLaw, (∀ x : ℝ, x < -R₁ - 2 → x ∉ F.support) ∧
      (∀ x : ℝ, R₁ + 2 < x → x ∉ F.support) ∧
      (∀ z : Cx, 0 < z.im → F.stieltjes z = bulkS p W φ β z) := by
  intro R₁
  set C_tail : ℝ := 2 * (1 + Real.sqrt φ) ^ 2 / cauchyConst
  let η : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n => by dsimp only [η]; positivity
  let Fn : ℕ → ProbLaw := fun n => bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos n)
  obtain ⟨σ, G, hσ_mono, hG_lim⟩ := exists_diag_subseq (fun n q => (Fn n).cdf (q : ℝ))
    fun n q => ⟨(Fn n).cdf_nonneg _, (Fn n).cdf_le_one _⟩
  have hη_zero : Tendsto (fun k => η (σ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((σ k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h1
  have hG_01 : ∀ q : ℚ, 0 ≤ G q ∧ G q ≤ 1 := fun q =>
    ⟨ge_of_tendsto (hG_lim q) (Eventually.of_forall fun k => (Fn (σ k)).cdf_nonneg _),
     le_of_tendsto (hG_lim q) (Eventually.of_forall fun k => (Fn (σ k)).cdf_le_one _)⟩
  have hG_mono : Monotone G := fun q₁ q₂ h12 =>
    le_of_tendsto_of_tendsto (hG_lim q₁) (hG_lim q₂)
      (Eventually.of_forall fun k => (Fn (σ k)).mono (Rat.cast_le.mpr h12))
  have hG_left0 : ∀ q : ℚ, (q : ℝ) ≤ -R₁ → G q = 0 := fun q hq => by
    have hle : G q ≤ 0 := by
      have hdom : Tendsto (fun k => C_tail * η (σ k) / R₁) atTop (𝓝 0) := by
        simpa using (hη_zero.const_mul C_tail).div_const R₁
      refine le_of_tendsto_of_tendsto (hG_lim q) hdom (Eventually.of_forall fun k => ?_)
      exact ((Fn (σ k)).mono hq).trans
        ((bulkLawApprox_tails hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k))).1 R₁ le_rfl)
    exact le_antisymm hle (hG_01 q).1
  have hG_right1 : ∀ q : ℚ, R₁ ≤ (q : ℝ) → G q = 1 := fun q hq => by
    have hge : 1 ≤ G q := by
      have hdom : Tendsto (fun k => 1 - C_tail * η (σ k) / R₁) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((hη_zero.const_mul C_tail).div_const R₁)
      refine le_of_tendsto_of_tendsto hdom (hG_lim q) (Eventually.of_forall fun k => ?_)
      have ht := (bulkLawApprox_tails hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k))).2 R₁ le_rfl
      linarith [(Fn (σ k)).mono hq]
    exact le_antisymm (hG_01 q).2 hge
  -- Right-continuous limit CDF: F_cdf x = sInf {G q | x < q}
  let F_cdf : ℝ → ℝ := fun x => sInf {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G q}
  have hS_ne : ∀ x : ℝ, {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G q}.Nonempty := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨G q, q, hq, rfl⟩
  have hS_bdd : ∀ x : ℝ, BddBelow {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G q} := fun _ =>
    ⟨0, fun _ hy => by rcases hy with ⟨q, _, rfl⟩; exact (hG_01 q).1⟩
  have hF_le_G : ∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → F_cdf x ≤ G q := fun x q hq =>
    csInf_le (hS_bdd x) ⟨q, hq, rfl⟩
  have hG_le_F : ∀ (q : ℚ) (x : ℝ), (q : ℝ) < x → G q ≤ F_cdf x := fun q x hq =>
    le_csInf (hS_ne x) fun _ ⟨r, hr, hEq⟩ => by
      subst hEq; exact hG_mono (Rat.cast_lt.mp (hq.trans hr)).le
  have hF_0 : ∀ x : ℝ, 0 ≤ F_cdf x :=
    fun x => le_csInf (hS_ne x) fun _ ⟨q, _, hEq⟩ => hEq ▸ (hG_01 q).1
  have hF_1 : ∀ x : ℝ, F_cdf x ≤ 1 := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact (hF_le_G x q hq).trans (hG_01 q).2
  have hF_mono : Monotone F_cdf := fun x y hxy =>
    le_csInf (hS_ne y) fun _ ⟨q, hq, hEq⟩ => hEq ▸ hF_le_G x q (lt_of_le_of_lt hxy hq)
  have hF_left0 : ∀ x : ℝ, x < -R₁ - 1 → F_cdf x = 0 := fun x hx => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < -R₁ by linarith)
    exact le_antisymm ((hF_le_G x q hq1).trans_eq (hG_left0 q hq2.le)) (hF_0 x)
  have hF_right1 : ∀ x : ℝ, R₁ + 1 < x → F_cdf x = 1 := fun x hx => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show R₁ < x by linarith)
    exact le_antisymm (hF_1 x) ((hG_right1 q hq1.le).symm.trans_le (hG_le_F q x hq2))
  let F : ProbLaw :=
    { cdf := F_cdf
      mono := hF_mono
      right_cont := fun x => by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨y₀, ⟨q, hxq, rfl⟩, hy₀⟩ :=
          exists_lt_of_csInf_lt (hS_ne x) (show F_cdf x < F_cdf x + ε by linarith)
        refine ⟨(q : ℝ) - x, sub_pos.mpr hxq, fun y hy hd => ?_⟩
        rw [Real.dist_eq] at hd ⊢
        have hxy : x ≤ y := Set.mem_Ici.mp hy
        have hyq : y < (q : ℝ) := by linarith [(abs_lt.mp hd).2]
        rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hxy))]
        linarith [hF_le_G y q hyq]
      tendsto_bot :=
        tendsto_const_nhds.congr' ((eventually_lt_atBot (-R₁ - 1)).mono fun x hx =>
        (hF_left0 x hx).symm)
      tendsto_top :=
        tendsto_const_nhds.congr' ((eventually_gt_atTop (R₁ + 1)).mono fun x hx =>
        (hF_right1 x hx).symm) }
  -- Compact support bounds
  have hsupp_lo : ∀ x : ℝ, x < -R₁ - 2 → x ∉ F.support := fun x hx =>
    F.not_mem_support_of_const_Icc (a := x - 1) (b := -R₁ - 3 / 2) ⟨by linarith, by linarith⟩
      (by change F_cdf (x - 1) = F_cdf (-R₁ - 3 / 2);
            rw [hF_left0 _ (by linarith), hF_left0 _ (by linarith)])
  have hsupp_hi : ∀ x : ℝ, R₁ + 2 < x → x ∉ F.support := fun x hx =>
    F.not_mem_support_of_const_Icc (a := R₁ + 3 / 2) (b := x + 1) ⟨by linarith, by linarith⟩
      (by change F_cdf (R₁ + 3 / 2) = F_cdf (x + 1);
            rw [hF_right1 _ (by linarith), hF_right1 _ (by linarith)])
  -- Rational-partition sandwich: for any continuous K with |K| ≤ M_K and |K t| ≤ 4 / t² for |t| ≥
  -- R_K,
  -- impInt ((Fn (σ k)).cdf * K) → impInt (F.cdf * K)
  have hst_conv : ∀ (K : ℝ → ℝ) (M_K R_K : ℝ), Continuous K → 0 < M_K → 1 ≤ R_K →
      (∀ t, |K t| ≤ M_K) → (∀ t, R_K ≤ |t| → |K t| ≤ 4 / t ^ 2) →
      Tendsto (fun k => impInt (fun t => (Fn (σ k)).cdf t * K t)) atTop
        (𝓝 (impInt (fun t => F.cdf t * K t))) := by
    intro K M_K R_K hKc hMK hRK hKbd hKtail
    -- Helper: for any ProbLaw P and M ≥ R_K, |impInt (P.cdf * K) - rInt (-M) M (P.cdf * K)| ≤ 8 / M
    have htail_P : ∀ (P : ProbLaw) (M : ℝ), R_K ≤ M →
        |impInt (fun t => P.cdf t * K t) - rInt (-M) M (fun t => P.cdf t * K t)| ≤ 8 / M := by
      intro P M hM
      have hMpos : 0 < M := by linarith
      set M_all : ℝ := max 4 (M_K * R_K ^ 2)
      have hP_imp : ImpIntegrable (fun t => P.cdf t * K t) :=
        (impIntegrable_of_tail_inv_sq (M := M_all) (by positivity)
          (fun a b hab =>
            rIntegrable_mono_mul_continuousOn hab (P.mono.monotoneOn _) hKc.continuousOn)
          (fun a c b hac hcb =>
            rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (P.mono.monotoneOn _)
            hKc.continuousOn)
          fun t ht => by
            rw [abs_mul, abs_of_nonneg (P.cdf_nonneg t)]
            have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
            by_cases hbig : R_K ≤ |t|
            · exact (mul_le_mul (P.cdf_le_one t) (hKtail t hbig) (abs_nonneg _) zero_le_one).trans
                (by rw [one_mul]; exact div_le_div_of_nonneg_right (le_max_left _ _) ht2.le)
            · push Not at hbig
              have hsq : t ^ 2 ≤ R_K ^ 2 := by
                rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hbig.le 2
              have h1 : |K t| ≤ (M_K * R_K ^ 2) / t ^ 2 := by
                rw [le_div_iff₀ ht2]; nlinarith [hKbd t]
              exact (mul_le_mul (P.cdf_le_one t) h1 (abs_nonneg _) zero_le_one).trans
                (by rw [one_mul]; exact div_le_div_of_nonneg_right (le_max_right _ _) ht2.le)).1
      have hR_bd : ∀ R : ℝ, M ≤ R →
          |rInt (-R) R (fun t => P.cdf t * K t) - rInt (-M) M (fun t => P.cdf t * K t)| ≤ 8 / M :=
            fun R hR => by
        have hs1 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R) (c := -M) (b := M) (by
          linarith) (by linarith)
          (P.mono.monotoneOn _) hKc.continuousOn
        have hs2 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R) (c := M) (b := R) (by
          linarith) hR
          (P.mono.monotoneOn _) hKc.continuousOn
        have heq : rInt (-R) R (fun t => P.cdf t * K t) - rInt (-M) M (fun t => P.cdf t * K t) =
            rInt (-R) (-M) (fun t => P.cdf t * K t) + rInt M R (fun t => P.cdf t * K t) := by
              linarith
        rw [heq]
        have hinv := hasRInt_const_mul 4 (hasRInt_inv_sq hMpos hR)
        have hpos_seg : |rInt M R (fun t => P.cdf t * K t)| ≤ 4 / M := by
          have habs := abs_hasRInt_le_of_le hR
            (hasRInt_rInt
              (rIntegrable_mono_mul_continuousOn hR (P.mono.monotoneOn _) hKc.continuousOn)) hinv
              fun t ht => by
              rw [abs_mul, abs_of_nonneg (P.cdf_nonneg t)]
              have ht_big : R_K ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
              have h1 := mul_le_mul (P.cdf_le_one t) (hKtail t ht_big) (abs_nonneg _) zero_le_one
              simpa [one_mul, div_eq_mul_inv] using h1
          have hsub : 4 * (M⁻¹ - R⁻¹) ≤ 4 / M := by
            rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R by linarith)]
          exact habs.trans hsub
        have hneg_seg : |rInt (-R) (-M) (fun t => P.cdf t * K t)| ≤ 4 / M := by
          have hneg := hasRInt_neg_arg (a := M) (b := R)
            (by simpa using hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by
                  linarith : -R ≤ -M) (P.mono.monotoneOn _) hKc.continuousOn))
          have habs := abs_hasRInt_le_of_le hR hneg hinv fun t ht => by
            rw [abs_mul, abs_of_nonneg (P.cdf_nonneg (-t))]
            have ht_big : R_K ≤ |-t| := by
              rw [abs_neg, abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
            have h1 :=
              mul_le_mul (P.cdf_le_one (-t)) (hKtail (-t) ht_big) (abs_nonneg _) zero_le_one
            rw [neg_sq] at h1
            simpa [one_mul, div_eq_mul_inv] using h1
          have hsub : 4 * (M⁻¹ - R⁻¹) ≤ 4 / M := by
            rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R by linarith)]
          exact habs.trans hsub
        have h44 : 4 / M + 4 / M = 8 / M := by ring
        linarith [abs_add_le (rInt (-R) (-M) (fun t => P.cdf t * K t)) (rInt M R (fun t =>
          P.cdf t * K t))]
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        ((hasImpInt_impInt hP_imp).2.sub tendsto_const_nhds)) ((eventually_ge_atTop M).mono hR_bd)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt (max R_K (48 / ε + 1))
    have hM_ge_RK : R_K ≤ (M_nat : ℝ) := (le_max_left _ _).trans hM_nat.le
    have hM_pos : (0 : ℝ) < (M_nat : ℝ) := by linarith
    have h16_M : 16 / (M_nat : ℝ) < ε / 3 := by
      have h1 : 48 / ε < (M_nat : ℝ) := lt_of_lt_of_le (by
        linarith) ((le_max_right R_K _).trans hM_nat.le)
      have h2 : 48 < (M_nat : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ hM_pos]; linarith
    obtain ⟨N_nat, hN_nat⟩ := exists_nat_gt (36 * (M_nat : ℝ) * M_K / ε + 1)
    have hN_pos : 0 < N_nat := by
      have : (1 : ℝ) < (N_nat : ℝ) := lt_of_le_of_lt (by
        linarith [show (0 : ℝ) ≤ 36 * (M_nat : ℝ) * M_K / ε by positivity]) hN_nat
      exact_mod_cast (by linarith : (0 : ℝ) < (N_nat : ℝ))
    have hN_rpos : (0 : ℝ) < (N_nat : ℝ) := Nat.cast_pos.mpr hN_pos
    set h : ℝ := 2 * (M_nat : ℝ) / (N_nat : ℝ)
    have hh_pos : 0 < h := by positivity
    have h3MK : 3 * M_K * h < ε / 6 := by
      have h1 : 36 * (M_nat : ℝ) * M_K / ε < (N_nat : ℝ) := by linarith
      have h2 : 36 * (M_nat : ℝ) * M_K < (N_nat : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ hN_rpos]; linarith
    set δ : ℝ := ε / (12 * (2 * (M_nat : ℝ)) * M_K + 1)
    have hδ : 0 < δ := by positivity
    let grid : ℤ → ℚ := fun j => (-(M_nat : ℚ)) + (j : ℚ) * (2 * (M_nat : ℚ)) / (N_nat : ℚ)
    have hgrid_cast : ∀ j : ℤ, ((grid j : ℚ) : ℝ) = -(M_nat : ℝ) + (j : ℝ) * h := fun j => by
      dsimp only [grid, h]; push_cast; ring
    have hgrid_step : ∀ j : ℤ, ((grid (j + 1) : ℚ) : ℝ) - ((grid j : ℚ) : ℝ) = h := fun j => by
      rw [hgrid_cast, hgrid_cast]; push_cast; ring
    have hgrid_lt : ∀ j : ℤ, ((grid j : ℚ) : ℝ) < ((grid (j + 1) : ℚ) : ℝ) := fun j => by
      linarith [hgrid_step j]
    -- Uniformly converge at the N_nat + 3 grid points j = -1, 0, ..., N_nat + 1
    have hfin : ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ i : Fin (N_nat + 3),
        |(Fn (σ k)).cdf (grid ((i : ℤ) - 1) : ℝ) - G (grid ((i : ℤ) - 1))| < δ := by
      choose K_i hK_i using fun i : Fin (N_nat + 3) =>
        (Metric.tendsto_atTop.mp (hG_lim (grid ((i : ℤ) - 1)))) δ hδ
      refine ⟨Finset.univ.sup K_i, fun k hk i => ?_⟩
      simpa [Real.dist_eq] using hK_i i k ((Finset.le_sup (f := K_i) (Finset.mem_univ i)).trans hk)
    obtain ⟨K₀, hK₀⟩ := hfin
    refine ⟨K₀, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hFk_int : ∀ a b : ℝ, a ≤ b → RIntegrable (fun t => (Fn (σ k)).cdf t * K t) a b :=
      fun a b hab =>
      rIntegrable_mono_mul_continuousOn hab ((Fn (σ k)).mono.monotoneOn _) hKc.continuousOn
    have hF_int : ∀ a b : ℝ, a ≤ b → RIntegrable (fun t => F.cdf t * K t) a b := fun a b hab =>
      rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hKc.continuousOn
    -- Per-cell bound on [grid j, grid (j + 1)] for 0 ≤ j < N_nat
    have hcell : ∀ j : ℕ, j < N_nat →
        |rInt (grid j : ℝ) (grid (j + 1 : ℤ) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
         rInt (grid j : ℝ) (grid (j + 1 : ℤ) : ℝ) (fun t => F.cdf t * K t)| ≤
        M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) := fun j hj => by
      have hab : (grid j : ℝ) ≤ (grid ((j : ℤ) + 1) : ℝ) := (hgrid_lt j).le
      have hsub := hasRInt_sub (hasRInt_rInt (hFk_int _ _ hab)) (hasRInt_rInt (hF_int _ _ hab))
      have hcongr :
        HasRInt (fun t => ((Fn (σ k)).cdf t - F.cdf t) * K t) (grid j : ℝ) (grid ((j : ℤ) + 1) : ℝ)
          (rInt (grid j : ℝ) (grid ((j : ℤ) + 1) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
           rInt (grid j : ℝ) (grid ((j : ℤ) + 1) : ℝ) (fun t => F.cdf t * K t)) :=
        hasRInt_congr hab (fun t _ => by ring) hsub
      have hj_lo := hK₀ k hk ⟨j + 1, by omega⟩
      have hj_hi := hK₀ k hk ⟨j + 2, by omega⟩
      have hcast1 : (((⟨j + 1, by omega⟩ : Fin (N_nat + 3)) : ℤ) - 1) = (j : ℤ) := by
        push_cast; ring
      have hcast2 : (((⟨j + 2, by omega⟩ : Fin (N_nat + 3)) : ℤ) - 1) = (j : ℤ) + 1 := by
        push_cast; ring
      rw [hcast1] at hj_lo; rw [hcast2] at hj_hi
      have hbound := abs_hasRInt_le_const hab hcongr fun t ht => by
        rw [abs_mul]
        have hFk_hi : (Fn (σ k)).cdf t ≤ G (grid ((j : ℤ) + 1)) + δ :=
          ((Fn (σ k)).mono ht.2).trans (by linarith [(abs_lt.mp hj_hi).2])
        have hFk_lo : G (grid j) - δ ≤ (Fn (σ k)).cdf t :=
          (show G (grid j) - δ ≤
            (Fn (σ k)).cdf (grid j :
            ℝ) by linarith [(abs_lt.mp hj_lo).1]).trans ((Fn (σ k)).mono ht.1)
        have hgl : ((grid ((j : ℤ) - 1) : ℚ) : ℝ) < (grid j : ℝ) := by
          simpa [sub_add_cancel] using hgrid_lt ((j : ℤ) - 1)
        have hF_hi : F.cdf t ≤ G (grid ((j : ℤ) + 2)) :=
          hF_le_G t (grid ((j : ℤ) + 2)) (ht.2.trans_lt (hgrid_lt ((j : ℤ) + 1)))
        have hF_lo : G (grid ((j : ℤ) - 1)) ≤ F.cdf t :=
          hG_le_F (grid ((j : ℤ) - 1)) t (hgl.trans_le ht.1)
        have hGm1 : G (grid ((j : ℤ) - 1)) ≤ G (grid j) :=
          hG_mono (Rat.cast_le.mp hgl.le)
        have hGm2 : G (grid ((j : ℤ) + 1)) ≤ G (grid ((j : ℤ) + 2)) :=
          hG_mono (Rat.cast_le.mp (hgrid_lt ((j : ℤ) + 1)).le)
        have hdiff_bd : |(Fn (σ k)).cdf t - F.cdf t| ≤
          G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ := by
          rw [abs_le]; constructor <;> linarith
        have hnn : 0 ≤ G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ := by
          have : G (grid ((j : ℤ) - 1)) ≤ G (grid ((j : ℤ) + 2)) :=
            hG_mono (Rat.cast_le.mp (by rw [hgrid_cast, hgrid_cast]; push_cast; nlinarith))
          linarith
        calc |(Fn (σ k)).cdf t - F.cdf t| * |K t|
            ≤ (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) * M_K :=
              mul_le_mul hdiff_bd (hKbd t) (abs_nonneg _) hnn
          _ = M_K * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) := mul_comm _ _
      rw [hgrid_step j] at hbound
      linarith [show M_K * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) * h =
          M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) by ring]
    -- Sum cells over j = 0..N_nat-1 via induction
    have hsum_cells : ∀ m : ℕ, m ≤ N_nat →
        |rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
         rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => F.cdf t * K t)| ≤
        ∑ j ∈ Finset.range m, M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) := by
      intro m hm; induction m with
      | zero =>
        have h0 : ((grid ((0 : ℕ) : ℤ) : ℚ) : ℝ) = -(M_nat : ℝ) := by rw [hgrid_cast]; simp
        have hrz : ∀ g : ℝ → ℝ, rInt (-(M_nat : ℝ)) (-(M_nat : ℝ)) g = 0 := fun g =>
          rInt_eq_of_hasRInt (by
            rw [HasRInt]; exact tendsto_const_nhds.congr fun n => by simp [riemannSum])
        rw [h0, hrz, hrz, sub_self, abs_zero, Finset.sum_range_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h0m : -(M_nat : ℝ) ≤ (grid m : ℝ) := by
          rw [hgrid_cast]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos]
        have hm1 : (grid m : ℝ) ≤ (grid ((m : ℤ) + 1) : ℝ) := (hgrid_lt m).le
        have hcast : ((grid ((m + 1 : ℕ) : ℤ) : ℚ) : ℝ) = (grid ((m : ℤ) + 1) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        have hs1 :=
          rInt_add_adjacent_of_mono_mul_continuousOn h0m hm1 ((Fn (σ k)).mono.monotoneOn _)
          hKc.continuousOn
        have hs2 :=
          rInt_add_adjacent_of_mono_mul_continuousOn h0m hm1 (F.mono.monotoneOn _) hKc.continuousOn
        have hrew : rInt (-(M_nat : ℝ)) (grid ((m : ℤ) + 1) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
              rInt (-(M_nat : ℝ)) (grid ((m : ℤ) + 1) : ℝ) (fun t => F.cdf t * K t) =
            (rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
              rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => F.cdf t * K t)) +
            (rInt (grid m : ℝ) (grid ((m : ℤ) + 1) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
              rInt (grid m : ℝ) (grid ((m : ℤ) + 1) : ℝ) (fun t => F.cdf t * K t)) := by linarith
        rw [hrew]
        exact (abs_add_le _ _).trans
          (add_le_add (ih (Nat.le_of_succ_le hm)) (hcell m (Nat.lt_of_succ_le hm)))
    have hmid_bd := hsum_cells N_nat le_rfl
    have hgridN : ((grid N_nat : ℚ) : ℝ) = (M_nat : ℝ) := by
      rw [hgrid_cast]; push_cast; dsimp only [h]; field_simp [hN_rpos.ne']; ring
    rw [hgridN] at hmid_bd
    -- Telescope sum ∑_{j < N_nat} (G(j+2) - G(j-1)) ≤ 3
    have htele : ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1))) ≤ 3 :=
      by
      have hsplit : ∀ m : ℕ, ∑ j ∈ Finset.range m,
        (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1))) =
          (∑ j ∈ Finset.range m, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) + 1)))) +
          (∑ j ∈ Finset.range m, (G (grid ((j : ℤ) + 1)) - G (grid (j : ℤ)))) +
          (∑ j ∈ Finset.range m, (G (grid (j : ℤ)) - G (grid ((j : ℤ) - 1)))) := fun m => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hstep_sum : ∀ (c : ℤ) (m : ℕ),
          ∑ j ∈ Finset.range m, (G (grid ((j : ℤ) + c + 1)) - G (grid ((j : ℤ) + c))) =
          G (grid ((m : ℤ) + c)) - G (grid c) := by
        intro c m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      have h1 : ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) + 1))) =
          G (grid ((N_nat : ℤ) + 1)) - G (grid 1) := by
        simpa [add_assoc] using hstep_sum 1 N_nat
      have h2 : ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 1)) - G (grid (j : ℤ))) =
          G (grid (N_nat : ℤ)) - G (grid 0) := by
        simpa using hstep_sum 0 N_nat
      have h3 : ∑ j ∈ Finset.range N_nat, (G (grid (j : ℤ)) - G (grid ((j : ℤ) - 1))) =
          G (grid ((N_nat : ℤ) - 1)) - G (grid (-1)) := by
        have hstep3 := hstep_sum (-1) N_nat
        have heq_l : ∑ j ∈ Finset.range N_nat, (G (grid (j : ℤ)) - G (grid ((j : ℤ) - 1))) =
            ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + -1 + 1)) - G (grid ((j : ℤ) + -1))) :=
          Finset.sum_congr rfl fun j _ => by
            rw [show (j : ℤ) + -1 + 1 = (j : ℤ) by ring, show (j : ℤ) + -1 = (j : ℤ) - 1 by ring]
        have heq_r : G (grid ((N_nat : ℤ) - 1)) = G (grid ((N_nat : ℤ) + -1)) := by congr 2
        rw [heq_l, heq_r]; exact hstep3
      rw [hsplit N_nat, h1, h2, h3]
      linarith [(hG_01 (grid ((N_nat : ℤ) + 1))).2, (hG_01 (grid (N_nat : ℤ))).2,
        (hG_01 (grid ((N_nat : ℤ) - 1))).2, (hG_01 (grid 1)).1, (hG_01 (grid 0)).1,
          (hG_01 (grid (-1))).1]
    have hsum_le : ∑ j ∈ Finset.range N_nat,
      M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) ≤
        3 * M_K * h + (2 * (M_nat : ℝ)) * M_K * δ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have hNh : (N_nat : ℝ) * h = 2 * (M_nat : ℝ) := by dsimp only [h]; field_simp [hN_rpos.ne']
      calc M_K * h *
        ((∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)))) +
        (N_nat : ℝ) * δ)
          ≤ M_K * h * (3 + (N_nat : ℝ) * δ) := mul_le_mul_of_nonneg_left (by linarith) (by
            positivity)
        _ = 3 * M_K * h + ((N_nat : ℝ) * h) * M_K * δ := by ring
        _ = 3 * M_K * h + (2 * (M_nat : ℝ)) * M_K * δ := by rw [hNh]
    have hδ_term : (2 * (M_nat : ℝ)) * M_K * δ < ε / 6 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hpos_m : 0 ≤ (2 * (M_nat : ℝ)) * M_K := by positivity
      nlinarith [hε, hpos_m]
    have ht1 := htail_P (Fn (σ k)) M_nat hM_ge_RK
    have ht2 := htail_P F M_nat hM_ge_RK
    have htri : |impInt (fun t => (Fn (σ k)).cdf t * K t) - impInt (fun t => F.cdf t * K t)| ≤
        |impInt (fun t => (Fn (σ k)).cdf t * K t) -
          rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t)| +
        |rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
          rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)| +
        |impInt (fun t => F.cdf t * K t) -
          rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)| := by
      have hrew : impInt (fun t => (Fn (σ k)).cdf t * K t) - impInt (fun t => F.cdf t * K t) =
          (impInt (fun t => (Fn (σ k)).cdf t * K t) -
            rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t)) +
          (rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
            rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)) +
          -(impInt (fun t => F.cdf t * K t) -
            rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)) := by ring
      rw [hrew]
      have a1 := abs_add_le
        ((impInt (fun t => (Fn (σ k)).cdf t * K t) -
          rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t)) +
         (rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
           rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)))
        (-(impInt (fun t => F.cdf t * K t) -
          rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)))
      have a2 := abs_add_le
        (impInt (fun t => (Fn (σ k)).cdf t * K t) -
          rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t))
        (rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
          rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t))
      rw [abs_neg] at a1; linarith
    have h88 : 8 / (M_nat : ℝ) + 8 / (M_nat : ℝ) = 16 / (M_nat : ℝ) := by ring
    linarith
  -- Identify F.stieltjes z₀ = bulkS z₀ for all z₀ with 0 < z₀.im
  refine ⟨F, hsupp_lo, hsupp_hi, fun z₀ hz₀ => ?_⟩
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hS_lim_re :
    Tendsto (fun k => ((Fn (σ k)).stieltjes z₀).re) atTop (𝓝 (bulkS p W φ β z₀).re) := by
    have hpt : Tendsto (fun k => (z₀.re, z₀.im + η (σ k))) atTop (𝓝 (z₀.re, z₀.im)) := by
      have h2 : Tendsto (fun k => z₀.im + η (σ k)) atTop (𝓝 (z₀.im + 0)) :=
        tendsto_const_nhds.add hη_zero
      rw [add_zero] at h2
      exact tendsto_const_nhds.prodMk_nhds h2
    have hc :=
      (hcont_all.1.continuousAt
      (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_snd) hz₀)).tendsto.comp hpt
    refine hc.congr fun k => ?_
    rw [bulkLawApprox_stieltjes_eq hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k)) hz₀]
    have hpt_eq : Cx.mk z₀.re (z₀.im + η (σ k)) = z₀ + Cx.mk 0 (η (σ k)) := by ext <;> simp
    change (bulkS p W φ β (Cx.mk z₀.re (z₀.im + η (σ k)))).re = _
    rw [hpt_eq]
  have hS_lim_im :
    Tendsto (fun k => ((Fn (σ k)).stieltjes z₀).im) atTop (𝓝 (bulkS p W φ β z₀).im) := by
    have hpt : Tendsto (fun k => (z₀.re, z₀.im + η (σ k))) atTop (𝓝 (z₀.re, z₀.im)) := by
      have h2 : Tendsto (fun k => z₀.im + η (σ k)) atTop (𝓝 (z₀.im + 0)) :=
        tendsto_const_nhds.add hη_zero
      rw [add_zero] at h2
      exact tendsto_const_nhds.prodMk_nhds h2
    have hc :=
      (hcont_all.2.1.continuousAt
      (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_snd) hz₀)).tendsto.comp hpt
    refine hc.congr fun k => ?_
    rw [bulkLawApprox_stieltjes_eq hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k)) hz₀]
    have hpt_eq : Cx.mk z₀.re (z₀.im + η (σ k)) = z₀ + Cx.mk 0 (η (σ k)) := by ext <;> simp
    change (bulkS p W φ β (Cx.mk z₀.re (z₀.im + η (σ k)))).im = _
    rw [hpt_eq]
  have hker_abs : ∀ t : ℝ, (((Cx.ofReal t - z₀) ^ 2)⁻¹).abs = ((t - z₀.re) ^ 2 + z₀.im ^ 2)⁻¹ :=
    fun t => by
    rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
  have hker_bd : ∀ t : ℝ, (((Cx.ofReal t - z₀) ^ 2)⁻¹).abs ≤ (z₀.im ^ 2)⁻¹ := fun t => by
    rw [hker_abs t]; exact inv_anti₀ (sq_pos_of_pos hz₀) (by linarith [sq_nonneg (t - z₀.re)])
  set R_K : ℝ := max 1 (2 * |z₀.re| + 1)
  have hker_tail : ∀ t : ℝ, R_K ≤ |t| → (((Cx.ofReal t - z₀) ^ 2)⁻¹).abs ≤ 4 / t ^ 2 :=
    fun t ht => by
    rw [hker_abs t]
    have htx : |t| / 2 ≤ |t - z₀.re| := by
      have h1 : 2 * |z₀.re| + 1 ≤ |t| := (le_max_right 1 _).trans ht
      linarith [abs_sub_abs_le_abs_sub t z₀.re]
    have hsq : t ^ 2 / 4 ≤ (t - z₀.re) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) htx 2
      rw [div_pow, sq_abs, sq_abs] at h1; linarith
    have ht2 : 0 < t ^ 2 := by
      rw [← sq_abs]; positivity [show (1 : ℝ) ≤ |t| from (le_max_left _ _).trans ht]
    calc ((t - z₀.re) ^ 2 + z₀.im ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by
      linarith [sq_nonneg z₀.im])
      _ = 4 / t ^ 2 := by field_simp [ht2.ne']
  have hcre : Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) := by
    have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) =
        fun t => ((t - z₀.re) ^ 2 - z₀.im ^ 2) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 :=
          funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).1
    rw [heq]
    exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2) fun _ =>
        ne_of_gt (by positivity)
  have hcim : Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) := by
    have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) =
        fun t => (2 * z₀.im * (t - z₀.re)) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 :=
          funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).2
    rw [heq]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2) fun _ =>
        ne_of_gt (by positivity)
  have hF_lim_re := hst_conv (fun t => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) (z₀.im ^ 2)⁻¹ R_K hcre
    (inv_pos.mpr (sq_pos_of_pos hz₀)) (le_max_left _ _)
    (fun t => (Cx.abs_re_le _).trans (hker_bd t)) (fun t ht =>
      (Cx.abs_re_le _).trans (hker_tail t ht))
  have hF_lim_im := hst_conv (fun t => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) (z₀.im ^ 2)⁻¹ R_K hcim
    (inv_pos.mpr (sq_pos_of_pos hz₀)) (le_max_left _ _)
    (fun t => (Cx.abs_im_le _).trans (hker_bd t)) (fun t ht =>
      (Cx.abs_im_le _).trans (hker_tail t ht))
  ext
  · exact tendsto_nhds_unique hF_lim_re hS_lim_re
  · exact tendsto_nhds_unique hF_lim_im hS_lim_im

lemma cmixExpect_eq_sum {C k : ℕ} (p : Fin k → ℝ) (F : Fin k → (Fin (C + k) → ℝ) → Cx) :
    cmixExpect p F = ∑ b : Fin k, Cx.ofReal (p b) *
      ⟨gaussExpect (C + k) (fun g => (F b g).re), gaussExpect (C + k) (fun g => (F b g).im)⟩ := by
  ext
  · simp only [cmixExpect, mixExpect, Cx.sum_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul,
      sub_zero]
  · simp only [cmixExpect, mixExpect, Cx.sum_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, zero_mul,
      add_zero]

/-- Existence and uniqueness of the effective bulk probability law `ν_M(β, G)` solving
the verbatim fixed-point Stieltjes equation on `ℂ⁺`. -/
theorem existsUnique_effectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) :
    ∃! ν : ProbLaw, IsEffectiveBulkLaw M p c α φ β G ν := by
  let W := fWeight M c α G β
  have hWc : ∀ b, Continuous (W b) := continuous_fWeight M c α G β
  have hW0 : ∀ b g, 0 ≤ W b g := fWeight_nonneg M c α G β
  have hW1 : ∀ b g, W b g ≤ 1 := fWeight_le_one M c α G β
  obtain ⟨ν, _, _, hν_st⟩ := exists_bulkLaw_of_weight hp hp_sum hWc hW0 hW1 hφ hβ
  refine ⟨ν, fun z hz => ?_, fun μ hμ => ?_⟩
  · rw [hν_st z hz]
    simpa only [cmixExpect_eq_sum] using (bulkS_spec hp hp_sum hWc hW0 hW1 hφ hβ hz).2
  · refine ProbLaw.eq_of_stieltjes_eq fun z hz => ?_
    rw [hν_st z hz]
    have hμ_im : 0 < (μ.stieltjes z).im := μ.stieltjes_im_pos hz
    have hμ_cmix : 1 + z * μ.stieltjes z = Cx.ofReal φ *
        cmixExpect p (fun b g => (μ.stieltjes z * Cx.ofReal (W b g)) /
          (Cx.ofReal (β * φ) + μ.stieltjes z * Cx.ofReal (W b g))) := by
      simpa only [cmixExpect_eq_sum] using hμ z hz
    have hfix := (bulkEq_iff_bulkPhi hWc hW0 hW1 hφ hβ z hμ_im).mp hμ_cmix
    have hτ_im : 0 < (-(μ.stieltjes z)⁻¹).im := by
      rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]
      exact div_pos hμ_im (Cx.normSq_pos fun h0 => by rw [h0, Cx.zero_im] at hμ_im; linarith)
    have huniq := (existsUnique_bulkTau hp hp_sum hWc hW0 hW1 hφ hβ hz).unique
      ⟨hτ_im, hfix⟩ (bulkTau_spec hp hp_sum hWc hW0 hW1 hφ hβ hz)
    have hinv : μ.stieltjes z = -(-(μ.stieltjes z)⁻¹)⁻¹ := by rw [inv_neg, inv_inv, neg_neg]
    rw [hinv, huniq]; rfl

/-- The unique effective bulk law `ν_M(β, G)` when `p` is a probability vector and `φ, β > 0`. -/
noncomputable def effectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) : ProbLaw :=
  Classical.choose (existsUnique_effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)

lemma effectiveBulkLaw_isEffectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) :
    IsEffectiveBulkLaw M p c α φ β G (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ) :=
  (Classical.choose_spec (existsUnique_effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)).1

lemma effectiveBulkLaw_eq_of_isEffectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k →
  Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    {ν : ProbLaw} (hν : IsEffectiveBulkLaw M p c α φ β G ν) :
    ν = effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ :=
  (Classical.choose_spec (existsUnique_effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)).2 ν hν

lemma effectiveBulkLaw_stieltjes_eq {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    {z : Cx} (hz : 0 < z.im) :
    (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjes z =
      bulkS p (fWeight M c α G β) φ β z := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  obtain ⟨ν, _, _, hν_st⟩ := exists_bulkLaw_of_weight hp hp_sum hWc hW0 hW1 hφ hβ
  have hν_eff : IsEffectiveBulkLaw M p c α φ β G ν := fun w hw => by
    rw [hν_st w hw];
      simpa only [cmixExpect_eq_sum] using (bulkS_spec hp hp_sum hWc hW0 hW1 hφ hβ hw).2
  rw [← effectiveBulkLaw_eq_of_isEffectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ hν_eff]
  exact hν_st z hz

lemma effectiveBulkLaw_support_bounded {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) :
    BddAbove (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support ∧
    BddBelow (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  obtain ⟨ν, hlo, hhi, hν_st⟩ := exists_bulkLaw_of_weight hp hp_sum hWc hW0 hW1 hφ hβ
  have hν_eff : IsEffectiveBulkLaw M p c α φ β G ν := fun w hw => by
    rw [hν_st w hw];
      simpa only [cmixExpect_eq_sum] using (bulkS_spec hp hp_sum hWc hW0 hW1 hφ hβ hw).2
  rw [← effectiveBulkLaw_eq_of_isEffectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ hν_eff]
  set R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
  refine ⟨⟨R₁ + 2, fun x hx => ?_⟩, ⟨-R₁ - 2, fun x hx => ?_⟩⟩
  · by_contra hgt; push Not at hgt; exact hhi x hgt hx
  · by_contra hlt; push Not at hlt; exact hlo x hlt hx

/-- Effective right-outlier set `O_M(β, G)` using the unique effective bulk law `ν_M(β, G)`. -/
noncomputable def effectiveRightOutliers {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) : Set ℝ :=
  effectiveRightOutliersOf M p c α φ β G (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)

/-! ### 7.4 Real-Axis Spectral Edge, Branch Identification, IVT Upper Bound, and Determinant
Factorization -/

/-- Real-axis bulk branch parametrization `z₀(t) = (β φ t)⁻¹ + β⁻¹ E[W / (1 - t W)]`. -/
noncomputable def zZero {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β t : ℝ) : ℝ :=
  (β * φ * t)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g))

/-- Bulk-edge stability diagnostic `B(t) = φ E[(t W / (1 - t W))²]`. -/
noncomputable def bFunc {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ t : ℝ) : ℝ :=
  φ * mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) ^ 2)

/-- Effective outlier kernel matrix `Δ^M(t) ∈ ℝ^{(C+k)×(C+k)}` appearing in
`det(z I_q - F^M(z, G)) = (β φ t)^{-q} det(I_q - φ t Δ^M(t))`. -/
noncomputable def deltaMatrix {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β t : ℝ) :
    Matrix (Fin (C + k)) (Fin (C + k)) ℝ :=
  fun i j =>
    mixExpect p (fun b g =>
      let fb := fWeight M c α G β b g
      (fb / (1 - t * fb)) *
        (g i * g j - (if i = j then (1 : ℝ) else 0) +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)))

lemma polyGrowth_real_weight_ratio {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {t c : ℝ} (hc : c < 1) (htW : ∀ b g, t * W b g ≤ c) (b : Fin k) :
    PolyGrowth (C + k) (fun g => W b g / (1 - t * W b g)) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  have hcont : Continuous (fun g => W b g / (1 - t * W b g)) :=
    (hW_cont b).div (continuous_const.sub (continuous_const.mul (hW_cont b))) fun g =>
      ne_of_gt (by linarith [htW b g])
  refine polyGrowth_of_bounded (M := (1 - c)⁻¹) hcont (by positivity) fun g => ?_
  have hden : 1 - c ≤ 1 - t * W b g := by linarith [htW b g]
  rw [abs_of_nonneg (div_nonneg (hW0 b g) (by linarith))]
  calc W b g / (1 - t * W b g) ≤ 1 / (1 - c) := div_le_div₀ zero_le_one (hW1 b g) h1c hden
    _ = (1 - c)⁻¹ := one_div _

lemma polyGrowth_real_bTerm {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {t c : ℝ} (_ht : 0 ≤ t) (hc : c < 1) (htW : ∀ b g, t * W b g ≤ c) (b : Fin k) :
    PolyGrowth (C + k) (fun g => t * W b g / (1 - t * W b g)) := by
  have h1 := polyGrowth_const_mul t (polyGrowth_real_weight_ratio hW_cont hW0 hW1 hc htW b)
  convert h1 using 1; ext g; ring

/-- Exact difference identity for `zZero(t₁) - zZero(t₂)`. -/
lemma zZero_diff_formula {C k : ℕ} {p : Fin k → ℝ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β t₁ t₂ c : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hc : c < 1) (h1 : ∀ b g, t₁ * W b g ≤ c) (h2 : ∀ b g, t₂ * W b g ≤ c) :
    zZero p W φ β t₁ - zZero p W φ β t₂ =
      ((t₂ - t₁) / (β * φ * t₁ * t₂)) *
        (1 - φ *
          mixExpect p (fun b g =>
          (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g)))) := by
  have hpg1 := polyGrowth_real_weight_ratio hW_cont hW0 hW1 hc h1
  have hpg2 := polyGrowth_real_weight_ratio hW_cont hW0 hW1 hc h2
  have hpg_prod : ∀ b, PolyGrowth (C + k) (fun g =>
      (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) := fun b =>
    polyGrowth_mul (polyGrowth_real_bTerm hW_cont hW0 hW1 ht₁.le hc h1 b)
      (polyGrowth_real_bTerm hW_cont hW0 hW1 ht₂.le hc h2 b)
  have hsub : mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) -
      mixExpect p (fun b g => W b g / (1 - t₂ * W b g)) =
      (t₁ - t₂) / (t₁ * t₂) *
        mixExpect p (fun b g =>
        (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) := by
    rw [← mixExpect_sub hpg1 hpg2, ← mixExpect_const_mul _ hpg_prod]
    refine mixExpect_congr fun b g => ?_
    have hd1 : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [h1 b g])
    have hd2 : 1 - t₂ * W b g ≠ 0 := ne_of_gt (by linarith [h2 b g])
    rw [div_sub_div _ _ hd1 hd2, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hd1 hd2)
        (mul_ne_zero (mul_ne_zero ht₁.ne' ht₂.ne') (mul_ne_zero hd1 hd2))]
    ring
  unfold zZero
  have hrew : (β * φ * t₁)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) -
      ((β * φ * t₂)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₂ * W b g))) =
      ((β * φ * t₁)⁻¹ - (β * φ * t₂)⁻¹) +
      β⁻¹ * (mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) -
        mixExpect p (fun b g => W b g / (1 - t₂ * W b g))) := by ring
  rw [hrew, hsub]
  field_simp [hβ.ne', hφ.ne', ht₁.ne', ht₂.ne']; ring

/-- Monotonicity of `bFunc` on `[0, t₂]` whenever `t₂ * W ≤ c < 1`. -/
lemma bFunc_mono {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ t₁ t₂ c : ℝ} (hφ : 0 < φ) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (hc : c < 1)
    (h2 : ∀ b g, t₂ * W b g ≤ c) :
    bFunc p W φ t₁ ≤ bFunc p W φ t₂ := by
  have h1 : ∀ b g, t₁ * W b g ≤ c :=
    fun b g => (mul_le_mul_of_nonneg_right h12 (hW0 b g)).trans (h2 b g)
  have hpg1 := polyGrowth_real_bTerm hW_cont hW0 hW1 ht₁ hc h1
  have hpg2 := polyGrowth_real_bTerm hW_cont hW0 hW1 (ht₁.trans h12) hc h2
  unfold bFunc
  refine mul_le_mul_of_nonneg_left (mixExpect_mono hp
    (fun b => by simpa [sq] using polyGrowth_mul (hpg1 b) (hpg1 b))
    (fun b => by simpa [sq] using polyGrowth_mul (hpg2 b) (hpg2 b)) fun b g => ?_) hφ.le
  have hd1 : 0 < 1 - t₁ * W b g := by linarith [h1 b g]
  have hd2 : 0 < 1 - t₂ * W b g := by linarith [h2 b g]
  have hle : t₁ * W b g / (1 - t₁ * W b g) ≤ t₂ * W b g / (1 - t₂ * W b g) := by
    rw [div_le_div_iff₀ hd1 hd2]; nlinarith [hW0 b g]
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg ht₁ (hW0 b g)) hd1.le) hle 2

/-- For every `x > zZero(t₁)` and `η > 0`, `Re(bulkTau(x + iη)) > (β φ t₁)⁻¹` (via 1D IVT). -/
lemma bulkTau_re_gt_of_gt_zZero {C k : ℕ} {p : Fin k →
  ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β t₁ c x η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (ht₁ : 0 < t₁) (hc : c < 1)
    (htW : ∀ b g, t₁ * W b g ≤ c) (hx : zZero p W φ β t₁ < x) (hη : 0 < η) :
    (β * φ * t₁)⁻¹ < (bulkTau p W φ β ⟨x, η⟩).re := by
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set τ₁ : ℝ := (a * t₁)⁻¹
  have hτ₁_pos : 0 < τ₁ := by positivity
  have haτ₁ : a * τ₁ = t₁⁻¹ := by dsimp only [τ₁]; field_simp [ha.ne', ht₁.ne']
  -- Step 1: For every u > zZero(t₁), (bulkTau ⟨u, η⟩).re ≠ τ₁
  have hne_τ₁ : ∀ u : ℝ, zZero p W φ β t₁ < u → (bulkTau p W φ β ⟨u, η⟩).re ≠ τ₁ := by
    intro u hu heq
    set τ := bulkTau p W φ β ⟨u, η⟩
    have hspec := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨u, η⟩) hη
    have hre := congrArg Cx.re hspec.2
    simp only [bulkPhi, Cx.add_re, Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul,
      sub_zero] at hre
    change τ.re = u - β⁻¹ * mixExpect p W + β⁻¹ * mixExpect p (fun b g =>
      (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re) at hre
    rw [heq] at hre
    have hpg_ker := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hspec.1
    have hpg_real : ∀ b, PolyGrowth (C + k) (fun g => -(t₁ * W b g ^ 2 / (1 - t₁ * W b g))) :=
      fun b => by
      have h1 :=
        polyGrowth_neg (polyGrowth_mul (polyGrowth_real_bTerm hW_cont hW0 hW1 ht₁.le hc htW b)
        (polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g =>
          by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g))
      convert h1 using 1; ext g; ring
    have hmono := mixExpect_mono hp hpg_real (fun b => (hpg_ker b).1) fun b g => by
      have hdiv_re : (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re =
          W b g ^ 2 * (W b g - a * τ₁) / ((W b g - a * τ₁) ^ 2 + (a * τ.im) ^ 2) := by
        rw [Cx.div_re]; unfold Cx.normSq; simp [heq]
      rw [hdiv_re]
      have hneg : W b g - a * τ₁ < 0 := by
        rw [haτ₁]
        have h1 : t₁ * W b g < 1 := lt_of_le_of_lt (htW b g) hc
        have h2 : W b g < t₁⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht₁, mul_comm]
        linarith
      have hreal_eq : -(t₁ * W b g ^ 2 / (1 - t₁ * W b g)) =
        W b g ^ 2 * (W b g - a * τ₁) / (W b g - a * τ₁) ^ 2 := by
        rw [haτ₁]
        have hd1 : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
        have hd2 : W b g - t₁⁻¹ ≠ 0 := ne_of_lt (by rw [← haτ₁]; linarith)
        have hlin : t₁ * (W b g - t₁⁻¹) = -(1 - t₁ * W b g) := by
          rw [mul_sub, mul_inv_cancel₀ ht₁.ne']; ring
        rw [← neg_div, div_eq_div_iff hd1 (pow_ne_zero 2 hd2)]
        linear_combination -W b g ^ 2 * (W b g - t₁⁻¹) * hlin
      rw [hreal_eq]
      have hden1 : 0 < (W b g - a * τ₁) ^ 2 := sq_pos_of_neg hneg
      have hden2 : 0 < (W b g - a * τ₁) ^ 2 + (a * τ.im) ^ 2 := by positivity
      have hnum_le : W b g ^ 2 * (W b g - a * τ₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [sq_nonneg (a * τ.im)]
    have hcomb : mixExpect p W - mixExpect p (fun b g => -(t₁ * W b g ^ 2 / (1 - t₁ * W b g))) =
        mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) := by
      rw [← mixExpect_sub (fun b => polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g =>
        by
        rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g) hpg_real]
      refine mixExpect_congr fun b g => ?_
      have hd : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
      rw [sub_neg_eq_add, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
    have hdist : β⁻¹ * mixExpect p W -
      β⁻¹ * mixExpect p (fun b g => -(t₁ * W b g ^ 2 / (1 - t₁ * W b g))) =
        β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) := by
      rw [← mul_sub, hcomb]
    have hge : u - β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) ≤ τ₁ := by
      have h1 := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hβ.le)
      linarith
    have hz0 : zZero p W φ β t₁ = τ₁ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) :=
      rfl
    linarith
  -- Step 2: At large X_big > x, (bulkTau ⟨X_big, η⟩).re > τ₁
  set X_big : ℝ := max (x + 1) (τ₁ + β⁻¹ + (β * a * η)⁻¹ + 1)
  have hX_gt_x : x < X_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hX_re : τ₁ < (bulkTau p W φ β ⟨X_big, η⟩).re := by
    set τ := bulkTau p W φ β ⟨X_big, η⟩
    have hspec := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨X_big, η⟩) hη
    have hτ_im : η ≤ τ.im := bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨X_big, η⟩) hη
    have hre := congrArg Cx.re hspec.2
    simp only [bulkPhi, Cx.add_re, Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul,
      sub_zero] at hre
    change τ.re = X_big - β⁻¹ * mixExpect p W + β⁻¹ * mixExpect p (fun b g =>
      (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re) at hre
    have hW_le1 : mixExpect p W ≤ 1 := by
      have h :=
        mixExpect_mono hp (fun b => polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g =>
        by
        rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g) (fun _ => polyGrowth_const (1 : ℝ)) hW1
      rwa [mixExpect_const (C := C) hp_sum 1] at h
    have hker_ge : -(a * η)⁻¹ ≤ mixExpect p (fun b g =>
        (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re) := by
      have hpg := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hspec.1
      have hmono :=
        mixExpect_mono hp (fun _ => polyGrowth_const (-(a * η)⁻¹)) (fun b => (hpg b).1) fun b g =>
        by
        have habs : |(Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re| ≤
          (a * η)⁻¹ := by
          refine (Cx.abs_re_le _).trans ?_
          rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), ← one_div]
          have h1 : W b g ^ 2 ≤ 1 := by nlinarith [hW0 b g, hW1 b g]
          have h2 : a * η ≤ (Cx.ofReal (W b g) - Cx.ofReal a * τ).abs :=
            (mul_le_mul_of_nonneg_left hτ_im ha.le).trans (cx_sub_ofReal_mul_abs_ge ha hspec.1)
          exact div_le_div₀ zero_le_one h1 (by positivity) h2
        linarith [(abs_le.mp habs).1]
      rwa [mixExpect_const (C := C) hp_sum] at hmono
    have hX_big_ge : τ₁ + β⁻¹ + (β * a * η)⁻¹ + 1 ≤ X_big := le_max_right _ _
    have hmul_b : β⁻¹ * (-(a * η)⁻¹) = -(β * a * η)⁻¹ := by field_simp [hβ.ne', ha.ne', hη.ne']
    nlinarith [inv_pos.mpr hβ]
  -- Step 3: Continuity of u ↦ (bulkTau ⟨u, η⟩).re on [x, X_big] via bulkTau_lipschitz + IVT
  have hcont : ContinuousOn (fun u : ℝ => (bulkTau p W φ β ⟨u, η⟩).re) (Set.Icc x X_big) := by
    set L := (1 - (β ^ 2 * φ * η ^ 2 + 1)⁻¹)⁻¹
    have hq_lt1 : (β ^ 2 * φ * η ^ 2 + 1)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hη, mul_pos (sq_pos_of_pos hβ) hφ]
    have hL : 0 < L := inv_pos.mpr (sub_pos.mpr hq_lt1)
    intro u₀ _
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun u _ hu => ?_⟩
    rw [Real.dist_eq] at hu ⊢
    have hlip :=
      bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hη (z₁ := ⟨u, η⟩) (z₂ :=
      ⟨u₀, η⟩) le_rfl le_rfl
    have hdu : (Cx.mk u η - Cx.mk u₀ η).abs = |u - u₀| := by
      have : Cx.mk u η - Cx.mk u₀ η = Cx.ofReal (u - u₀) := by ext <;> simp
      rw [this, Cx.abs_ofReal]
    rw [hdu] at hlip
    have hre_le : |(bulkTau p W φ β ⟨u, η⟩).re - (bulkTau p W φ β ⟨u₀, η⟩).re| ≤ L * |u - u₀| := by
      rw [← Cx.sub_re]; exact (Cx.abs_re_le _).trans hlip
    have hlt : |u - u₀| * (L + 1) < ε := (lt_div_iff₀ (by positivity)).mp hu
    nlinarith [abs_nonneg (u - u₀)]
  by_contra hle
  push Not at hle
  have hmem : τ₁ ∈ Set.Icc ((bulkTau p W φ β ⟨x, η⟩).re) ((bulkTau p W φ β ⟨X_big, η⟩).re) :=
    ⟨hle, hX_re.le⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hX_gt_x.le hcont hmem
  exact hne_τ₁ u (hx.trans_le hu_mem.1) hu_eq

/-- Spectral-edge upper bound: if `bFunc(t₁) < 1` with `t₁ * W ≤ c < 1`, then `sSup ν.support ≤
zZero(t₁)`. -/
lemma effectiveBulkLaw_sSup_le_zZero {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t₁ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht₁ : 0 < t₁) (hc₀ : c₀ < 1) (htW : ∀ b g, t₁ * fWeight M c α G β b g ≤ c₀)
    (hB : bFunc p (fWeight M c α G β) φ t₁ < 1) :
    sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support ≤
      zZero p (fWeight M c α G β) φ β t₁ := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set τ₁ : ℝ := (a * t₁)⁻¹
  have hτ₁ : 0 < τ₁ := by positivity
  have haτ₁ : a * τ₁ = t₁⁻¹ := by dsimp only [τ₁]; field_simp [ha.ne', ht₁.ne']
  set C_bd : ℝ := (1 - bFunc p W φ t₁)⁻¹ * (τ₁ ^ 2)⁻¹
  have hC_bd : 0 ≤ C_bd := by positivity [sub_pos.mpr hB]
  -- For every x > zZero(t₁) and η ∈ (0, 1), Im S(x + iη) ≤ C_bd * η
  have him_le : ∀ x : ℝ, zZero p W φ β t₁ < x → ∀ η : ℝ, 0 < η →
      (ν.stieltjes ⟨x, η⟩).im ≤ C_bd * η := by
    intro x hx η hη
    rw [effectiveBulkLaw_stieltjes_eq M p c α φ β G hp hp_sum hφ hβ hη]
    set τ := bulkTau p W φ β ⟨x, η⟩
    have hspec := bulkTau_spec hp hp_sum hWc hW0 hW1 hφ hβ (z := ⟨x, η⟩) hη
    have hre_gt : τ₁ < τ.re :=
      bulkTau_re_gt_of_gt_zZero hp hp_sum hWc hW0 hW1 hφ hβ ht₁ hc₀ htW hx hη
    have hpg_ker := polyGrowth_bulkKernel hWc hW0 hW1 ha hspec.1
    have hpg_b := polyGrowth_real_bTerm hWc hW0 hW1 ht₁.le hc₀ htW
    have hE2_le : φ *
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) ≤
        bFunc p W φ t₁ := by
      refine mul_le_mul_of_nonneg_left (mixExpect_mono hp
        (fun b => by
          have hcont :
            Continuous (fun g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
            have hd : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
              have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
                  fun g => (W b g - a * τ.re) ^ 2 + (a * τ.im) ^ 2 := by
                    ext g; unfold Cx.normSq; simp
              rw [heq]; exact (((hWc b).sub continuous_const).pow 2).add continuous_const
            exact ((hWc b).pow 2).div hd fun g =>
              (Cx.normSq_pos (cx_sub_ofReal_mul_ne_zero ha hspec.1)).ne'
          exact polyGrowth_of_bounded (M := (a * τ.im)⁻¹ ^ 2) hcont (by positivity) fun g => by
            rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Cx.normSq_nonneg _)), inv_pow, ← one_div]
            exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by
              positivity [hspec.1])
              cx_sub_ofReal_mul_normSq_ge)
        (fun b => by simpa [sq] using polyGrowth_mul (hpg_b b) (hpg_b b)) fun b g => ?_) hφ.le
      have hden_gt : 0 < a * τ₁ - W b g := by
        rw [haτ₁]
        have h1 : t₁ * W b g < 1 := lt_of_le_of_lt (htW b g) hc₀
        have h2 : W b g < t₁⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht₁, mul_comm]
        linarith
      have hns_ge : (a * τ₁ - W b g) ^ 2 ≤ (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
        unfold Cx.normSq;
          simp only [Cx.sub_re, Cx.sub_im, Cx.mul_re, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im,
          zero_mul, sub_zero]
        have h1 : a * τ₁ - W b g ≤ a * τ.re - W b g := by nlinarith
        nlinarith [sq_nonneg (a * τ.im)]
      have heq_r : (t₁ * W b g / (1 - t₁ * W b g)) ^ 2 = W b g ^ 2 / (a * τ₁ - W b g) ^ 2 := by
        rw [haτ₁]
        have hd1 : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
        have hd2 : t₁⁻¹ - W b g ≠ 0 := ne_of_gt (by rwa [← haτ₁])
        have hlin : t₁ * (t₁⁻¹ - W b g) = 1 - t₁ * W b g := by rw [mul_sub, mul_inv_cancel₀ ht₁.ne']
        rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)]
        have : (t₁ * W b g) ^ 2 * (t₁⁻¹ - W b g) ^ 2 = W b g ^ 2 * (t₁ * (t₁⁻¹ - W b g)) ^ 2 := by
          ring
        rw [this, hlin]
      rw [heq_r]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hden_gt) hns_ge
    have him_eq := bulkPhi_im_eq p hWc hW0 hW1 hφ hβ ⟨x, η⟩ τ hspec.1
    rw [← hspec.2] at him_eq
    have hτ_im_le : τ.im ≤ (1 - bFunc p W φ t₁)⁻¹ * η := by
      have h1 : (1 - bFunc p W φ t₁) * τ.im ≤ η := by
        have hmul := mul_le_mul_of_nonneg_left hE2_le hspec.1.le
        linarith
      rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hB), mul_comm]; exact h1
    have hτ_ns : τ₁ ^ 2 ≤ τ.normSq := by unfold Cx.normSq; nlinarith [sq_nonneg τ.im]
    have hS_im : (bulkS p W φ β ⟨x, η⟩).im = τ.im / τ.normSq := by
      change (-(τ⁻¹)).im = _; simp only [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]
    rw [hS_im]
    calc τ.im / τ.normSq ≤ ((1 - bFunc p W φ t₁)⁻¹ * η) / τ₁ ^ 2 :=
          div_le_div₀ (by positivity [sub_pos.mpr hB]) hτ_im_le (sq_pos_of_pos hτ₁) hτ_ns
      _ = C_bd * η := by dsimp only [C_bd]; ring
  -- Every z > zZero(t₁) is outside ν.support
  have hnot : ∀ z : ℝ, zZero p W φ β t₁ < z → z ∉ ν.support := fun z hz =>
    ν.support_disjoint_of_im_stieltjes_le (a := (zZero p W φ β t₁ + z) / 2) (b := z + 1)
      (by linarith) hC_bd (fun x hx η hη => him_le x (by
            linarith [hx.1]) η hη.1) z ⟨by linarith, by linarith⟩
  refine csSup_le ν.support_nonempty fun z hz => ?_
  by_contra hgt; push Not at hgt; exact hnot z hgt hz


end EffectiveBulkTheory
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
