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

public import Papers.small_snr_monotonicity.Part07

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 8)

Part 8 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section EffectiveBulkTheory

lemma ProbLaw.stieltjes_integrable (F : ProbLaw) {z : Cx} (hz : 0 < z.im) :
    let M : ℝ := max (4 : ℝ) ((2 * |z.re| + 1) ^ 2 / z.im ^ 2)
    (ImpIntegrable (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re) ∧
      ∀ R : ℝ, 1 ≤ R →
        |(F.stieltjes z).re - rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re)| ≤
        2 * M / R) ∧
    (ImpIntegrable (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im) ∧
      ∀ R : ℝ, 1 ≤ R →
        |(F.stieltjes z).im - rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im)| ≤
        2 * M / R) := by
  intro M
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hden_pos : ∀ t : ℝ, 0 < ((t - z.re) ^ 2 + z.im ^ 2) ^ 2 := fun t => by positivity
  have hcre : Continuous (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.re) := by
    have heq : (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.re) =
        fun t => ((t - z.re) ^ 2 - z.im ^ 2) / ((t - z.re) ^ 2 + z.im ^ 2) ^ 2 := by
      ext t; exact (inv_sq_sub_re_im t z.re z.im).1
    rw [heq]
    exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
      fun t => (hden_pos t).ne'
  have hcim : Continuous (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.im) := by
    have heq : (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.im) =
        fun t => (2 * z.im * (t - z.re)) / ((t - z.re) ^ 2 + z.im ^ 2) ^ 2 := by
      ext t; exact (inv_sq_sub_re_im t z.re z.im).2
    rw [heq]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
      fun t => (hden_pos t).ne'
  have hre_res :=
    impIntegrable_of_tail_inv_sq (f := fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re) hM
    (fun a b hab => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hcre.continuousOn)
    (fun a c b hac hcb =>
      rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _) hcre.continuousOn)
    (fun t ht => by
      rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
      calc F.cdf t * |((Cx.ofReal t - z) ^ 2)⁻¹.re|
          ≤ 1 * (((Cx.ofReal t - z) ^ 2)⁻¹).abs :=
            mul_le_mul (F.cdf_le_one t) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one
        _ = (((Cx.ofReal t - Cx.mk z.re z.im) ^ 2)⁻¹).abs := by rw [one_mul]
        _ ≤ M / t ^ 2 := inv_sq_sub_abs_le hz ht)
  have him_res :=
    impIntegrable_of_tail_inv_sq (f := fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im) hM
    (fun a b hab => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hcim.continuousOn)
    (fun a c b hac hcb =>
      rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _) hcim.continuousOn)
    (fun t ht => by
      rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
      calc F.cdf t * |((Cx.ofReal t - z) ^ 2)⁻¹.im|
          ≤ 1 * (((Cx.ofReal t - z) ^ 2)⁻¹).abs :=
            mul_le_mul (F.cdf_le_one t) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one
        _ = (((Cx.ofReal t - Cx.mk z.re z.im) ^ 2)⁻¹).abs := by rw [one_mul]
        _ ≤ M / t ^ 2 := inv_sq_sub_abs_le hz ht)
  exact ⟨hre_res, him_res⟩

/-- Fubini swap on bounded rectangles for `F(t) * g(t, x)` (`F` monotone in `[0, 1]`, `g`
continuous). -/
lemma hasRInt_rInt_mono_mul_cont {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hFmono : Monotone F) (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hg : ContinuousOn g (Set.Icc c d ×ˢ Set.Icc a b)) :
    HasRInt (fun x => rInt c d (fun t => F t * g (t, x))) a b
      (rInt c d (fun t => F t * rInt a b (fun x => g (t, x)))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hz : (fun t => F t * rInt a a (fun x => g (t, x))) = fun _ => 0 := by
      ext t; simp [rInt_self]
    rw [hz, rInt_eq_of_hasRInt (hasRInt_const 0 c d), zero_mul]
    exact hasRInt_self _ a
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have huc : UniformContinuousOn g (Set.Icc c d ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  -- Uniform convergence of x-Riemann sum of g(t, x) to rInt a b (g t) over t ∈ [c, d]
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc c d,
      |riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (b - a))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N, fun n hn t ht => ?_⟩
    have hp_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hpn_δ : (b - a) / ((n + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hp_pos]
      have h1 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + 1)
      have h2 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      nlinarith
    have hIt : HasRInt (fun x => g (t, x)) a b (rInt a b (fun x => g (t, x))) :=
      hasRInt_rInt (rIntegrable_of_continuousOn hab
        (hg.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩))
    have hstep : ∀ q : ℕ, 0 < q →
        |riemannSum (fun x => g (t, x)) a b n -
          riemannSum (fun x => g (t, x)) a b ((n + 1) * q - 1)| ≤ ε := by
      intro q hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hsub := riemannSum_mul_subdiv (fun x => g (t, x)) a b (Nat.succ_pos n) hq
      have hmn : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hmn] at hsub
      rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
      have hpt : ∀ (i : Fin (n + 1)) (j : Fin q),
          |g (t, a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n + 1 : ℕ) : ℝ)) -
           g (t, a +
             ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) *
             (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)))| ≤
            ε / (2 * (b - a)) := by
        intro i j
        set x₁ := a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n + 1 : ℕ) : ℝ)
        set x₂ :=
          a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ))
        have hx₁ : x₁ ∈ Set.Icc a b := by
          have := midpoint_mem_Icc hab n i
          simpa [x₁, Nat.cast_add, Nat.cast_one] using this
        have hx₂ : x₂ ∈ Set.Icc a b := by
          have hlt_pq : i.val * q + j.val < (n + 1) * q := by
            have hi : i.val + 1 ≤ n + 1 := i.isLt
            have hj : j.val < q := j.isLt
            nlinarith
          have h1 := midpoint_mem_Icc hab ((n + 1) * q - 1) ⟨i.val * q + j.val, by omega⟩
          have hpqc : (((n + 1) * q - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * (q : ℝ) := by
            rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos n) hq), Nat.cast_one, Nat.cast_mul]; ring
          simpa [x₂, hpqc] using h1
        have hdist : dist (t, x₁) (t, x₂) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          have hdiff : x₁ - x₂ =
            (((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)) * ((b - a) / ((n + 1 : ℕ) : ℝ)) := by
            dsimp only [x₁, x₂]; push_cast
            field_simp [hp_pos.ne', hq_pos.ne']; ring
          rw [hdiff, abs_mul, abs_of_pos (div_pos hba_pos hp_pos)]
          have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
          have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
          have hcoef : |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]
            constructor <;> linarith
          calc |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| * ((b - a) / ((n + 1 : ℕ) : ℝ))
              ≤ 1 * ((b - a) / ((n + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcoef (by
                positivity)
            _ = (b - a) / ((n + 1 : ℕ) : ℝ) := one_mul _
            _ < δ := hpn_δ
        exact (hδ_prop (t, x₁) ⟨ht, hx₁⟩ (t, x₂) ⟨ht, hx₂⟩ hdist).le
      calc (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * |∑ i : Fin (n + 1), ∑ j : Fin q, _|
          ≤ (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * ∑ _i : Fin (n + 1), ∑ _j : Fin q,
            (ε / (2 * (b - a))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ => hpt i j))) (by positivity)
        _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hp_pos.ne', hq_pos.ne', hba_pos.ne']
        _ ≤ ε := by linarith
    have hlim_q : Tendsto (fun q : ℕ =>
        |riemannSum (fun x => g (t, x)) a b n -
          riemannSum (fun x => g (t, x)) a b ((n + 1) * (q + 1) - 1)|)
        atTop (𝓝 |riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))|) := by
      have htq : Tendsto (fun q : ℕ => riemannSum (fun x => g (t, x)) a b ((n + 1) * (q + 1) - 1))
          atTop (𝓝 (rInt a b (fun x => g (t, x)))) :=
        hIt.comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => by
          have : (n + 1) * (q + 1) ≥ q + 1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n); omega⟩)
      exact continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub htq)
    exact le_of_tendsto hlim_q (Eventually.of_forall fun q => hstep (q + 1) (Nat.succ_pos q))
  -- Identify riemannSum of outer integral with rInt c d of (F t * riemannSum (g t) a b n)
  have hsum_eq : ∀ n : ℕ,
      riemannSum (fun x => rInt c d (fun t => F t * g (t, x))) a b n =
        rInt c d (fun t => F t * riemannSum (fun x => g (t, x)) a b n) := by
    intro n
    unfold riemannSum
    have hint_k : ∀ k : Fin (n + 1),
        HasRInt (fun t => F t * g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))) c d
          (rInt c d (fun t =>
            F t * g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)))) :=
      fun k => hasRInt_rInt (rIntegrable_mono_mul_continuousOn hcd (hFmono.monotoneOn _)
        (hg.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
          ⟨ht, midpoint_mem_Icc hab n k⟩))
    have hsum_int :=
      hasRInt_const_mul ((b - a) / ((n : ℝ) + 1)) (hasRInt_finset_sum Finset.univ fun k _ =>
      hint_k k)
    have hcongr : HasRInt (fun t => F t * (((b - a) / ((n : ℝ) + 1)) *
        ∑ k : Fin (n + 1), g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)))) c d
        (((b - a) / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
          rInt c d (fun t => F t * g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)))) :=
      hasRInt_congr hcd (fun t _ => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring) hsum_int
    exact (rInt_eq_of_hasRInt hcongr).symm
  -- Pass n → ∞ using uniform bound on [c, d]
  have htarget_int : RIntegrable (fun t => F t * rInt a b (fun x => g (t, x))) c d :=
    rIntegrable_mono_mul_continuousOn hcd (hFmono.monotoneOn _)
      (continuousOn_rInt_param hcd hab hg)
  rw [HasRInt, Metric.tendsto_atTop]
  intro ε hε
  have hdc1 : 0 < d - c + 1 := by linarith
  obtain ⟨N, hN⟩ := hunif (ε / (2 * (d - c + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, hsum_eq n]
  have hcur_int : RIntegrable (fun t => F t * riemannSum (fun x => g (t, x)) a b n) c d := by
    refine rIntegrable_mono_mul_continuousOn hcd (hFmono.monotoneOn _) ?_
    unfold riemannSum
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
      hg.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
        ⟨ht, midpoint_mem_Icc hab n k⟩)
  have hsub := hasRInt_sub (hasRInt_rInt hcur_int) (hasRInt_rInt htarget_int)
  have hbd := abs_hasRInt_le_const hcd hsub (M := ε / (2 * (d - c + 1))) fun t ht => by
    have hfac : F t * riemannSum (fun x => g (t, x)) a b n - F t * rInt a b (fun x => g (t, x)) =
        F t * (riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (hF0 t)]
    calc F t * |riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))|
        ≤ 1 * (ε / (2 * (d - c + 1))) :=
          mul_le_mul (hF1 t) (hN n hn t ht) (abs_nonneg _) zero_le_one
      _ = ε / (2 * (d - c + 1)) := one_mul _
  have hlt : ε / (2 * (d - c + 1)) * (d - c) < ε := by
    have hdc1 : 0 < d - c + 1 := by linarith
    have hrew : ε / (2 * (d - c + 1)) * (d - c) = (ε / 2) * ((d - c) / (d - c + 1)) := by
      field_simp [hdc1.ne']
    rw [hrew]
    have hfrac : (d - c) / (d - c + 1) ≤ 1 := (div_le_one hdc1).mpr (by linarith)
    nlinarith
  exact hbd.trans_lt hlt

/-- If `f_R → f` uniformly on `[a, b]` as `R → ∞` and `HasRInt f_R a b (I R)` with `I R → I`, then
`HasRInt f a b I`. -/
lemma hasRInt_of_uniform_approx {f : ℝ → ℝ} {fR : ℝ → ℝ → ℝ} {IR : ℝ → ℝ} {a b I C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hR_int : ∀ R : ℝ, 1 ≤ R → HasRInt (fR R) a b (IR R))
    (hunif : ∀ R : ℝ, 1 ≤ R → ∀ x ∈ Set.Icc a b, |f x - fR R x| ≤ C / R)
    (hI_lim : Tendsto IR atTop (𝓝 I)) :
    HasRInt f a b I := by
  rw [HasRInt, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hI_lim (ε / 3) (by positivity)
  set R : ℝ := max 1 (max R₁ (3 * C * (b - a + 1) / ε + 1))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_geR1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := by linarith
  have hIR_err : |IR R - I| < ε / 3 := by simpa [Real.dist_eq] using hR₁ R hR_geR1
  have hC_err : (C / R) * (b - a) < ε / 3 := by
    have hbig : 3 * C * (b - a + 1) / ε < R := lt_of_lt_of_le (by linarith)
      ((le_max_right _ _).trans (le_max_right _ _))
    have hmul : 3 * C * (b - a + 1) < R * ε := (div_lt_iff₀ hε).mp hbig
    have hba1 : C * (b - a) ≤ C * (b - a + 1) := by nlinarith
    have hrew : (C / R) * (b - a) = (C * (b - a)) / R := by ring
    rw [hrew, div_lt_iff₀ hR_pos]; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hR_int R hR_ge1) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : |riemannSum f a b n - riemannSum (fR R) a b n| ≤ (C / R) * (b - a) := by
    have hsub : riemannSum f a b n - riemannSum (fR R) a b n =
        ((b - a) / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
          (f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)) -
           fR R (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))) := by
      unfold riemannSum; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    calc (b - a) / ((n : ℝ) + 1) * |∑ k : Fin (n + 1), _|
        ≤ (b - a) / ((n : ℝ) + 1) * ∑ _k : Fin (n + 1), (C / R) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => hunif R hR_ge1 _ (midpoint_mem_Icc hab n k))) (by
              positivity)
      _ = (C / R) * (b - a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hn_ne]
  have h2 : |riemannSum (fR R) a b n - IR R| < ε / 3 := by simpa [Real.dist_eq] using hN n hn
  have htri : |riemannSum f a b n - I| ≤
      |riemannSum f a b n - riemannSum (fR R) a b n| + |riemannSum (fR R) a b n - IR R| +
        |IR R - I| := by
    have hrew : riemannSum f a b n - I =
        (riemannSum f a b n - riemannSum (fR R) a b n) + (riemannSum (fR R) a b n - IR R) +
          (IR R - I) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Exact Poisson-convolution identity for `∫_a^b Im S_F(x + iη) dx` (for any `ProbLaw F`, `a ≤
b`, `η > 0`). -/
theorem ProbLaw.rInt_im_stieltjes_eq (F : ProbLaw) {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    HasRInt (fun x => (F.stieltjes ⟨x, η⟩).im) a b
      (impInt (fun u => (F.cdf (b + η * u) - F.cdf (a + η * u)) * (1 + u ^ 2)⁻¹)) := by
  let g : ℝ × ℝ → ℝ := fun p => (2 * η * (p.1 - p.2)) / ((p.1 - p.2) ^ 2 + η ^ 2) ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_fst.sub continuous_snd)).div
      ((((continuous_fst.sub continuous_snd).pow 2).add continuous_const).pow 2)
      fun p => ne_of_gt (by positivity)
  have hg_eq : ∀ t x : ℝ, ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im = g (t, x) :=
    fun t x => (inv_sq_sub_re_im t x η).2
  -- FTC in x: ∫_a^b g(t, x) dx = η / ((t - b)^2 + η^2) - η / ((t - a)^2 + η^2)
  have hftc_x : ∀ t : ℝ, rInt a b (fun x => g (t, x)) =
      η / ((t - b) ^ 2 + η ^ 2) - η / ((t - a) ^ 2 + η ^ 2) := by
    intro t
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun s => η / ((t - s) ^ 2 + η ^ 2)) (g (t, x)) x := fun x _ => by
      have hden_ne : (t - x) ^ 2 + η ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hsub : HasDerivAt (fun s : ℝ => t - s) (-1) x := by
        simpa using hasDerivAt_sub_real (hasDerivAt_const x t) (hasDerivAt_id x)
      have hsq : HasDerivAt (fun s : ℝ => (t - s) ^ 2) (2 * (t - x) * (-1)) x := by
        have h2 := (hasDerivAt_pow 2 (t - x)).comp x hsub
        simpa [Function.comp_def, pow_one] using h2
      have hden : HasDerivAt (fun s : ℝ => (t - s) ^ 2 + η ^ 2) (2 * (t - x) * (-1)) x := by
        simpa using hasDerivAt_add_real hsq (hasDerivAt_const x (η ^ 2))
      have hni := (hasDerivAt_neg_inv hden_ne).comp x hden
      have hmul := hasDerivAt_neg_real (hasDerivAt_const_mul_real η hni)
      convert hmul using 1
      · ext s; simp [Function.comp_apply, div_eq_mul_inv]
      · dsimp only [g]; field_simp [hden_ne]
    have hFc : ContinuousOn (fun s => η / ((t - s) ^ 2 + η ^ 2)) (Set.Icc a b) :=
      continuousOn_const.div
        (((continuousOn_const.sub continuousOn_id).pow 2).add continuousOn_const)
        fun s _ => ne_of_gt (by positivity)
    have hfc : ContinuousOn (fun x => g (t, x)) (Set.Icc a b) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact rInt_eq_of_hasRInt (hasRInt_of_hasDerivAt hab hfc hFc hderiv)
  -- Poisson kernel integrability & affine change of variables for c ∈ {a, b}
  have hpois : ∀ c : ℝ,
      HasImpInt (fun t => F.cdf t * (η / ((t - c) ^ 2 + η ^ 2)))
        (impInt (fun u => F.cdf (c + η * u) * (1 + u ^ 2)⁻¹)) := by
    intro c
    have hPc : Continuous (fun t : ℝ => η / ((t - c) ^ 2 + η ^ 2)) :=
      continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun t => ne_of_gt (by positivity)
    set M_c : ℝ := η * max (4 : ℝ) ((2 * |c| + 1) ^ 2 / η ^ 2)
    have hMc : 0 ≤ M_c := by positivity
    have htail_c : ∀ t : ℝ, 1 ≤ |t| → |F.cdf t * (η / ((t - c) ^ 2 + η ^ 2))| ≤ M_c / t ^ 2 := by
      intro t ht
      rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_of_pos (by positivity)]
      have h1 := inv_sq_sub_abs_le (x := c) hη ht
      have habs_eq : (((Cx.ofReal t - Cx.mk c η) ^ 2)⁻¹).abs = ((t - c) ^ 2 + η ^ 2)⁻¹ := by
        rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
      rw [habs_eq] at h1
      calc F.cdf t * (η / ((t - c) ^ 2 + η ^ 2))
          ≤ 1 * (η * ((t - c) ^ 2 + η ^ 2)⁻¹) := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
        _ = η * ((t - c) ^ 2 + η ^ 2)⁻¹ := one_mul _
        _ ≤ η * (max (4 : ℝ) ((2 * |c| + 1) ^ 2 / η ^ 2) / t ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hη.le
        _ = M_c / t ^ 2 := by dsimp only [M_c]; ring
    have hint_orig := (impIntegrable_of_tail_inv_sq hMc
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hPc.continuousOn)
      (fun u m v hum hmv =>
        rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hPc.continuousOn)
      htail_c).1
    have hshift := impInt_add_const_of_tail c hMc
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hPc.continuousOn)
      (fun u m v hum hmv =>
        rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hPc.continuousOn)
      htail_c
    have hscale := hasImpInt_const_mul η (hasImpInt_const_mul_arg hη.ne' hshift)
    have hval_eq : η * (|η|⁻¹ * impInt (fun t => F.cdf t * (η / ((t - c) ^ 2 + η ^ 2)))) =
        impInt (fun t => F.cdf t * (η / ((t - c) ^ 2 + η ^ 2))) := by
      rw [abs_of_pos hη]; field_simp [hη.ne']
    rw [hval_eq] at hscale
    have hfn_eq : ∀ u : ℝ, η * (F.cdf (η * u + c) * (η / ((η * u + c - c) ^ 2 + η ^ 2))) =
        F.cdf (c + η * u) * (1 + u ^ 2)⁻¹ := fun u => by
      have h1 : η * u + c = c + η * u := add_comm _ _
      have h2 : η * u + c - c = η * u := by ring
      rw [h2, h1]
      have hden1 : (η * u) ^ 2 + η ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hden2 : 1 + u ^ 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hden1, hden2, hη.ne']; ring
    have hchange := hasImpInt_congr hfn_eq hscale
    rw [impInt_eq_of_hasImpInt hchange]
    exact hasImpInt_impInt hint_orig
  have hdiff_imp : HasImpInt (fun t => F.cdf t * rInt a b (fun x => g (t, x)))
      (impInt (fun u => (F.cdf (b + η * u) - F.cdf (a + η * u)) * (1 + u ^ 2)⁻¹)) := by
    have hsub := hasImpInt_sub (hpois b) (hpois a)
    have hcongr : HasImpInt (fun t => F.cdf t * rInt a b (fun x => g (t, x)))
        (impInt (fun u => F.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
          impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) :=
      hasImpInt_congr (fun t => by rw [hftc_x t]; ring) hsub
    have hsub_u : ImpIntegrable (fun u => F.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ∧
        ImpIntegrable (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) := by
      have hmk : ∀ c : ℝ, ImpIntegrable (fun u => F.cdf (c + η * u) * (1 + u ^ 2)⁻¹) := fun c => by
        have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
          (continuous_const.add (continuous_pow 2)).inv₀ fun u => by dsimp; positivity
        have hFshift : Monotone (fun u => F.cdf (c + η * u)) := fun u v huv =>
          F.mono (by nlinarith)
        exact (impIntegrable_of_tail_inv_sq zero_le_one
          (fun u v huv =>
            rIntegrable_mono_mul_continuousOn huv (hFshift.monotoneOn _) hc_inv.continuousOn)
          (fun u m v hum hmv =>
            rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFshift.monotoneOn _)
            hc_inv.continuousOn)
          (fun u hu => by
            rw [abs_mul, abs_of_nonneg (F.cdf_nonneg _), abs_of_pos (by positivity)]
            have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
            calc F.cdf (c + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right (F.cdf_le_one _) (by positivity)
              _ = (1 + u ^ 2)⁻¹ := one_mul _
              _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))).1
      exact ⟨hmk b, hmk a⟩
    have hrhs_eq : impInt (fun u => F.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
        impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => (F.cdf (b + η * u) - F.cdf (a + η * u)) * (1 + u ^ 2)⁻¹) := by
      rw [← impInt_sub hsub_u.1 hsub_u.2]
      congr 1; ext u; ring
    rwa [hrhs_eq] at hcongr
  -- Apply uniform approximation to pass R → ∞
  set X : ℝ := max |a| |b|
  set M_unif : ℝ := max (4 : ℝ) ((2 * X + 1) ^ 2 / η ^ 2)
  refine hasRInt_of_uniform_approx (fR := fun R x => rInt (-R) R (fun t => F.cdf t * g (t, x)))
    (IR := fun R => rInt (-R) R (fun t => F.cdf t * rInt a b (fun x => g (t, x))))
    (C := 2 * M_unif) hab (by positivity) ?_ ?_ hdiff_imp.2
  · intro R hR
    exact hasRInt_rInt_mono_mul_cont hab (by
      linarith) F.mono F.cdf_nonneg F.cdf_le_one hg_cont.continuousOn
  · intro R hR x hx
    have hx_le : |x| ≤ X := by
      dsimp only [X]; rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
             by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
    have hM_le : max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) ≤ M_unif := by
      dsimp only [M_unif]
      refine max_le (le_max_left _ _) ((div_le_div_of_nonneg_right ?_ (by
        positivity)).trans (le_max_right _ _))
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hbd_x := (F.stieltjes_integrable (z := ⟨x, η⟩) hη).2.2 R hR
    have hfn_eq : (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) = fun t =>
      F.cdf t * g (t, x) := by
      ext t; rw [hg_eq t x]
    rw [hfn_eq] at hbd_x
    exact hbd_x.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- Uniqueness of a Borel probability law from its complex Stieltjes transform on `ℂ⁺`. -/
theorem ProbLaw.eq_of_stieltjes_eq {F₁ F₂ : ProbLaw}
    (h : ∀ z : Cx, 0 < z.im → F₁.stieltjes z = F₂.stieltjes z) : F₁ = F₂ := by
  have hint_shift : ∀ (F : ProbLaw) (c η : ℝ), 0 < η →
      ImpIntegrable (fun u => F.cdf (c + η * u) * (1 + u ^ 2)⁻¹) := fun F c η hη => by
    have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun u => by dsimp; positivity
    have hFm : Monotone (fun u => F.cdf (c + η * u)) := fun u v huv => F.mono (by nlinarith)
    exact (impIntegrable_of_tail_inv_sq zero_le_one
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u m v hum hmv =>
        rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u hu => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg _), abs_of_pos (by positivity)]
        have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
        calc F.cdf (c + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (F.cdf_le_one _) (by positivity)
          _ = (1 + u ^ 2)⁻¹ := one_mul _
          _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))).1
  have hbot_zero : ∀ (F : ProbLaw) (η : ℝ), 0 < η →
      Tendsto (fun a : ℝ => impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) atBot (𝓝 0) := by
    intro F η hη
    rw [Metric.tendsto_nhds]
    intro ε hε
    set R : ℝ := max 1 (4 / ε + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_tail : 2 / R < ε / 2 := by
      have hpos : 0 < R := by linarith
      have hbig : 4 / ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hmul : 4 < R * ε := (div_lt_iff₀ hε).mp hbig
      rw [div_lt_iff₀ hpos]; linarith
    have hFbot :=
      (Metric.tendsto_nhds.mp F.tendsto_bot) (ε /
      (2 * cauchyConst)) (div_pos hε (mul_pos two_pos cauchyConst_pos))
    rw [Filter.eventually_atBot] at hFbot ⊢
    obtain ⟨A₀, hA₀⟩ := hFbot
    refine ⟨A₀ - η * R, fun a ha => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun u => by dsimp; positivity
    have hFm : Monotone (fun u => F.cdf (a + η * u)) := fun u v huv => F.mono (by nlinarith)
    have hres := impIntegrable_of_tail_inv_sq zero_le_one
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u m v hum hmv =>
        rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u hu => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg _), abs_of_pos (by positivity)]
        have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
        calc F.cdf (a + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (F.cdf_le_one _) (by positivity)
          _ = (1 + u ^ 2)⁻¹ := one_mul _
          _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))
    have hnn : 0 ≤ impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) := by
      have h0 : HasImpInt (fun _ : ℝ => (0 : ℝ)) 0 :=
        ⟨fun R _ => ⟨0, by simpa using hasRInt_const 0 (-R) R⟩,
         tendsto_const_nhds.congr fun R => by simp [rInt_eq_of_hasRInt (hasRInt_const 0 (-R) R)]⟩
      exact hasImpInt_mono h0 (hasImpInt_impInt hres.1) fun u => mul_nonneg (F.cdf_nonneg _) (by
        positivity)
    have hFaR : F.cdf (a + η * R) < ε / (2 * cauchyConst) := by
      have h1 := hA₀ (a + η * R) (by linarith)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (F.cdf_nonneg _)] at h1
    have hmid : rInt (-R) R (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) ≤
        F.cdf (a + η * R) * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) :=
      hasRInt_mono (by linarith)
        (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by
          linarith) (hFm.monotoneOn _) hc_inv.continuousOn))
        (hasRInt_const_mul (F.cdf (a + η * R)) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by
          linarith))))
        fun u hu => mul_le_mul_of_nonneg_right (F.mono (by nlinarith [hu.2])) (by positivity)
    have hinv_le : rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ cauchyConst := by
      have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
          rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ rInt (-R₂) R₂ (fun u => (1 + u ^ 2)⁻¹) :=
            fun R₂ hR₂ => by
        have h1 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := -R) (b := R) (by
          linarith) (by linarith) hc_inv.continuousOn
        have h2 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := R) (b := R₂) (by
          linarith) hR₂ hc_inv.continuousOn
        have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun u => (1 + u ^ 2)⁻¹) := by
          simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
            (hasRInt_rInt (rIntegrable_of_continuousOn (by
              linarith) hc_inv.continuousOn)) (fun _ _ => by positivity)
        have hnn2 : 0 ≤ rInt R R₂ (fun u => (1 + u ^ 2)⁻¹) := by
          simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
            (hasRInt_rInt (rIntegrable_of_continuousOn hR₂ hc_inv.continuousOn)) (fun _ _ =>
              by positivity)
        linarith
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
        ((eventually_ge_atTop R).mono hmono_R)
    have htail_bd := hres.2 R hR1
    have hmid_lt : F.cdf (a + η * R) * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) < ε / 2 := by
      have h1 : F.cdf (a + η * R) * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤
          F.cdf (a + η * R) * cauchyConst := mul_le_mul_of_nonneg_left hinv_le (F.cdf_nonneg _)
      have h2 : F.cdf (a + η * R) * cauchyConst < ε / 2 := by
        have := (lt_div_iff₀ (mul_pos two_pos cauchyConst_pos)).mp hFaR
        linarith
      linarith
    rw [abs_of_nonneg hnn]
    linarith [(abs_le.mp htail_bd).2]
  -- Equal Poisson convolutions at every b and η > 0
  have hpois_eq : ∀ (b η : ℝ), 0 < η →
      impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
    intro b η hη
    have hsub_eq : ∀ a : ℝ, a ≤ b →
        impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
          impInt (fun u => F₁.cdf (a + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
          impInt (fun u => F₂.cdf (a + η * u) * (1 + u ^ 2)⁻¹) := by
      intro a hab
      have h1 := F₁.rInt_im_stieltjes_eq hab hη
      have h2 := F₂.rInt_im_stieltjes_eq hab hη
      have h2' : HasRInt (fun x => (F₁.stieltjes ⟨x, η⟩).im) a b
          (impInt (fun u => (F₂.cdf (b + η * u) - F₂.cdf (a + η * u)) * (1 + u ^ 2)⁻¹)) :=
        hasRInt_congr hab (fun x _ => congrArg Cx.im (h ⟨x, η⟩ hη).symm) h2
      have heq := hasRInt_unique h1 h2'
      have hrew1 : (fun u => (F₁.cdf (b + η * u) - F₁.cdf (a + η * u)) * (1 + u ^ 2)⁻¹) =
          fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹ - F₁.cdf (a + η * u) * (1 + u ^ 2)⁻¹ := by
            ext u; ring
      have hrew2 : (fun u => (F₂.cdf (b + η * u) - F₂.cdf (a + η * u)) * (1 + u ^ 2)⁻¹) =
          fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹ - F₂.cdf (a + η * u) * (1 + u ^ 2)⁻¹ := by
            ext u; ring
      rw [hrew1, hrew2, impInt_sub (hint_shift F₁ b η hη) (hint_shift F₁ a η hη),
        impInt_sub (hint_shift F₂ b η hη) (hint_shift F₂ a η hη)] at heq
      exact heq
    have hl1 : Tendsto (fun a : ℝ => impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
        impInt (fun u => F₁.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) atBot
        (𝓝 (impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) - 0)) :=
      tendsto_const_nhds.sub (hbot_zero F₁ η hη)
    have hl2 : Tendsto (fun a : ℝ => impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
        impInt (fun u => F₂.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) atBot
        (𝓝 (impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) - 0)) :=
      tendsto_const_nhds.sub (hbot_zero F₂ η hη)
    have hl1' := hl1.congr' ((eventually_le_atBot b).mono hsub_eq)
    have huniq := tendsto_nhds_unique hl1' hl2
    linarith
  -- Deduce F₁.cdf x ≤ F₂.cdf y for all x < y, then use right-continuity!
  have hle_of_eq : ∀ (G₁ G₂ : ProbLaw),
      (∀ b η : ℝ, 0 < η → impInt (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => G₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹)) →
      ∀ x : ℝ, G₁.cdf x ≤ G₂.cdf x := by
    intro G₁ G₂ heq x
    have hxy : ∀ y : ℝ, x < y → G₁.cdf x ≤ G₂.cdf y := by
      intro y hxy_lt
      set b := (x + y) / 2
      set r := (y - x) / 2
      have hr : 0 < r := by dsimp only [r]; linarith
      have hR_ineq : ∀ R : ℝ, 1 ≤ R →
          G₁.cdf x * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤
            G₂.cdf y * cauchyConst + 2 / R := by
        intro R hR
        set η : ℝ := r / (2 * R)
        have hη : 0 < η := by positivity
        have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
          (continuous_const.add (continuous_pow 2)).inv₀ fun u => by dsimp; positivity
        have hG1m : Monotone (fun u => G₁.cdf (b + η * u)) := fun u v huv => G₁.mono (by nlinarith)
        have hG2m : Monotone (fun u => G₂.cdf (b + η * u)) := fun u v huv => G₂.mono (by nlinarith)
        have h1_low : G₁.cdf x * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤
            rInt (-R) R (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) :=
          hasRInt_mono (by linarith)
            (hasRInt_const_mul (G₁.cdf x) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by
              linarith))))
            (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by
              linarith) (hG1m.monotoneOn _) hc_inv.continuousOn))
            fun u hu => by
              have hbu : x ≤ b + η * u := by
                have h1 : -R ≤ u := hu.1
                have h2 : η * (-R) = -(r / 2) := by
                  dsimp only [η]; field_simp [show R ≠ 0 by linarith]
                have h3 : η * (-R) ≤ η * u := mul_le_mul_of_nonneg_left h1 hη.le
                dsimp only [b, r] at h2 ⊢; linarith
              exact mul_le_mul_of_nonneg_right (G₁.mono hbu) (by positivity)
        have h1_imp : rInt (-R) R (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ≤
            impInt (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
          have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
              rInt (-R) R (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ≤
                rInt (-R₂) R₂ (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := fun R₂ hR₂ => by
            have h1 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R₂) (c := -R) (b := R) (by
              linarith) (by linarith) (hG1m.monotoneOn _) hc_inv.continuousOn
            have h2 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R₂) (c := R) (b := R₂) (by
              linarith) hR₂ (hG1m.monotoneOn _) hc_inv.continuousOn
            have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
                (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by
                  linarith) (hG1m.monotoneOn _) hc_inv.continuousOn))
                fun _ _ => mul_nonneg (G₁.cdf_nonneg _) (by positivity)
            have hnn2 : 0 ≤ rInt R R₂ (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
                (hasRInt_rInt
                  (rIntegrable_mono_mul_continuousOn hR₂ (hG1m.monotoneOn _) hc_inv.continuousOn))
                fun _ _ => mul_nonneg (G₁.cdf_nonneg _) (by positivity)
            linarith
          exact le_of_tendsto_of_tendsto tendsto_const_nhds
            (hasImpInt_impInt (hint_shift G₁ b η hη)).2
            ((eventually_ge_atTop R).mono hmono_R)
        have h2_res := impIntegrable_of_tail_inv_sq zero_le_one
          (fun u v huv =>
            rIntegrable_mono_mul_continuousOn huv (hG2m.monotoneOn _) hc_inv.continuousOn)
          (fun u m v hum hmv =>
            rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hG2m.monotoneOn _)
            hc_inv.continuousOn)
          (fun u hu => by
            rw [abs_mul, abs_of_nonneg (G₂.cdf_nonneg _), abs_of_pos (by positivity)]
            have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
            calc G₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right (G₂.cdf_le_one _) (by positivity)
              _ = (1 + u ^ 2)⁻¹ := one_mul _
              _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))
        have h2_tail := h2_res.2 R hR
        have h2_mid : rInt (-R) R (fun u => G₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ≤
            G₂.cdf y * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) :=
          hasRInt_mono (by linarith)
            (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by
              linarith) (hG2m.monotoneOn _) hc_inv.continuousOn))
            (hasRInt_const_mul (G₂.cdf y) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by
              linarith))))
            fun u hu => by
              have hbu : b + η * u ≤ y := by
                have h1 : u ≤ R := hu.2
                have h2 : η * R = r / 2 := by dsimp only [η]; field_simp [show R ≠ 0 by linarith]
                have h3 : η * u ≤ η * R := mul_le_mul_of_nonneg_left h1 hη.le
                dsimp only [b, r] at h2 ⊢; linarith
              exact mul_le_mul_of_nonneg_right (G₂.mono hbu) (by positivity)
        have hinv_le : rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ cauchyConst := by
          have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
              rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ rInt (-R₂) R₂ (fun u => (1 + u ^ 2)⁻¹) :=
                fun R₂ hR₂ => by
            have h1 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := -R) (b := R) (by
              linarith) (by linarith) hc_inv.continuousOn
            have h2 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := R) (b := R₂) (by
              linarith) hR₂ hc_inv.continuousOn
            have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun u => (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
                (hasRInt_rInt (rIntegrable_of_continuousOn (by
                  linarith) hc_inv.continuousOn)) (fun _ _ => by positivity)
            have hnn2 : 0 ≤ rInt R R₂ (fun u => (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
                (hasRInt_rInt (rIntegrable_of_continuousOn hR₂ hc_inv.continuousOn)) (fun _ _ =>
                  by positivity)
            linarith
          exact le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
            ((eventually_ge_atTop R).mono hmono_R)
        have hG2_mul : G₂.cdf y * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ G₂.cdf y * cauchyConst :=
          mul_le_mul_of_nonneg_left hinv_le (G₂.cdf_nonneg y)
        rw [heq b η hη] at h1_imp
        linarith [(abs_le.mp h2_tail).2]
      have hlhs : Tendsto (fun R : ℝ => G₁.cdf x * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹)) atTop
          (𝓝 (G₁.cdf x * cauchyConst)) :=
        hasImpInt_inv_one_add_sq.2.const_mul (G₁.cdf x)
      have hrhs : Tendsto (fun R : ℝ => G₂.cdf y * cauchyConst + 2 / R) atTop
          (𝓝 (G₂.cdf y * cauchyConst + 0)) := by
        have hinv : Tendsto (fun R : ℝ => (2 : ℝ) * R⁻¹) atTop (𝓝 (2 * 0)) :=
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := G₂.cdf y * cauchyConst)).add hinv
      have hlim := le_of_tendsto_of_tendsto hlhs hrhs ((eventually_ge_atTop (1 : ℝ)).mono hR_ineq)
      have hcpos := cauchyConst_pos
      nlinarith
    have hseq : Tendsto (fun n : ℕ => G₂.cdf (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (G₂.cdf x)) := by
      have harg : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici x] x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n =>
            by simp only [Set.mem_Ici]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        have h1 : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (x + 0)) :=
          (tendsto_const_nhds (x := x)).add
            ((tendsto_inv_atTop_zero (𝕜 :=
              ℝ)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [one_div] using h1
      exact (G₂.right_cont x).tendsto.comp harg
    exact ge_of_tendsto hseq (Eventually.of_forall fun n => hxy _ (by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  rw [ProbLaw.ext_iff]
  ext x
  exact le_antisymm (hle_of_eq F₁ F₂ hpois_eq x) (hle_of_eq F₂ F₁ (fun b η hη =>
    (hpois_eq b η hη).symm) x)

/-- Support exclusion: if `Im S_F(x + iη) ≤ C * η` on `[a, b] × (0, 1)`, then `(a, b)` is
disjoint from `F.support`. -/
theorem ProbLaw.support_disjoint_of_im_stieltjes_le (F : ProbLaw) {a b C : ℝ} (hab : a < b)
    (hC : 0 ≤ C) (hle : ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      (F.stieltjes ⟨x, η⟩).im ≤ C * η) :
    ∀ z ∈ Set.Ioo a b, z ∉ F.support := by
  intro z hz
  set x := (a + z) / 2
  set y := (z + b) / 2
  set c := (a + x) / 2
  set d := (y + b) / 2
  have hac : a < c := by dsimp only [c, x]; linarith [hz.1]
  have hcx : c < x := by dsimp only [c, x]; linarith [hz.1]
  have hxy : x < y := by dsimp only [x, y]; linarith [hz.1, hz.2]
  have hyd : y < d := by dsimp only [y, d]; linarith [hz.2]
  have hdb : d < b := by dsimp only [d, y]; linarith [hz.2]
  -- Show F.cdf y - F.cdf x ≤ C * (d - c) * η for all sufficiently small η > 0
  have hη_bound : ∀ η : ℝ, 0 < η → η < min 1 (min (x - c) (d - y)) →
      F.cdf y - F.cdf x ≤ C * (d - c) * η := by
    intro η hη hη_lt
    have hη1 : η < 1 := hη_lt.trans_le (min_le_left _ _)
    have hη_xc : η < x - c := hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hη_dy : η < d - y := hη_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun u => by dsimp; positivity
    have hFm_d : Monotone (fun u => F.cdf (d + η * u)) := fun u v huv => F.mono (by nlinarith)
    have hFm_c : Monotone (fun u => F.cdf (c + η * u)) := fun u v huv => F.mono (by nlinarith)
    have hdiff_int : ∀ u v : ℝ, u ≤ v →
        RIntegrable (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) u v :=
          fun u v huv => by
      have h1 :=
        hasRInt_rInt
        (rIntegrable_mono_mul_continuousOn huv (hFm_d.monotoneOn _) hc_inv.continuousOn)
      have h2 :=
        hasRInt_rInt
        (rIntegrable_mono_mul_continuousOn huv (hFm_c.monotoneOn _) hc_inv.continuousOn)
      exact ⟨_, hasRInt_congr huv (fun t _ => by ring) (hasRInt_sub h1 h2)⟩
    have hdiff_add : ∀ u m v : ℝ, u ≤ m → m ≤ v →
        rInt u m (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) +
          rInt m v (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) =
        rInt u v (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
      intro u m v hum hmv
      have hsp : ∀ p q : ℝ, p ≤ q →
          rInt p q (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) =
          rInt p q (fun t => F.cdf (d + η * t) * (1 + t ^ 2)⁻¹) -
            rInt p q (fun t => F.cdf (c + η * t) * (1 + t ^ 2)⁻¹) := fun p q hpq => by
        have h1 :=
          hasRInt_rInt
          (rIntegrable_mono_mul_continuousOn hpq (hFm_d.monotoneOn _) hc_inv.continuousOn)
        have h2 :=
          hasRInt_rInt
          (rIntegrable_mono_mul_continuousOn hpq (hFm_c.monotoneOn _) hc_inv.continuousOn)
        exact rInt_eq_of_hasRInt (hasRInt_congr hpq (fun t _ => by ring) (hasRInt_sub h1 h2))
      rw [hsp u m hum, hsp m v hmv, hsp u v (hum.trans hmv)]
      have hd_a :=
        rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm_d.monotoneOn _) hc_inv.continuousOn
      have hc_a :=
        rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm_c.monotoneOn _) hc_inv.continuousOn
      linarith
    have hdiff_nn : ∀ t : ℝ, 0 ≤ (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹ := fun t =>
      mul_nonneg (sub_nonneg.mpr (F.mono (by linarith))) (by positivity)
    have hdiff_imp :
      ImpIntegrable (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) :=
      (impIntegrable_of_tail_inv_sq zero_le_one hdiff_int hdiff_add fun t ht => by
        rw [abs_of_nonneg (hdiff_nn t)]
        have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
        have hle1 : F.cdf (d + η * t) - F.cdf (c + η * t) ≤ 1 := by
          linarith [F.cdf_le_one (d + η * t), F.cdf_nonneg (c + η * t)]
        calc (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹
            ≤ 1 * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = (1 + t ^ 2)⁻¹ := one_mul _
          _ ≤ 1 / t ^ 2 := by rw [one_div]; exact inv_anti₀ ht2 (by linarith)).1
    -- Lower bound: rInt (-1) 1 ≤ impInt
    have hlow_imp : rInt (-1) 1 (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) ≤
        impInt (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
      have hmono_R : ∀ R : ℝ, 1 ≤ R →
          rInt (-1) 1 (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) ≤
            rInt (-R) R (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) :=
              fun R hR => by
        have h1 := hdiff_add (-R) (-1) 1 (by linarith) (by linarith)
        have h2 := hdiff_add (-R) 1 R (by linarith) hR
        have hnn1 : 0 ≤
          rInt (-R) (-1) (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
          simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R) (-1))
            (hasRInt_rInt (hdiff_int (-R) (-1) (by linarith))) fun t _ => hdiff_nn t
        have hnn2 : 0 ≤
          rInt 1 R (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
          simpa using hasRInt_mono hR (hasRInt_const 0 1 R)
            (hasRInt_rInt (hdiff_int 1 R hR)) fun t _ => hdiff_nn t
        linarith
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (hasImpInt_impInt hdiff_imp).2
        ((eventually_ge_atTop (1 : ℝ)).mono hmono_R)
    -- On [-1, 1], (1 + t^2)⁻¹ ≥ 1/2 and F(d + ηt) - F(c + ηt) ≥ F(y) - F(x)
    have hlow_box : F.cdf y - F.cdf x ≤
        rInt (-1) 1 (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
      have hconst := hasRInt_const ((F.cdf y - F.cdf x) / 2) (-1) 1
      have hval : ((F.cdf y - F.cdf x) / 2) * (1 - -1) = F.cdf y - F.cdf x := by ring
      rw [hval] at hconst
      exact hasRInt_mono (by
        norm_num) hconst (hasRInt_rInt (hdiff_int (-1) 1 (by norm_num))) fun t ht => by
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hinv : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
        have hFc : F.cdf (c + η * t) ≤ F.cdf x := F.mono (by nlinarith [ht.2])
        have hFd : F.cdf y ≤ F.cdf (d + η * t) := F.mono (by nlinarith [ht.1])
        have hFnn : 0 ≤ F.cdf y - F.cdf x := sub_nonneg.mpr (F.mono hxy.le)
        calc (F.cdf y - F.cdf x) / 2 = (F.cdf y - F.cdf x) * (1 / 2) := by ring
          _ ≤ (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹ :=
              mul_le_mul (by linarith) hinv (by norm_num) (by linarith)
    -- Upper bound from rInt_im_stieltjes_eq
    have hupper : impInt (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) ≤
        C * (d - c) * η := by
      have hcd_le : c ≤ d := (hcx.trans (hxy.trans hyd)).le
      have hr := F.rInt_im_stieltjes_eq hcd_le hη
      have hconst := hasRInt_const (C * η) c d
      have hle_int := hasRInt_mono hcd_le hr hconst fun t ht =>
        hle t ⟨hac.le.trans ht.1, ht.2.trans hdb.le⟩ η ⟨hη, hη1⟩
      linarith
    linarith
  have hFy_le_Fx : F.cdf y ≤ F.cdf x := by
    by_contra hlt
    push Not at hlt
    set m : ℝ := min 1 (min (x - c) (d - y))
    have hm : 0 < m := lt_min zero_lt_one (lt_min (sub_pos.mpr hcx) (sub_pos.mpr hyd))
    set η : ℝ := min (m / 2) ((F.cdf y - F.cdf x) / (2 * (C * (d - c) + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos (sub_pos.mpr hlt) (by nlinarith))
    have hη_lt : η < m := (min_le_left _ _).trans_lt (by linarith)
    have hbd := hη_bound η hη_pos hη_lt
    have hle2 : C * (d - c) * η ≤ (F.cdf y - F.cdf x) / 2 := by
      have h1 : η ≤ (F.cdf y - F.cdf x) / (2 * (C * (d - c) + 1)) := min_le_right _ _
      have h2 : (C * (d - c) + 1) * η ≤ (F.cdf y - F.cdf x) / 2 := by
        have hpos_den : 0 < 2 * (C * (d - c) + 1) := by nlinarith
        have hmul := (le_div_iff₀ hpos_den).mp h1
        linarith
      linarith
    linarith
  have hconst_xy : F.cdf x = F.cdf y := le_antisymm (F.mono hxy.le) hFy_le_Fx
  exact F.not_mem_support_of_const_Icc ⟨by dsimp only [x]; linarith [hz.1],
    by dsimp only [y]; linarith [hz.2]⟩ hconst_xy


end EffectiveBulkTheory
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
