module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Papers.adaptive_minimax_testing.Part02

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 3)

Part 3 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section RiemannGaussian

lemma tendsto_gaussCDF_seq (x : ℝ) :
    Tendsto (fun M : ℕ => rInt gaussWeight (-(M : ℝ)) x) atTop
      (𝓝 (limUnder atTop (fun M : ℕ => rInt gaussWeight (-(M : ℝ)) x))) := by
  refine CauchySeq.tendsto_limUnder ?_
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge |x|
  have hx_ge : ∀ M : ℕ, M₀ ≤ M → -(M : ℝ) ≤ x := by
    intro M hM
    have : |x| ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast hM)
    linarith [neg_abs_le x]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun M : ℕ => 2 * rexp (1 / 2) * rexp (-((M : ℝ) / 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun M : ℕ => -((M : ℝ) / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by
        norm_num))
    simpa using (tendsto_rexp_atBot.comp hneg).const_mul (2 * rexp (1 / 2))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨max M₀ K, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have hstep : ∀ p q : ℕ, max M₀ K ≤ p → p ≤ q →
      |rInt gaussWeight (-(q : ℝ)) x - rInt gaussWeight (-(p : ℝ)) x| < ε := by
    intro p q hKp hpq
    have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    have hpx : -(p : ℝ) ≤ x := hx_ge p (le_trans (le_max_left _ _) hKp)
    have hadd := rInt_add_adjacent (f := gaussWeight) (by linarith : -(q : ℝ) ≤ -(p : ℝ)) hpx
      continuous_gaussWeight.continuousOn
    have hdiff : rInt gaussWeight (-(q : ℝ)) x - rInt gaussWeight (-(p : ℝ)) x =
        rInt gaussWeight (-(q : ℝ)) (-(p : ℝ)) := by linarith
    rw [hdiff]
    have hnn := rInt_nonneg (by linarith : -(q : ℝ) ≤ -(p : ℝ)) continuous_gaussWeight.continuousOn
      (fun z _ => gaussWeight_nonneg z)
    rw [abs_of_nonneg hnn]
    have hrew : rInt gaussWeight (-(q : ℝ)) (-(p : ℝ)) = rInt gaussWeight (p : ℝ) (q : ℝ) := by
      have h := rInt_comp_neg (f := gaussWeight) hpq' continuous_gaussWeight.continuousOn
      simpa [gaussWeight_neg] using h
    rw [hrew]
    have hle : rInt gaussWeight (p : ℝ) (q : ℝ) ≤
      rInt (fun z => rexp (1 / 2) * rexp (-(z / 2))) (p : ℝ) (q : ℝ) := by
      refine rInt_mono hpq' continuous_gaussWeight.continuousOn
        (continuous_const.mul continuous_rexp_neg_half).continuousOn ?_
      intro z hz
      have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg p) hz.1
      calc gaussWeight z ≤ rexp (1 / 2 - |z|) := gaussWeight_le_exp_neg_abs z
        _ ≤ rexp (1 / 2 - z / 2) := by rw [abs_of_nonneg hz0, rexp_le_rexp]; linarith
        _ = rexp (1 / 2) * rexp (-(z / 2)) := by rw [sub_eq_add_neg, rexp_add]
    rw [rInt_const_mul _ hpq' continuous_rexp_neg_half.continuousOn,
      rInt_rexp_neg_half_le hpq'] at hle
    have hlt := hK p (le_trans (le_max_right _ _) hKp)
    have hnn_p : 0 ≤ 2 * rexp (1 / 2) * rexp (-((p : ℝ) / 2)) :=
      mul_nonneg (mul_nonneg two_pos.le (rexp_nonneg _)) (rexp_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_p] at hlt
    have hpos_q : 0 ≤ rexp (1 / 2) * (2 * rexp (-((q : ℝ) / 2))) :=
      mul_nonneg (rexp_nonneg _) (mul_nonneg two_pos.le (rexp_nonneg _))
    linarith
  rcases le_total n m with hnm | hmn
  · exact hstep n m hn hnm
  · rw [abs_sub_comm]; exact hstep m n hm hmn

lemma gaussCDF_sub {a b : ℝ} (hab : a ≤ b) :
    gaussCDF b - gaussCDF a = gaussNorm⁻¹ * rInt gaussWeight a b := by
  unfold gaussCDF
  rw [← mul_sub]
  congr 1
  have h1 := tendsto_gaussCDF_seq b
  have h2 := tendsto_gaussCDF_seq a
  have hconst : ∀ᶠ M : ℕ in atTop,
      rInt gaussWeight (-(M : ℝ)) b - rInt gaussWeight (-(M : ℝ)) a = rInt gaussWeight a b := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge |a|
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have haM : -(M : ℝ) ≤ a := by
      have : |a| ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast hM)
      linarith [neg_abs_le a]
    have hadd := rInt_add_adjacent (f := gaussWeight) haM hab continuous_gaussWeight.continuousOn
    linarith
  exact tendsto_nhds_unique (h1.sub h2) (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))

lemma gaussCDF_strictMono : StrictMono gaussCDF := by
  intro a b hab
  have hsub := gaussCDF_sub hab.le
  have hmin : (b - a) * min (gaussWeight a) (gaussWeight b) ≤ rInt gaussWeight a b := by
    have hmono := rInt_mono (f := fun _ => min (gaussWeight a) (gaussWeight b)) (g := gaussWeight)
      hab.le continuousOn_const continuous_gaussWeight.continuousOn ?_
    · rw [rInt_const _ hab.le] at hmono; linarith
    · intro x hx
      have hsq : x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
        rcases le_total 0 x with hx0 | hx0
        · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
        · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)
      rcases le_total (a ^ 2) (b ^ 2) with h2 | h2
      · rw [max_eq_right h2] at hsq
        exact le_trans (min_le_right _ _) (by unfold gaussWeight; rw [rexp_le_rexp]; linarith)
      · rw [max_eq_left h2] at hsq
        exact le_trans (min_le_left _ _) (by unfold gaussWeight; rw [rexp_le_rexp]; linarith)
  have hpos : 0 < rInt gaussWeight a b := by
    have hm : 0 < min (gaussWeight a) (gaussWeight b) :=
      lt_min (gaussWeight_pos a) (gaussWeight_pos b)
    have : 0 < (b - a) * min (gaussWeight a) (gaussWeight b) := mul_pos (sub_pos.mpr hab) hm
    linarith
  have hpos2 : 0 < gaussNorm⁻¹ * rInt gaussWeight a b := mul_pos (inv_pos.mpr gaussNorm_pos) hpos
  linarith

lemma gaussCDF_continuous : Continuous gaussCDF := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * gaussNorm, mul_pos hε gaussNorm_pos, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hbound : ∀ u v : ℝ, u ≤ v → rInt gaussWeight u v ≤ v - u := by
    intro u v huv
    have h :=
      rInt_mono huv continuous_gaussWeight.continuousOn continuousOn_const (f := gaussWeight) (g :=
      fun _ => 1)
      (fun z _ => by unfold gaussWeight; rw [← rexp_zero, rexp_le_rexp]; nlinarith)
    rw [rInt_const 1 huv, one_mul] at h
    exact h
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (gaussCDF_strictMono.monotone hxy)), gaussCDF_sub hxy]
    have h1 := hbound x y hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
    calc gaussNorm⁻¹ * rInt gaussWeight x y ≤ gaussNorm⁻¹ * (y - x) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr gaussNorm_pos.le)
      _ < gaussNorm⁻¹ * (ε * gaussNorm) := mul_lt_mul_of_pos_left hy (inv_pos.mpr gaussNorm_pos)
      _ = ε := by field_simp [gaussNorm_pos.ne']
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (gaussCDF_strictMono.monotone hyx)),
      gaussCDF_sub hyx]
    have h1 := hbound y x hyx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
    calc gaussNorm⁻¹ * rInt gaussWeight y x ≤ gaussNorm⁻¹ * (x - y) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr gaussNorm_pos.le)
      _ < gaussNorm⁻¹ * (ε * gaussNorm) := mul_lt_mul_of_pos_left hy (inv_pos.mpr gaussNorm_pos)
      _ = ε := by field_simp [gaussNorm_pos.ne']

lemma gaussCDF_pos (x : ℝ) : 0 < gaussCDF x := by
  have hnn : 0 ≤ gaussCDF (x - 1) := by
    unfold gaussCDF
    apply mul_nonneg (inv_nonneg.mpr gaussNorm_pos.le)
    refine ge_of_tendsto (tendsto_gaussCDF_seq (x - 1)) ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge |x - 1|
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hle : -(M : ℝ) ≤ x - 1 := by
      have : |x - 1| ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast hM)
      linarith [neg_abs_le (x - 1)]
    exact rInt_nonneg hle continuous_gaussWeight.continuousOn (fun z _ => gaussWeight_nonneg z)
  have hlt := gaussCDF_strictMono (by linarith : x - 1 < x)
  linarith

lemma gaussCDF_add_neg (x : ℝ) : gaussCDF x + gaussCDF (-x) = 1 := by
  have hconst : ∀ y : ℝ, gaussCDF y + gaussCDF (-y) = gaussCDF 0 + gaussCDF 0 := by
    intro y
    rcases le_total 0 y with hy | hy
    · have h1 := gaussCDF_sub hy
      have h2 := gaussCDF_sub (a := -y) (b := 0) (by linarith)
      have h3 : rInt gaussWeight (-y) 0 = rInt gaussWeight 0 y := by
        have h := rInt_comp_neg hy continuous_gaussWeight.continuousOn
        simpa [gaussWeight_neg] using h
      rw [h3] at h2
      linarith
    · have h1 := gaussCDF_sub hy
      have h2 := gaussCDF_sub (a := 0) (b := -y) (by linarith)
      have h3 : rInt gaussWeight y 0 = rInt gaussWeight 0 (-y) := by
        have h := rInt_comp_neg (a := 0) (b := -y) (by linarith) continuous_gaussWeight.continuousOn
        simpa [gaussWeight_neg] using h
      rw [h3] at h1
      linarith
  have hzero : gaussCDF 0 + gaussCDF 0 = 1 := by
    have hlim : Tendsto (fun M : ℕ => rInt gaussWeight (-(M : ℝ)) 0 + rInt gaussWeight (-(M : ℝ)) 0)
        atTop (𝓝 gaussNorm) := by
      have heq : ∀ M : ℕ, rInt gaussWeight (-(M : ℝ)) 0 + rInt gaussWeight (-(M : ℝ)) 0 =
          rInt gaussWeight (-(M : ℝ)) (M : ℝ) := by
        intro M
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have h1 : rInt gaussWeight (-(M : ℝ)) 0 = rInt gaussWeight 0 (M : ℝ) := by
          have h := rInt_comp_neg (f := gaussWeight) hMnn continuous_gaussWeight.continuousOn
          simpa [gaussWeight_neg] using h
        have h2 := rInt_add_adjacent (f := gaussWeight) (a := -(M : ℝ)) (b := 0) (c := (M : ℝ))
          (by linarith) hMnn continuous_gaussWeight.continuousOn
        linarith
      simp_rw [heq]
      exact tendsto_gaussNorm
    have h2 := (tendsto_gaussCDF_seq 0).add (tendsto_gaussCDF_seq 0)
    have heq0 := tendsto_nhds_unique h2 hlim
    unfold gaussCDF
    rw [← mul_add, heq0, inv_mul_cancel₀ gaussNorm_pos.ne']
  rw [hconst x, hzero]

lemma gaussCDF_lt_one (x : ℝ) : gaussCDF x < 1 := by
  have := gaussCDF_add_neg x
  have := gaussCDF_pos (-x)
  linarith

lemma tendsto_gaussCDF_atTop : Tendsto gaussCDF atTop (𝓝 1) := by
  have hnat : Tendsto (fun M : ℕ => gaussCDF (M : ℝ)) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun M : ℕ => gaussCDF (M : ℝ) - gaussCDF (-(M : ℝ))) atTop (𝓝 1) := by
      have heq : ∀ M : ℕ, gaussCDF (M : ℝ) - gaussCDF (-(M : ℝ)) =
          gaussNorm⁻¹ * rInt gaussWeight (-(M : ℝ)) (M : ℝ) := fun M =>
        gaussCDF_sub (by linarith [Nat.cast_nonneg (α := ℝ) M])
      simp_rw [heq]
      have h := tendsto_gaussNorm.const_mul gaussNorm⁻¹
      rwa [inv_mul_cancel₀ gaussNorm_pos.ne'] at h
    have hrew : (fun M : ℕ => gaussCDF (M : ℝ)) =
        fun M : ℕ => (1 + (gaussCDF (M : ℝ) - gaussCDF (-(M : ℝ)))) / 2 := by
      ext M; linarith [gaussCDF_add_neg (M : ℝ)]
    rw [hrew]
    have h := (tendsto_const_nhds (x := (1 : ℝ)).add hdiff).div_const 2
    norm_num at h
    exact h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hnat ε hε
  refine ⟨(M : ℝ), fun x hx => ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (gaussCDF_lt_one x)), neg_sub]
  have h1 := hM M le_rfl
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (gaussCDF_lt_one M)), neg_sub] at h1
  have hle := gaussCDF_strictMono.monotone hx
  linarith

lemma tendsto_gaussCDF_atBot : Tendsto gaussCDF atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 - gaussCDF (-x)) atBot (𝓝 0) := by
    have h1 := tendsto_gaussCDF_atTop.comp tendsto_neg_atBot_atTop
    have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub h1
    simpa [sub_self] using h2
  refine h.congr fun x => ?_
  linarith [gaussCDF_add_neg x]

lemma exists_gaussCDF_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : ∃ x : ℝ, gaussCDF x = u := by
  have ha : ∃ a : ℝ, gaussCDF a ≤ u := by
    obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp ((tendsto_order.mp tendsto_gaussCDF_atBot).2 u hu0)
    exact ⟨a, (ha a le_rfl).le⟩
  have hb : ∃ b : ℝ, u ≤ gaussCDF b := by
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp tendsto_gaussCDF_atTop).1 u hu1)
    exact ⟨b, (hb b le_rfl).le⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt
    have := gaussCDF_strictMono hlt
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab gaussCDF_continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- Standard Gaussian quantile function `Φ⁻¹` on `(0, 1)` (0 outside `(0, 1)`). -/
noncomputable def gaussQuantile (u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1 then Classical.choose (exists_gaussCDF_eq h.1 h.2) else 0

lemma gaussCDF_gaussQuantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    gaussCDF (gaussQuantile u) = u := by
  unfold gaussQuantile
  rw [dite_eq_left (And.intro hu0 hu1)]
  exact Classical.choose_spec (exists_gaussCDF_eq hu0 hu1)

lemma gaussQuantile_gaussCDF (x : ℝ) : gaussQuantile (gaussCDF x) = x :=
  gaussCDF_strictMono.injective (gaussCDF_gaussQuantile (gaussCDF_pos x) (gaussCDF_lt_one x))

lemma gaussQuantile_le_iff {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    gaussQuantile u ≤ x ↔ u ≤ gaussCDF x := by
  rw [← gaussCDF_strictMono.le_iff_le, gaussCDF_gaussQuantile hu0 hu1]

lemma lt_gaussQuantile_iff {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    x < gaussQuantile u ↔ gaussCDF x < u := by
  rw [← gaussCDF_strictMono.lt_iff_lt, gaussCDF_gaussQuantile hu0 hu1]

/-! ### Exact 1D Gaussian Moment, MGF & Likelihood Identities -/

lemma gaussInt_exp_mul (a : ℝ) : gaussInt (fun z => rexp (a * z)) = rexp (a ^ 2 / 2) := by
  unfold gaussInt
  have hrew : ∀ z : ℝ,
    rexp (a * z) * gaussWeight z = rexp (a ^ 2 / 2) * gaussWeight (1 * z + (-a)) := by
    intro z; unfold gaussWeight; rw [← rexp_add, ← rexp_add]; congr 1; ring
  have hcont_aff : Continuous (fun z : ℝ => gaussWeight (1 * z + (-a))) :=
    continuous_gaussWeight.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hlim : Tendsto (fun M : ℕ => rInt (fun z => rexp (a * z) * gaussWeight z) (-(M : ℝ)) (M : ℝ))
      atTop (𝓝 (rexp (a ^ 2 / 2) * gaussNorm)) := by
    have hstep : ∀ M : ℕ,
        rInt (fun z => rexp (a * z) * gaussWeight z) (-(M : ℝ)) (M : ℝ) =
          rexp (a ^ 2 / 2) * rInt gaussWeight (-(M : ℝ) - a) ((M : ℝ) - a) := by
      intro M
      have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have h1 : (fun z => rexp (a * z) * gaussWeight z) =
          (fun z => rexp (a ^ 2 / 2) * gaussWeight (1 * z + (-a))) := funext hrew
      rw [h1, rInt_const_mul (rexp (a ^ 2 / 2)) hM hcont_aff.continuousOn,
        rInt_affine zero_lt_one hM continuous_gaussWeight.continuousOn]
      simp [sub_eq_add_neg]
    simp_rw [hstep]
    have hcdf : ∀ M : ℕ, rInt gaussWeight (-(M : ℝ) - a) ((M : ℝ) - a) =
        gaussNorm * (gaussCDF ((M : ℝ) - a) - gaussCDF (-(M : ℝ) - a)) := by
      intro M
      have hMa : -(M : ℝ) - a ≤ (M : ℝ) - a := by linarith [Nat.cast_nonneg (α := ℝ) M]
      rw [gaussCDF_sub hMa]
      field_simp [gaussNorm_pos.ne']
    simp_rw [hcdf]
    have htop : Tendsto (fun M : ℕ => gaussCDF ((M : ℝ) - a)) atTop (𝓝 1) :=
      tendsto_gaussCDF_atTop.comp ((tendsto_natCast_atTop_atTop (R :=
        ℝ)).atTop_add tendsto_const_nhds)
    have hbot : Tendsto (fun M : ℕ => gaussCDF (-(M : ℝ) - a)) atTop (𝓝 0) :=
      tendsto_gaussCDF_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R :=
        ℝ))).atBot_add tendsto_const_nhds)
    have hsub := htop.sub hbot
    rw [sub_zero] at hsub
    have hfin := (hsub.const_mul gaussNorm).const_mul (rexp (a ^ 2 / 2))
    simpa [mul_one] using hfin
  rw [hlim.limUnder_eq]
  field_simp [gaussNorm_pos.ne']

lemma gaussInt_exp_sq_sub_one {t : ℝ} (ht1 : t < 1 / 2) :
    gaussInt (fun z => rexp (t * (z ^ 2 - 1))) = rexp (-t) * (Real.sqrt (1 - 2 * t))⁻¹ := by
  unfold gaussInt
  set c := Real.sqrt (1 - 2 * t)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 1 - 2 * t := Real.sq_sqrt (by linarith)
  have hrew : ∀ z : ℝ,
    rexp (t * (z ^ 2 - 1)) * gaussWeight z = rexp (-t) * gaussWeight (c * z + 0) := by
    intro z
    unfold gaussWeight
    rw [← rexp_add, ← rexp_add, add_zero, mul_pow, hc_sq]
    congr 1; ring
  have hcont_aff : Continuous (fun z : ℝ => gaussWeight (c * z + 0)) :=
    continuous_gaussWeight.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hlim :
    Tendsto (fun M : ℕ => rInt (fun z => rexp (t * (z ^ 2 - 1)) * gaussWeight z) (-(M : ℝ)) (M : ℝ))
      atTop (𝓝 (rexp (-t) * c⁻¹ * gaussNorm)) := by
    have hstep : ∀ M : ℕ,
        rInt (fun z => rexp (t * (z ^ 2 - 1)) * gaussWeight z) (-(M : ℝ)) (M : ℝ) =
          rexp (-t) * c⁻¹ * (gaussNorm * (gaussCDF (c * (M : ℝ)) - gaussCDF (-(c * (M : ℝ))))) := by
      intro M
      have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have h1 : (fun z => rexp (t * (z ^ 2 - 1)) * gaussWeight z) =
          (fun z => rexp (-t) * gaussWeight (c * z + 0)) := funext hrew
      rw [h1, rInt_const_mul (rexp (-t)) hM hcont_aff.continuousOn,
        rInt_affine hc_pos hM continuous_gaussWeight.continuousOn]
      have hcdf := gaussCDF_sub (a := -(c * (M : ℝ))) (b := c * (M : ℝ))
        (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
      simp only [add_zero, mul_neg]
      rw [hcdf]
      field_simp [gaussNorm_pos.ne']
    simp_rw [hstep]
    have htop : Tendsto (fun M : ℕ => gaussCDF (c * (M : ℝ))) atTop (𝓝 1) :=
      tendsto_gaussCDF_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc_pos)
    have hbot : Tendsto (fun M : ℕ => gaussCDF (-(c * (M : ℝ)))) atTop (𝓝 0) :=
      tendsto_gaussCDF_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R :=
        ℝ)).const_mul_atTop hc_pos))
    have hsub := htop.sub hbot
    rw [sub_zero] at hsub
    simpa [mul_one, mul_assoc] using (hsub.const_mul gaussNorm).const_mul (rexp (-t) * c⁻¹)
  rw [hlim.limUnder_eq]
  field_simp [gaussNorm_pos.ne']

lemma gaussInt_odd {h : ℝ → ℝ} (hh : Continuous h) (hodd : ∀ z, h (-z) = -h z) :
    gaussInt h = 0 := by
  unfold gaussInt
  have hzero : ∀ M : ℕ, rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ) = 0 := by
    intro M
    have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have h1 :=
      rInt_comp_neg (f :=
      fun z => h z * gaussWeight z) hM (hh.mul continuous_gaussWeight).continuousOn
    simp only [neg_neg] at h1
    have hrew : (fun z => h (-z) * gaussWeight (-z)) =
      (fun z => (-1 : ℝ) * (h z * gaussWeight z)) := by
      ext z; rw [hodd, gaussWeight_neg]; ring
    rw [hrew, rInt_const_mul (-1) hM (f := fun z => h z * gaussWeight z)
      (hh.mul continuous_gaussWeight).continuousOn] at h1
    linarith
  simp_rw [hzero]
  rw [tendsto_const_nhds.limUnder_eq, mul_zero]

lemma tendsto_pow_mul_gaussWeight_zero (p : ℕ) :
    Tendsto (fun M : ℕ => ((M : ℝ) ^ p) * gaussWeight (M : ℝ)) atTop (𝓝 0) := by
  have hdecay :
    Tendsto (fun M : ℕ =>
    (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (1 / 2 - (M : ℝ) / 2)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun M : ℕ => (1 / 2 : ℝ) - (M : ℝ) / 2) atTop atBot := by
      have h1 : Tendsto (fun M : ℕ => -((M : ℝ) / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by
          norm_num))
      simpa [sub_eq_add_neg, add_comm] using h1.atBot_add tendsto_const_nhds
    simpa using (tendsto_rexp_atBot.comp hbot).const_mul ((p.factorial : ℝ) * (2 : ℝ) ^ p)
  refine squeeze_zero (fun M => mul_nonneg (by
    positivity) (gaussWeight_nonneg _)) (fun M => ?_) hdecay
  have h := abs_pow_mul_gaussWeight_le p (M : ℝ)
  rwa [abs_of_nonneg (Nat.cast_nonneg M)] at h

lemma hasDerivAt_gaussWeight (x : ℝ) :
    HasDerivAt gaussWeight (-x * gaussWeight x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
    have hp := hasDerivAt_neg' (hasDerivAt_div_const' (2 : ℝ) (hasDerivAt_pow 2 x))
    convert hp using 1; ring
  have h2 := (hasDerivAt_rexp (-(x ^ 2 / 2))).comp x h1
  convert h2 using 1
  · ext t; simp [gaussWeight]
  · unfold gaussWeight; ring

lemma gaussInt_sq : gaussInt (fun z => z ^ 2) = 1 := by
  unfold gaussInt
  have hderiv : ∀ x : ℝ,
    HasDerivAt (fun z => -z * gaussWeight z) ((x ^ 2 - 1) * gaussWeight x) x := by
    intro x
    have h1 := hasDerivAt_mul' (hasDerivAt_neg' (hasDerivAt_id' x)) (hasDerivAt_gaussWeight x)
    convert h1 using 1
    ring
  have hstep : ∀ M : ℕ,
      rInt (fun z => z ^ 2 * gaussWeight z) (-(M : ℝ)) (M : ℝ) =
        rInt gaussWeight (-(M : ℝ)) (M : ℝ) - 2 * ((M : ℝ) * gaussWeight (M : ℝ)) := by
    intro M
    have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hftc := rInt_eq_sub_of_hasDerivAt hM
      (show ContinuousOn (fun z : ℝ => -z * gaussWeight z) _ from
        (continuous_neg.mul continuous_gaussWeight).continuousOn)
      (show ContinuousOn (fun z : ℝ => (z ^ 2 - 1) * gaussWeight z) _ from
        (((continuous_pow 2).sub continuous_const).mul continuous_gaussWeight).continuousOn)
      (fun x _ => hderiv x)
    have hrew : (fun z => (z ^ 2 - 1) * gaussWeight z) =
      (fun z => z ^ 2 * gaussWeight z - gaussWeight z) := by
      ext z; ring
    rw [hrew, rInt_sub (f := fun z => z ^ 2 * gaussWeight z) (g := gaussWeight) hM
      ((continuous_pow 2).mul continuous_gaussWeight).continuousOn
      continuous_gaussWeight.continuousOn] at hftc
    simp only [gaussWeight_neg] at hftc
    linarith
  simp_rw [hstep]
  have hzero := (tendsto_pow_mul_gaussWeight_zero 1).const_mul 2
  simp only [pow_one, mul_zero] at hzero
  have hlim :
    Tendsto (fun M : ℕ => rInt gaussWeight (-(M : ℝ)) (M : ℝ) - 2 * ((M : ℝ) * gaussWeight (M : ℝ)))
      atTop (𝓝 gaussNorm) := by
    simpa using tendsto_gaussNorm.sub hzero
  rw [hlim.limUnder_eq, inv_mul_cancel₀ gaussNorm_pos.ne']

lemma gaussInt_pow_four : gaussInt (fun z => z ^ 4) = 3 := by
  unfold gaussInt
  have hderiv : ∀ x : ℝ,
    HasDerivAt (fun z => -(z ^ 3) * gaussWeight z) ((x ^ 4 - 3 * x ^ 2) * gaussWeight x) x := by
    intro x
    have h1 := hasDerivAt_mul' (hasDerivAt_neg' (hasDerivAt_pow 3 x)) (hasDerivAt_gaussWeight x)
    convert h1 using 1; ring
  have hlim2 : Tendsto (fun M : ℕ => rInt (fun z => z ^ 2 * gaussWeight z) (-(M : ℝ)) (M : ℝ))
      atTop (𝓝 gaussNorm) := by
    have hCnn : (0 : ℝ) ≤ (2 : ℝ) * 4 * rexp (1 / 2) := mul_nonneg (by norm_num) (rexp_nonneg _)
    have h := tendsto_gaussInt_of_exp_decay (continuous_pow 2) hCnn
      (fun x => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (gaussWeight_pos x)]
        have hp := abs_pow_mul_gaussWeight_le 2 x
        rw [sq_abs] at hp
        have hrew : (Nat.factorial 2 : ℝ) * (2 : ℝ) ^ 2 * rexp (1 / 2 - |x| / 2) =
            (2 : ℝ) * 4 * rexp (1 / 2) * rexp (-(|x| / 2)) := by
          rw [sub_eq_add_neg, rexp_add]; norm_num [Nat.factorial]; ring
        linarith)
    rw [gaussInt_sq] at h
    have h' := h.const_mul gaussNorm
    simpa [mul_inv_cancel_left₀ gaussNorm_pos.ne'] using h'
  have hstep : ∀ M : ℕ,
      rInt (fun z => z ^ 4 * gaussWeight z) (-(M : ℝ)) (M : ℝ) =
        3 * rInt (fun z => z ^ 2 * gaussWeight z) (-(M : ℝ)) (M : ℝ) -
        2 * (((M : ℝ) ^ 3) * gaussWeight (M : ℝ)) := by
    intro M
    have hM : -(M : ℝ) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hftc := rInt_eq_sub_of_hasDerivAt hM
      (show ContinuousOn (fun z : ℝ => -(z ^ 3) * gaussWeight z) _ from
        ((continuous_pow 3).neg.mul continuous_gaussWeight).continuousOn)
      (show ContinuousOn (fun z : ℝ => (z ^ 4 - 3 * z ^ 2) * gaussWeight z) _ from
        ((((continuous_pow 4).sub (continuous_const.mul (continuous_pow 2)))).mul
          continuous_gaussWeight).continuousOn)
      (fun x _ => hderiv x)
    have hrew : (fun z => (z ^ 4 - 3 * z ^ 2) * gaussWeight z) =
        (fun z => z ^ 4 * gaussWeight z - 3 * (z ^ 2 * gaussWeight z)) := by ext z; ring
    rw [hrew, rInt_sub (f := fun z => z ^ 4 * gaussWeight z)
      (g := fun z => 3 * (z ^ 2 * gaussWeight z)) hM
      ((continuous_pow 4).mul continuous_gaussWeight).continuousOn
      (continuous_const.mul ((continuous_pow 2).mul continuous_gaussWeight)).continuousOn,
      rInt_const_mul 3 hM (f := fun z => z ^ 2 * gaussWeight z)
        ((continuous_pow 2).mul continuous_gaussWeight).continuousOn] at hftc
    simp only [gaussWeight_neg] at hftc
    have hneg3 : (-(M : ℝ)) ^ 3 = -((M : ℝ) ^ 3) := by ring
    rw [hneg3] at hftc
    linarith
  simp_rw [hstep]
  have hzero := (tendsto_pow_mul_gaussWeight_zero 3).const_mul 2
  simp only [mul_zero] at hzero
  have hlim := (hlim2.const_mul 3).sub hzero
  rw [sub_zero] at hlim
  rw [hlim.limUnder_eq]
  field_simp [gaussNorm_pos.ne']

/-- Exact 1D Gaussian likelihood-ratio integral on an interval `[a, b]`. -/
lemma rInt_likelihood_interval {n θ a b : ℝ} (hn : 0 < n) (hab : a ≤ b) :
    gaussNorm⁻¹ * rInt (fun z => rexp (n * θ * (z / Real.sqrt n) - n * θ ^ 2 / 2) * gaussWeight z)
      (Real.sqrt n * a) (Real.sqrt n * b) =
    gaussCDF (Real.sqrt n * (b - θ)) - gaussCDF (Real.sqrt n * (a - θ)) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsn_sq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn.le
  have hrew : (fun z => rexp (n * θ * (z / Real.sqrt n) - n * θ ^ 2 / 2) * gaussWeight z) =
      (fun z => gaussWeight (1 * z + (-(Real.sqrt n * θ)))) := by
    ext z
    unfold gaussWeight
    rw [← rexp_add]
    congr 1
    have hne : Real.sqrt n ≠ 0 := hsn.ne'
    field_simp [hne]
    nlinarith [hsn_sq]
  rw [hrew,
    rInt_affine zero_lt_one (mul_le_mul_of_nonneg_left hab hsn.le)
    continuous_gaussWeight.continuousOn]
  simp only [inv_one, one_mul, ← sub_eq_add_neg]
  rw [← gaussCDF_sub (by
    nlinarith : Real.sqrt n * a - Real.sqrt n * θ ≤ Real.sqrt n * b - Real.sqrt n * θ)]
  congr 1 <;> ring_nf

end RiemannGaussian

/-! ## Section 2B: Borel σ-Algebra, Genuine `ProbMeasure`, Dyadic Lebesgue Integral & Cantor
`coinProb` -/

section MeasureAndIntegral

/-- Standard Borel σ-algebra on `ℝ` generated by open sets. -/
scoped instance instMeasurableSpaceReal : MeasurableSpace ℝ :=
  MeasurableSpace.generateFrom {s : Set ℝ | IsOpen s}

/-- Standard Borel σ-algebra on `ℝ≥0∞` generated by open rays `(c, ∞]`. -/
scoped instance instMeasurableSpaceENNReal : MeasurableSpace ℝ≥0∞ :=
  MeasurableSpace.generateFrom {s : Set ℝ≥0∞ | ∃ c : ℝ≥0∞, s = Ioi c}

lemma measurableSet_of_isOpen {s : Set ℝ} (hs : IsOpen s) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

lemma measurableSet_of_isClosed {s : Set ℝ} (hs : IsClosed s) : MeasurableSet s := by
  rw [← compl_compl s]; exact (measurableSet_of_isOpen hs.isOpen_compl).compl

lemma measurableSet_Iio_real (a : ℝ) : MeasurableSet (Iio a) :=
  measurableSet_of_isOpen isOpen_Iio

lemma measurableSet_Ioi_real (a : ℝ) : MeasurableSet (Ioi a) :=
  measurableSet_of_isOpen isOpen_Ioi

lemma measurableSet_Iic_real (a : ℝ) : MeasurableSet (Iic a) :=
  measurableSet_of_isClosed isClosed_Iic

lemma measurableSet_Ici_real (a : ℝ) : MeasurableSet (Ici a) :=
  measurableSet_of_isClosed isClosed_Ici

lemma measurableSet_Ioc_real (a b : ℝ) : MeasurableSet (Ioc a b) :=
  (measurableSet_Ioi_real a).inter (measurableSet_Iic_real b)

lemma measurableSet_Ico_real (a b : ℝ) : MeasurableSet (Ico a b) :=
  (measurableSet_Ici_real a).inter (measurableSet_Iio_real b)

lemma measurableSet_Icc_real (a b : ℝ) : MeasurableSet (Icc a b) :=
  (measurableSet_Ici_real a).inter (measurableSet_Iic_real b)

lemma measurableSet_Ioo_real (a b : ℝ) : MeasurableSet (Ioo a b) :=
  (measurableSet_Ioi_real a).inter (measurableSet_Iio_real b)

lemma continuous_measurable_real {f : ℝ → ℝ} (hf : Continuous f) : Measurable f :=
  measurable_generateFrom fun _ ht => measurableSet_of_isOpen (ht.preimage hf)

lemma measurable_iff_Ioi_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} :
    Measurable f ↔ ∀ a : ℝ, MeasurableSet {ω | a < f ω} := by
  constructor
  · intro hf a; exact hf (measurableSet_Ioi_real a)
  · intro h
    have hIoo : ∀ a b : ℝ, MeasurableSet (f ⁻¹' Ioo a b) := by
      intro a b
      have h2 : f ⁻¹' Iio b = ⋃ n : ℕ, {ω | b - ((n : ℝ) + 1)⁻¹ < f ω}ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_lt]
        constructor
        · intro hlt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          refine ⟨n, ?_⟩
          rw [one_div] at hn; linarith
        · rintro ⟨n, hn⟩
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith
      have hIio : MeasurableSet (f ⁻¹' Iio b) := by
        rw [h2]; exact MeasurableSet.iUnion fun n => (h _).compl
      exact (h a).inter hIio
    refine measurable_generateFrom fun U hU => ?_
    -- Every open set in `ℝ` is a countable union of rational open intervals `Ioo (p : ℝ) q`
    let Q := {pq : ℚ × ℚ | Ioo (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
    have hU_eq : U = ⋃ pq : Q, Ioo ((pq.val.1 : ℝ)) ((pq.val.2 : ℝ)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (show IsOpen U from hU) x hx
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (by linarith : x - ε < x)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x < x + ε)
        refine ⟨⟨(p, q), fun y hy => hball ?_⟩, hp2, hq1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      · rintro ⟨⟨pq, hpq⟩, hx⟩; exact hpq hx
    rw [hU_eq, Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun pq => hIoo pq.val.1 pq.val.2

lemma measurable_iff_Ioi_ennreal {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ≥0∞} :
    Measurable f ↔ ∀ c : ℝ≥0∞, MeasurableSet {ω | c < f ω} := by
  constructor
  · intro hf c
    exact hf (MeasurableSpace.measurableSet_generateFrom ⟨c, rfl⟩)
  · intro h
    exact measurable_generateFrom fun _ ⟨c, hc⟩ => hc ▸ h c

lemma measurable_ofReal_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun ω => ENNReal.ofReal (f ω)) := by
  rw [measurable_iff_Ioi_ennreal]
  intro c
  rcases eq_or_ne c ⊤ with rfl | hc
  · have : {ω | (⊤ : ℝ≥0∞) < ENNReal.ofReal (f ω)} = ∅ := by ext ω; simp
    rw [this]; exact MeasurableSet.empty
  · have : {ω | c < ENNReal.ofReal (f ω)} = {ω | c.toReal < f ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hlt
        have hpos : 0 < ENNReal.ofReal (f ω) := lt_of_le_of_lt (zero_le) hlt
        have hfpos : 0 < f ω := ENNReal.ofReal_pos.mp hpos
        have := (ENNReal.toReal_lt_toReal hc ENNReal.ofReal_ne_top).mpr hlt
        rwa [ENNReal.toReal_ofReal hfpos.le] at this
      · intro hlt
        have hfpos : 0 < f ω := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
        rw [← ENNReal.ofReal_toReal hc]
        exact (ENNReal.ofReal_lt_ofReal_iff hfpos).mpr hlt
    rw [this]
    exact (measurable_iff_Ioi_real.mp hf) c.toReal

lemma measurable_add_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω + g ω) := by
  rw [measurable_iff_Ioi_real]
  intro a
  have heq : {ω | a < f ω + g ω} = ⋃ q : ℚ, ({ω | (q : ℝ) < f ω} ∩ {ω | a - (q : ℝ) < g ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : a - g ω < f ω)
      exact ⟨q, hq2, by linarith⟩
    · rintro ⟨q, h1, h2⟩; linarith
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    (measurable_iff_Ioi_real.mp hf q).inter (measurable_iff_Ioi_real.mp hg (a - q))

lemma measurable_const_mul_real {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => c * f ω) :=
  (continuous_measurable_real (continuous_const.mul continuous_id)).comp hf

lemma measurable_sub_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω - g ω) := by
  simpa [sub_eq_add_neg] using measurable_add_real hf (measurable_const_mul_real (-1) hg)

lemma measurable_sq_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => (f ω) ^ 2) :=
  (continuous_measurable_real (continuous_pow 2)).comp hf

lemma measurable_mul_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω * g ω) := by
  have heq : (fun ω => f ω * g ω) = fun ω => (1 / 4 : ℝ) * ((f ω + g ω) ^ 2 - (f ω - g ω) ^ 2) := by
    ext ω; ring
  rw [heq]
  exact measurable_const_mul_real _
    (measurable_sub_real (measurable_sq_real (measurable_add_real hf hg))
      (measurable_sq_real (measurable_sub_real hf hg)))

lemma measurable_finset_sum_real {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hrew]
    exact measurable_add_real (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma measurable_finset_prod_real {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    (f : α → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => ∏ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun ω => ∏ i ∈ insert a s, f i ω) = fun ω => f a ω * ∏ i ∈ s, f i ω := by
      ext ω; exact Finset.prod_insert ha
    rw [hrew]
    exact measurable_mul_real (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma measurable_ennreal_add {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω + g ω) := by
  rw [measurable_iff_Ioi_ennreal]
  intro c
  rcases eq_or_ne c ⊤ with rfl | hc
  · have : {ω | (⊤ : ℝ≥0∞) < f ω + g ω} = ∅ := by ext ω; simp
    rw [this]; exact MeasurableSet.empty
  · have heq : {ω | c < f ω + g ω} =
        {ω | c < f ω} ∪ {ω | c < g ω} ∪
        ⋃ q : ℚ, if hq : 0 ≤ q ∧ (q : ℝ) ≤ c.toReal then
          {ω | ENNReal.ofReal (q : ℝ) < f ω} ∩ {ω | ENNReal.ofReal (c.toReal - (q : ℝ)) < g ω}
        else ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
      constructor
      · intro hlt
        by_cases hf_gt : c < f ω
        · exact Or.inl (Or.inl hf_gt)
        by_cases hg_gt : c < g ω
        · exact Or.inl (Or.inr hg_gt)
        push Not at hf_gt hg_gt
        have hf_ne : f ω ≠ ⊤ := ne_top_of_le_ne_top hc hf_gt
        have hg_ne : g ω ≠ ⊤ := ne_top_of_le_ne_top hc hg_gt
        have hlt_r : c.toReal < (f ω).toReal + (g ω).toReal := by
          rw [← ENNReal.toReal_add hf_ne hg_ne]
          exact (ENNReal.toReal_lt_toReal hc (ENNReal.add_ne_top.mpr ⟨hf_ne, hg_ne⟩)).mpr hlt
        have hfr_le : (f ω).toReal ≤ c.toReal := ENNReal.toReal_mono hc hf_gt
        have hgr_le : (g ω).toReal ≤ c.toReal := ENNReal.toReal_mono hc hg_gt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by
          linarith : c.toReal - (g ω).toReal < (f ω).toReal)
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
        have hqc : (q : ℝ) ≤ c.toReal := by linarith
        have hq_rat : 0 ≤ q ∧ (q : ℝ) ≤ c.toReal := ⟨by exact_mod_cast hq0, hqc⟩
        refine Or.inr ⟨q, ?_⟩
        rw [dite_eq_left hq_rat]
        refine ⟨?_, ?_⟩
        · change ENNReal.ofReal (q : ℝ) < f ω
          rw [← ENNReal.ofReal_toReal hf_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq2
        · change ENNReal.ofReal (c.toReal - (q : ℝ)) < g ω
          rw [← ENNReal.ofReal_toReal hg_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      · rintro ((hf_gt | hg_gt) | ⟨q, hmem⟩)
        · exact lt_of_lt_of_le hf_gt le_self_add
        · exact lt_of_lt_of_le hg_gt le_add_self
        · by_cases hq : 0 ≤ q ∧ (q : ℝ) ≤ c.toReal
          · rw [dite_eq_left hq] at hmem
            have hsum : c = ENNReal.ofReal (q : ℝ) + ENNReal.ofReal (c.toReal - (q : ℝ)) := by
              rw [← ENNReal.ofReal_add (by exact_mod_cast hq.1) (by linarith [hq.2]),
                add_sub_cancel, ENNReal.ofReal_toReal hc]
            rw [hsum]
            exact lt_of_lt_of_le (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hmem.1)
              (add_le_add le_rfl hmem.2.le)
          · rw [dite_eq_right hq] at hmem; exact False.elim hmem
    rw [heq]
    refine (((measurable_iff_Ioi_ennreal.mp hf c).union (measurable_iff_Ioi_ennreal.mp hg c)).union
      (MeasurableSet.iUnion fun q => ?_))
    split_ifs
    · exact (measurable_iff_Ioi_ennreal.mp hf _).inter (measurable_iff_Ioi_ennreal.mp hg _)
    · exact MeasurableSet.empty

lemma borelReal_eq_generateFrom_Ioc :
    instMeasurableSpaceReal =
      MeasurableSpace.generateFrom (Set.range fun p : ℝ × ℝ => Ioc p.1 p.2) := by
  refine le_antisymm ?_ ?_
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    let Q := {pq : ℚ × ℚ | Ioc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
    have hU_eq : U = ⋃ pq : Q, Ioc (pq.val.1 : ℝ) (pq.val.2 : ℝ) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (show IsOpen U from hU) x hx
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (by linarith : x - ε < x)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x < x + ε)
        refine ⟨⟨(p, q), fun y hy => hball ?_⟩, hp2, hq1.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      · rintro ⟨⟨pq, hpq⟩, hx⟩; exact hpq hx
    rw [hU_eq]
    exact MeasurableSet.iUnion fun pq =>
      MeasurableSpace.measurableSet_generateFrom ⟨(pq.val.1, pq.val.2), rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact measurableSet_Ioc_real a b

/-- Finite cylinder π-system of half-open boxes `∏_{i ∈ s} (a_i, b_i]` in `ι → ℝ`. -/
def piIocSystem (ι : Type*) : Set (Set (ι → ℝ)) :=
  {A | A = ∅ ∨ ∃ (s : Finset ι) (a b : ι → ℝ), (∀ i ∈ s, a i < b i) ∧
    A = {y : ι → ℝ | ∀ i ∈ s, y i ∈ Ioc (a i) (b i)}}

lemma isPiSystem_piIocSystem (ι : Type*) : IsPiSystem (piIocSystem ι) := by
  classical
  rintro A (rfl | ⟨s₁, a₁, b₁, hab₁, rfl⟩) B (rfl | ⟨s₂, a₂, b₂, hab₂, rfl⟩) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · right
    let s := s₁ ∪ s₂
    let a : ι → ℝ := fun i =>
      if i ∈ s₁ ∧ i ∈ s₂ then max (a₁ i) (a₂ i)
      else if i ∈ s₁ then a₁ i else a₂ i
    let b : ι → ℝ := fun i =>
      if i ∈ s₁ ∧ i ∈ s₂ then min (b₁ i) (b₂ i)
      else if i ∈ s₁ then b₁ i else b₂ i
    obtain ⟨y₀, hy₁, hy₂⟩ := hne
    refine ⟨s, a, b, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · by_cases h2' : i ∈ s₂
        · simp only [a, b, ite_eq_left (And.intro h1 h2'), max_lt_iff, lt_min_iff]
          have m1 := hy₁ i h1; have m2 := hy₂ i h2'
          constructor <;> constructor <;> linarith [m1.1, m1.2, m2.1, m2.2]
        · simp only [a, b, show ¬ (i ∈ s₁ ∧ i ∈ s₂) by tauto, ite_false, ite_eq_left h1]
          exact hab₁ i h1
      · by_cases h1' : i ∈ s₁
        · simp only [a, b, ite_eq_left (And.intro h1' h2), max_lt_iff, lt_min_iff]
          have m1 := hy₁ i h1'; have m2 := hy₂ i h2
          constructor <;> constructor <;> linarith [m1.1, m1.2, m2.1, m2.2]
        · simp only [a, b, show ¬ (i ∈ s₁ ∧ i ∈ s₂) by tauto, ite_false, ite_eq_right h1']
          exact hab₂ i h2
    · ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · by_cases hi2' : i ∈ s₂
          · simp only [a, b, ite_eq_left (And.intro hi1 hi2'), max_lt_iff, le_min_iff]
            exact ⟨⟨(h1 i hi1).1, (h2 i hi2').1⟩, ⟨(h1 i hi1).2, (h2 i hi2').2⟩⟩
          · simp only [a, b, show ¬ (i ∈ s₁ ∧ i ∈ s₂) by tauto, ite_false, ite_eq_left hi1]
            exact h1 i hi1
        · by_cases hi1' : i ∈ s₁
          · simp only [a, b, ite_eq_left (And.intro hi1' hi2), max_lt_iff, le_min_iff]
            exact ⟨⟨(h1 i hi1').1, (h2 i hi2).1⟩, ⟨(h1 i hi1').2, (h2 i hi2).2⟩⟩
          · simp only [a, b, show ¬ (i ∈ s₁ ∧ i ∈ s₂) by tauto, ite_false, ite_eq_right hi1']
            exact h2 i hi2
      · intro h
        constructor
        · intro i hi1
          have h' := h i (Finset.mem_union_left s₂ hi1)
          by_cases hi2 : i ∈ s₂
          · simp only [a, b, ite_eq_left (And.intro hi1 hi2), max_lt_iff, le_min_iff] at h'
            exact ⟨h'.1.1, h'.2.1⟩
          · simp only [a, b, show ¬ (i ∈ s₁ ∧ i ∈ s₂) by tauto, ite_false, ite_eq_left hi1] at h'
            exact h'
        · intro i hi2
          have h' := h i (Finset.mem_union_right s₁ hi2)
          by_cases hi1 : i ∈ s₁
          · simp only [a, b, ite_eq_left (And.intro hi1 hi2), max_lt_iff, le_min_iff] at h'
            exact ⟨h'.1.2, h'.2.2⟩
          · simp only [a, b, show ¬ (i ∈ s₁ ∧ i ∈ s₂) by tauto, ite_false, ite_eq_right hi1] at h'
            exact h'

lemma measurableSpace_pi_eq_generateFrom_piIoc (ι : Type*) :
    (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom (piIocSystem ι) := by
  refine le_antisymm ?_ ?_
  · rw [MeasurableSpace.pi, iSup_le_iff]
    intro i
    rw [MeasurableSpace.comap_le_iff_le_map, borelReal_eq_generateFrom_Ioc]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨⟨a, b⟩, rfl⟩
    by_cases hab : a < b
    · refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{i}, fun _ => a, fun _ =>
        b, ?_, ?_⟩)
      · intro j hj; exact hab
      · ext y; simp
    · have hemp : (Function.eval i ⁻¹' Ioc a b : Set (ι → ℝ)) = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [h.1, h.2]
      change @MeasurableSet (ι → ℝ) (MeasurableSpace.generateFrom (piIocSystem ι))
        (Function.eval i ⁻¹' Ioc a b)
      rw [hemp]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · apply MeasurableSpace.generateFrom_le
    rintro A (rfl | ⟨s, a, b, _, rfl⟩)
    · exact MeasurableSet.empty
    · have heq : {y : ι → ℝ | ∀ i ∈ s, y i ∈ Ioc (a i) (b i)} =
          ⋂ i ∈ s, (fun y : ι → ℝ => y i) ⁻¹' Ioc (a i) (b i) := by
        ext y; simp
      rw [heq]
      exact Finset.measurableSet_biInter s fun i _ =>
        measurable_pi_apply i (measurableSet_Ioc_real (a i) (b i))

/-! ### Genuine σ-Additive Probability Measure `ProbMeasure` -/

/-- A genuine σ-additive probability measure on `(Ω, m)` (Carathéodory / Kolmogorov axioms). -/
structure ProbMeasure (Ω : Type*) [MeasurableSpace Ω] where
  /-- Field `toFun` of `ProbMeasure`. -/
  toFun : Set Ω → ℝ≥0∞
  empty' : toFun ∅ = 0
  univ' : toFun Set.univ = 1
  mono' : ∀ ⦃s t⦄, s ⊆ t → toFun s ≤ toFun t
  iUnion_le' : ∀ s : ℕ → Set Ω, toFun (⋃ n, s n) ≤ ∑' n, toFun (s n)
  iUnion_disjoint' : ∀ s : ℕ → Set Ω, (∀ n, MeasurableSet (s n)) →
    Pairwise (Function.onFun Disjoint s) → toFun (⋃ n, s n) = ∑' n, toFun (s n)

instance {Ω : Type*} [MeasurableSpace Ω] : CoeFun (ProbMeasure Ω) (fun _ => Set Ω → ℝ≥0∞) :=
  ⟨ProbMeasure.toFun⟩

namespace ProbMeasure

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : ProbMeasure Ω)

@[simp] lemma empty : μ ∅ = 0 := μ.empty'
@[simp] lemma univ : μ Set.univ = 1 := μ.univ'
lemma mono {s t : Set Ω} (h : s ⊆ t) : μ s ≤ μ t := μ.mono' h
lemma le_one (s : Set Ω) : μ s ≤ 1 := (μ.mono (Set.subset_univ s)).trans μ.univ.le
lemma ne_top (s : Set Ω) : μ s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one s)
lemma iUnion_le (s : ℕ → Set Ω) : μ (⋃ n, s n) ≤ ∑' n, μ (s n) := μ.iUnion_le' s
lemma iUnion_disjoint (s : ℕ → Set Ω) (hm : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Function.onFun Disjoint s)) : μ (⋃ n, s n) = ∑' n, μ (s n) :=
  μ.iUnion_disjoint' s hm hd

lemma union_disjoint {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) : μ (s ∪ t) = μ s + μ t := by
  let f : ℕ → Set Ω := fun n => match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hm : ∀ n, MeasurableSet (f n) := by
    rintro (_ | _ | n) <;> simp [f, hs, ht]
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      simp [f, Function.onFun, hd, hd.symm] at hij ⊢
  have hunion : (⋃ n, f n) = s ∪ t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨_ | _ | n, hx⟩ <;> simp [f] at hx ⊢ <;> tauto
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  have htsum : (∑' n, μ (f n)) = μ s + μ t := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [f]
    · intro b hb; rcases b with _ | _ | b <;> simp [f] at hb ⊢
  rw [← hunion, μ.iUnion_disjoint f hm hdisj, htsum]

lemma compl {s : Set Ω} (hs : MeasurableSet s) : μ sᶜ = 1 - μ s := by
  have h := μ.union_disjoint hs hs.compl disjoint_compl_right
  rw [Set.union_compl_self, μ.univ, add_comm] at h
  exact ENNReal.eq_sub_of_add_eq (μ.ne_top s) h.symm

lemma diff_subset {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : t ⊆ s) :
    μ (s \ t) = μ s - μ t := by
  have h := μ.union_disjoint (hs.diff ht) ht disjoint_sdiff_self_left
  rw [Set.sdiff_union_of_subset hst] at h
  exact ENNReal.eq_sub_of_add_eq (μ.ne_top t) h.symm

lemma union_le (s t : Set Ω) : μ (s ∪ t) ≤ μ s + μ t := by
  let f : ℕ → Set Ω := fun n => match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hunion : (⋃ n, f n) = s ∪ t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨_ | _ | n, hx⟩ <;> simp [f] at hx ⊢ <;> tauto
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  have htsum : (∑' n, μ (f n)) = μ s + μ t := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [f]
    · intro b hb; rcases b with _ | _ | b <;> simp [f] at hb ⊢
  rw [← hunion, ← htsum]; exact μ.iUnion_le f

lemma biUnion_finset_disjoint {α : Type*} (I : Finset α) (s : α → Set Ω)
    (hm : ∀ i ∈ I, MeasurableSet (s i))
    (hd : Set.PairwiseDisjoint (I : Set α) s) :
    μ (⋃ i ∈ I, s i) = ∑ i ∈ I, μ (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (s a) (⋃ i ∈ I, s i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [μ.union_disjoint (hm a (Finset.mem_insert_self _ _))
      (Finset.measurableSet_biUnion I fun i hi => hm i (Finset.mem_insert_of_mem hi)) hdisj,
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
         (hd.subset (Finset.subset_insert a I))]

lemma iUnion_monotone {s : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (s n)) (hmono : Monotone s) :
    μ (⋃ n, s n) = ⨆ n, μ (s n) := by
  let d : ℕ → Set Ω := fun n => match n with | 0 => s 0 | n + 1 => s (n + 1) \ s n
  have hdm : ∀ n, MeasurableSet (d n) := by
    rintro (_ | n)
    · exact hm 0
    · exact (hm (n + 1)).diff (hm n)
  have hdd : Pairwise (Function.onFun Disjoint d) := by
    intro i j hij
    dsimp only [Function.onFun]
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    cases j with
    | zero => omega
    | succ j' =>
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hx_sj : x ∈ s j' := by
        cases i with
        | zero => exact hmono (Nat.zero_le j') hxi
        | succ i' => exact hmono (by omega : i' + 1 ≤ j') hxi.1
      exact hxj.2 hx_sj
  have hunion : (⋃ n, d n) = ⋃ n, s n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨_ | n, hx⟩
      · exact ⟨0, hx⟩
      · exact ⟨n + 1, hx.1⟩
    · rintro ⟨n, hx⟩
      classical
      have hex : ∃ m, x ∈ s m := ⟨n, hx⟩
      let k := Nat.find hex
      have hk : x ∈ s k := Nat.find_spec hex
      cases hk_eq : k with
      | zero => exact ⟨0, by simpa [d, hk_eq] using hk⟩
      | succ k' =>
        have hnot : x ∉ s k' := Nat.find_min hex (by omega : k' < k)
        exact ⟨k' + 1, by simpa [d, hk_eq] using hk, hnot⟩
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 1), μ (d k)) = μ (s N) := by
    intro N
    induction N with
    | zero => simp [d]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← μ.union_disjoint (hm N) ((hm (N + 1)).diff (hm N))
        disjoint_sdiff_self_right, Set.union_sdiff_cancel (hmono (Nat.le_succ N))]
  rw [← hunion, μ.iUnion_disjoint d hdm hdd, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N => rw [hpart N]; exact le_iSup (fun n => μ (s n)) N
  · refine iSup_le fun N => ?_
    rw [← hpart N]; exact le_iSup (fun M => ∑ k ∈ Finset.range M, μ (d k)) (N + 1)

lemma iInter_antitone {s : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) :
    μ (⋂ n, s n) = ⨅ n, μ (s n) := by
  have hmono : Monotone (fun n => (s n)ᶜ) := fun i j hij => Set.compl_subset_compl.mpr (hanti hij)
  have hu := μ.iUnion_monotone (fun n => (hm n).compl) hmono
  rw [← Set.compl_iInter, μ.compl (MeasurableSet.iInter hm)] at hu
  simp_rw [μ.compl (hm _)] at hu
  have hsub : 1 - μ (⋂ n, s n) = 1 - ⨅ n, μ (s n) := by
    rw [hu, ENNReal.sub_iInf]
  have hle1 : μ (⋂ n, s n) ≤ 1 := μ.le_one _
  have hle2 : (⨅ n, μ (s n)) ≤ 1 := (iInf_le _ 0).trans (μ.le_one _)
  have h1 : (1 - μ (⋂ n, s n)) + μ (⋂ n, s n) = 1 := tsub_add_cancel_of_le hle1
  have h2 : (1 - ⨅ n, μ (s n)) + (⨅ n, μ (s n)) = 1 := tsub_add_cancel_of_le hle2
  rw [hsub] at h1
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp
    (h1.trans h2.symm)

lemma iUnion_countable_le {α : Type*} [Countable α] (s : α → Set Ω) :
    μ (⋃ a, s a) ≤ ∑' a, μ (s a) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  let t : ℕ → Set Ω := fun n => if h : ∃ a, e a = n then s (Classical.choose h) else ∅
  have hcov : (⋃ a, s a) ⊆ ⋃ n, t n := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    refine Set.mem_iUnion.mpr ⟨e a, ?_⟩
    have hex : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [t, dite_eq_left hex]
    have hch : Classical.choose hex = a := he (Classical.choose_spec hex)
    rwa [hch]
  have hsum : (∑' n, μ (t n)) ≤ ∑' a, μ (s a) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let F' : Finset ℕ := F.filter (fun n => ∃ a, e a = n)
    let pick : {n // n ∈ F'} → α := fun n => Classical.choose (Finset.mem_filter.mp n.property).2
    let A : Finset α := F'.attach.image pick
    have hle : (∑ n ∈ F, μ (t n)) ≤ ∑ a ∈ A, μ (s a) := by
      have hF' : (∑ n ∈ F, μ (t n)) = ∑ n ∈ F', μ (t n) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ F) fun n hn hn' => ?_
        have hnot : ¬ ∃ a, e a = n := by
          intro hex; exact hn' (Finset.mem_filter.mpr ⟨hn, hex⟩)
        simp [t, dite_eq_right hnot]
      rw [hF']
      have hsum_attach : (∑ n ∈ F', μ (t n)) =
          ∑ n ∈ F'.attach, μ (s (pick n)) := by
        rw [← Finset.sum_attach F' (fun n => μ (t n))]
        refine Finset.sum_congr rfl fun ⟨n, hn⟩ _ => ?_
        have hex := (Finset.mem_filter.mp hn).2
        simp [t, pick, dite_eq_left hex]
      rw [hsum_attach]
      rw [Finset.sum_image]
      intro ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ _ hEq
      apply Subtype.ext
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hn₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hn₂).2
      change Classical.choose (Finset.mem_filter.mp hn₁).2 =
          Classical.choose (Finset.mem_filter.mp hn₂).2 at hEq
      rw [hEq] at h1
      exact h1.symm.trans h2
    exact hle.trans (sum_le_tsum A)
  exact (μ.mono hcov).trans ((μ.iUnion_le t).trans hsum)

/-- Pushforward of a `ProbMeasure` along a measurable map. -/
def map (f : Ω → Ω') (hf : Measurable f) : ProbMeasure Ω' where
  toFun s := μ (f ⁻¹' s)
  empty' := by simp
  univ' := by simp
  mono' _ _ h := μ.mono (Set.preimage_mono h)
  iUnion_le' s := by rw [Set.preimage_iUnion]; exact μ.iUnion_le _
  iUnion_disjoint' s hm hd := by
    rw [Set.preimage_iUnion]
    exact μ.iUnion_disjoint _ (fun n => hf (hm n))
      (fun i j hij => (hd hij).preimage f)

@[simp] lemma map_apply (f : Ω → Ω') (hf : Measurable f) (s : Set Ω') :
    μ.map f hf s = μ (f ⁻¹' s) := rfl

omit [MeasurableSpace Ω] in
/-- π-λ uniqueness for `ProbMeasure`: two probability measures agreeing on a generating π-system
agree on all measurable sets. -/
theorem ext_of_piSystem {m : MeasurableSpace Ω} (μ ν : @ProbMeasure Ω m)
    {C : Set (Set Ω)} (hC_pi : IsPiSystem C) (hC_gen : m = MeasurableSpace.generateFrom C)
    (heq : ∀ s ∈ C, μ s = ν s) : ∀ s, @MeasurableSet Ω m s → μ s = ν s := by
  intro s hs
  refine MeasurableSpace.induction_on_inter hC_gen hC_pi ?_ heq ?_ ?_ s hs
  · rw [μ.empty, ν.empty]
  · intro t ht hteq
    rw [@ProbMeasure.compl Ω m μ t ht, @ProbMeasure.compl Ω m ν t ht, hteq]
  · intro f hd hm ih
    rw [@ProbMeasure.iUnion_disjoint Ω m μ f hm hd, @ProbMeasure.iUnion_disjoint Ω m ν f hm hd]
    exact tsum_congr ih

end ProbMeasure

/-! ### Dyadic Lebesgue Integral `lintegral` and `expectTest` -/

/-- Dyadic layer-cake lower approximation at resolution `2^k` using strict `<` (for exact MCT). -/
noncomputable def dyadicApprox {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbMeasure Ω) (f : Ω → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ k)⁻¹ * ∑' j : ℕ, μ {ω | ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k < f ω}

/-- Lebesgue integral `∫⁻ f dμ` defined as the supremum of dyadic layer-cake approximations. -/
noncomputable def lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbMeasure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ k : ℕ, dyadicApprox μ f k

lemma dyadicApprox_mono_fun {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {f g : Ω → ℝ≥0∞} (hfg : ∀ ω, f ω ≤ g ω) (k : ℕ) :
    dyadicApprox μ f k ≤ dyadicApprox μ g k := by
  unfold dyadicApprox
  gcongr with j
  exact μ.mono fun ω hω => lt_of_lt_of_le hω (hfg ω)

lemma lintegral_mono {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {f g : Ω → ℝ≥0∞} (hfg : ∀ ω, f ω ≤ g ω) :
    lintegral μ f ≤ lintegral μ g :=
  iSup_mono fun k => dyadicApprox_mono_fun μ hfg k


end MeasureAndIntegral
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
