module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with
Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet's Conjecture",
Hexagon 2612.01991v1 (2026), https://hexagonmath.org/2612.01991v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-diagonal-kge3-lean/tree/b23dd4302dca7913a5a98f9a54d991d943fde064
-/

public import Papers.marcus_diagonal_kge3.BernsteinCertsPart1

/-!
# Bernstein Certificates (Part 2: 30-Interval Integral and Derivatives)
-/

namespace Papers.marcus_diagonal_kge3

@[expose] public section

open scoped BigOperators Topology
open Real Set

namespace MarcusDiagonal

/-! #### Direct Unconditional 30-Interval Rational Integral Proof of `g(21/20) > 591/2000` -/

/-- Horner form of the 8-term rational Taylor polynomial of `exp b`. -/
def expTaylor8 (b : ℚ) : ℚ :=
  1 + b * (1 + b * (1 / 2 + b * (1 / 6 + b * (1 / 24 + b * (1 / 120 + b * (1 / 720 + b / 5040))))))

/-- Exact rational upper bound on `phiIntegrand q` using the 8-term Taylor denominator of `exp(β)`.
-/
def phiRatUb (q : ℚ) : ℚ :=
  if q ≤ 0 then 0
  else (q / (1 + q)) ^ 2 / expTaylor8 (1 / (q * (1 + q)))

lemma phiIntegrand_le_phiRatUb (q : ℚ) : phiIntegrand (q : ℝ) ≤ (phiRatUb q : ℝ) := by
  by_cases hq : q ≤ 0
  · have hqr : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    simp [phiIntegrand, phiRatUb, hq, hqr]
  · push Not at hq
    have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [phiIntegrand_eq_of_pos hqr]
    simp only [phiRatUb, ite_eq_right (not_le.mpr hq)]
    push_cast
    set b : ℝ := 1 / ((q : ℝ) * (1 + (q : ℝ)))
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hsum_eq : (expTaylor8 (1 / (q * (1 + q))) : ℝ) =
        ∑ j ∈ Finset.range 8, b ^ j / (j.factorial : ℝ) := by
      simp only [expTaylor8, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial]
      push_cast
      dsimp [b]
      ring
    have hexp_ge : (expTaylor8 (1 / (q * (1 + q))) : ℝ) ≤ Real.exp b := by
      rw [hsum_eq]
      exact Real.sum_le_exp_of_nonneg (le_of_lt hb_pos) 8
    have hs_pos : (0 : ℝ) < (expTaylor8 (1 / (q * (1 + q))) : ℝ) := by
      rw [hsum_eq]
      exact Finset.sum_pos (fun j _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hs_pos hexp_ge

lemma hasDerivAt_phiIntegrand {t : ℝ} (ht : 0 < t) :
    HasDerivAt phiIntegrand
      (phiIntegrand t * ((2 * t ^ 2 + 4 * t + 1) / (t ^ 2 * (1 + t) ^ 2))) t := by
  have h1 : (1 + t : ℝ) ≠ 0 := by linarith
  have h2 : t * (1 + t) ≠ 0 := mul_ne_zero ht.ne' h1
  have hev : phiIntegrand =ᶠ[𝓝 t] fun s => (s / (1 + s)) ^ 2 * Real.exp (-(1 / (s * (1 + s)))) := by
    filter_upwards [lt_mem_nhds ht] with s hs; exact phiIntegrand_eq_of_pos hs
  have hf : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + t) ^ 2) t :=
    ((hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1).congr_deriv
      (by dsimp only [id]; ring)
  have hf2 : HasDerivAt (fun s => (s / (1 + s)) ^ 2) (2 * (t / (1 + t)) * (1 / (1 + t) ^ 2)) t := by
    simpa [Pi.pow_def, pow_one] using hf.pow 2
  have hb : HasDerivAt (fun s => -(1 / (s * (1 + s)))) ((2 * t + 1) / (t * (1 + t)) ^ 2) t := by
    have hmul : HasDerivAt (fun s => s * (1 + s)) (1 * (1 + t) + t * 1) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 1)
    have hrec : HasDerivAt (fun s => (s * (1 + s))⁻¹) (-(1 * (1 + t) + t * 1) / (t * (1 +
      t)) ^ 2) t :=
      hmul.inv h2
    have hfun : (fun s : ℝ => -(1 / (s * (1 + s)))) = (fun s => -((s * (1 + s))⁻¹)) := by
      ext s; simp [one_div]
    rw [hfun]
    convert hrec.neg using 1; ring
  have hprod := hf2.mul hb.exp
  have hres := hprod.congr_of_eventuallyEq hev
  convert hres using 1
  rw [phiIntegrand_eq_of_pos ht]
  field_simp [ht.ne', h1]
  ring

lemma phiIntegrand_monoOn : MonotoneOn phiIntegrand (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact continuous_phiIntegrand.continuousOn
  · intro t ht; rw [interior_Ici] at ht
    exact (hasDerivAt_phiIntegrand (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [(hasDerivAt_phiIntegrand ht0).deriv]
    have hnn := phiIntegrand_nonneg t
    positivity

lemma hasDerivAt_phiIntegrand_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)))
      (phiIntegrand t * ((-4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1) /
        (t ^ 4 * (1 + t) ^ 4))) t := by
  have h1 : (1 + t : ℝ) ≠ 0 := by linarith
  have hden : t ^ 2 * (1 + t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht.ne') (pow_ne_zero 2 h1)
  have hnum : HasDerivAt (fun s : ℝ => 2 * s ^ 2 + 4 * s + 1) (4 * t + 4) t := by
    have h1' : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
    have h2' : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
    exact (h1'.add h2').add_const 1
  have hden_d : HasDerivAt (fun s : ℝ => s ^ 2 * (1 + s) ^ 2)
      (2 * t * (1 + t) ^ 2 + t ^ 2 * (2 * (1 + t))) t := by
    have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hb : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) (2 * (1 + t)) t := by
      simpa [Pi.pow_def, pow_one] using ((hasDerivAt_id t).const_add 1).pow 2
    exact ha.mul hb
  have hrat := hnum.div hden_d hden
  convert (hasDerivAt_phiIntegrand ht).mul hrat using 1
  simp only [Pi.div_apply]
  field_simp [ht.ne', h1]
  ring

lemma phiIntegrand_convexOn : ConvexOn ℝ (Icc 0 (93 / 100)) phiIntegrand := by
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 (93 / 100))
  · exact continuous_phiIntegrand.continuousOn
  · intro t ht; rw [interior_Icc] at ht
    exact (hasDerivAt_phiIntegrand ht.1).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have hev : deriv phiIntegrand =ᶠ[𝓝 t]
        fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)) := by
      filter_upwards [lt_mem_nhds ht.1] with s hs; exact (hasDerivAt_phiIntegrand hs).deriv
    exact ((hasDerivAt_phiIntegrand_deriv ht.1).congr_of_eventuallyEq
      hev).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have hev : deriv phiIntegrand =ᶠ[𝓝 t]
        fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)) := by
      filter_upwards [lt_mem_nhds ht.1] with s hs; exact (hasDerivAt_phiIntegrand hs).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one,
        ((hasDerivAt_phiIntegrand_deriv ht.1).congr_of_eventuallyEq hev).deriv]
    have hnn := phiIntegrand_nonneg t
    have hpoly : 0 ≤ -4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1 := by
      -- On `0 < t < 93/100`, `10t^2 + 6t + 1 - 4t^3(t^2 + 3t + 1)` is decreasing and `> 0` at
      -- `93/100`
      have h1 : t ≤ 93 / 100 := le_of_lt ht.2
      have h0 : 0 ≤ t := le_of_lt ht.1
      set u := t
      set v := (93 / 100 : ℝ) - t
      have hu : 0 ≤ u := h0
      have hv : 0 ≤ v := by dsimp [v]; linarith
      -- Exact degree-5 Bernstein expansion on `[0, 93/100]`
      set U : ℝ := 100 * t
      set V : ℝ := 93 - 100 * t
      have hU : 0 ≤ U := by dsimp [U]; linarith
      have hV : 0 ≤ V := by dsimp [V]; linarith
      have hbern : (17392209232500000000 : ℝ) *
          (-4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1) =
          2500000000 * V ^ 5 + 26450000000 * U * V ^ 4 + 102422500000 * U ^ 2 * V ^ 3 +
          165523930000 * U ^ 3 * V ^ 2 + 94638799700 * U ^ 4 * V + 630486007 * U ^ 5 := by
        dsimp [U, V]; ring
      have hnn : 0 ≤ 2500000000 * V ^ 5 + 26450000000 * U * V ^ 4 + 102422500000 * U ^ 2 * V ^ 3 +
          165523930000 * U ^ 3 * V ^ 2 + 94638799700 * U ^ 4 * V + 630486007 * U ^ 5 := by
            positivity
      linarith
    have hden : 0 < t ^ 4 * (1 + t) ^ 4 := by have := ht.1; positivity
    exact mul_nonneg hnn (div_nonneg hpoly (le_of_lt hden))

lemma phiIntegrand_deriv_antitoneOn :
    AntitoneOn (fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)))
      (Ici (94 / 100)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (94 / 100))
  · intro t ht
    have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
    exact (hasDerivAt_phiIntegrand_deriv ht0).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    exact (hasDerivAt_phiIntegrand_deriv ht0).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_gt : 94 / 100 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    rw [(hasDerivAt_phiIntegrand_deriv ht0).deriv]
    have hnn := phiIntegrand_nonneg t
    have hpoly : -4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1 ≤ 0 := by
      set U : ℝ := 100 * t - 94
      have hU : 0 ≤ U := by dsimp [U]; linarith
      have hray : (2500000000 : ℝ) * (-(-4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t +
        1)) =
          377349024 + 1032155280 * U + 24530640 * U ^ 2 + 211160 * U ^ 3 + 770 * U ^ 4 + U ^ 5 := by
        dsimp [U]; ring
      have hpos : 0 ≤ 377349024 + 1032155280 * U + 24530640 * U ^ 2 + 211160 * U ^ 3 + 770 * U ^ 4 +
        U ^ 5 := by
        positivity
      linarith
    have hden : 0 < t ^ 4 * (1 + t) ^ 4 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hnn (div_nonpos_of_nonpos_of_nonneg hpoly (le_of_lt hden))

lemma integral_le_trapezoid {a b : ℝ} (hab : a ≤ b)
    (ha0 : 0 ≤ a) (hb93 : b ≤ 93 / 100) :
    ∫ t in a..b, phiIntegrand t ≤ (phiIntegrand a + phiIntegrand b) / 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let L : ℝ → ℝ := fun t => phiIntegrand a + (phiIntegrand b - phiIntegrand a) * ((t - a) / (b - a))
  have hle : ∀ t ∈ Icc a b, phiIntegrand t ≤ L t := by
    intro t ht
    set s : ℝ := (t - a) / (b - a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hba)
    have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one hba]; linarith [ht.2]
    have hcomb : (1 - s) * a + s * b = t := by dsimp [s]; field_simp [hba.ne']; ring
    have hc := phiIntegrand_convexOn.2 ⟨ha0, le_trans hab hb93⟩ ⟨le_trans ha0 hab,
      hb93⟩ hs1 hs0 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have hrew : (1 - s) * phiIntegrand a + s * phiIntegrand b = L t := by dsimp [L, s]; ring
    linarith
  have hL_cont : Continuous L := by unfold L; fun_prop
  have hint_le : ∫ t in a..b, phiIntegrand t ≤ ∫ t in a..b, L t :=
    intervalIntegral.integral_mono_on hab (continuous_phiIntegrand.intervalIntegrable a b)
      (hL_cont.intervalIntegrable a b) hle
  have hL_int : ∫ t in a..b, L t = (phiIntegrand a + phiIntegrand b) / 2 * (b - a) := by
    let F : ℝ → ℝ := fun t => phiIntegrand a * t + (phiIntegrand b - phiIntegrand a) / (2 * (b -
      a)) * (t - a) ^ 2
    have hF : ∀ t ∈ uIcc a b, HasDerivAt F (L t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => phiIntegrand a * s) (phiIntegrand a) t := by
        simpa using (hasDerivAt_id t).const_mul (phiIntegrand a)
      have h2 : HasDerivAt (fun s => (s - a) ^ 2) (2 * (t - a)) t := by
        simpa [Pi.pow_def, pow_one] using ((hasDerivAt_id t).sub_const a).pow 2
      convert h1.add (h2.const_mul ((phiIntegrand b - phiIntegrand a) / (2 * (b - a)))) using 1
      dsimp [L]; field_simp [hba.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hL_cont.intervalIntegrable a b)]
    dsimp [F]
    field_simp [hba.ne']; ring
  linarith

lemma integral_le_midpoint {a b : ℝ} (hab : a ≤ b) (ha94 : 94 / 100 ≤ a) :
    ∫ t in a..b, phiIntegrand t ≤ phiIntegrand ((a + b) / 2) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set m : ℝ := (a + b) / 2
  have hm94 : 94 / 100 ≤ m := by dsimp [m]; linarith
  set d : ℝ := phiIntegrand m * ((2 * m ^ 2 + 4 * m + 1) / (m ^ 2 * (1 + m) ^ 2))
  let T : ℝ → ℝ := fun t => phiIntegrand m + d * (t - m)
  have hle : ∀ t ∈ Icc a b, phiIntegrand t ≤ T t := by
    intro t ht
    rcases lt_trichotomy t m with htm | rfl | hmt
    · have hcont : ContinuousOn phiIntegrand (Icc t m) := continuous_phiIntegrand.continuousOn
      have hdiff : ∀ s ∈ Ioo t m, HasDerivAt phiIntegrand
          (phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2))) s :=
        fun s hs => hasDerivAt_phiIntegrand (by linarith [ht.1, hs.1])
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope phiIntegrand _ htm hcont hdiff
      have hanti : d ≤ phiIntegrand ξ * ((2 * ξ ^ 2 + 4 * ξ + 1) / (ξ ^ 2 * (1 + ξ) ^ 2)) :=
        phiIntegrand_deriv_antitoneOn (mem_Ici.mpr (by linarith [ha94, ht.1,
          hξ.1])) hm94 (le_of_lt hξ.2)
      rw [hmvt, le_div_iff₀ (sub_pos.mpr htm)] at hanti
      dsimp [T]; linarith
    · simp [T]
    · have hcont : ContinuousOn phiIntegrand (Icc m t) := continuous_phiIntegrand.continuousOn
      have hdiff : ∀ s ∈ Ioo m t, HasDerivAt phiIntegrand
          (phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2))) s :=
        fun s hs => hasDerivAt_phiIntegrand (by linarith [hm94, hs.1])
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope phiIntegrand _ hmt hcont hdiff
      have hanti : phiIntegrand ξ * ((2 * ξ ^ 2 + 4 * ξ + 1) / (ξ ^ 2 * (1 + ξ) ^ 2)) ≤ d :=
        phiIntegrand_deriv_antitoneOn hm94 (mem_Ici.mpr (by linarith [hm94, hξ.1])) (le_of_lt hξ.1)
      rw [hmvt, div_le_iff₀ (sub_pos.mpr hmt)] at hanti
      dsimp [T]; linarith
  have hT_cont : Continuous T := by unfold T; fun_prop
  have hint_le : ∫ t in a..b, phiIntegrand t ≤ ∫ t in a..b, T t :=
    intervalIntegral.integral_mono_on hab (continuous_phiIntegrand.intervalIntegrable a b)
      (hT_cont.intervalIntegrable a b) hle
  have hT_int : ∫ t in a..b, T t = phiIntegrand m * (b - a) := by
    let F : ℝ → ℝ := fun t => phiIntegrand m * t + d / 2 * (t - m) ^ 2
    have hF : ∀ t ∈ uIcc a b, HasDerivAt F (T t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => phiIntegrand m * s) (phiIntegrand m) t := by
        simpa using (hasDerivAt_id t).const_mul (phiIntegrand m)
      have h2 : HasDerivAt (fun s => (s - m) ^ 2) (2 * (t - m)) t := by
        simpa [Pi.pow_def, pow_one] using ((hasDerivAt_id t).sub_const m).pow 2
      convert h1.add (h2.const_mul (d / 2)) using 1
      dsimp [T]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hT_cont.intervalIntegrable a b)]
    dsimp [F, m]; ring
  linarith

lemma integral_le_right {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) :
    ∫ t in a..b, phiIntegrand t ≤ phiIntegrand b * (b - a) := by
  have hle : ∀ t ∈ Icc a b, phiIntegrand t ≤ phiIntegrand b :=
    fun t ht => phiIntegrand_monoOn (le_trans ha0 ht.1) (le_trans ha0 hab) ht.2
  have h : ∫ t in a..b, phiIntegrand t ≤ ∫ _ in a..b, phiIntegrand b :=
    intervalIntegral.integral_mono_on hab (continuous_phiIntegrand.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

private lemma integral_trap_rat (qa qb : ℚ) (ca cb : ℕ) (a b : ℝ)
    (ha : (qa : ℝ) = a) (hb : (qb : ℝ) = b)
    (hab : qa ≤ qb) (ha0 : 0 ≤ qa) (hb93 : qb ≤ 93 / 100)
    (hca : phiRatUb qa ≤ (ca : ℚ) / 1000000) (hcb : phiRatUb qb ≤ (cb : ℚ) / 1000000) :
    ∫ t in a..b, phiIntegrand t ≤
      (((ca : ℝ) / 1000000) + ((cb : ℝ) / 1000000)) / 2 * (b - a) := by
  rw [← ha, ← hb]
  have hab' : (qa : ℝ) ≤ (qb : ℝ) := (Rat.cast_le (K := ℝ)).mpr hab
  have ha0' : (0 : ℝ) ≤ (qa : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr ha0; simpa using this
  have hb93' : (qb : ℝ) ≤ 93 / 100 := by
    have := (Rat.cast_le (K := ℝ)).mpr hb93; push_cast at this; exact this
  have ht := integral_le_trapezoid hab' ha0' hb93'
  have h1 : phiIntegrand (qa : ℝ) ≤ (ca : ℝ) / 1000000 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hca; push_cast at hq
    exact le_trans (phiIntegrand_le_phiRatUb qa) hq
  have h2 : phiIntegrand (qb : ℝ) ≤ (cb : ℝ) / 1000000 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hcb; push_cast at hq
    exact le_trans (phiIntegrand_le_phiRatUb qb) hq
  have hdiff : 0 ≤ (qb : ℝ) - (qa : ℝ) := sub_nonneg.mpr hab'
  nlinarith

private lemma integral_mid_rat (qa qb : ℚ) (cm : ℕ) (a b : ℝ)
    (ha : (qa : ℝ) = a) (hb : (qb : ℝ) = b)
    (hab : qa ≤ qb) (ha94 : 94 / 100 ≤ qa)
    (hcm : phiRatUb ((qa + qb) / 2) ≤ (cm : ℚ) / 1000000) :
    ∫ t in a..b, phiIntegrand t ≤
      ((cm : ℝ) / 1000000) * (b - a) := by
  rw [← ha, ← hb]
  have hab' : (qa : ℝ) ≤ (qb : ℝ) := (Rat.cast_le (K := ℝ)).mpr hab
  have ha94' : (94 / 100 : ℝ) ≤ (qa : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr ha94; push_cast at this; exact this
  have hm := integral_le_midpoint hab' ha94'
  have hq_cast : (((qa + qb) / 2 : ℚ) : ℝ) = ((qa : ℝ) + (qb : ℝ)) / 2 := by push_cast; ring
  have h1 : phiIntegrand (((qa : ℝ) + (qb : ℝ)) / 2) ≤ (cm : ℝ) / 1000000 := by
    rw [← hq_cast]
    have hq := (Rat.cast_le (K := ℝ)).mpr hcm; push_cast at hq
    exact le_trans (phiIntegrand_le_phiRatUb ((qa + qb) / 2)) hq
  have hdiff : 0 ≤ (qb : ℝ) - (qa : ℝ) := sub_nonneg.mpr hab'
  nlinarith

private lemma integral_phi_part1 :
    ∫ t in (0 : ℝ)..(53 / 100 : ℝ), phiIntegrand t ≤ 5163 / 1250000 := by
  have hp0  : phiRatUb (0 : ℚ) ≤ (0 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp1  : phiRatUb (13 / 100 : ℚ) ≤ (24 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp2  : phiRatUb (17 / 100 : ℚ) ≤ (161 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp3  : phiRatUb (21 / 100 : ℚ) ≤ (618 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp4  : phiRatUb (1 / 4 : ℚ) ≤ (1659 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp5  : phiRatUb (29 / 100 : ℚ) ≤ (3512 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp6  : phiRatUb (33 / 100 : ℚ) ≤ (6323 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp7  : phiRatUb (37 / 100 : ℚ) ≤ (10154 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp8  : phiRatUb (41 / 100 : ℚ) ≤ (15000 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp9  : phiRatUb (9 / 20 : ℚ) ≤ (20807 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp10 : phiRatUb (49 / 100 : ℚ) ≤ (27493 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp11 : phiRatUb (53 / 100 : ℚ) ≤ (34964 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have ht0  :=
    integral_trap_rat 0 (13 / 100) 0 24 (0 : ℝ) (13 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp0 hp1
  have ht1  :=
    integral_trap_rat (13 / 100) (17 / 100) 24 161 (13 / 100 : ℝ) (17 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp1 hp2
  have ht2  :=
    integral_trap_rat (17 / 100) (21 / 100) 161 618 (17 / 100 : ℝ) (21 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp2 hp3
  have ht3  :=
    integral_trap_rat (21 / 100) (1 / 4) 618 1659 (21 / 100 : ℝ) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp3 hp4
  have ht4  :=
    integral_trap_rat (1 / 4) (29 / 100) 1659 3512 (1 / 4 : ℝ) (29 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5
  have ht5  :=
    integral_trap_rat (29 / 100) (33 / 100) 3512 6323 (29 / 100 : ℝ) (33 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6
  have ht6  :=
    integral_trap_rat (33 / 100) (37 / 100) 6323 10154 (33 / 100 : ℝ) (37 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7
  have ht7  :=
    integral_trap_rat (37 / 100) (41 / 100) 10154 15000 (37 / 100 : ℝ) (41 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp7 hp8
  have ht8  :=
    integral_trap_rat (41 / 100) (9 / 20) 15000 20807 (41 / 100 : ℝ) (9 / 20) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp8 hp9
  have ht9  :=
    integral_trap_rat (9 / 20) (49 / 100) 20807 27493 (9 / 20 : ℝ) (49 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp9 hp10
  have ht10 :=
    integral_trap_rat (49 / 100) (53 / 100) 27493 34964 (49 / 100 : ℝ) (53 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp10 hp11
  have hs1  : ∫ t in (0 : ℝ)..(17 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(13 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (13 / 100 : ℝ)..(17 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs2  : ∫ t in (0 : ℝ)..(21 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(17 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (17 / 100 : ℝ)..(21 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs3  : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(21 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (21 / 100 : ℝ)..(1 / 4 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs4  : ∫ t in (0 : ℝ)..(29 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
    phiIntegrand t) + (∫ t in (1 / 4 : ℝ)..(29 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs5  : ∫ t in (0 : ℝ)..(33 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(29 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (29 / 100 : ℝ)..(33 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs6  : ∫ t in (0 : ℝ)..(37 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(33 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (33 / 100 : ℝ)..(37 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs7  : ∫ t in (0 : ℝ)..(41 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(37 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (37 / 100 : ℝ)..(41 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs8  : ∫ t in (0 : ℝ)..(9 / 20 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(41 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (41 / 100 : ℝ)..(9 / 20 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs9  : ∫ t in (0 : ℝ)..(49 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(9 / 20 : ℝ),
    phiIntegrand t) + (∫ t in (9 / 20 : ℝ)..(49 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs10 : ∫ t in (0 : ℝ)..(53 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(49 / 100 : ℝ),
    phiIntegrand t) + (∫ t in (49 / 100 : ℝ)..(53 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  linarith

private lemma integral_phi_part2 :
    ∫ t in (53 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t ≤ 1703179 / 50000000 := by
  have hp11 : phiRatUb (53 / 100 : ℚ) ≤ (34964 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp12 : phiRatUb (57 / 100 : ℚ) ≤ (43119 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp13 : phiRatUb (61 / 100 : ℚ) ≤ (51857 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp14 : phiRatUb (13 / 20 : ℚ) ≤ (61084 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp15 : phiRatUb (69 / 100 : ℚ) ≤ (70712 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp16 : phiRatUb (73 / 100 : ℚ) ≤ (80662 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp17 : phiRatUb (77 / 100 : ℚ) ≤ (90862 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp18 : phiRatUb (81 / 100 : ℚ) ≤ (101249 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp19 : phiRatUb (17 / 20 : ℚ) ≤ (111768 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp20 : phiRatUb (89 / 100 : ℚ) ≤ (122369 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp21 : phiRatUb (93 / 100 : ℚ) ≤ (133013 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have ht11 :=
    integral_trap_rat (53 / 100) (57 / 100) 34964 43119 (53 / 100 : ℝ) (57 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp11 hp12
  have ht12 :=
    integral_trap_rat (57 / 100) (61 / 100) 43119 51857 (57 / 100 : ℝ) (61 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp12 hp13
  have ht13 :=
    integral_trap_rat (61 / 100) (13 / 20) 51857 61084 (61 / 100 : ℝ) (13 / 20) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp13 hp14
  have ht14 :=
    integral_trap_rat (13 / 20) (69 / 100) 61084 70712 (13 / 20 : ℝ) (69 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp14 hp15
  have ht15 :=
    integral_trap_rat (69 / 100) (73 / 100) 70712 80662 (69 / 100 : ℝ) (73 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp15 hp16
  have ht16 :=
    integral_trap_rat (73 / 100) (77 / 100) 80662 90862 (73 / 100 : ℝ) (77 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp16 hp17
  have ht17 :=
    integral_trap_rat (77 / 100) (81 / 100) 90862 101249 (77 / 100 : ℝ) (81 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp17 hp18
  have ht18 :=
    integral_trap_rat (81 / 100) (17 / 20) 101249 111768 (81 / 100 : ℝ) (17 / 20) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp18 hp19
  have ht19 :=
    integral_trap_rat (17 / 20) (89 / 100) 111768 122369 (17 / 20 : ℝ) (89 / 100) (by norm_num) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) hp19 hp20
  have ht20 :=
    integral_trap_rat (89 / 100) (93 / 100) 122369 133013 (89 / 100 : ℝ) (93 / 100) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp20 hp21
  have hr_mid : ∫ t in (93 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t ≤
      ((135676 : ℝ) / 1000000) * ((47 / 50 : ℝ) - (93 / 100 : ℝ)) := by
    have h := integral_le_right (a := (93 / 100 : ℝ)) (b :=
      (47 / 50 : ℝ)) (by norm_num) (by norm_num)
    have hq_ub : phiRatUb (47 / 50 : ℚ) ≤ (135676 : ℚ) / 1000000 := by norm_num [phiRatUb,
      expTaylor8]
    have hq_r := (Rat.cast_le (K := ℝ)).mpr hq_ub; push_cast at hq_r
    have h1 : phiIntegrand ((47 / 50 : ℚ) : ℝ) ≤ (135676 : ℝ) / 1000000 :=
      le_trans (phiIntegrand_le_phiRatUb (47 / 50)) hq_r
    have hq : ((47 / 50 : ℚ) : ℝ) = (47 / 50 : ℝ) := by norm_num
    rw [hq] at h1
    nlinarith
  have hs12 : ∫ t in (53 / 100 : ℝ)..(61 / 100 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(57 / 100 : ℝ), phiIntegrand t) +
    (∫ t in (57 / 100 : ℝ)..(61 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs13 : ∫ t in (53 / 100 : ℝ)..(13 / 20 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(61 / 100 : ℝ), phiIntegrand t) + (∫ t in (61 / 100 : ℝ)..(13 / 20 : ℝ),
    phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs14 : ∫ t in (53 / 100 : ℝ)..(69 / 100 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(13 / 20 : ℝ), phiIntegrand t) + (∫ t in (13 / 20 : ℝ)..(69 / 100 : ℝ),
    phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs15 : ∫ t in (53 / 100 : ℝ)..(73 / 100 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(69 / 100 : ℝ), phiIntegrand t) +
    (∫ t in (69 / 100 : ℝ)..(73 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs16 : ∫ t in (53 / 100 : ℝ)..(77 / 100 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(73 / 100 : ℝ), phiIntegrand t) +
    (∫ t in (73 / 100 : ℝ)..(77 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs17 : ∫ t in (53 / 100 : ℝ)..(81 / 100 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(77 / 100 : ℝ), phiIntegrand t) +
    (∫ t in (77 / 100 : ℝ)..(81 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs18 : ∫ t in (53 / 100 : ℝ)..(17 / 20 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(81 / 100 : ℝ), phiIntegrand t) + (∫ t in (81 / 100 : ℝ)..(17 / 20 : ℝ),
    phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs19 : ∫ t in (53 / 100 : ℝ)..(89 / 100 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(17 / 20 : ℝ), phiIntegrand t) + (∫ t in (17 / 20 : ℝ)..(89 / 100 : ℝ),
    phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs20 : ∫ t in (53 / 100 : ℝ)..(93 / 100 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(89 / 100 : ℝ), phiIntegrand t) +
    (∫ t in (89 / 100 : ℝ)..(93 / 100 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs21 : ∫ t in (53 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t =
    (∫ t in (53 / 100 : ℝ)..(93 / 100 : ℝ), phiIntegrand t) + (∫ t in (93 / 100 : ℝ)..(47 / 50 : ℝ),
    phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  linarith

private lemma integral_phi_part3 :
    ∫ t in (47 / 50 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t ≤ 6734737299 / 40000000000 := by
  have hm0 :=
    integral_mid_rat (47 / 50) (82563 / 80000) 147921 (47 / 50 : ℝ) (82563 / 80000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm1 :=
    integral_mid_rat (82563 / 80000) (44963 / 40000) 172231 (82563 / 80000 : ℝ) (44963 / 40000) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm2 :=
    integral_mid_rat (44963 / 40000) (97289 / 80000) 196088 (44963 / 40000 : ℝ) (97289 / 80000) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm3 :=
    integral_mid_rat (97289 / 80000) (26163 / 20000) 219312 (97289 / 80000 : ℝ) (26163 / 20000) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm4 :=
    integral_mid_rat (26163 / 20000) (22403 / 16000) 241791 (26163 / 20000 : ℝ) (22403 / 16000) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm5 :=
    integral_mid_rat (22403 / 16000) (59689 / 40000) 263460 (22403 / 16000 : ℝ) (59689 / 40000) (by
    norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm6 :=
    integral_mid_rat (59689 / 40000) (126741 / 80000) 284285 (59689 / 40000 : ℝ) (126741 / 80000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm7 :=
    integral_mid_rat (126741 / 80000) (16763 / 10000) 304258 (126741 / 80000 : ℝ) (16763 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hs23 : ∫ t in (47 / 50 : ℝ)..(44963 / 40000 : ℝ), phiIntegrand t =
    (∫ t in (47 / 50 : ℝ)..(82563 / 80000 : ℝ), phiIntegrand t) +
    (∫ t in (82563 / 80000 : ℝ)..(44963 / 40000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs24 : ∫ t in (47 / 50 : ℝ)..(97289 / 80000 : ℝ), phiIntegrand t =
    (∫ t in (47 / 50 : ℝ)..(44963 / 40000 : ℝ), phiIntegrand t) +
    (∫ t in (44963 / 40000 : ℝ)..(97289 / 80000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs25 : ∫ t in (47 / 50 : ℝ)..(26163 / 20000 : ℝ), phiIntegrand t =
    (∫ t in (47 / 50 : ℝ)..(97289 / 80000 : ℝ), phiIntegrand t) +
    (∫ t in (97289 / 80000 : ℝ)..(26163 / 20000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs26 : ∫ t in (47 / 50 : ℝ)..(22403 / 16000 : ℝ), phiIntegrand t =
    (∫ t in (47 / 50 : ℝ)..(26163 / 20000 : ℝ), phiIntegrand t) +
    (∫ t in (26163 / 20000 : ℝ)..(22403 / 16000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs27 : ∫ t in (47 / 50 : ℝ)..(59689 / 40000 : ℝ), phiIntegrand t =
    (∫ t in (47 / 50 : ℝ)..(22403 / 16000 : ℝ), phiIntegrand t) +
    (∫ t in (22403 / 16000 : ℝ)..(59689 / 40000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs28 : ∫ t in (47 / 50 : ℝ)..(126741 / 80000 : ℝ), phiIntegrand t =
    (∫ t in (47 / 50 : ℝ)..(59689 / 40000 : ℝ), phiIntegrand t) +
    (∫ t in (59689 / 40000 : ℝ)..(126741 / 80000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs29 : ∫ t in (47 / 50 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t =
    (∫ t in (47 / 50 : ℝ)..(126741 / 80000 : ℝ), phiIntegrand t) +
    (∫ t in (126741 / 80000 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _
    _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  linarith

/-- **Unconditional Proof of `g(21/20) > 591/2000`** (via 30-interval rational convexity/concavity
    integration of `phiIntegrand` on `[0, 16763/10000]`; zero Euler constant, zero DLMF). -/
theorem g_fn_lambda_gt : (591 / 2000 : ℝ) < gFn (21 / 20) := by
  -- Step 1: `x ↦ Phi x - (20/41) D(x)` is strictly increasing on `(0, x(21/20)]`
  have hx0_lt : (16763 / 10000 : ℝ) < xOfR (21 / 20) := by
    have h1 : xOfR (rOfX (16763 / 10000)) = 16763 / 10000 := xOfR_rOfX (by norm_num)
    rw [← h1]
    apply xOfR_strictMonoOn (by unfold rOfX; norm_num) (by norm_num)
    unfold rOfX; norm_num
  let Q : ℝ → ℝ := fun x => Phi x - (20 / 41 : ℝ) * DFn x
  have hQ_deriv : ∀ x ∈ Ioo (0 : ℝ) (xOfR (21 / 20)),
      HasDerivAt Q (AFn x - (20 / 41 : ℝ) * (x / (1 + x))) x :=
    fun x hx =>
      (hasDerivAt_Phi hx.1).sub ((hasDerivAt_D_fn (by linarith [hx.1])).const_mul (20 / 41))
  have hQ_mono : StrictMonoOn Q (Icc (16763 / 10000) (xOfR (21 / 20))) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (hasDerivAt_Phi (by linarith [hx.1])).sub
        ((hasDerivAt_D_fn (by linarith [hx.1])).const_mul (20 / 41))
          |>.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [(hQ_deriv x ⟨hx0, hx.2⟩).deriv]
      unfold AFn
      have hr_le : rOfX x ≤ 21 / 20 := by
        rw [← rOfX_xOfR (r := (21 / 20 : ℝ)) (by norm_num)]
        exact rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (xOfR_nonneg (by norm_num)) (le_of_lt
          hx.2)
      -- `(x/(1+x)) * exp(-β) = (1 + β) * exp(-β) * (r/(1+r)) < r/(1+r) ≤ 21/41`
      have h1eb : (1 + beta x) * Real.exp (-beta x) < 1 := by
        have hb : 0 < beta x := by unfold beta; positivity
        have h := exp_neg_lt_inv_one_add hb
        have hpos : 0 < 1 + beta x := by linarith
        have := mul_lt_mul_of_pos_left h hpos
        rwa [mul_one_div_cancel hpos.ne'] at this
      have hfac_eq : x / (1 + x) * Real.exp (-beta x) =
          (1 + beta x) * Real.exp (-beta x) * (rOfX x / (1 + rOfX x)) := by
        unfold beta rOfX
        have h1 : (1 + x : ℝ) ≠ 0 := by linarith
        have h2 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
        field_simp [hx0.ne', h1, h2]; ring
      have hfrac_le : rOfX x / (1 + rOfX x) ≤ 21 / 41 := by
        have hr0 : 0 < rOfX x := by unfold rOfX; positivity
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hrfrac_pos : 0 < rOfX x / (1 + rOfX x) := by unfold rOfX; positivity
      have hlt1 : x / (1 + x) * Real.exp (-beta x) < 21 / 41 := by
        rw [hfac_eq]
        calc (1 + beta x) * Real.exp (-beta x) * (rOfX x / (1 + rOfX x))
            < 1 * (rOfX x / (1 + rOfX x)) := mul_lt_mul_of_pos_right h1eb hrfrac_pos
          _ = rOfX x / (1 + rOfX x) := one_mul _
          _ ≤ 21 / 41 := hfrac_le
      have hrew : x / (1 + x) - (x / (1 + x)) ^ 2 * Real.exp (-beta x) -
          (20 / 41 : ℝ) * (x / (1 + x)) =
          (x / (1 + x)) * (21 / 41 - (x / (1 + x)) * Real.exp (-beta x)) := by ring
      rw [hrew]
      exact mul_pos (by positivity) (by linarith)
  have hg_gt_Q : 2 * Q (16763 / 10000) < gFn (21 / 20) := by
    have hlt :=
      hQ_mono (left_mem_Icc.mpr (le_of_lt hx0_lt)) (right_mem_Icc.mpr (le_of_lt hx0_lt)) hx0_lt
    have hglam : gFn (21 / 20) = 2 * Q (xOfR (21 / 20)) := by
      unfold gFn Q; ring
    linarith
  -- Step 2: Combine the 3 exact rational integral parts
  have h1 := integral_phi_part1
  have h2 := integral_phi_part2
  have h3 := integral_phi_part3
  have ha1 : ∫ t in (0 : ℝ)..(47 / 50 : ℝ), phiIntegrand t =
      (∫ t in (0 : ℝ)..(53 / 100 : ℝ), phiIntegrand t) +
      (∫ t in (53 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_phiIntegrand.intervalIntegrable _ _)
      (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have ha2 : ∫ t in (0 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t =
      (∫ t in (0 : ℝ)..(47 / 50 : ℝ), phiIntegrand t) +
      (∫ t in (47 / 50 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_phiIntegrand.intervalIntegrable _ _)
      (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hQ_eval : Q (16763 / 10000) =
      (21 / 41 : ℝ) * (16763 / 10000 - Real.log (26763 / 10000)) -
        ∫ t in (0 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t := by
    unfold Q Phi DFn
    have hrew : (1 + 16763 / 10000 : ℝ) = 26763 / 10000 := by norm_num
    rw [hrew]; ring
  have hlog_ub := log_26763_10000_lt
  linarith

/-- **Zhang Eq. (C.16):** For all `1/2 ≤ r ≤ 21/20`, `(7/20) r - 51/700 < g(r)`. -/
theorem zhang_C16 {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 21 / 20) :
    (7 / 20 : ℝ) * r - 51 / 700 < gFn r := by
  have hdiff : gFn (21 / 20) - gFn r ≤ (7 / 20 : ℝ) * (21 / 20 - r) := by
    rcases eq_or_lt_of_le hr2 with rfl | hlt
    · simp
    have hcont : ContinuousOn gFn (Icc r (21 / 20)) :=
      continuousOn_g_fn.mono (fun y hy => mem_Ici.mpr (by linarith [hy.1, hr1]))
    have hderiv : ∀ y ∈ Ioo r (21 / 20), HasDerivAt gFn (gDeriv y) y :=
      fun y hy => hasDerivAt_g_fn (by linarith [hy.1, hr1])
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope gFn gDeriv hlt hcont hderiv
    have hc3 := zhang_C3 (r := ξ) (by linarith [hξ.1]) (le_of_lt hξ.2)
    rw [hmvt, div_lt_iff₀ (sub_pos.mpr hlt)] at hc3
    linarith
  linarith [g_fn_lambda_gt]

/-- **Integrated Zhang Eq. (C.4):** For all `r ≥ 21/20`,
    `g(r) > 591/2000 + (14/9) log((1 + r)/(41/20)) + (647/360) (1/(1 + r) - 20/41)`. -/
theorem zhang_C4_integrated {r : ℝ} (hr : 21 / 20 ≤ r) :
    591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + r) / (41 / 20)) +
      (647 / 360 : ℝ) * (1 / (1 + r) - 20 / 41) < gFn r := by
  let L : ℝ → ℝ := fun y =>
    591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + y) / (41 / 20)) +
      (647 / 360 : ℝ) * (1 / (1 + y) - 20 / 41)
  have hL_lam : L (21 / 20) = 591 / 2000 := by
    dsimp [L]
    have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
    have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
    rw [h1, Real.log_one, h2]; ring
  have hL_deriv : ∀ y ∈ Ici (21 / 20 : ℝ),
      HasDerivAt L ((14 / 9 : ℝ) / (1 + y) - (647 / 360 : ℝ) / (1 + y) ^ 2) y := by
    intro y hy
    have h1 : 0 < 1 + y := by linarith [mem_Ici.mp hy]
    have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (41 / 20))) (1 / (1 + y)) y := by
      have hq : HasDerivAt (fun s => (1 + s) / (41 / 20)) (1 / (41 / 20)) y := by
        simpa using ((hasDerivAt_id y).const_add 1).div_const (41 / 20 : ℝ)
      convert hq.log (by positivity) using 1
      field_simp [h1.ne']
    have hinv : HasDerivAt (fun s => 1 / (1 + s) - 20 / 41) (-1 / (1 + y) ^ 2) y := by
      have hfun : (fun s : ℝ => 1 / (1 + s)) = (fun s => (1 + s)⁻¹) := funext fun s => one_div _
      have hr' : HasDerivAt (fun s => 1 / (1 + s)) (-1 / (1 + y) ^ 2) y := by
        rw [hfun]
        simpa [Pi.inv_def] using ((hasDerivAt_id y).const_add 1).inv h1.ne'
      exact hr'.sub_const (20 / 41 : ℝ)
    convert ((hlog.const_mul (14 / 9 : ℝ)).const_add (591 / 2000 : ℝ)).add
        (hinv.const_mul (647 / 360 : ℝ)) using 1
    ring
  have hmono : MonotoneOn (fun y => gFn y - L y) (Ici (21 / 20)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (21 / 20))
    · intro y hy
      exact ((hasDerivAt_g_fn (by linarith [mem_Ici.mp hy])).sub (hL_deriv y
        hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact ((hasDerivAt_g_fn (by linarith [mem_Ioi.mp hy])).sub
        (hL_deriv y (mem_Ici.mpr (le_of_lt (mem_Ioi.mp
          hy))))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy_ge : 21 / 20 ≤ y := le_of_lt (mem_Ioi.mp hy)
      rw [((hasDerivAt_g_fn (by linarith)).fun_sub (hL_deriv y hy_ge)).deriv]
      have := zhang_C4 (r := y) (by linarith)
      linarith
  have hge := hmono self_mem_Ici hr hr
  have hlam_pos : 0 < gFn (21 / 20) - L (21 / 20) := by
    rw [hL_lam]; linarith [g_fn_lambda_gt]
  have hpos : 0 < gFn r - L r := lt_of_lt_of_le hlam_pos hge
  dsimp only [L] at hpos
  linarith

/-! ### Section 3: Rational Bounds on `r u h'(x; u)` & All 23 Exact Bernstein/Ray Certificates -/

/-- Elementary rational upper bound on `r u h'(x; u)` using `e^{-β} > 0` and Zhang Eq. (B.7) `N =
1`. -/
noncomputable def ruhpEb0 (x : ℝ) : ℝ :=
  rOfX x * (x * (1 + x) / (x ^ 2 + x + 1)) *
    (x / (1 + x) + (x * (1 + x) / (x ^ 2 + x + 1)) *
      (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2)

/-- Elementary rational upper bound on `r u h'(x; u)` using cubic `e^{-β} > 1 - β + β^2/2 - β^3/6`.
-/
noncomputable def ruhpTay (x : ℝ) : ℝ :=
  rOfX x * (x * (1 + x) / (x ^ 2 + x + 1)) *
    (x / (1 + x) - (x / (1 + x)) ^ 2 *
      (1 - 1 / (x * (1 + x)) + (1 / (x * (1 + x))) ^ 2 / 2 - (1 / (x * (1 + x))) ^ 3 / 6) +
      (x * (1 + x) / (x ^ 2 + x + 1)) *
        (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2)

/-- Exact derivative of `ruhpTay` with respect to `x`. -/
noncomputable def dRuhpTay (x : ℝ) : ℝ :=
  x * (22 * x ^ 13 + 258 * x ^ 12 + 1463 * x ^ 11 + 5193 * x ^ 10 + 12660 * x ^ 9 +
    22179 * x ^ 8 + 28594 * x ^ 7 + 27265 * x ^ 6 + 18769 * x ^ 5 + 8594 * x ^ 4 +
    2024 * x ^ 3 - 64 * x ^ 2 - 80 * x + 32) /
    (6 * (1 + x) ^ 6 * (2 + x) ^ 4 * (x ^ 2 + x + 1) ^ 3)

/-- Degree-6 Taylor upper bound for `(1/2) log(1 + r(x)^2)` near `r = 0`. -/
noncomputable def rhsTay (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (rOfX x ^ 2 - rOfX x ^ 4 / 2 + rOfX x ^ 6 / 3)

/-- Tangent upper bound for `(1/2) log(1 + r(x)^2)` at `r^2 = 1/2`. -/
noncomputable def rhsTanHalf (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (811 / 2000 + (2 / 3 : ℝ) * (rOfX x ^ 2 - 1 / 2))

/-- Tangent upper bound for `(1/2) log(1 + r(x)^2)` at `r^2 = 1`. -/
noncomputable def rhsTanOne (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1733 / 2500 + (1 / 2 : ℝ) * (rOfX x ^ 2 - 1))

/-- Rational derivative formula for the Piece-3 auxiliary gap function `f3Fn k α`. -/
noncomputable def dF3Rat (k α x : ℝ) : ℝ :=
  (k / 2) * ((14 / 9 : ℝ) / (1 + rOfX x) - (647 / 360 : ℝ) / (1 + rOfX x) ^ 2) *
    (x * (x + 2) / (1 + x) ^ 2) -
  α * dRuhpTay x -
  rOfX x * (x * (x + 2) / (1 + x) ^ 2) / (1 + rOfX x ^ 2)

/-- Rational lower-bound surrogate for `f3Fn 3 (29/100)` on a subinterval `[ra, rb]`. -/
noncomputable def f3MidRat (ra rb la lb ym lym x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (591 / 2000 + (14 / 9 : ℝ) * (la + (lb - la) * (rOfX x - ra) / (rb - ra) -
    7179 / 10000) +
    (647 / 360 : ℝ) * (1 / (1 + rOfX x) - 20 / 41)) -
  (29 / 100 : ℝ) * ruhpTay x -
  (1 / 2 : ℝ) * (lym + (rOfX x ^ 2 - ym) / (1 + ym))

lemma ru_hDeriv_lt_ruhpEb0 {x : ℝ} (hx : 0 < x) :
    rOfX x * uOfR (rOfX x) * hDeriv x (uOfR (rOfX x)) < ruhpEb0 x := by
  rw [uOfR_eq_of_x (le_of_lt hx)]
  unfold hDeriv AFn BFn ruhpEb0
  have hr : 0 < rOfX x := by unfold rOfX; positivity
  have hu : 0 < x * (1 + x) / (x ^ 2 + x + 1) := by
    have : 0 < x ^ 2 + x + 1 := by nlinarith
    positivity
  apply mul_lt_mul_of_pos_left _ (mul_pos hr hu)
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hB_rew : (x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x)) =
      (x / (1 + x) - Real.log (1 + x)) / x ^ 2 := by
    field_simp [hx.ne', h1]
  rw [hB_rew]
  have hlog := log_one_add_gt_w3 hx
  have hexp : 0 < (x / (1 + x)) ^ 2 * Real.exp (-beta x) := by positivity
  have hB_lt : (x / (1 + x) - Real.log (1 + x)) / x ^ 2 <
      (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hu_lt := mul_lt_mul_of_pos_left hB_lt hu
  have hassoc : x * (1 + x) / (x ^ 2 + x + 1) *
      (x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2 =
    x * (1 + x) / (x ^ 2 + x + 1) *
      ((x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2) := by ring
  linarith

lemma ru_hDeriv_lt_ruhpTay {x : ℝ} (hx : 0 < x) :
    rOfX x * uOfR (rOfX x) * hDeriv x (uOfR (rOfX x)) < ruhpTay x := by
  rw [uOfR_eq_of_x (le_of_lt hx)]
  unfold hDeriv AFn BFn ruhpTay beta
  have hr : 0 < rOfX x := by unfold rOfX; positivity
  have hu : 0 < x * (1 + x) / (x ^ 2 + x + 1) := by
    have : 0 < x ^ 2 + x + 1 := by nlinarith
    positivity
  apply mul_lt_mul_of_pos_left _ (mul_pos hr hu)
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hB_rew : (x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x)) =
      (x / (1 + x) - Real.log (1 + x)) / x ^ 2 := by
    field_simp [hx.ne', h1]
  rw [hB_rew]
  have hlog := log_one_add_gt_w3 hx
  have hb_pos : 0 < 1 / (x * (1 + x)) := by positivity
  have hexp := exp_neg_gt_cubic hb_pos
  have hsq : 0 < (x / (1 + x)) ^ 2 := by positivity
  have hE_lt : (x / (1 + x)) ^ 2 * (1 - 1 / (x * (1 + x)) + (1 / (x * (1 + x))) ^ 2 / 2 -
      (1 / (x * (1 + x))) ^ 3 / 6) <
      (x / (1 + x)) ^ 2 * Real.exp (-(1 / (x * (1 + x)))) :=
    mul_lt_mul_of_pos_left hexp hsq
  have hB_lt : (x / (1 + x) - Real.log (1 + x)) / x ^ 2 <
      (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hu_lt := mul_lt_mul_of_pos_left hB_lt hu
  have hassoc : x * (1 + x) / (x ^ 2 + x + 1) *
      (x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2 =
    x * (1 + x) / (x ^ 2 + x + 1) *
      ((x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2) := by ring
  linarith

lemma ruhpTay_eq_rat {x : ℝ} (hx : 0 < x) :
    ruhpTay x =
      x ^ 2 * (6 * x ^ 10 + 56 * x ^ 9 + 234 * x ^ 8 + 567 * x ^ 7 + 874 * x ^ 6 +
        889 * x ^ 5 + 586 * x ^ 4 + 213 * x ^ 3 + 14 * x ^ 2 - 4 * x + 8) /
        (6 * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
  unfold ruhpTay rOfX
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [hx.ne', h1, h2, h3]
  ring

lemma hasDerivAt_ruhpTay {x : ℝ} (hx : 0 < x) :
    HasDerivAt ruhpTay (dRuhpTay x) x := by
  have hev : ruhpTay =ᶠ[𝓝 x] fun t =>
      t ^ 2 * (6 * t ^ 10 + 56 * t ^ 9 + 234 * t ^ 8 + 567 * t ^ 7 + 874 * t ^ 6 +
        889 * t ^ 5 + 586 * t ^ 4 + 213 * t ^ 3 + 14 * t ^ 2 - 4 * t + 8) /
        (6 * (1 + t) ^ 5 * (2 + t) ^ 3 * (t ^ 2 + t + 1) ^ 2) := by
    filter_upwards [lt_mem_nhds hx] with t ht; exact ruhpTay_eq_rat ht
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hden : 6 * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2 ≠ 0 := by positivity
  -- Compute derivative of the rational numerator and denominator directly
  let N : ℝ → ℝ := fun t =>
    6 * t ^ 12 + 56 * t ^ 11 + 234 * t ^ 10 + 567 * t ^ 9 + 874 * t ^ 8 +
    889 * t ^ 7 + 586 * t ^ 6 + 213 * t ^ 5 + 14 * t ^ 4 - 4 * t ^ 3 + 8 * t ^ 2
  let N' : ℝ :=
    72 * x ^ 11 + 616 * x ^ 10 + 2340 * x ^ 9 + 5103 * x ^ 8 + 6992 * x ^ 7 +
    6223 * x ^ 6 + 3516 * x ^ 5 + 1065 * x ^ 4 + 56 * x ^ 3 - 12 * x ^ 2 + 16 * x
  have hN : HasDerivAt N N' x := by
    unfold N N'
    have p12 := (hasDerivAt_pow 12 x).const_mul (6 : ℝ)
    have p11 := (hasDerivAt_pow 11 x).const_mul (56 : ℝ)
    have p10 := (hasDerivAt_pow 10 x).const_mul (234 : ℝ)
    have p9  := (hasDerivAt_pow 9 x).const_mul (567 : ℝ)
    have p8  := (hasDerivAt_pow 8 x).const_mul (874 : ℝ)
    have p7  := (hasDerivAt_pow 7 x).const_mul (889 : ℝ)
    have p6  := (hasDerivAt_pow 6 x).const_mul (586 : ℝ)
    have p5  := (hasDerivAt_pow 5 x).const_mul (213 : ℝ)
    have p4  := (hasDerivAt_pow 4 x).const_mul (14 : ℝ)
    have p3  := (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
    have p2  := (hasDerivAt_pow 2 x).const_mul (8 : ℝ)
    convert (((((((((p12.add p11).add p10).add p9).add p8).add p7).add p6).add p5).add p4).sub
      p3).add p2 using 1
    ring
  let D : ℝ → ℝ := fun t => 6 * (1 + t) ^ 5 * (2 + t) ^ 3 * (t ^ 2 + t + 1) ^ 2
  let D' : ℝ :=
    6 * (5 * (1 + x) ^ 4 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2 +
         (1 + x) ^ 5 * (3 * (2 + x) ^ 2) * (x ^ 2 + x + 1) ^ 2 +
         (1 + x) ^ 5 * (2 + x) ^ 3 * (2 * (x ^ 2 + x + 1) * (2 * x + 1)))
  have hD : HasDerivAt D D' x := by
    have hd1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 5) (5 * (1 + x) ^ 4) x := by
      simpa [Pi.pow_def] using ((hasDerivAt_id x).const_add 1).pow 5
    have hd2 : HasDerivAt (fun t : ℝ => (2 + t) ^ 3) (3 * (2 + x) ^ 2) x := by
      simpa [Pi.pow_def] using ((hasDerivAt_id x).const_add 2).pow 3
    have hd3 : HasDerivAt (fun t : ℝ => (t ^ 2 + t + 1) ^ 2) (2 * (x ^ 2 + x + 1) * (2 * x +
      1)) x := by
      have hq : HasDerivAt (fun t : ℝ => t ^ 2 + t + 1) (2 * x + 1) x := by
        have h1' : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        exact ((h1'.add (hasDerivAt_id x)).add_const 1).congr_deriv (by ring)
      simpa [Pi.pow_def, pow_one] using hq.pow 2
    convert (((hd1.const_mul (6 : ℝ)).mul hd2).mul hd3) using 1
    dsimp [D']; ring
  have hq := hN.div hD hden
  have hev' : ruhpTay =ᶠ[𝓝 x] fun t => N t / D t := by
    filter_upwards [hev] with t ht
    rw [ht]; dsimp [N, D]; ring
  have hres := hq.congr_of_eventuallyEq hev'
  convert hres using 1
  unfold dRuhpTay
  dsimp [N, N', D, D']
  field_simp [h1, h2, h3]
  ring

lemma ruhpTay_strictMono_ge_one : StrictMonoOn ruhpTay (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · exact fun x hx =>
    (hasDerivAt_ruhpTay (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    rw [(hasDerivAt_ruhpTay (by linarith)).deriv]
    unfold dRuhpTay
    apply div_pos _ (by positivity)
    have hpoly : 0 < 22 * x ^ 13 + 258 * x ^ 12 + 1463 * x ^ 11 + 5193 * x ^ 10 + 12660 * x ^ 9 +
        22179 * x ^ 8 + 28594 * x ^ 7 + 27265 * x ^ 6 + 18769 * x ^ 5 + 8594 * x ^ 4 +
        2024 * x ^ 3 - 64 * x ^ 2 - 80 * x + 32 := by
      have h1 : 64 * x ^ 2 + 80 * x < 2024 * x ^ 3 := by nlinarith
      have h2 : 0 ≤ 22 * x ^ 13 + 258 * x ^ 12 + 1463 * x ^ 11 + 5193 * x ^ 10 + 12660 * x ^ 9 +
          22179 * x ^ 8 + 28594 * x ^ 7 + 27265 * x ^ 6 + 18769 * x ^ 5 + 8594 * x ^ 4 := by
            positivity
      linarith
    exact mul_pos (by linarith) hpoly

/-- Endpoint positivity helper for homogeneous Bernstein sums `a * v^d + mid + b * u^d`. -/
lemma pos_of_endpoints_pos_lin {u v p q a b mid : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (_hp : 0 < p) (hq : 0 < q) (hsum : 0 < p * u + q * v)
    (ha : 0 < a) (hb : 0 < b) (hmid : 0 ≤ mid) (d : ℕ) :
    0 < a * v ^ d + mid + b * u ^ d := by
  by_cases h : u = 0
  · subst h
    have hv' : 0 < v := by nlinarith
    positivity
  · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    positivity


end MarcusDiagonal

end

end Papers.marcus_diagonal_kge3
