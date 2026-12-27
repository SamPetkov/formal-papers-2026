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

public import Papers.small_snr_monotonicity.Part06

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 7)

Part 7 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section GaussianExpectation

lemma gaussExpect2D_cone_inner_err {f : ℝ → ℝ → ℝ} {M c₀ ε δ : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hfc : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfbd : ∀ x y : ℝ, |f x y| ≤ M)
    (hfin : ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |f x y - c₀| ≤ ε / 4)
    (hfout : ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |f x y| ≤ ε / 4) (y : ℝ) :
    |gaussExpect1D (fun x => f x y * (x ^ 2 - 1)) -
      gaussZ⁻¹ * (c₀ * (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)))| ≤
    ε / 2 + (4 * M + 2 * |c₀| + 1) * δ / (Real.sqrt 3 * gaussZ) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set B : ℝ := 4 * M + 2 * |c₀| + 1
  set a : ℝ := |y| / Real.sqrt 3
  set s : ℝ := δ / Real.sqrt 3
  have hs_pos : 0 < s := div_pos hδ hs3
  have hfx_c : Continuous (fun x => f x y * (x ^ 2 - 1)) :=
    (hfc.comp (continuous_id.prodMk continuous_const)).mul ((continuous_pow 2).sub continuous_const)
  have hKx_c : Continuous (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) :=
    hfx_c.mul continuous_gaussPdf
  have hKx_imp : ImpIntegrable (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf hfx_c hM (m := 2) (fun x => by
      rw [abs_mul, sq_abs]
      have hx : |x ^ 2 - 1| ≤ 1 + x ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
      exact mul_le_mul (hfbd x y) hx (abs_nonneg _) hM)
  have hq_c : Continuous (fun x => (x ^ 2 + 1) * gaussPdf x) :=
    ((continuous_pow 2).add continuous_const).mul continuous_gaussPdf
  have hq_imp : ImpIntegrable (fun x => (x ^ 2 + 1) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf ((continuous_pow 2).add continuous_const) zero_le_one (m := 2)
      (fun x => by rw [abs_of_pos (by positivity), sq_abs]; linarith)
  have hbase_c : Continuous (fun x => (x ^ 2 - 1) * gaussPdf x) :=
    ((continuous_pow 2).sub continuous_const).mul continuous_gaussPdf
  have hici := hasImpIntIci_sq_sub_one_gaussPdf a
  have hR_bd : ∀ R : ℝ, |a| + s + 1 ≤ R →
      |rInt (-R) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
        c₀ * rInt a R (fun x => (x ^ 2 - 1) * gaussPdf x)| ≤
        (ε / 4) * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + B * s := by
    intro R hR
    have h1 : -R ≤ a - s := by linarith [neg_abs_le a]
    have h2 : a - s ≤ a + s := by linarith
    have h3 : a + s ≤ R := by linarith [le_abs_self a]
    have ha_le_as : a ≤ a + s := by linarith
    have hsp1 := rInt_add_adjacent_of_continuousOn h1 (h2.trans h3) hKx_c.continuousOn
    have hsp2 := rInt_add_adjacent_of_continuousOn h2 h3 hKx_c.continuousOn
    have hbsp := rInt_add_adjacent_of_continuousOn ha_le_as h3 hbase_c.continuousOn
    have hqsp1 := rInt_add_adjacent_of_continuousOn h1 (h2.trans h3) hq_c.continuousOn
    have hqsp2 := rInt_add_adjacent_of_continuousOn h2 h3 hq_c.continuousOn
    have hb_left : |rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x)| ≤
        (ε / 4) * rInt (-R) (a - s) (fun x => (x ^ 2 + 1) * gaussPdf x) :=
      abs_hasRInt_le_of_le (a := -R) (b := a - s) h1
        (hasRInt_rInt (rIntegrable_of_continuousOn h1 hKx_c.continuousOn))
        (hasRInt_const_mul (ε /
          4) (hasRInt_rInt (rIntegrable_of_continuousOn h1 hq_c.continuousOn)))
        (fun x hx => by
          rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hle : Real.sqrt 3 * x ≤ |y| - δ := by
            have ha' : Real.sqrt 3 * a = |y| := by dsimp only [a]; field_simp [hs3.ne']
            have hs' : Real.sqrt 3 * s = δ := by dsimp only [s]; field_simp [hs3.ne']
            have hmul := mul_le_mul_of_nonneg_left hx.2 hs3.le
            linarith
          have h1' := hfout x y hle
          have h2' : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
            rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          have h3' := mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
          have h4' := mul_le_mul_of_nonneg_right h3' (gaussPdf_nonneg x)
          linarith)
    have hb_right : |rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
          c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x)| ≤
        (ε / 4) * rInt (a + s) R (fun x => (x ^ 2 + 1) * gaussPdf x) := by
      have hr1 := hasRInt_rInt (rIntegrable_of_continuousOn h3 hKx_c.continuousOn)
      have hr2 :=
        hasRInt_const_mul c₀ (hasRInt_rInt (rIntegrable_of_continuousOn h3 hbase_c.continuousOn))
      exact abs_hasRInt_le_of_le (a := a + s) (b := R) h3 (hasRInt_sub hr1 hr2)
        (hasRInt_const_mul (ε /
          4) (hasRInt_rInt (rIntegrable_of_continuousOn h3 hq_c.continuousOn)))
        (fun x hx => by
          have hrew : f x y * (x ^ 2 - 1) * gaussPdf x - c₀ * ((x ^ 2 - 1) * gaussPdf x) =
              (f x y - c₀) * ((x ^ 2 - 1) * gaussPdf x) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hge : Real.sqrt 3 * x ≥ |y| + δ := by
            have ha' : Real.sqrt 3 * a = |y| := by dsimp only [a]; field_simp [hs3.ne']
            have hs' : Real.sqrt 3 * s = δ := by dsimp only [s]; field_simp [hs3.ne']
            have hmul := mul_le_mul_of_nonneg_left hx.1 hs3.le
            linarith
          have h1' := hfin x y hge
          have h2' : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
            rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          have h3' := mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
          have h4' := mul_le_mul_of_nonneg_right h3' (gaussPdf_nonneg x)
          linarith)
    have hb_mid1 : |rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x)| ≤
      4 * M * s := by
      have hle :=
        abs_hasRInt_le_const h2 (hasRInt_rInt (rIntegrable_of_continuousOn h2 hKx_c.continuousOn))
        (fun x _ => by
          rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hx : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
            rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          calc |f x y| * |x ^ 2 - 1| * gaussPdf x ≤ M * (x ^ 2 + 1) * gaussPdf x :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hfbd x y) hx (abs_nonneg _) hM)
                  (gaussPdf_nonneg x)
            _ = M * ((x ^ 2 + 1) * gaussPdf x) := by ring
            _ ≤ M * 2 := mul_le_mul_of_nonneg_left (sq_add_one_mul_gaussPdf_le_two x) hM
            _ = 2 * M := by ring)
      linarith
    have hb_mid2 : |c₀ * rInt a (a + s) (fun x => (x ^ 2 - 1) * gaussPdf x)| ≤ 2 * |c₀| * s := by
      rw [abs_mul]
      have hle :=
        abs_hasRInt_le_const ha_le_as
        (hasRInt_rInt (rIntegrable_of_continuousOn ha_le_as hbase_c.continuousOn))
        (fun x _ => by
          rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hx : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
            rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          exact (mul_le_mul_of_nonneg_right hx (gaussPdf_nonneg x)).trans
            (sq_add_one_mul_gaussPdf_le_two x))
      have hlen : (a + s) - a = s := by ring
      rw [hlen] at hle
      have := mul_le_mul_of_nonneg_left hle (abs_nonneg c₀)
      linarith
    have hq_mid_nn : 0 ≤ rInt (a - s) (a + s) (fun x => (x ^ 2 + 1) * gaussPdf x) := by
      simpa using hasRInt_mono h2 (hasRInt_const 0 (a - s) (a + s))
        (hasRInt_rInt (rIntegrable_of_continuousOn h2 hq_c.continuousOn))
        (fun x _ => mul_nonneg (by positivity) (gaussPdf_nonneg x))
    have hdecomp : rInt (-R) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
          c₀ * rInt a R (fun x => (x ^ 2 - 1) * gaussPdf x) =
        rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
        rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
        (rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
          c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x)) -
        c₀ * rInt a (a + s) (fun x => (x ^ 2 - 1) * gaussPdf x) := by
      rw [← hsp1, ← hsp2, ← hbsp]; ring
    rw [hdecomp]
    have ht1 := abs_sub
      (rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
       rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
       (rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
         c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x)))
      (c₀ * rInt a (a + s) (fun x => (x ^ 2 - 1) * gaussPdf x))
    have ht2 := abs_add_le
      (rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
       rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x))
      (rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
        c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x))
    have ht3 := abs_add_le
      (rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x))
      (rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x))
    have hqm : 0 ≤ (ε / 4) * rInt (a - s) (a + s) (fun x => (x ^ 2 + 1) * gaussPdf x) :=
      mul_nonneg (by positivity) hq_mid_nn
    have hB_le : 4 * M * s + 2 * |c₀| * s ≤ B * s := by
      dsimp only [B]; nlinarith [hs_pos]
    have hq_tot : (ε / 4) * rInt (-R) (a - s) (fun x => (x ^ 2 + 1) * gaussPdf x) +
        (ε / 4) * rInt (a - s) (a + s) (fun x => (x ^ 2 + 1) * gaussPdf x) +
        (ε / 4) * rInt (a + s) R (fun x => (x ^ 2 + 1) * gaussPdf x) =
        (ε / 4) * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) := by
      rw [← hqsp1, ← hqsp2]; ring
    linarith [ht1, ht2, ht3, hb_left, hb_right, hb_mid1, hb_mid2, hqm, hB_le, hq_tot]
  have hlim_bd : |impInt (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) - c₀ * (a * gaussPdf a)| ≤
      (ε / 4) * (2 * gaussZ) + B * s := by
    have hlhs := continuous_abs.continuousAt.tendsto.comp
      ((hasImpInt_impInt hKx_imp).2.sub (hici.2.const_mul c₀))
    have hrhs :
      Tendsto (fun R : ℝ => (ε / 4) * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + B * s)
        atTop (𝓝 ((ε / 4) * (2 * gaussZ) + B * s)) := by
      rw [← impInt_sq_add_one_gaussPdf]
      exact ((hasImpInt_impInt hq_imp).2.const_mul (ε / 4)).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs ((eventually_ge_atTop (|a| + s + 1)).mono hR_bd)
  unfold gaussExpect1D
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos)]
  calc gaussZ⁻¹ * |impInt (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) - c₀ * (a * gaussPdf a)|
      ≤ gaussZ⁻¹ * ((ε / 4) * (2 * gaussZ) + B * s) :=
        mul_le_mul_of_nonneg_left hlim_bd (inv_nonneg.mpr gaussZ_pos.le)
    _ = ε / 2 + B * δ / (Real.sqrt 3 * gaussZ) := by
        dsimp only [s]; field_simp [gaussZ_pos.ne', hs3.ne']; ring

/-- Limit theorem for the exact 2D selection-bias eigenvalue `E[h_β(U₀, U₁)(U₀² - 1)] → c₀ √3 / (2
Z_G²)`. -/
theorem gaussExpect2D_cone_limit {h : ℝ → ℝ → ℝ → ℝ} {M c₀ : ℝ} (hM : 0 ≤ M)
    (hcont : ∀ β > 0, Continuous (fun p : ℝ × ℝ => h β p.1 p.2))
    (hbd : ∀ β > 0, ∀ x y : ℝ, |h β x y| ≤ M)
    (hin : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |h β x y - c₀| ≤ ε)
    (hout : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |h β x y| ≤ ε) :
    Tendsto (fun β => gaussExpect 2 (fun u => h β (u 0) (u 1) * ((u 0) ^ 2 - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (c₀ * Real.sqrt 3 / (2 * gaussZ ^ 2))) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B : ℝ := 4 * M + 2 * |c₀| + 1
  have hB : 0 < B := by positivity
  set δ : ℝ := ε * Real.sqrt 3 * gaussZ / (4 * B)
  have hδ : 0 < δ := by positivity [gaussZ_pos]
  have h_in := hin δ hδ (ε / 4) (by positivity)
  have h_out := hout δ hδ (ε / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin, h_in, h_out] with β hβ hβ_in hβ_out
  rw [Real.dist_eq]
  have hβ_pos : 0 < β := hβ
  let K : ℝ × ℝ → ℝ := fun p => h β p.1 p.2 * (p.1 ^ 2 - 1)
  have hKc : Continuous K :=
    (hcont β hβ_pos).mul (((continuous_pow 2).comp continuous_fst).sub continuous_const)
  have hKbd : ∀ x y : ℝ, |K (x, y)| ≤ M * (1 + |x| ^ 2) * (1 + |y| ^ 2) := fun x y => by
    dsimp only [K]; rw [abs_mul, sq_abs, sq_abs]
    have hx : |x ^ 2 - 1| ≤ 1 + x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have h1 := mul_le_mul (hbd β hβ_pos x y) hx (abs_nonneg _) hM
    have h2 : M * (1 + x ^ 2) * 1 ≤ M * (1 + x ^ 2) * (1 + y ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) (mul_nonneg hM (by positivity))
    linarith
  have hswap : gaussExpect 2 (fun u => h β (u 0) (u 1) * ((u 0) ^ 2 - 1)) =
      gaussExpect1D (fun y => gaussExpect1D (fun x => K (x, y))) := by
    change gaussExpect 2 (fun u => K (u 0, u 1)) = _
    rw [gaussExpect2_eq_iter (fun x y => K (x, y))]
    exact gaussExpect1D_swap_of_poly (H := K) hKc hM hKbd
  rw [hswap]
  let target : ℝ → ℝ :=
    fun y => gaussZ⁻¹ * (c₀ * (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)))
  have hinner_err : ∀ y : ℝ,
      |gaussExpect1D (fun x => K (x, y)) - target y| ≤ ε / 2 + B * δ / (Real.sqrt 3 * gaussZ) :=
    fun y => gaussExpect2D_cone_inner_err hM hε hδ (hcont β hβ_pos) (hbd β hβ_pos) hβ_in hβ_out y
  have htarget_imp : ImpIntegrable (fun y => target y * gaussPdf y) := by
    have h := hasImpInt_const_mul (gaussZ⁻¹ * c₀) hasImpInt_cone_outer
    refine ⟨_, hasImpInt_congr (fun y => by dsimp only [target]; ring) h⟩
  have htarget_val : gaussExpect1D target = c₀ * Real.sqrt 3 / (2 * gaussZ ^ 2) := by
    unfold gaussExpect1D
    have h := hasImpInt_const_mul (gaussZ⁻¹ * c₀) hasImpInt_cone_outer
    have h' : HasImpInt (fun y => target y * gaussPdf y) (gaussZ⁻¹ * c₀ * (Real.sqrt 3 / 2)) :=
      hasImpInt_congr (fun y => by dsimp only [target]; ring) h
    rw [impInt_eq_of_hasImpInt h']
    field_simp [gaussZ_pos.ne']
  have houter_c : Continuous (fun y => gaussExpect1D (fun x => K (x, y))) := by
    have h2 : Continuous (fun y => gaussExpect 1 (fun v => K (v 0, y))) :=
      continuous_gaussExpect_param 1 (H := fun p : ℝ × (Fin 1 → ℝ) => K (p.2 0, p.1))
        (hKc.comp (((continuous_apply 0).comp continuous_snd).prodMk continuous_fst))
        (fun _ => ⟨Set.univ, Filter.univ_mem, M, hM, 2, fun y _ v => by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq_abs]
          dsimp only [K]; rw [abs_mul]
          have hx : |(v 0) ^ 2 - 1| ≤ 1 + (v 0) ^ 2 := by
            rw [abs_le]; constructor <;> linarith [sq_nonneg (v 0)]
          exact mul_le_mul (hbd β hβ_pos (v 0) y) hx (abs_nonneg _) hM⟩)
    refine h2.congr fun y => ?_
    simp only [gaussExpect, Fin.cons_zero]
  have htarget_le : ∀ y : ℝ, |target y| ≤ gaussZ⁻¹ * |c₀| * (1 + |y| / Real.sqrt 3) := fun y => by
    dsimp only [target]
    rw [abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos), abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (abs_nonneg y) hs3.le), abs_of_pos (gaussPdf_pos _)]
    have hp := gaussPdf_le_one (|y| / Real.sqrt 3)
    have hnn : 0 ≤ |y| / Real.sqrt 3 := div_nonneg (abs_nonneg y) hs3.le
    have h1 : |y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3) ≤ 1 + |y| / Real.sqrt 3 := by
      nlinarith
    have h2 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.mpr gaussZ_pos.le) (abs_nonneg c₀))
    linarith
  have houter_imp : ImpIntegrable (fun y => gaussExpect1D (fun x => K (x, y)) * gaussPdf y) := by
    set E0 : ℝ := ε / 2 + B * δ / (Real.sqrt 3 * gaussZ)
    refine impIntegrable_poly_gaussPdf houter_c (C :=
      E0 + gaussZ⁻¹ * |c₀| * (1 + (Real.sqrt 3)⁻¹)) (m := 1)
      (by positivity [gaussZ_pos]) fun y => ?_
    have h1 := hinner_err y
    have h2 := htarget_le y
    have htri := abs_add_le (gaussExpect1D (fun x => K (x, y)) - target y) (target y)
    rw [sub_add_cancel] at htri
    have hrew : |y| / Real.sqrt 3 = (Real.sqrt 3)⁻¹ * |y| := by rw [div_eq_inv_mul]
    rw [hrew] at h2
    have h3 : 1 + (Real.sqrt 3)⁻¹ * |y| ≤ (1 + (Real.sqrt 3)⁻¹) * (1 + |y| ^ 1) := by
      rw [pow_one]; nlinarith [abs_nonneg y, inv_nonneg.mpr hs3.le]
    have h4 : gaussZ⁻¹ * |c₀| * (1 + (Real.sqrt 3)⁻¹ * |y|) ≤
        gaussZ⁻¹ * |c₀| * (1 + (Real.sqrt 3)⁻¹) * (1 + |y| ^ 1) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ gaussZ⁻¹ * |c₀| by positivity [gaussZ_pos])
      linarith
    have h5 : E0 ≤ E0 * (1 + |y| ^ 1) := by
      rw [pow_one]; nlinarith [abs_nonneg y, show 0 ≤ E0 by positivity [gaussZ_pos]]
    linarith
  have hdiff_imp :
    ImpIntegrable (fun y => (gaussExpect1D (fun x => K (x, y)) - target y) * gaussPdf y) := by
    have h := hasImpInt_sub (hasImpInt_impInt houter_imp) (hasImpInt_impInt htarget_imp)
    exact ⟨_, hasImpInt_congr (fun y => by ring) h⟩
  have hconst_imp :
    ImpIntegrable (fun y => (ε / 2 + B * δ / (Real.sqrt 3 * gaussZ)) * gaussPdf y) :=
    ⟨_, hasImpInt_const_mul _ hasImpInt_gaussPdf⟩
  have hres := abs_gaussExpect1D_le hdiff_imp hconst_imp hinner_err
  rw [gaussExpect1D_sub houter_imp htarget_imp, htarget_val, gaussExpect1D_const] at hres
  have hval : B * δ / (Real.sqrt 3 * gaussZ) = ε / 4 := by
    dsimp only [δ]; field_simp [hB.ne', hs3.ne', gaussZ_pos.ne']
  linarith

/-- Key numerical inequality for Counterexample A: `25 √3 / (6 Z_G²) > 1` (since `Z_G² < 7` and
`42² = 1764 < 1875`). -/
lemma counterexampleA_ratio_gt_one : 1 < 25 * Real.sqrt 3 / (6 * gaussZ ^ 2) := by
  have hZ2 : gaussZ ^ 2 < 7 := gaussZ_sq_lt_seven
  have hZpos : 0 < gaussZ ^ 2 := sq_pos_of_pos gaussZ_pos
  rw [one_lt_div (by positivity)]
  have h1 : (6 * gaussZ ^ 2) ^ 2 < (25 * Real.sqrt 3) ^ 2 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : 6 * gaussZ ^ 2 < 42 := by linarith
    have hsq : (6 * gaussZ ^ 2) ^ 2 < 42 ^ 2 := by nlinarith
    have hrhs : (25 * Real.sqrt 3) ^ 2 = 1875 := by
      calc (25 * Real.sqrt 3) ^ 2 = 625 * Real.sqrt 3 ^ 2 := by ring
        _ = 625 * 3 := by rw [hs3]
        _ = 1875 := by norm_num
    linarith
  have hs3_nn : 0 ≤ 25 * Real.sqrt 3 := by positivity
  nlinarith [sq_nonneg (6 * gaussZ ^ 2), sq_nonneg (25 * Real.sqrt 3)]

/-- Key numerical inequality for strictly PD Counterexample B (`O_I`): `50 √3 / (7 Z_G²) > 1`. -/
lemma counterexampleB_ratio_gt_one : 1 < 50 * Real.sqrt 3 / (7 * gaussZ ^ 2) := by
  have hZ2 : gaussZ ^ 2 < 7 := gaussZ_sq_lt_seven
  have hZpos : 0 < gaussZ ^ 2 := sq_pos_of_pos gaussZ_pos
  rw [one_lt_div (by positivity)]
  have hs3 : 1 < Real.sqrt 3 := by
    have h : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  nlinarith

end GaussianExpectation

/-! ## Section 6: Exact Faithful Formalization of the Problem Statement -/

section ProblemDefinitions

/-! ### 6.1 Improper Integrals on `(-∞, B]` and Borel Probability Laws (`ProbLaw`) -/

/-- Improper integral on `(-∞, B]`: `∫_{-∞}^B f(t) dt = lim_{R → ∞} ∫_{B - R}^B f(t) dt`. -/
def HasImpIntIic (B : ℝ) (f : ℝ → ℝ) (I : ℝ) : Prop :=
  (∀ R : ℝ, 0 ≤ R → RIntegrable f (B - R) B) ∧
    Tendsto (fun R : ℝ => rInt (B - R) B f) atTop (𝓝 I)

/-- Auxiliary definition `ImpIntegrableIic`. -/
def ImpIntegrableIic (B : ℝ) (f : ℝ → ℝ) : Prop := ∃ I : ℝ, HasImpIntIic B f I

/-- Auxiliary definition `impIntIic`. -/
noncomputable def impIntIic (B : ℝ) (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : ImpIntegrableIic B f then Classical.choose h else 0

lemma hasImpIntIic_unique {B I J : ℝ} {f : ℝ → ℝ}
    (hI : HasImpIntIic B f I) (hJ : HasImpIntIic B f J) : I = J :=
  tendsto_nhds_unique hI.2 hJ.2

lemma hasImpIntIic_impIntIic {B : ℝ} {f : ℝ → ℝ} (h : ImpIntegrableIic B f) :
    HasImpIntIic B f (impIntIic B f) := by
  classical
  simp only [impIntIic, dite_eq_left h]
  exact Classical.choose_spec h

lemma impIntIic_eq_of_hasImpIntIic {B I : ℝ} {f : ℝ → ℝ} (h : HasImpIntIic B f I) :
    impIntIic B f = I :=
  hasImpIntIic_unique (hasImpIntIic_impIntIic ⟨I, h⟩) h

lemma hasImpIntIic_of_tail_inv_sq {B M : ℝ} {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hint : ∀ a b : ℝ, a ≤ b → b ≤ B → RIntegrable f a b)
    (hadd : ∀ a c b : ℝ, a ≤ c → c ≤ b → b ≤ B → rInt a c f + rInt c b f = rInt a b f)
    (htail : ∀ t : ℝ, t ≤ B - 1 → |f t| ≤ M / (B - t) ^ 2) :
    ImpIntegrableIic B f ∧ ∀ R : ℝ, 1 ≤ R → |impIntIic B f - rInt (B - R) B f| ≤ M / R := by
  -- Reduce to HasImpIntIci 0 on g(u) = f(B - u) with tail M / u^2
  have hdiff_bd : ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → R₁ ≤ R₂ →
      |rInt (B - R₂) B f - rInt (B - R₁) B f| ≤ M / R₁ := by
    intro R₁ R₂ hR₁ hR₁₂
    have hsplit := hadd (B - R₂) (B - R₁) B (by linarith) (by linarith) le_rfl
    have heq : rInt (B - R₂) B f - rInt (B - R₁) B f = rInt (B - R₂) (B - R₁) f := by linarith
    rw [heq]
    have hinv_deriv : ∀ t ∈ Set.Ioo (B - R₂) (B - R₁),
        HasDerivAt (fun s => M / (B - s)) (M / (B - t) ^ 2) t := fun t ht => by
      have hne : B - t ≠ 0 := by linarith [ht.2]
      have hlin : HasDerivAt (fun s : ℝ => B - s) (-1) t := by
        simpa using hasDerivAt_sub_real (hasDerivAt_const t B) (hasDerivAt_id t)
      have hni := (hasDerivAt_neg_inv hne).comp t hlin
      have hmul := hasDerivAt_const_mul_real M hni
      have hfn : (fun s : ℝ => M * -((B - s)⁻¹)) = fun s => -(M / (B - s)) := by
        ext s; rw [div_eq_mul_inv]; ring
      -- Simpler: derivative of M * (B - s)⁻¹ is M / (B - t)^2 via neg_real of hmul!
      have hneg := hasDerivAt_neg_real hmul
      convert hneg using 1
      · ext s; simp [Function.comp_apply, div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    have hfc_inv : ContinuousOn (fun s => M / (B - s) ^ 2) (Set.Icc (B - R₂) (B - R₁)) :=
      continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun s hs => ne_of_gt (sq_pos_of_pos (by linarith [hs.2])))
    have hFc_inv : ContinuousOn (fun s => M / (B - s)) (Set.Icc (B - R₂) (B - R₁)) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun s hs => by linarith [hs.2])
    have hftc := hasRInt_of_hasDerivAt (by linarith : B - R₂ ≤ B - R₁) hfc_inv hFc_inv hinv_deriv
    have hbd := abs_hasRInt_le_of_le (a := B - R₂) (b := B - R₁) (by linarith)
      (hasRInt_rInt (hint (B - R₂) (B - R₁) (by linarith) (by linarith))) hftc
      (fun t ht => htail t (by linarith [ht.2]))
    have hval : M / (B - (B - R₁)) - M / (B - (B - R₂)) = M / R₁ - M / R₂ := by
      have h1 : B - (B - R₁) = R₁ := by ring
      have h2 : B - (B - R₂) = R₂ := by ring
      rw [h1, h2]
    have hnn : 0 ≤ M / R₂ := div_nonneg hM (by linarith)
    linarith
  have hcauchy : CauchySeq (fun n : ℕ => rInt (B - ((n : ℝ) + 1)) B f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hle : ∀ a b : ℕ, N ≤ a → a ≤ b →
        |rInt (B - ((b : ℝ) + 1)) B f - rInt (B - ((a : ℝ) + 1)) B f| < ε := by
      intro a b ha hab
      have h1 := hdiff_bd ((a : ℝ) + 1) ((b : ℝ) + 1)
        (by linarith [show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a])
        (by exact_mod_cast Nat.add_le_add_right hab 1)
      have hlt : M / ((a : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : M < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have ha' : (N : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha
        nlinarith
      exact h1.trans_lt hlt
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hle m n hm hmn
    · exact hle n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hreal_lim : Tendsto (fun R : ℝ => rInt (B - R) B f) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * M / ε)
    refine ⟨(max (N₁ + 1) (N₂ + 1) : ℕ), fun R hR => ?_⟩
    set n : ℕ := Nat.floor R
    have hmax_le : (max (N₁ + 1) (N₂ + 1) : ℕ) ≤ n := Nat.le_floor hR
    have hn_ge1 : 1 ≤ n := by omega
    have hR_ge_n : (n : ℝ) ≤ R := Nat.floor_le (by
      linarith [show (0 : ℝ) ≤ (max (N₁ + 1) (N₂ + 1) : ℕ) from Nat.cast_nonneg _])
    have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn_ge1, Nat.cast_one]; ring
    have hb1 := hdiff_bd (n : ℝ) R (by exact_mod_cast hn_ge1) hR_ge_n
    have hb2 : |rInt (B - (n : ℝ)) B f - L| < ε / 2 := by
      have h := hN₁ (n - 1) (by omega)
      rw [Real.dist_eq, hn_eq] at h; exact h
    have hb1_lt : M / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hN2' : 2 * M < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      have hn2 : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₂ < n)
      nlinarith
    rw [Real.dist_eq]
    have htri := abs_sub_le (rInt (B - R) B f) (rInt (B - (n : ℝ)) B f) L
    linarith
  have himp : HasImpIntIic B f L := ⟨fun R hR => hint (B - R) B (by linarith) le_rfl, hreal_lim⟩
  refine ⟨⟨L, himp⟩, fun R hR => ?_⟩
  rw [impIntIic_eq_of_hasImpIntIic himp]
  have ht :=
    continuous_abs.continuousAt.tendsto.comp (hreal_lim.sub (tendsto_const_nhds (x :=
    rInt (B - R) B f)))
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop R] with R₂ hR₂
  exact hdiff_bd R R₂ hR hR₂

/-- A Borel probability law on `ℝ`, uniquely identified by its right-continuous cumulative
distribution function `F : ℝ → ℝ` (`F(t) = ν((-∞, t])`). -/
structure ProbLaw where
  /-- Field `cdf` of `ProbLaw`. -/
  cdf : ℝ → ℝ
  mono : Monotone cdf
  right_cont : ∀ x : ℝ, ContinuousWithinAt cdf (Set.Ici x) x
  tendsto_bot : Tendsto cdf atBot (𝓝 0)
  tendsto_top : Tendsto cdf atTop (𝓝 1)

lemma ProbLaw.ext_iff {F G : ProbLaw} : F = G ↔ F.cdf = G.cdf := by
  cases F; cases G; simp

lemma ProbLaw.cdf_nonneg (F : ProbLaw) (x : ℝ) : 0 ≤ F.cdf x :=
  le_of_tendsto F.tendsto_bot ((eventually_le_atBot x).mono fun _ ht => F.mono ht)

lemma ProbLaw.cdf_le_one (F : ProbLaw) (x : ℝ) : F.cdf x ≤ 1 :=
  ge_of_tendsto F.tendsto_top ((eventually_ge_atTop x).mono fun _ ht => F.mono ht)

/-- Topological support of a Borel probability law `ν` with CDF `F`:
`x ∈ supp(ν) ↔ ∀ ε > 0, F(x - ε) < F(x + ε)`. -/
def ProbLaw.support (F : ProbLaw) : Set ℝ :=
  {x : ℝ | ∀ ε > 0, F.cdf (x - ε) < F.cdf (x + ε)}

/-- If `[a, b]` is disjoint from `F.support`, then `F.cdf` is constant on `[a, b]`. -/
lemma ProbLaw.cdf_eq_of_disjoint_support (F : ProbLaw) {a b : ℝ} (hab : a ≤ b)
    (hdisj : ∀ x ∈ Set.Icc a b, x ∉ F.support) : F.cdf a = F.cdf b := by
  have hloc : ∀ x ∈ Set.Icc a b, ∃ ε > 0, F.cdf (x - ε) = F.cdf (x + ε) := by
    intro x hx
    have hnot := hdisj x hx
    simp only [ProbLaw.support, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨ε, hε, hle⟩ := hnot
    exact ⟨ε, hε, le_antisymm (F.mono (by linarith)) hle⟩
  choose ε hε hε_eq using fun x : Set.Icc a b => hloc x.val x.property
  have hcov : Set.Icc a b ⊆ ⋃ x : Set.Icc a b, Set.Ioo (x.val - ε x) (x.val + ε x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hε ⟨x, hx⟩], by linarith [hε ⟨x, hx⟩]⟩
  obtain ⟨s, hs⟩ :=
    isCompact_Icc.elim_finite_subcover (fun x : Set.Icc a b => Set.Ioo (x.val - ε x) (x.val + ε x))
    (fun x => isOpen_Ioo) hcov
  -- Show S := {t ∈ [a, b] | F.cdf t = F.cdf a} has sSup = b and contains b
  let S : Set ℝ := {t ∈ Set.Icc a b | F.cdf t = F.cdf a}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  set c : ℝ := sSup S
  have hc_mem : c ∈ Set.Icc a b :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hab⟩, rfl⟩, csSup_le hS_ne fun t ht => ht.1.2⟩
  obtain ⟨xi, _, hxi⟩ := Set.mem_iUnion₂.mp (hs hc_mem)
  -- Since c ∈ (xi - ε xi, xi + ε xi), there is t ∈ S inside (xi - ε xi, c]
  have hlt_c : xi.val - ε xi < c := hxi.1
  obtain ⟨t, htS, htl⟩ := exists_lt_of_lt_csSup hS_ne hlt_c
  have ht_le_c : t ≤ c := le_csSup hS_bdd htS
  have hconst_xi : ∀ u ∈ Set.Icc (xi.val - ε xi) (xi.val + ε xi), F.cdf u = F.cdf (xi.val - ε xi) :=
    fun u hu =>
    le_antisymm ((F.mono hu.2).trans_eq (hε_eq xi).symm) (F.mono hu.1)
  have hFa_eq : F.cdf a = F.cdf (xi.val - ε xi) := by
    rw [← htS.2]
    exact hconst_xi t ⟨htl.le, ht_le_c.trans hxi.2.le⟩
  have hc_eq_b : c = b := by
    by_contra hne
    have hcb : c < b := lt_of_le_of_ne hc_mem.2 hne
    set c' := min b ((c + (xi.val + ε xi)) / 2)
    have hc_lt_c' : c < c' := lt_min hcb (by linarith [hxi.2])
    have hc'_mem : c' ∈ S := by
      refine ⟨⟨hc_mem.1.trans hc_lt_c'.le, min_le_left _ _⟩, ?_⟩
      have h1 : c' ≤ xi.val + ε xi := (min_le_right _ _).trans (by linarith [hxi.2])
      rw [hconst_xi c' ⟨hxi.1.le.trans hc_lt_c'.le, h1⟩, hFa_eq]
    exact not_lt.mpr (le_csSup hS_bdd hc'_mem) hc_lt_c'
  have hFb : F.cdf b = F.cdf (xi.val - ε xi) :=
    (congrArg F.cdf hc_eq_b.symm).trans (hconst_xi c ⟨hxi.1.le, hxi.2.le⟩)
  rw [hFa_eq, hFb]

lemma ProbLaw.support_nonempty (F : ProbLaw) : F.support.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hconst : ∀ a b : ℝ, a ≤ b → F.cdf a = F.cdf b := fun a b hab =>
    F.cdf_eq_of_disjoint_support hab (fun x _ hx => by rw [hemp] at hx; exact hx)
  have hall : ∀ x : ℝ, F.cdf x = F.cdf 0 := fun x => by
    rcases le_total x 0 with h | h
    · exact hconst x 0 h
    · exact (hconst 0 x h).symm
  have h0 : F.cdf 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hall x).symm) F.tendsto_bot
  have h1 : F.cdf 0 = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hall x).symm) F.tendsto_top
  linarith

lemma ProbLaw.cdf_eq_one_of_gt_sSup (F : ProbLaw) (hbdd : BddAbove F.support)
    {x : ℝ} (hx : sSup F.support < x) : F.cdf x = 1 := by
  have hconst : ∀ y : ℝ, x ≤ y → F.cdf y = F.cdf x := fun y hy =>
    (F.cdf_eq_of_disjoint_support hy fun t ht ht_mem =>
      not_lt.mpr (le_csSup hbdd ht_mem) (hx.trans_le ht.1)).symm
  have hlim : Tendsto F.cdf atTop (𝓝 (F.cdf x)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun y hy => (hconst y hy).symm)
  exact tendsto_nhds_unique hlim F.tendsto_top

lemma ProbLaw.cdf_eq_zero_of_lt_sInf (F : ProbLaw) (hbdd : BddBelow F.support)
    {x : ℝ} (hx : x < sInf F.support) : F.cdf x = 0 := by
  have hconst : ∀ y : ℝ, y ≤ x → F.cdf y = F.cdf x := fun y hy =>
    F.cdf_eq_of_disjoint_support hy fun t ht ht_mem =>
      not_lt.mpr (csInf_le hbdd ht_mem) (ht.2.trans_lt hx)
  have hlim : Tendsto F.cdf atBot (𝓝 (F.cdf x)) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot x).mono fun y hy => (hconst y hy).symm)
  exact tendsto_nhds_unique hlim F.tendsto_bot

lemma ProbLaw.not_mem_support_of_const_Icc (F : ProbLaw) {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hconst : F.cdf a = F.cdf b) : x ∉ F.support := by
  intro hmem
  set ε : ℝ := min (x - a) (b - x)
  have hε : 0 < ε := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have h1 : F.cdf a ≤ F.cdf (x - ε) := F.mono (by linarith [min_le_left (x - a) (b - x)])
  have h2 : F.cdf (x + ε) ≤ F.cdf b := F.mono (by linarith [min_le_right (x - a) (b - x)])
  linarith [hmem ε hε]

/-- Complex Stieltjes transform `S_ν(z) = ∫ (λ - z)⁻¹ dν(λ) = ∫ F(λ) / (λ - z)² dλ` for `z ∈ ℂ⁺`. -/
noncomputable def ProbLaw.stieltjes (F : ProbLaw) (z : Cx) : Cx :=
  ⟨impInt (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re),
   impInt (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im)⟩

/-- Real-axis Stieltjes transform `S_ν(x) = ∫ (λ - x)⁻¹ dν(λ)` for `x > sup supp(ν)` via IBP at
`B = (sup supp(ν) + x) / 2`. -/
noncomputable def ProbLaw.stieltjesReal (F : ProbLaw) (x : ℝ) : ℝ :=
  let B := (sSup F.support + x) / 2
  (B - x)⁻¹ + impIntIic B (fun t => F.cdf t / (t - x) ^ 2)

/-- Independence of the integration-by-parts cutoff `B ∈ (sup supp(ν), x)` in `stieltjesReal`. -/
lemma ProbLaw.stieltjesReal_eq_at_cutoff (F : ProbLaw) (hbdd : BddAbove F.support)
    {x B : ℝ} (hB1 : sSup F.support < B) (hB2 : B < x) :
    F.stieltjesReal x = (B - x)⁻¹ + impIntIic B (fun t => F.cdf t / (t - x) ^ 2) := by
  have hint_fn : ∀ B' : ℝ, B' < x →
      ImpIntegrableIic B' (fun t => F.cdf t / (t - x) ^ 2) := fun B' hB' => by
    have hcont : ContinuousOn (fun t : ℝ => (t - x) ^ 2) (Set.Iic B') :=
      (continuousOn_id.sub continuousOn_const).pow 2
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B') :=
      hcont.inv₀ fun t ht => ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
    have hrew : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    rw [hrew]
    refine (hasImpIntIic_of_tail_inv_sq (B := B') (M := 1) zero_le_one
      (fun a b hab hbB => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun a c b hac hcb hbB =>
        rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun t ht => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_of_pos (inv_pos.mpr
          (sq_pos_of_neg (by linarith)))]
        have hle1 : F.cdf t ≤ 1 := F.cdf_le_one t
        have hsq : (B' - t) ^ 2 ≤ (t - x) ^ 2 := by nlinarith
        have hpos : 0 < (B' - t) ^ 2 := by nlinarith
        calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = 1 / (t - x) ^ 2 := by rw [one_mul, one_div]
          _ ≤ 1 / (B' - t) ^ 2 := div_le_div_of_nonneg_left zero_le_one hpos hsq)).1
  have hshift : ∀ B₁ B₂ : ℝ, sSup F.support < B₁ → B₁ ≤ B₂ → B₂ < x →
      (B₁ - x)⁻¹ + impIntIic B₁ (fun t => F.cdf t / (t - x) ^ 2) =
        (B₂ - x)⁻¹ + impIntIic B₂ (fun t => F.cdf t / (t - x) ^ 2) := by
    intro B₁ B₂ h1 h12 h2
    have hseg : HasRInt (fun t => F.cdf t / (t - x) ^ 2) B₁ B₂ ((B₁ - x)⁻¹ - (B₂ - x)⁻¹) := by
      have hderiv : ∀ t ∈ Set.Ioo B₁ B₂, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t :=
        fun t ht => by
        have hne : t - x ≠ 0 := by linarith [ht.2]
        have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
          simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
        have hcomp := (hasDerivAt_neg_inv hne).comp t hsub
        simpa [Function.comp_def] using hcomp
      have hfc : ContinuousOn (fun s => ((s - x) ^ 2)⁻¹) (Set.Icc B₁ B₂) :=
        ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun s hs => by
          dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
          exact ne_of_gt (sq_pos_of_neg (by linarith [hs.2]))
      have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc B₁ B₂) :=
        ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => by
          dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]).neg
      have hftc := hasRInt_of_hasDerivAt h12 hfc hFc hderiv
      refine hasRInt_congr h12 (fun t ht => ?_) (by convert hftc using 1; ring)
      rw [F.cdf_eq_one_of_gt_sSup hbdd (h1.trans ht.1), one_div]
    -- Relate impIntIic B₂ to impIntIic B₁ + rInt B₁ B₂
    have hi1 := hasImpIntIic_impIntIic (hint_fn B₁ (h12.trans_lt h2))
    have hi2 := hasImpIntIic_impIntIic (hint_fn B₂ h2)
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B₂) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
        dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
        exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
    have hlim_sum : Tendsto (fun R : ℝ => rInt (B₂ - R) B₂ (fun t => F.cdf t / (t - x) ^ 2))
        atTop (𝓝 (impIntIic B₁ (fun t => F.cdf t / (t - x) ^ 2) + ((B₁ - x)⁻¹ - (B₂ - x)⁻¹))) := by
      have hshift_lim :
        Tendsto (fun R : ℝ => rInt (B₁ - (R - (B₂ - B₁))) B₁ (fun t => F.cdf t / (t - x) ^ 2) +
          ((B₁ - x)⁻¹ - (B₂ - x)⁻¹)) atTop
          (𝓝 (impIntIic B₁ (fun t => F.cdf t / (t - x) ^ 2) + ((B₁ - x)⁻¹ - (B₂ - x)⁻¹))) := by
        have harg : Tendsto (fun R : ℝ => R - (B₂ - B₁)) atTop atTop := by
          have hrew : (fun R : ℝ => R - (B₂ - B₁)) = fun R => R + (-(B₂ - B₁)) := by ext R; ring
          rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
        exact (hi1.2.comp harg).add tendsto_const_nhds
      refine hshift_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (B₂ - B₁)] with R hR
      have hrew : B₁ - (R - (B₂ - B₁)) = B₂ - R := by ring
      rw [hrew]
      have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
        ext t; rw [div_eq_mul_inv]
      have hadd_eq : rInt (B₂ - R) B₁ (fun t => F.cdf t / (t - x) ^ 2) +
          rInt B₁ B₂ (fun t => F.cdf t / (t - x) ^ 2) =
          rInt (B₂ - R) B₂ (fun t => F.cdf t / (t - x) ^ 2) := by
        rw [hfn_eq]
        exact rInt_add_adjacent_of_mono_mul_continuousOn (by linarith) h12 (F.mono.monotoneOn _)
          (hinv_c.mono fun t ht => ht.2)
      rw [rInt_eq_of_hasRInt hseg] at hadd_eq
      exact hadd_eq
    have heq_lim := tendsto_nhds_unique hi2.2 hlim_sum
    linarith
  set B₀ := (sSup F.support + x) / 2
  have hB₀1 : sSup F.support < B₀ := by dsimp only [B₀]; linarith
  have hB₀2 : B₀ < x := by dsimp only [B₀]; linarith
  unfold ProbLaw.stieltjesReal
  rcases le_total B₀ B with h | h
  · exact hshift B₀ B hB₀1 h hB2
  · exact (hshift B B₀ hB1 h hB₀2).symm

/-- `stieltjesReal` is strictly negative for `x > sup supp(ν)`. -/
lemma ProbLaw.stieltjesReal_neg (F : ProbLaw) (_hbdd : BddAbove F.support)
    {x : ℝ} (hx : sSup F.support < x) : F.stieltjesReal x < 0 := by
  set B := (sSup F.support + x) / 2
  have hB1 : sSup F.support < B := by dsimp only [B]; linarith
  have hB2 : B < x := by dsimp only [B]; linarith
  -- Pick A < B with F.cdf A ≤ 1/2
  have hbot : ∀ᶠ t in atBot, |F.cdf t - 0| < (1 / 2 : ℝ) :=
    (Metric.tendsto_nhds.mp F.tendsto_bot) (1 / 2) (by norm_num)
  rw [Filter.eventually_atBot] at hbot
  obtain ⟨A₀, hA₀⟩ := hbot
  set A : ℝ := min A₀ (B - 1)
  have hAB : A < B := (min_le_right _ _).trans_lt (by linarith)
  have hFA : F.cdf A ≤ 1 / 2 := by
    have h := hA₀ A (min_le_left _ _)
    rw [sub_zero, abs_of_nonneg (F.cdf_nonneg A)] at h
    exact h.le
  have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B) :=
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
      dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
      exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
  have hftc_inv : ∀ u v : ℝ, u ≤ v → v ≤ B →
      HasRInt (fun t => ((t - x) ^ 2)⁻¹) u v ((u - x)⁻¹ - (v - x)⁻¹) := fun u v huv hvB => by
    have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t :=
      fun t ht => by
      have hne : t - x ≠ 0 := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
        simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
      simpa [Function.comp_def] using (hasDerivAt_neg_inv hne).comp t hsub
    have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc u v) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => by
        dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]).neg
    have h := hasRInt_of_hasDerivAt huv (hinv_c.mono fun t ht => ht.2.trans hvB) hFc hderiv
    convert h using 1; ring
  -- Bound rInt (B - R) B ≤ (1/2) * (A - x)⁻¹ - (B - x)⁻¹ for large R
  have hR_le : ∀ R : ℝ, B - A + 1 ≤ R →
      rInt (B - R) B (fun t => F.cdf t / (t - x) ^ 2) ≤
        ((1 / 2 : ℝ) * (A - x)⁻¹ - (B - x)⁻¹) + (1 / 2 : ℝ) * (B - R - x)⁻¹ := by
    intro R hR
    have h1 : B - R ≤ A := by linarith
    have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    have hsplit : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) +
        rInt A B (fun t => F.cdf t / (t - x) ^ 2) =
        rInt (B - R) B (fun t => F.cdf t / (t - x) ^ 2) := by
      rw [hfn_eq]
      exact rInt_add_adjacent_of_mono_mul_continuousOn h1 hAB.le (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2)
    have hleft : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) ≤
        (1 / 2 : ℝ) * ((B - R - x)⁻¹ - (A - x)⁻¹) := by
      have hint_l : RIntegrable (fun t => F.cdf t / (t - x) ^ 2) (B - R) A := by
        rw [hfn_eq]
        exact rIntegrable_mono_mul_continuousOn h1 (F.mono.monotoneOn _)
          (hinv_c.mono fun t ht => ht.2.trans hAB.le)
      exact hasRInt_mono h1 (hasRInt_rInt hint_l)
        (hasRInt_const_mul (1 / 2 : ℝ) (hftc_inv (B - R) A h1 hAB.le))
        (fun t ht => by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right ((F.mono ht.2).trans hFA) (by positivity))
    have hright : rInt A B (fun t => F.cdf t / (t - x) ^ 2) ≤ (A - x)⁻¹ - (B - x)⁻¹ := by
      have hint_r : RIntegrable (fun t => F.cdf t / (t - x) ^ 2) A B := by
        rw [hfn_eq]
        exact rIntegrable_mono_mul_continuousOn hAB.le (F.mono.monotoneOn _)
          (hinv_c.mono fun t ht => ht.2)
      exact hasRInt_mono hAB.le (hasRInt_rInt hint_r) (hftc_inv A B hAB.le le_rfl)
        (fun t _ => by
          rw [div_eq_mul_inv]
          calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
            _ = ((t - x) ^ 2)⁻¹ := one_mul _)
    linarith
  -- Pass R → ∞: (B - R - x)⁻¹ → 0, hence impIntIic B ≤ (1/2) * (A - x)⁻¹ - (B - x)⁻¹
  have hi : ImpIntegrableIic B (fun t => F.cdf t / (t - x) ^ 2) := by
    have hrew : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    rw [hrew]
    exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
      (fun a b hab hbB => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun a c b hac hcb hbB =>
        rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun t ht => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_of_pos (inv_pos.mpr
          (sq_pos_of_neg (by linarith)))]
        have hsq : (B - t) ^ 2 ≤ (t - x) ^ 2 := by nlinarith
        have hpos : 0 < (B - t) ^ 2 := by nlinarith
        calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
          _ = 1 / (t - x) ^ 2 := by rw [one_mul, one_div]
          _ ≤ 1 / (B - t) ^ 2 := div_le_div_of_nonneg_left zero_le_one hpos hsq)).1
  have hrhs_lim :
    Tendsto (fun R : ℝ => ((1 / 2 : ℝ) * (A - x)⁻¹ - (B - x)⁻¹) + (1 / 2 : ℝ) * (B - R - x)⁻¹)
      atTop (𝓝 ((1 / 2 : ℝ) * (A - x)⁻¹ - (B - x)⁻¹)) := by
    have h0 : Tendsto (fun R : ℝ => (B - R - x)⁻¹) atTop (𝓝 0) := by
      have hneg : Tendsto (fun R : ℝ => -(B - R - x)) atTop atTop := by
        have hrew : (fun R : ℝ => -(B - R - x)) = fun R => R + (x - B) := by ext R; ring
        rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
      have hinv := (tendsto_inv_atTop_zero.comp hneg).neg
      simp only [neg_zero] at hinv
      exact hinv.congr fun R => by
        simp only [Function.comp_apply]
        rw [← inv_neg]; congr 1; ring
    simpa using tendsto_const_nhds.add (h0.const_mul (1 / 2 : ℝ))
  have hlim_le := le_of_tendsto_of_tendsto (hasImpIntIic_impIntIic hi).2 hrhs_lim
    ((eventually_ge_atTop (B - A + 1)).mono hR_le)
  have hAx_neg : (A - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  rw [ProbLaw.stieltjesReal]
  dsimp only [B] at hlim_le hAx_neg ⊢
  linarith

/-- For compactly supported laws (`supp(ν) ⊆ [A, B]`), `S_ν(x) = (A - x)⁻¹ - ∫_A^B (1 - F(t))/(t -
x)² dt`. -/
lemma ProbLaw.stieltjesReal_compact_formula (F : ProbLaw) (hbdd_above : BddAbove F.support)
    (hbdd_below : BddBelow F.support) {A B x : ℝ}
    (hA : A < sInf F.support) (hB : sSup F.support < B) (hBx : B < x) :
    F.stieltjesReal x = (A - x)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) := by
  have hAB : A ≤ B := by
    obtain ⟨s₀, hs₀⟩ := F.support_nonempty
    exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans
      ((le_csSup hbdd_above hs₀).trans_lt hB).le
  rw [F.stieltjesReal_eq_at_cutoff hbdd_above hB hBx]
  have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B) :=
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
      dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
      exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
  -- impIntIic B equals rInt A B because F.cdf t = 0 for t ≤ A
  have hi_eq : impIntIic B (fun t => F.cdf t / (t - x) ^ 2) =
    rInt A B (fun t => F.cdf t / (t - x) ^ 2) := by
    have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    have hhas :
      HasImpIntIic B (fun t =>
      F.cdf t / (t - x) ^ 2) (rInt A B (fun t => F.cdf t / (t - x) ^ 2)) := by
      refine ⟨fun R hR => ?_, ?_⟩
      · rw [hfn_eq]
        exact rIntegrable_mono_mul_continuousOn (by
          linarith) (F.mono.monotoneOn _) (hinv_c.mono fun t ht => ht.2)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (B - A + 1)] with R hR
        have h1 : B - R ≤ A := by linarith
        have hsplit : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) +
            rInt A B (fun t => F.cdf t / (t - x) ^ 2) =
            rInt (B - R) B (fun t => F.cdf t / (t - x) ^ 2) := by
          rw [hfn_eq]
          exact rInt_add_adjacent_of_mono_mul_continuousOn h1 hAB (F.mono.monotoneOn _)
            (hinv_c.mono fun t ht => ht.2)
        have hzero : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) = 0 := by
          have hz := hasRInt_congr (f := fun _ => (0 : ℝ)) (g := fun t => F.cdf t / (t - x) ^ 2) h1
            (fun t ht => by
              rw [F.cdf_eq_zero_of_lt_sInf hbdd_below (ht.2.trans hA), zero_div])
            (hasRInt_const 0 (B - R) A)
          rw [zero_mul] at hz
          exact rInt_eq_of_hasRInt hz
        linarith
    exact impIntIic_eq_of_hasImpIntIic hhas
  rw [hi_eq]
  -- Split ∫_A^B F(t)/(t-x)² = ∫_A^B 1/(t-x)² - ∫_A^B (1 - F(t))/(t-x)²
  have hftc : HasRInt (fun t => ((t - x) ^ 2)⁻¹) A B ((A - x)⁻¹ - (B - x)⁻¹) := by
    have hderiv : ∀ t ∈ Set.Ioo A B, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t :=
      fun t ht => by
      have hne : t - x ≠ 0 := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
        simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
      simpa [Function.comp_def] using (hasDerivAt_neg_inv hne).comp t hsub
    have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc A B) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => by
        dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]).neg
    have h := hasRInt_of_hasDerivAt hAB (hinv_c.mono fun t ht => ht.2) hFc hderiv
    convert h using 1; ring
  have hF_int : RIntegrable (fun t => F.cdf t / (t - x) ^ 2) A B := by
    have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    rw [hfn_eq]
    exact rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) (hinv_c.mono fun t ht => ht.2)
  have hsub := hasRInt_sub hftc (hasRInt_rInt hF_int)
  have hcongr : HasRInt (fun t => (1 - F.cdf t) / (t - x) ^ 2) A B
      (((A - x)⁻¹ - (B - x)⁻¹) - rInt A B (fun t => F.cdf t / (t - x) ^ 2)) :=
    hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv, div_eq_mul_inv]; ring) hsub
  have heq := rInt_eq_of_hasRInt hcongr
  linarith

/-- For compactly supported laws, `S_ν(x)` is strictly increasing on `(sup supp(ν), ∞)`. -/
lemma ProbLaw.stieltjesReal_strictMono (F : ProbLaw) (hbdd_above : BddAbove F.support)
    (hbdd_below : BddBelow F.support) {x₁ x₂ : ℝ}
    (hx₁ : sSup F.support < x₁) (h12 : x₁ < x₂) :
    F.stieltjesReal x₁ < F.stieltjesReal x₂ := by
  set A := sInf F.support - 1
  set B := (sSup F.support + x₁) / 2
  have hA : A < sInf F.support := by dsimp only [A]; linarith
  have hB1 : sSup F.support < B := by dsimp only [B]; linarith
  have hB2 : B < x₁ := by dsimp only [B]; linarith
  have hAB : A ≤ B := by
    obtain ⟨s₀, hs₀⟩ := F.support_nonempty
    exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans
      ((le_csSup hbdd_above hs₀).trans_lt hB1).le
  rw [F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 hB2,
    F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 (hB2.trans h12)]
  have hterm1 : (A - x₁)⁻¹ < (A - x₂)⁻¹ := by
    have h1 : x₁ - A < x₂ - A := by linarith
    have hpos1 : 0 < x₁ - A := by linarith
    have hinv : (x₂ - A)⁻¹ < (x₁ - A)⁻¹ := inv_strictAnti₀ hpos1 h1
    have hr1 : (A - x₁)⁻¹ = -(x₁ - A)⁻¹ := by rw [← inv_neg]; congr 1; ring
    have hr2 : (A - x₂)⁻¹ = -(x₂ - A)⁻¹ := by rw [← inv_neg]; congr 1; ring
    linarith
  -- Compare integrals: (1 - F(t)) / (t - x₂)² ≤ (1 - F(t)) / (t - x₁)²
  have hint_sub : ∀ x : ℝ, B < x → RIntegrable (fun t => (1 - F.cdf t) / (t - x) ^ 2) A B :=
    fun x hBx => by
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Icc A B) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
        dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
        exact ne_of_gt (sq_pos_of_neg (by linarith [ht.2]))
    have h1 := rIntegrable_of_continuousOn hAB hinv_c
    have h2 : RIntegrable (fun t => F.cdf t * ((t - x) ^ 2)⁻¹) A B :=
      rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) hinv_c
    have hs := hasRInt_sub (hasRInt_rInt h1) (hasRInt_rInt h2)
    exact ⟨_, hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv]; ring) hs⟩
  have hterm2 : rInt A B (fun t => (1 - F.cdf t) / (t - x₂) ^ 2) ≤
      rInt A B (fun t => (1 - F.cdf t) / (t - x₁) ^ 2) :=
    hasRInt_mono hAB (hasRInt_rInt (hint_sub x₂ (hB2.trans h12))) (hasRInt_rInt (hint_sub x₁ hB2))
      (fun t ht => by
        have hnn : 0 ≤ 1 - F.cdf t := sub_nonneg.mpr (F.cdf_le_one t)
        have hsq : (t - x₁) ^ 2 ≤ (t - x₂) ^ 2 := by nlinarith [ht.2]
        have hpos : 0 < (t - x₁) ^ 2 := by nlinarith [ht.2]
        exact div_le_div_of_nonneg_left hnn hpos hsq)
  linarith

/-! ### 6.2 Verbatim Mixture-Model, Effective Bulk Law, and Right-Outlier Definitions -/

/-- Matrix mode `M ∈ {H, I}` (Hessian vs. Fisher / information matrix). -/
inductive Mode : Type
  | H : Mode
  | I : Mode
  deriving DecidableEq

/-- Block column concatenation `(x, μ) ∈ ℝ^{d × (C + k)}`. -/
def joinCols {d C k : ℕ} (x : Matrix (Fin d) (Fin C) ℝ) (μ : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin (C + k)) ℝ :=
  fun r col =>
    if h : col.val < C then x r ⟨col.val, h⟩
    else μ r ⟨col.val - C, by omega⟩

/-- Feasibility of a summary Gram matrix `G ∈ ℝ^{(C+k)×(C+k)}`:
`G = (x, μ)ᵀ (x, μ)` for some ambient dimension `d` and `(x, μ)`. -/
def IsFeasibleGram {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) : Prop :=
  ∃ (d : ℕ) (x : Matrix (Fin d) (Fin C) ℝ) (μ : Matrix (Fin d) (Fin k) ℝ),
    G = (joinCols x μ)ᵀ * joinCols x μ

lemma isPsd_of_isFeasibleGram {C k : ℕ} {G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ}
    (hG : IsFeasibleGram G) : IsPsd G := by
  obtain ⟨d, x, μ, rfl⟩ := hG
  exact isPsd_transpose_mul_self (joinCols x μ)

lemma isFeasibleGram_iff_isPsd {C k : ℕ} {G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ} :
    IsFeasibleGram G ↔ IsPsd G := by
  refine ⟨isPsd_of_isFeasibleGram, fun hG => ?_⟩
  let S := psdSqrt G
  let x : Matrix (Fin (C + k)) (Fin C) ℝ := fun r i => S r ⟨i.val, by omega⟩
  let μ : Matrix (Fin (C + k)) (Fin k) ℝ := fun r b => S r ⟨C + b.val, by omega⟩
  have hjoin : joinCols x μ = S := by
    ext r col
    unfold joinCols x μ
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  refine ⟨C + k, x, μ, ?_⟩
  rw [hjoin, (psdSqrt_isPsd hG).1, psdSqrt_mul_self hG]

/-- Index of parameter vector `x_i` (`i ∈ [C]`) inside `Fin (C + k)`. -/
def idxX {C k : ℕ} (i : Fin C) : Fin (C + k) := ⟨i.val, by omega⟩

/-- Index of class mean `μ_b` (`b ∈ [k]`) inside `Fin (C + k)` (explicitly column `C + b`). -/
def idxMu {C k : ℕ} (b : Fin k) : Fin (C + k) := ⟨C + b.val, by omega⟩

/-- Top-left `C × C` block `G_{[C],[C]} = xᵀ x`. -/
def topLeftBlock {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) :
    Matrix (Fin C) (Fin C) ℝ :=
  fun i j => G (idxX i) (idxX j)

/-- Column `G_{[C], C + b} = xᵀ μ_b ∈ ℝ^C`. -/
def muColX {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (b : Fin k) : Fin C → ℝ :=
  fun i => G (idxX i) (idxMu b)

/-- First `C` coordinates `g_{[C]}` of `g ∈ ℝ^{C + k}`. -/
def headX {C k : ℕ} (g : Fin (C + k) → ℝ) : Fin C → ℝ :=
  fun i => g (idxX i)

lemma topLeftBlock_isPsd {C k : ℕ} {G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ} (hG : IsPsd G) :
    IsPsd (topLeftBlock G) :=
  isPsd_submatrix hG idxX

/-- Softmax probability `sm_α(u) = exp(u_α) / ∑_{j=1}^C exp(u_j)`. -/
noncomputable def softmax {C : ℕ} (α : Fin C) (u : Fin C → ℝ) : ℝ :=
  rexp (u α) / ∑ j : Fin C, rexp (u j)

lemma softmax_pos {C : ℕ} (α : Fin C) (u : Fin C → ℝ) : 0 < softmax α u := by
  unfold softmax
  have hden : 0 < ∑ j : Fin C, rexp (u j) :=
    lt_of_lt_of_le (rexp_pos (u α))
      (Finset.single_le_sum (f :=
        fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α))
  exact div_pos (rexp_pos _) hden

lemma softmax_le_one {C : ℕ} (α : Fin C) (u : Fin C → ℝ) : softmax α u ≤ 1 := by
  unfold softmax
  have hden : 0 < ∑ j : Fin C, rexp (u j) :=
    lt_of_lt_of_le (rexp_pos (u α))
      (Finset.single_le_sum (f :=
        fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α))
  rw [div_le_one hden]
  exact Finset.single_le_sum (f :=
    fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α)

lemma continuous_softmax {C : ℕ} (α : Fin C) : Continuous (softmax α) := by
  unfold softmax
  refine (continuous_rexp.comp (continuous_apply α)).div
    (continuous_finsetSum _ fun j _ => continuous_rexp.comp (continuous_apply j)) fun u => ?_
  have hden : 0 < ∑ j : Fin C, rexp (u j) :=
    lt_of_lt_of_le (rexp_pos (u α))
      (Finset.single_le_sum (f :=
        fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α))
  exact hden.ne'

/-- Softmax argument `G_{[C], b} + G_{[C],[C]}^{1/2} β^{-1/2} g_{[C]}` (column `C + b`). -/
noncomputable def softmaxArg {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) : Fin C → ℝ :=
  fun i => muColX G b i + ((psdSqrt (topLeftBlock G)) *ᵥ headX g) i / Real.sqrt β

/-- Weight functions `f_b^H(β^{-1/2} g; G)` and `f_b^I(β^{-1/2} g; G)`. -/
noncomputable def fWeight {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) : ℝ :=
  let s := softmax α (softmaxArg G β b g)
  match M with
  | Mode.H => s * (1 - s)
  | Mode.I => ((if c b = α then (1 : ℝ) else 0) - s) ^ 2

lemma fWeight_nonneg {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) :
    0 ≤ fWeight M c α G β b g := by
  unfold fWeight
  cases M
  · exact mul_nonneg (softmax_pos α _).le (sub_nonneg.mpr (softmax_le_one α _))
  · exact sq_nonneg _

lemma fWeight_le_one {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) :
    fWeight M c α G β b g ≤ 1 := by
  unfold fWeight
  have hs0 : 0 ≤ softmax α (softmaxArg G β b g) := (softmax_pos α _).le
  have hs1 : softmax α (softmaxArg G β b g) ≤ 1 := softmax_le_one α _
  cases M
  · nlinarith
  · split_ifs <;> nlinarith

lemma fWeight_H_le_quarter {C k : ℕ} (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) :
    fWeight Mode.H c α G β b g ≤ 1 / 4 := by
  unfold fWeight
  nlinarith [sq_nonneg (softmax α (softmaxArg G β b g) - 1 / 2)]

lemma continuous_fWeight {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) :
    Continuous (fWeight M c α G β b) := by
  have harg : Continuous (softmaxArg G β b) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun g : Fin (C + k) → ℝ =>
      muColX G b i + (∑ j : Fin C, psdSqrt (topLeftBlock G) i j * g (idxX j)) / Real.sqrt β)
    refine continuous_const.add ?_
    refine (continuous_finsetSum _ fun j _ => ?_).div_const _
    exact continuous_const.mul (continuous_apply (idxX j))
  have hsm : Continuous (fun g => softmax α (softmaxArg G β b g)) :=
    (continuous_softmax α).comp harg
  unfold fWeight
  cases M
  · exact hsm.mul (continuous_const.sub hsm)
  · exact (continuous_const.sub hsm).pow 2

lemma polyGrowth_fWeight {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) :
    PolyGrowth (C + k) (fWeight M c α G β b) :=
  polyGrowth_of_bounded (continuous_fWeight M c α G β b) zero_le_one fun g => by
    rw [abs_of_nonneg (fWeight_nonneg M c α G β b g)]
    exact fWeight_le_one M c α G β b g

/-- Mixture expectation `∑_{b=1}^k p_b E_{g ~ N(0, I_{C+k})}[h b g]`. -/
noncomputable def mixExpect {C k : ℕ} (p : Fin k → ℝ) (h : Fin k → (Fin (C + k) → ℝ) → ℝ) : ℝ :=
  ∑ b : Fin k, p b * gaussExpect (C + k) (h b)

/-- Effective bulk law predicate: `ν` solves the fixed-point Stieltjes equation on `ℂ⁺`:
  `1 + z S(z) = φ ∑_{b=1}^k p_b E[ (S(z) f_b^M) / (β φ + S(z) f_b^M) ]`. -/
def IsEffectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (ν : ProbLaw) : Prop :=
  ∀ z : Cx, 0 < z.im →
    1 + z * ν.stieltjes z =
      Cx.ofReal φ * ∑ b : Fin k, Cx.ofReal (p b) *
        ⟨gaussExpect (C + k) (fun g =>
           let w := Cx.ofReal (fWeight M c α G β b g)
           ((ν.stieltjes z * w) / (Cx.ofReal (β * φ) + ν.stieltjes z * w)).re),
         gaussExpect (C + k) (fun g =>
           let w := Cx.ofReal (fWeight M c α G β b g)
           ((ν.stieltjes z * w) / (Cx.ofReal (β * φ) + ν.stieltjes z * w)).im)⟩

/-- Effective spike matrix `F^M(z, G) ∈ ℝ^{(C+k)×(C+k)}` relative to a bulk law `ν`. -/
noncomputable def FMatrixOf {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (ν : ProbLaw) (z : ℝ) : Matrix (Fin (C + k)) (Fin (C + k)) ℝ :=
  let s := ν.stieltjesReal z
  fun i j =>
    β * φ * ∑ b : Fin k, p b *
      gaussExpect (C + k) (fun g =>
        let fb := fWeight M c α G β b g
        (fb / (β * φ + s * fb)) *
          (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
          (g j / Real.sqrt β + psdSqrt G j (idxMu b)))

/-- Effective right-outlier set `O_M(β, G)` relative to a bulk law `ν`:
`{z ∈ ℝ : det(z I_q - F^M(z, G)) = 0 ∧ z > sup supp(ν)}`. -/
def effectiveRightOutliersOf {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (ν : ProbLaw) : Set ℝ :=
  {z : ℝ | Matrix.det (z • (1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) -
             FMatrixOf M p c α φ β G ν z) = 0 ∧
           BddAbove ν.support ∧ sSup ν.support < z}

end ProblemDefinitions

/-! ## Section 7: Effective Bulk Law, Stieltjes Inversion, and Spectral-Edge Bounds -/

section EffectiveBulkTheory

/-! ### 7.1 Stieltjes Inversion, Uniqueness, Support Exclusion, and Real-Axis Limit -/

lemma inv_sq_sub_re_im (t x η : ℝ) :
    (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).re = ((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2 ∧
    (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).im = (2 * η * (t - x)) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
  have hsq : (Cx.ofReal t - Cx.mk x η) ^ 2 = ⟨(t - x) ^ 2 - η ^ 2, -(2 * η * (t - x))⟩ := by
    rw [sq]; ext <;> simp <;> ring
  have hns : ((Cx.ofReal t - Cx.mk x η) ^ 2).normSq = ((t - x) ^ 2 + η ^ 2) ^ 2 := by
    rw [hsq]; unfold Cx.normSq; ring
  constructor
  · rw [Cx.inv_re, hns, hsq]
  · rw [Cx.inv_im, hns, hsq]; simp

lemma inv_sq_sub_abs_le {t x η : ℝ} (hη : 0 < η) (ht : 1 ≤ |t|) :
    (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs ≤ max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 := by
  have hns : (Cx.ofReal t - Cx.mk x η).normSq = (t - x) ^ 2 + η ^ 2 := by
    unfold Cx.normSq; simp
  have habs : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
    rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq, hns]
  rw [habs]
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  by_cases hbig : 2 * |x| + 1 ≤ |t|
  · have htx : |t| / 2 ≤ |t - x| := by
      have h1 : |t| - |x| ≤ |t - x| := abs_sub_abs_le_abs_sub t x
      linarith
    have hsq : t ^ 2 / 4 ≤ (t - x) ^ 2 := by
      have h1 : (|t| / 2) ^ 2 ≤ |t - x| ^ 2 := pow_le_pow_left₀ (by positivity) htx 2
      rw [sq_abs, div_pow, sq_abs] at h1; linarith
    have hden : t ^ 2 / 4 ≤ (t - x) ^ 2 + η ^ 2 := by nlinarith
    calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hden
      _ = 4 / t ^ 2 := by field_simp [ht2.ne']
      _ ≤ max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_right (le_max_left _ _) ht2.le
  · push Not at hbig
    have htsq : t ^ 2 ≤ (2 * |x| + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbig.le 2
    have hden : η ^ 2 ≤ (t - x) ^ 2 + η ^ 2 := by nlinarith
    calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (η ^ 2)⁻¹ := inv_anti₀ (by positivity) hden
      _ = ((2 * |x| + 1) ^ 2 / η ^ 2) / (2 * |x| + 1) ^ 2 := by
          have h2x : (2 * |x| + 1) ^ 2 ≠ 0 := by positivity
          field_simp [h2x, hη.ne']
      _ ≤ ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) ht2 htsq
      _ ≤ max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_right (le_max_right _ _) ht2.le


end EffectiveBulkTheory
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
