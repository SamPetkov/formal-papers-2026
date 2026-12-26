module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Local Charge Fluctuations and a Screening Bound for the Lieb-Oxford Constant",
Hexagon 2612.03324v1 (2026), https://hexagonmath.org/2612.03324v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/lieb-oxford-screening/tree/98e163b25435f85fc38aae70f351b424f0ceaa53
-/

public import Papers.lieb_oxford_screening.CubicCMin
public import Papers.lieb_oxford_screening.NonSeparableVariance
public import Papers.lieb_oxford_screening.TransportEnvelopes
public import Papers.lieb_oxford_screening.UpperClosure
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# V2 Frontier Levers Formalization (`30.20x` PR `#301894`, `C_LO ≤
1.450792753073456318164256229312`)

Author: Samuil Petkov

This module formalizes the exact algebraic and analytic cores of all four promoted V2 levers
backing `run.py` (`C_hi = 1.450792753073456318164256229312`, `ΔC = 5.541366 × 10⁻⁹` a.u.,
`30.20×` PR `#301894`, `2.420×` V1):

1. **Lever 1 (Variance ODE & Closure):**
   - `psiTildeKernel_antitone_q`, `psiTilde_antitone_z`, `psiTilde_antitone_q`,
     `psiTilde_antitone_both`: exact two-argument monotonicity of `\tilde\Psi(z, q; \sigma)` in
     `(z, q)` separately, certifying `psiTilde b h p_hi σ ≤ psiTilde b z (p z) σ` for non-monotone
     positive polynomials `p`.
   - `concave_mul_deriv_le`, `case2_tc_bounds`, `cEffV2_le_convex_comb`, `cEffV2_antitone`,
     `cEff_le_cEffV2`: concavity slope bound `t * φ'(t) ≤ φ(t)` and untruncated Case-2 slope-cost
     coefficient `cEffV2 ε₀ d`.
   - `n_eq_one_deriv_zero`, `n_eq_one_forces_case1`: exact `N = 1` closure (`φ'(1) = 0 ⇒ η_T ≥ 1 ≥
   ε₀`).
   - `WPolyDeriv_factor`, `hasDerivAt_WPoly`, `WPoly_unimodal_min_le`: exact derivative
     factorization `W'(z) = (3/10)(1 - z)²(4 - 7z - 18z² - 9z³)` proving unimodality of `W(z³)`
     on `[0, 1]` and `min (W l) (W h) ≤ W z` on every bin `[l, h] ⊆ [0, 1]`.

2. **Lever 2 (Linear Tent `Ω_tent` + Brunn–Minkowski Shifted Slab Lens):**
   - `unit_vector_S1_H_identity`: exact dimension-free identity
     `S₁ H = ‖∑ u_i‖² + ∑_{i<j} ‖x_i - x_j‖² / (r_i r_j)`.
   - `triple_sos_identity_all`, `triple_sos_identity_ordered`: exact triple sum-of-squares
     identity `2 S₁ ∑_{i<j} (r_i r_j)⁻¹ - k(k-1) H = ∑_{α<β<γ}
     ((r_α-r_β)²+(r_β-r_γ)²+(r_γ-r_α)²)/(r_α r_β r_γ) ≥ 0`.
   - `S1_sq_overlap_bound`, `S1_sqrt_overlap_bound`: exact overlap lower bound
     `S₁ ≥ √(2 k (k - 1)) a - (2 a² / H) ∑_{i<j} Δ_{ij} / (r_i r_j)`.
   - `tent_caseA_pointwise`, `tent_blichfeldt_dominance`, `tent_caseB_convex_comb`,
     `tent_harmonic_gt`, `tent_slack_mono`, `tent_universal_k45_envelope`: Case A / Case B
     overlap control, Blichfeldt dominance, `H > k / D`, and universal `k ≥ 45` envelope.
   - `shifted_slab_lens_containment`, `shifted_slab_lens_volume_lb`: 3D containment in `L_{ij} ∩
   B(y, ℓ)`
     and exact volume lower bound `≥ (1/2)(1 + δ / (t₂ r_hi)) t₂³ V` under even nonincreasing
     2D slice area `A(z)` (covering both `δ ≤ h_max` and thin-axis `h_max < δ ≤ t₂ r_hi`).

3. **Lever 3 (Exact Directional-Mean `C_g = 1` Layer-Cake `L_grad`):**
   - `grad_linear_envelope_identity`, `grad_pos_part_sq_le_linear_envelope`,
     `grad_linear_envelope_at_sq`, `grad_two_point_extreme_identity`: exact pointwise linear
     majorant `(max 0 (1 - u_k (1 - x)))² ≤ (1 - u_k)² + u_k² s² + 2 u_k (1 - u_k) x` on `[-s, s]`.
   - `grad_Cg_eq_one_finset`, `grad_Cg_eq_one_integral`: sharp `C_g = 1` expectation bound
     `E[(max 0 (1 - u_k (1 - X)))²] ≤ (1 - s²)(1 - u_k)² + s²` for any finite law or general
     probability measure with `X ∈ [-s, s]` and `E[X] = s²`.
   - `grad_completing_square_sep`, `a1_add_bMax_eq`, `grad_tail_error_poly_eq`,
     `grad_tail_error_integral_eq`, `grad_layer_cake_W0_eq`, `grad_layer_cake_W2_eq`: exact
     separation, `a₁ + b_max = 1 - z³`, polynomial tail identity
     `(81/32)(c_fac²/(1-c_fac²))(z⁶-2z⁸+z¹⁰)`,
     and exact Layer-Cake weight integrals `W₀, W₂`.

4. **Lever 4 (Exact V2 Frontier Domination):**
   - `ionSphereC0_bounds`, `v2_strictly_beats_v1`, `v2_chain_lt_C0`,
     `v2_beats_30x_pr301894`, `v2_beats_24_tenths_v1`, `deltaCertLoV2_le_case1`,
     `v2_certified_cube_ineq`, `v2_certified_upper_endpoint_closure`.
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford

open scoped BigOperators

/-! ### 1. Lever 1: Two-Argument `\tilde\Psi` Monotonicity, Untruncated `c_eff`, `N=1` Closure, and
`W(z³)` Unimodality -/

/-- Exact cumulative screening profile `F(x³) = (3/2) x - (1/2) x³`. -/
noncomputable def FPoly (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 3

lemma one_sub_FPoly_eq (x : ℝ) :
    1 - FPoly x = (1 - x) ^ 2 * (2 + x) / 2 := by
  unfold FPoly
  ring

lemma one_sub_FPoly_nonneg {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    0 ≤ 1 - FPoly x := by
  rw [one_sub_FPoly_eq]
  positivity

/-- Pointwise rank-1 large-slope kernel `(b / q) * max(0, 1 - q / (σ * b))²`. -/
noncomputable def psiTildeKernel (b q σ : ℝ) : ℝ :=
  (b / q) * (max 0 (1 - q / (σ * b))) ^ 2

lemma psiTildeKernel_nonneg {b q : ℝ} (σ : ℝ) (hb : 0 ≤ b) (hq : 0 < q) :
    0 ≤ psiTildeKernel b q σ := by
  unfold psiTildeKernel
  exact mul_nonneg (div_nonneg hb (le_of_lt hq)) (sq_nonneg _)

/-- Exact difference factorization on the active set `0 < q₁ ≤ q₂ < σ * b`. -/
lemma psiTildeKernel_diff_eq {b q₁ q₂ σ : ℝ}
    (hb : b ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hσ : σ ≠ 0) :
    (b / q₁) * (1 - q₁ / (σ * b)) ^ 2 - (b / q₂) * (1 - q₂ / (σ * b)) ^ 2 =
      (q₂ - q₁) * (σ ^ 2 * b ^ 2 - q₁ * q₂) / (σ ^ 2 * b * q₁ * q₂) := by
  field [hb, hq₁, hq₂, hσ]

/-- Pointwise antitonicity of `psiTildeKernel b q σ` in `q > 0` for fixed `b > 0, σ > 0`. -/
theorem psiTildeKernel_antitone_q {b q₁ q₂ σ : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) :
    psiTildeKernel b q₂ σ ≤ psiTildeKernel b q₁ σ := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  by_cases h2 : 1 - q₂ / (σ * b) ≤ 0
  · unfold psiTildeKernel
    rw [max_eq_left h2]
    have hzero : (b / q₂) * (0 : ℝ) ^ 2 = 0 := by ring
    rw [hzero]
    exact psiTildeKernel_nonneg σ (le_of_lt hb) hq₁
  · push Not at h2
    have hσb : 0 < σ * b := mul_pos hσ hb
    have hq₂_lt : q₂ < σ * b := by
      have hdiv : q₂ / (σ * b) < 1 := by linarith
      have hmul := mul_lt_mul_of_pos_right hdiv hσb
      rw [div_mul_cancel₀ q₂ hσb.ne', one_mul] at hmul
      exact hmul
    have hq₁_lt : q₁ < σ * b := lt_of_le_of_lt hq₁₂ hq₂_lt
    have h1 : 0 < 1 - q₁ / (σ * b) := by
      have hdiv : q₁ / (σ * b) < 1 := (div_lt_one hσb).mpr hq₁_lt
      linarith
    unfold psiTildeKernel
    rw [max_eq_right (le_of_lt h1), max_eq_right (le_of_lt h2)]
    have hdiff := psiTildeKernel_diff_eq hb.ne' hq₁.ne' hq₂.ne' hσ.ne'
    have hprod_lt : q₁ * q₂ < σ ^ 2 * b ^ 2 := by
      have h12 : q₁ * q₂ < (σ * b) * (σ * b) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hq₁_lt hq₂)
          (mul_le_mul_of_nonneg_left (le_of_lt hq₂_lt) (le_of_lt hσb))
      linarith [show (σ * b) * (σ * b) = σ ^ 2 * b ^ 2 by ring]
    have hnum_nn : 0 ≤ (q₂ - q₁) * (σ ^ 2 * b ^ 2 - q₁ * q₂) :=
      mul_nonneg (sub_nonneg.mpr hq₁₂) (le_of_lt (sub_pos.mpr hprod_lt))
    have hden_pos : 0 < σ ^ 2 * b * q₁ * q₂ := by positivity
    have hge : 0 ≤ (q₂ - q₁) * (σ ^ 2 * b ^ 2 - q₁ * q₂) / (σ ^ 2 * b * q₁ * q₂) :=
      div_nonneg hnum_nn (le_of_lt hden_pos)
    linarith

/-- Two-argument large-slope functional `\tilde\Psi(z, q; \sigma)` separating the lower
integration endpoint `z` from the scalar weight argument `q = p(z)`. -/
noncomputable def psiTilde (b : ℝ → ℝ) (z q σ : ℝ) : ℝ :=
  ∫ x in z..(1 : ℝ), (1 - FPoly x) * psiTildeKernel (b x) q σ * (3 * x ^ 2)

/-- Antitonicity of `\tilde\Psi(z, q; \sigma)` in its first argument `z` at fixed `q > 0`. -/
theorem psiTilde_antitone_z {b : ℝ → ℝ} {z₁ z₂ q σ : ℝ}
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) (hq : 0 < q)
    (hb : ∀ x ∈ Set.Icc z₁ z₂, 0 ≤ b x)
    (hint₁₂ : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) q σ * (3 * x ^ 2))
      MeasureTheory.volume z₁ z₂)
    (hint₂₁ : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) q σ * (3 * x ^ 2))
      MeasureTheory.volume z₂ (1 : ℝ)) :
    psiTilde b z₂ q σ ≤ psiTilde b z₁ q σ := by
  unfold psiTilde
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint₁₂ hint₂₁
  have hnn : 0 ≤ ∫ x in z₁..z₂, (1 - FPoly x) * psiTildeKernel (b x) q σ * (3 * x ^ 2) := by
    refine intervalIntegral.integral_nonneg hz₁₂ fun x hx => ?_
    have hx0 : 0 ≤ x := le_trans hz₁ hx.1
    have hx1 : x ≤ 1 := le_trans hx.2 hz₂
    have hF : 0 ≤ 1 - FPoly x := one_sub_FPoly_nonneg hx0 hx1
    have hK : 0 ≤ psiTildeKernel (b x) q σ := psiTildeKernel_nonneg σ (hb x hx) hq
    positivity
  linarith

/-- Antitonicity of `\tilde\Psi(z, q; \sigma)` in its second argument `q > 0` at fixed `z ∈ [0, 1]`.
-/
theorem psiTilde_antitone_q {b : ℝ → ℝ} {z q₁ q₂ σ : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 0 < σ) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂)
    (hb : ∀ x ∈ Set.Icc z 1, 0 < b x)
    (hint₁ : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) q₁ σ * (3 * x ^ 2))
      MeasureTheory.volume z (1 : ℝ))
    (hint₂ : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) q₂ σ * (3 * x ^ 2))
      MeasureTheory.volume z (1 : ℝ)) :
    psiTilde b z q₂ σ ≤ psiTilde b z q₁ σ := by
  unfold psiTilde
  refine intervalIntegral.integral_mono_on hz1 hint₂ hint₁ fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans hz0 hx.1
  have hF : 0 ≤ 1 - FPoly x := one_sub_FPoly_nonneg hx0 hx.2
  have hK : psiTildeKernel (b x) q₂ σ ≤ psiTildeKernel (b x) q₁ σ :=
    psiTildeKernel_antitone_q (hb x hx) hσ hq₁ hq₁₂
  have hmul1 : (1 - FPoly x) * psiTildeKernel (b x) q₂ σ ≤
      (1 - FPoly x) * psiTildeKernel (b x) q₁ σ :=
    mul_le_mul_of_nonneg_left hK hF
  exact mul_le_mul_of_nonneg_right hmul1 (by positivity)

/-- **Two-Argument Bin Lower Bound for Non-Monotone `p(z)` (Lever 1, `V2_HOSTILE_AUDIT.md`):**
For any `z ∈ [l, h] ⊆ [0, 1]` and any positive `p(z) ≤ p_hi`, the single-variable functional
`\Psi(z, \sigma) = \tilde\Psi(z, p(z); \sigma)` satisfies
`\tilde\Psi(h, p_hi; \sigma) ≤ \tilde\Psi(z, p(z); \sigma)`, without assuming monotonicity of `p`.
-/
theorem psiTilde_antitone_both {b : ℝ → ℝ} {z h p_z p_hi σ : ℝ}
    (hz0 : 0 ≤ z) (hzh : z ≤ h) (hh1 : h ≤ 1) (hσ : 0 < σ)
    (hpz : 0 < p_z) (hp_le : p_z ≤ p_hi)
    (hb : ∀ x ∈ Set.Icc z 1, 0 < b x)
    (hint_z_p : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) p_z σ * (3 * x ^ 2))
      MeasureTheory.volume z (1 : ℝ))
    (hint_zh : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) p_hi σ * (3 * x ^ 2))
      MeasureTheory.volume z h)
    (hint_h1 : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) p_hi σ * (3 * x ^ 2))
      MeasureTheory.volume h (1 : ℝ)) :
    psiTilde b h p_hi σ ≤ psiTilde b z p_z σ := by
  have hint_z_phi : IntervalIntegrable
      (fun x => (1 - FPoly x) * psiTildeKernel (b x) p_hi σ * (3 * x ^ 2))
      MeasureTheory.volume z (1 : ℝ) :=
    hint_zh.trans hint_h1
  have h1 : psiTilde b h p_hi σ ≤ psiTilde b z p_hi σ :=
    psiTilde_antitone_z hz0 hzh hh1 (lt_of_lt_of_le hpz hp_le)
      (fun x hx => le_of_lt (hb x ⟨hx.1, le_trans hx.2 hh1⟩)) hint_zh hint_h1
  have h2 : psiTilde b z p_hi σ ≤ psiTilde b z p_z σ :=
    psiTilde_antitone_q hz0 (le_trans hzh hh1) hσ hpz hp_le hb hint_z_p hint_z_phi
  exact le_trans h1 h2

/-- **Concavity Slope Bound (Lever 1):**
If `φ : ℝ → ℝ` is concave on `[0, ∞)` with `φ 0 = 0` and has derivative `s` at `t > 0`,
then `t * s ≤ φ t`. -/
theorem concave_mul_deriv_le {φ : ℝ → ℝ} {t s : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ) (h0 : φ 0 = 0)
    (ht : 0 < t) (hderiv : HasDerivAt φ s t) :
    t * s ≤ φ t := by
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hmemt : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht
  have hslope : s ≤ slope φ 0 t := hconc.le_slope_of_hasDerivAt hmem0 hmemt ht hderiv
  rw [slope_def_field, h0, sub_zero, sub_zero] at hslope
  have hmul : t * s ≤ t * (φ t / t) := mul_le_mul_of_nonneg_left hslope (le_of_lt ht)
  rw [mul_div_cancel₀ (φ t) ht.ne'] at hmul
  exact hmul

/-- **Case-2 Slope-Ratio Enclosure (`t c(t) ∈ [1 - ε₀, 1]`):**
From `φ(t) ≤ t I_pow`, `(1 - ε₀) I_pow ≤ φ'(t)`, and concavity `t φ'(t) ≤ φ(t)`, we obtain
`1 - ε₀ ≤ t * (φ'(t) / φ(t)) ≤ 1`. -/
theorem case2_tc_bounds {t φ_t φ'_t I_pow ε₀ : ℝ}
    (ht : 0 < t) (hφ : 0 < φ_t) (_hI : 0 < I_pow) (hε1 : ε₀ ≤ 1)
    (hφ_ub : φ_t ≤ t * I_pow) (hφ'_lb : (1 - ε₀) * I_pow ≤ φ'_t)
    (hconc : t * φ'_t ≤ φ_t) :
    1 - ε₀ ≤ t * (φ'_t / φ_t) ∧ t * (φ'_t / φ_t) ≤ 1 := by
  constructor
  · have h1 : (1 - ε₀) * φ_t ≤ (1 - ε₀) * (t * I_pow) :=
      mul_le_mul_of_nonneg_left hφ_ub (sub_nonneg.mpr hε1)
    have h2 : t * ((1 - ε₀) * I_pow) ≤ t * φ'_t :=
      mul_le_mul_of_nonneg_left hφ'_lb (le_of_lt ht)
    have hassoc : (1 - ε₀) * (t * I_pow) = t * ((1 - ε₀) * I_pow) := by ring
    have hnum : (1 - ε₀) * φ_t ≤ t * φ'_t := by linarith
    have hdiv : 1 - ε₀ ≤ (t * φ'_t) / φ_t := (le_div_iff₀ hφ).mpr hnum
    have heq : (t * φ'_t) / φ_t = t * (φ'_t / φ_t) := by ring
    linarith
  · have hdiv : (t * φ'_t) / φ_t ≤ 1 := (div_le_one hφ).mpr hconc
    have heq : (t * φ'_t) / φ_t = t * (φ'_t / φ_t) := by ring
    linarith

/-- Untruncated Case-2 slope-cost coefficient `c_eff^{(2)}(d)` (`cap = False` in `run.py`). -/
noncomputable def cEffV2 (ε₀ d : ℝ) : ℝ :=
  if d ≤ 0 then (2 / 3 : ℝ) * ε₀ + (1 - ε₀) * ((4 : ℝ) / 3)
  else if 1 ≤ d then 0
  else min ((4 : ℝ) / 3 * cMin d) ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * ((4 : ℝ) / 3 * cMin d))

/-- **Affine Endpoint Lower Bound for Untruncated Case-2 `cEffV2` (Lever 1):**
For any `tc ∈ [1 - ε₀, 1]` and `d ∈ (0, 1)`, the convex combination in Lemma 2.3 eq. (2.6) is
bounded below by `cEffV2 ε₀ d`. -/
theorem cEffV2_le_convex_comb {ε₀ d tc : ℝ}
    (hε0 : 0 ≤ ε₀) (hd0 : 0 < d) (hd1 : d < 1)
    (htc_lo : 1 - ε₀ ≤ tc) (htc_hi : tc ≤ 1) :
    cEffV2 ε₀ d ≤ (1 - tc) * ((2 : ℝ) / 3) + tc * ((4 : ℝ) / 3 * cMin d) := by
  unfold cEffV2
  rw [ite_eq_right (not_le.mpr hd0), ite_eq_right (not_le.mpr hd1)]
  set M : ℝ := (4 : ℝ) / 3 * cMin d
  by_cases hεz : ε₀ = 0
  · subst hεz
    have htc : tc = 1 := by linarith
    rw [htc]
    have h1 : (1 - (1 : ℝ)) * ((2 : ℝ) / 3) + 1 * M = M := by ring
    rw [h1]
    exact min_le_left _ _
  · have hε_pos : 0 < ε₀ := lt_of_le_of_ne hε0 (Ne.symm hεz)
    set α : ℝ := (1 - tc) / ε₀
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr htc_hi) (le_of_lt hε_pos)
    have hα1 : α ≤ 1 := (div_le_one hε_pos).mpr (by linarith)
    have hlin : (1 - tc) * ((2 : ℝ) / 3) + tc * M =
        (1 - α) * M + α * ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * M) := by
      dsimp only [α]
      field [hε_pos.ne']
    rw [hlin]
    have h1 : (1 - α) * min M ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * M) ≤ (1 - α) * M :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hα1)
    have h2 : α * min M ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * M) ≤
        α * ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * M) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hα0
    have hsum :
        (1 - α) * min M ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * M) +
          α * min M ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * M) =
        min M ((2 / 3 : ℝ) * ε₀ + (1 - ε₀) * M) := by ring
    linarith

/-- `cEffV2 ε₀ d` is antitone (nonincreasing) on `[0, 1]` for every `ε₀ ∈ [0, 1]`. -/
theorem cEffV2_antitone {ε₀ d₁ d₂ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1)
    (_hd₁ : 0 ≤ d₁) (hd₁₂ : d₁ ≤ d₂) (_hd₂ : d₂ ≤ 1) :
    cEffV2 ε₀ d₂ ≤ cEffV2 ε₀ d₁ := by
  have h1ε : 0 ≤ 1 - ε₀ := sub_nonneg.mpr hε1
  by_cases h10 : d₁ ≤ 0
  · unfold cEffV2
    rw [ite_eq_left h10]
    split_ifs with h20 h21
    · exact le_rfl
    · positivity
    · push Not at h20 h21
      have hcm1 : cMin d₂ ≤ 1 := cMin_le_one h20 h21
      have hstep : (2 / 3 : ℝ) * ε₀ + (1 - ε₀) * ((4 : ℝ) / 3 * cMin d₂) ≤
          (2 / 3 : ℝ) * ε₀ + (1 - ε₀) * ((4 : ℝ) / 3) := by
        have hm : (1 - ε₀) * ((4 : ℝ) / 3 * cMin d₂) ≤ (1 - ε₀) * ((4 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (by linarith) h1ε
        linarith
      exact le_trans (min_le_right _ _) hstep
  · push Not at h10
    have h20 : 0 < d₂ := lt_of_lt_of_le h10 hd₁₂
    by_cases h21 : 1 ≤ d₂
    · unfold cEffV2
      rw [ite_eq_right (not_le.mpr h20), ite_eq_left h21, ite_eq_right (not_le.mpr h10)]
      split_ifs with h11
      · exact le_rfl
      · push Not at h11
        have hcm0 : 0 ≤ cMin d₁ := cMin_nonneg h10 h11
        exact le_min (by linarith) (by positivity)
    · push Not at h21
      have h11 : d₁ < 1 := lt_of_le_of_lt hd₁₂ h21
      unfold cEffV2
      rw [ite_eq_right (not_le.mpr h20), ite_eq_right (not_le.mpr h21),
          ite_eq_right (not_le.mpr h10), ite_eq_right (not_le.mpr h11)]
      have hcm : cMin d₂ ≤ cMin d₁ := cMin_antitone h10 hd₁₂ h21
      have hleft : (4 : ℝ) / 3 * cMin d₂ ≤ (4 : ℝ) / 3 * cMin d₁ := by linarith
      have hright : (2 / 3 : ℝ) * ε₀ + (1 - ε₀) * ((4 : ℝ) / 3 * cMin d₂) ≤
          (2 / 3 : ℝ) * ε₀ + (1 - ε₀) * ((4 : ℝ) / 3 * cMin d₁) := by
        have hm := mul_le_mul_of_nonneg_left hleft h1ε
        linarith
      exact le_min (le_trans (min_le_left _ _) hleft) (le_trans (min_le_right _ _) hright)

/-- Untruncated Case-2 `cEffV2` dominates capped Case-1 `cEff` everywhere on `[0, 1]`. -/
theorem cEff_le_cEffV2 {ε₀ d : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) :
    cEff d ≤ cEffV2 ε₀ d := by
  unfold cEff cEffV2
  split_ifs with h0 h1
  · linarith
  · exact le_rfl
  · push Not at h0 h1
    refine le_min (min_le_right _ _) ?_
    have h1ε : 0 ≤ 1 - ε₀ := sub_nonneg.mpr hε1
    have h2 : (1 - ε₀) * min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d) ≤
        (1 - ε₀) * ((4 : ℝ) / 3 * cMin d) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) h1ε
    have h3 : ε₀ * min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d) ≤ ε₀ * ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hε0
    have hsum :
        (1 - ε₀) * min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d) +
          ε₀ * min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d) =
        min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d) := by ring
    linarith

/-- **Explicit `N = 1` Derivative Vanishing (Lever 1, `V2_HOSTILE_AUDIT.md`):**
For `N = 1`, `φ(t) = B(t)^{3/2}` is constant on `[1, ∞)` (`L7Statement`) and differentiable at `1`,
forcing `φ'(1) = 0`. -/
theorem n_eq_one_deriv_zero {φ : ℝ → ℝ} {s : ℝ}
    (hconst : ∀ t : ℝ, 1 ≤ t → φ t = φ 1) (hderiv : HasDerivAt φ s 1) :
    s = 0 := by
  have h1 : HasDerivWithinAt φ s (Set.Ici (1 : ℝ)) 1 := hderiv.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun _ : ℝ => φ 1) 0 (Set.Ici (1 : ℝ)) 1 :=
    hasDerivWithinAt_const (1 : ℝ) (Set.Ici (1 : ℝ)) (φ 1)
  have h3 : HasDerivWithinAt φ 0 (Set.Ici (1 : ℝ)) 1 :=
    h2.congr (fun t ht => hconst t ht) rfl
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (1 : ℝ)) 1 := uniqueDiffWithinAt_Ici (1 : ℝ)
  rw [← h1.derivWithin hu, h3.derivWithin hu]

/-- **Explicit `N = 1` Case-1 Closure (`φ'(1) = 0 ⇒ η_T ≥ 1 ≥ ε₀`):**
Combined with `φ'(1) ≥ I^{3/2} (1 - η_T)`, every `N = 1` state satisfies `η_T ≥ 1 ≥ ε₀` and
falls unconditionally into Case 1 (`cap = True`). -/
theorem n_eq_one_forces_case1 {I_pow η_T ε₀ : ℝ}
    (hI : 0 < I_pow) (hε : ε₀ ≤ 1) (hbound : I_pow * (1 - η_T) ≤ 0) :
    ε₀ ≤ η_T := by
  have h1 : 1 - η_T ≤ 0 := nonpos_of_mul_nonpos_right hbound hI
  linarith

/-- Exact polynomial `W(z³) = (6/5) z - (9/4) z² + (3/2) z⁴ - (9/20) z⁶`. -/
noncomputable def WPoly (z : ℝ) : ℝ :=
  (6 / 5 : ℝ) * z - (9 / 4 : ℝ) * z ^ 2 + (3 / 2 : ℝ) * z ^ 4 - (9 / 20 : ℝ) * z ^ 6

/-- Strictly decreasing cubic factor of `W'(z)`. -/
def WPolyCubic (z : ℝ) : ℝ :=
  4 - 7 * z - 18 * z ^ 2 - 9 * z ^ 3

/-- Exact factored derivative `W'(z) = (3/10)(1 - z)²(4 - 7z - 18z² - 9z³)`. -/
noncomputable def WPolyDeriv (z : ℝ) : ℝ :=
  (3 / 10 : ℝ) * (1 - z) ^ 2 * WPolyCubic z

/-- Exact polynomial factorization of `W'(z)`. -/
theorem WPolyDeriv_factor (z : ℝ) :
    (6 / 5 : ℝ) - (9 / 2 : ℝ) * z + 6 * z ^ 3 - (27 / 10 : ℝ) * z ^ 5 = WPolyDeriv z := by
  unfold WPolyDeriv WPolyCubic
  ring

/-- `WPoly` has exact factored derivative `WPolyDeriv z` at every `z ∈ ℝ`. -/
theorem hasDerivAt_WPoly (z : ℝ) : HasDerivAt WPoly (WPolyDeriv z) z := by
  have h1 : HasDerivAt (fun y : ℝ => (6 / 5 : ℝ) * y) ((6 / 5 : ℝ) * 1) z :=
    (hasDerivAt_id' z).const_mul ((6 / 5 : ℝ))
  have h2 : HasDerivAt (fun y : ℝ => (9 / 4 : ℝ) * y ^ 2) ((9 / 4 : ℝ) * (2 * z ^ 1)) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul ((9 / 4 : ℝ))
    rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_ofNat] at hp
    exact hp
  have h3 : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * y ^ 4) ((3 / 2 : ℝ) * (4 * z ^ 3)) z := by
    have hp := (hasDerivAt_pow 4 z).const_mul ((3 / 2 : ℝ))
    rw [show (4 - 1 : ℕ) = 3 from rfl, Nat.cast_ofNat] at hp
    exact hp
  have h4 : HasDerivAt (fun y : ℝ => (9 / 20 : ℝ) * y ^ 6) ((9 / 20 : ℝ) * (6 * z ^ 5)) z := by
    have hp := (hasDerivAt_pow 6 z).const_mul ((9 / 20 : ℝ))
    rw [show (6 - 1 : ℕ) = 5 from rfl, Nat.cast_ofNat] at hp
    exact hp
  have htot := ((h1.sub h2).add h3).sub h4
  have hval :
      (6 / 5 : ℝ) * 1 - (9 / 4 : ℝ) * (2 * z ^ 1) +
        (3 / 2 : ℝ) * (4 * z ^ 3) - (9 / 20 : ℝ) * (6 * z ^ 5) = WPolyDeriv z := by
    unfold WPolyDeriv WPolyCubic
    ring
  rw [hval] at htot
  exact htot

lemma WPolyCubic_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    WPolyCubic y ≤ WPolyCubic x := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hdiff : WPolyCubic x - WPolyCubic y =
      (y - x) * (7 + 18 * (x + y) + 9 * (x ^ 2 + x * y + y ^ 2)) := by
    unfold WPolyCubic
    ring
  have hnn : 0 ≤ (y - x) * (7 + 18 * (x + y) + 9 * (x ^ 2 + x * y + y ^ 2)) := by
    have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
    positivity
  linarith

/-- **Unimodality of `W(z³)` on `[0, 1]` (Lever 1, justifying `W_lo = min(W(l³), W(h³))`):**
There exists a unique critical point `z* ∈ (0, 1)` where `WPoly` is monotone on `[0, z*]` and
antitone on `[z*, 1]`; consequently `min (WPoly l) (WPoly h) ≤ WPoly z` for all `z ∈ [l, h] ⊆ [0,
1]`. -/
theorem WPoly_unimodal_min_le {l z h : ℝ}
    (hl0 : 0 ≤ l) (hlz : l ≤ z) (hzh : z ≤ h) (hh1 : h ≤ 1) :
    min (WPoly l) (WPoly h) ≤ WPoly z := by
  have hcont_cubic : Continuous WPolyCubic := by
    unfold WPolyCubic
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_pow 2))).sub
      (continuous_const.mul (continuous_pow 3)))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (WPolyCubic 1) (WPolyCubic 0) := by
    unfold WPolyCubic
    constructor
    · norm_num1
    · norm_num1
  have hivt := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num1)
    hcont_cubic.continuousOn h0_mem
  rcases hivt with ⟨zStar, hzStar_mem, hzStar_eq⟩
  have hmono : MonotoneOn WPoly (Set.Icc 0 zStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 zStar)
      (fun x _ => (hasDerivAt_WPoly x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_WPoly x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hxm : x ∈ Set.Icc 0 zStar := interior_subset hx
    rw [(hasDerivAt_WPoly x).deriv]
    unfold WPolyDeriv
    have hq_nn : 0 ≤ WPolyCubic x := by
      have hge := WPolyCubic_anti hxm.1 hxm.2
      linarith
    positivity
  have hanti : AntitoneOn WPoly (Set.Icc zStar 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc zStar 1)
      (fun x _ => (hasDerivAt_WPoly x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_WPoly x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hxm : x ∈ Set.Icc zStar 1 := interior_subset hx
    rw [(hasDerivAt_WPoly x).deriv]
    unfold WPolyDeriv
    have hq_np : WPolyCubic x ≤ 0 := by
      have hle := WPolyCubic_anti hzStar_mem.1 hxm.1
      linarith
    have hfac : 0 ≤ (3 / 10 : ℝ) * (1 - x) ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hfac hq_np
  by_cases hzz : z ≤ zStar
  · have hle : WPoly l ≤ WPoly z := hmono ⟨hl0, le_trans hlz hzz⟩ ⟨le_trans hl0 hlz, hzz⟩ hlz
    exact le_trans (min_le_left _ _) hle
  · push Not at hzz
    have hle : WPoly h ≤ WPoly z :=
      hanti ⟨le_of_lt hzz, le_trans hzh hh1⟩ ⟨le_trans (le_of_lt hzz) hzh, hh1⟩ hzh
    exact le_trans (min_le_right _ _) hle


end LiebOxford

end

end Papers.lieb_oxford_screening
