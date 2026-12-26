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

public import Papers.lieb_oxford_screening.NonSeparableVariance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Closed-Form Transport Envelopes (`A₀^new`, `A₂^new`, `C_X`, `C_E^new`), Blichfeldt Packing Ratio,
and Contracted Full/Half Lens Geometry (Lemmas 5.1–5.2)

Author: Samuil Petkov

This module formally closes the prose-only analytic and geometric core of Lemmas 5.1–5.2
(`SCOPE.md` Section 2.2) in Lean 4.31.0 with zero `sorry`, zero `native_decide`, and narrow
Mathlib imports:

1. **Pointwise screening clip and stopping-radius ratio bounds (Lemma 5.1, eq. 5.4):**
   - `screening_clip_lower_bound`: `S_u(x) ≥ u (q_y³ - (q_y³ - q_x³)_+ - min(q_x, q_y) D_u(x))`.
   - `transport_I0_ratio_bounds`, `transport_Idiff_ratio_bounds`, `lens_good_set_ratio_bounds`.
2. **Pointwise optimal-peak bounds and closed-form transport envelopes `A₀^new`, `A₂^new`
   (Lemma 5.1, eq. 5.1):**
   - Exact algebraic factorizations (`inv_quad_peak_bound`, `inv_quad_left_bound`,
     `inv_quad_right_bound`, `inv_cube_quad_left_bound`, `inv_cube_quad_peak_bound`,
     `inv_cube_quad_right_bound`) proving pointwise dominance of the 5-piece envelope `envA0` and
     3-piece envelope `envA2` over all `h ∈ [b₀, c₀]` and `h ∈ [b₂, 1]`.
   - Exact `intervalIntegral` evaluation `A0_integral_eq_closed_form` and
     `A2_integral_eq_closed_form` matching eq. (5.1) verbatim, plus monotone rational upper bounds
     `A0New_le_rational_bound` and `A2New_le_rational_bound` matching `lts/run.py`.
3. **Closed-form lens segment integrals `C_X` and logarithm-free `C_E^new` (Lemma 5.2, eqs.
5.6–5.7):**
   - `lens_young_split`: `q_y⁴ / m³ ≤ (1 + β) q_v⁴ / m³ + (1 + 1/β) (q_y² - q_v²)_+² / m³`.
   - `CX_radial_integral_eq`: `∫_0^{ℓp} 3 r² max(p/W₀, r/ℓ)^{-3} dr = ℓ³ (1 + 3 log W₀)`.
   - `CE_new_radial_integral_eq`: `∫_0^{ℓp} (r⁴/p²) max(p/W₀, r/ℓ)^{-3} dr = ℓ⁵ (1/2 - 3/(10 W₀²))`.
4. **3D Blichfeldt centroid/packing ratio and contracted full/half lens inequalities (Lemma 5.2):**
   - `blichfeldt_centroid_identity`, `blichfeldt_packing_ineq`, `blichfeldt_lens_ratio_assembly`.
   - `lens_midpoint_dist_sq`, `lens_inscribed_ball`, `lens_circumscribed_ball`,
     `lens_volume_integral_eq`, `contracted_full_lens_containment`,
     `contracted_half_lens_containment`.
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford

open scoped BigOperators

/-! ### 1. Pointwise Screening Clip and Stopping-Radius Ratio Bounds (Lemmas 5.1–5.2) -/

/-- **Pointwise screening lower bound (Lemma 5.1, eq. 5.4):**
From `S_u ≥ u (q_x³ - q_x D_u)` and `0 ≤ D_u ≤ q_x²`, we obtain
`S_u ≥ u (q_y³ - (q_y³ - q_x³)_+ - min(q_x, q_y) D_u)`. -/
theorem screening_clip_lower_bound {u qx qy Du Su : ℝ}
    (hu : 0 ≤ u) (hqx : 0 ≤ qx) (hqy : 0 ≤ qy)
    (_hDu0 : 0 ≤ Du) (hDu_le : Du ≤ qx ^ 2)
    (hSu : u * (qx ^ 3 - qx * Du) ≤ Su) :
    u * (qy ^ 3 - max 0 (qy ^ 3 - qx ^ 3) - min qx qy * Du) ≤ Su := by
  rcases le_or_gt qx qy with hle | hgt
  · have hcube : qx ^ 3 ≤ qy ^ 3 := pow_le_pow_left₀ hqx hle 3
    have hmax : max 0 (qy ^ 3 - qx ^ 3) = qy ^ 3 - qx ^ 3 := max_eq_right (sub_nonneg.mpr hcube)
    have hmin : min qx qy = qx := min_eq_left hle
    rw [hmax, hmin]
    have heq : qy ^ 3 - (qy ^ 3 - qx ^ 3) - qx * Du = qx ^ 3 - qx * Du := by ring
    rw [heq]
    exact hSu
  · have hcube : qy ^ 3 ≤ qx ^ 3 := pow_le_pow_left₀ hqy (le_of_lt hgt) 3
    have hmax : max 0 (qy ^ 3 - qx ^ 3) = 0 := max_eq_left (sub_nonpos.mpr hcube)
    have hmin : min qx qy = qy := min_eq_right (le_of_lt hgt)
    rw [hmax, hmin]
    have hdiff : (qx ^ 3 - qx * Du) - (qy ^ 3 - 0 - qy * Du) =
        (qx - qy) * ((qx ^ 2 - Du) + qx * qy + qy ^ 2) := by
      ring
    have hsub1 : 0 ≤ qx - qy := sub_nonneg.mpr (le_of_lt hgt)
    have hsub2 : 0 ≤ qx ^ 2 - Du := sub_nonneg.mpr hDu_le
    have hnn : 0 ≤ (qx - qy) * ((qx ^ 2 - Du) + qx * qy + qy ^ 2) := by positivity
    have hineq : qy ^ 3 - 0 - qy * Du ≤ qx ^ 3 - qx * Du := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hineq hu) hSu

/-- **Transport stopping-radius ratio bounds for `I₀` (Lemma 5.1):**
On `|x - y| = d < D m`, with `v₀ ∈ B̄(y, ℓ m)` satisfying `r(v₀) ≤ m`, `r(w) ≥ (1 - c_dip) m`
at distance `min(d, ℓ m)` along `[y, x]`, and `r_low = 1 - c_dip + ℓ - D > 0`, the ratio
`h = m / p` lies in `[(1 + ℓ + D)⁻¹, r_low⁻¹]`. -/
theorem transport_I0_ratio_bounds {m p d ell D c_dip : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hell : 0 < ell) (hD : ell < D)
    (hd : d < D * m)
    (hrlow : 0 < 1 - c_dip + ell - D)
    (hp_le : p ≤ m + ell * m + D * m)
    (hp_ge : (1 - c_dip) * m - max 0 (d - ell * m) ≤ p) :
    (1 + ell + D)⁻¹ ≤ m / p ∧ m / p ≤ (1 - c_dip + ell - D)⁻¹ := by
  have h1eD : 0 < 1 + ell + D := by linarith
  have hp_le' : p ≤ (1 + ell + D) * m := by linarith
  have hmax_le : max 0 (d - ell * m) ≤ (D - ell) * m := by
    apply max_le
    · have hDe : 0 ≤ D - ell := by linarith
      positivity
    · linarith
  have hp_ge' : (1 - c_dip + ell - D) * m ≤ p := by linarith
  constructor
  · rw [← one_div, div_le_div_iff₀ h1eD hp]
    linarith
  · rw [← one_div, div_le_div_iff₀ hp hrlow]
    linarith

/-- **Transport stopping-radius ratio bounds for `I_diff` (Lemma 5.1):**
When `R ≤ p ≤ (1 + D) R`, the ratio `h = R / p` lies in `[(1 + D)⁻¹, 1]`. -/
theorem transport_Idiff_ratio_bounds {R p D : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hRp : R ≤ p) (hp_le : p ≤ (1 + D) * R) :
    (1 + D)⁻¹ ≤ R / p ∧ R / p ≤ 1 := by
  have hp : 0 < p := lt_of_lt_of_le hR hRp
  have h1D : 0 < 1 + D := by linarith
  constructor
  · rw [← one_div, div_le_div_iff₀ h1D hp]
    linarith
  · exact (div_le_one₀ hp).mpr hRp

/-- **Good-set ratio bounds for `C_X` and `C_E^new` (Lemma 5.2):**
For `v ∈ G_y` with `m ≤ p = r(v)`, `d < ℓ m`, and `p ≤ (1 + 2 ℓ) m`, we have `d < ℓ p` and
`max (p / (1 + 2 ℓ)) (d / ℓ) ≤ m`. -/
theorem lens_good_set_ratio_bounds {m p d ell : ℝ}
    (_hm : 0 < m) (hell : 0 < ell) (hmp : m ≤ p) (hd : d < ell * m)
    (hp_le : p ≤ (1 + 2 * ell) * m) :
    d < ell * p ∧ max (p / (1 + 2 * ell)) (d / ell) ≤ m := by
  have hW : 0 < 1 + 2 * ell := by linarith
  constructor
  · have hmul : ell * m ≤ ell * p := mul_le_mul_of_nonneg_left hmp (le_of_lt hell)
    linarith
  · apply max_le
    · exact (div_le_iff₀ hW).mpr (by linarith)
    · exact (div_le_iff₀ hell).mpr (by linarith)

/-! ### 2. Pointwise Optimal-Peak Bounds and Closed-Form `A₀^new`, `A₂^new` (Lemma 5.1) -/

/-- Exact peak constant `M₀ = (3/5)^{3/2} · (2/5)` appearing in `A₀^new` (Lemma 5.1, eq. 5.1). -/
noncomputable def M0Const : ℝ :=
  (Real.sqrt ((3 : ℝ) / 5)) ^ 3 * ((2 : ℝ) / 5)

lemma M0Const_pos : 0 < M0Const := by
  unfold M0Const
  have hs : 0 < Real.sqrt ((3 : ℝ) / 5) := Real.sqrt_pos.mpr (by norm_num)
  positivity

lemma M0Const_sq : M0Const ^ 2 = ((3 : ℝ) / 5) ^ 3 * ((2 : ℝ) / 5) ^ 2 := by
  unfold M0Const
  have hsq : Real.sqrt ((3 : ℝ) / 5) ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
  calc ((Real.sqrt ((3 : ℝ) / 5)) ^ 3 * ((2 : ℝ) / 5)) ^ 2
      = ((Real.sqrt ((3 : ℝ) / 5)) ^ 2) ^ 3 * ((2 : ℝ) / 5) ^ 2 := by ring
    _ = ((3 : ℝ) / 5) ^ 3 * ((2 : ℝ) / 5) ^ 2 := by rw [hsq]

/-- Closed-form transport envelope `A₀^new(D, b₀, c₀)` (Lemma 5.1, eq. 5.1). -/
noncomputable def A0New (D b₀ c₀ : ℝ) : ℝ :=
  D ^ 3 * ((2 : ℝ) / 5 + (1 - b₀ ^ 2) / (15 * Real.sqrt 3) + 3 * M0Const * Real.log c₀)

/-- Closed-form logarithm-free transport envelope `A₂^new(D, b₂)` (Lemma 5.1, eq. 5.1). -/
noncomputable def A2New (D b₂ : ℝ) : ℝ :=
  D ^ 5 * ((2 : ℝ) / 35 + (1 - b₂ ^ 4) / (630 * Real.sqrt 3))

/-- **Pointwise peak bound for `h⁻¹ (1 - r² / (D² h²))_+`:**
Unconditionally for all `h, D, r > 0`, `h⁻¹ max(0, 1 - r² / (D² h²)) ≤ 2 D / (3 √3 r)`,
proved via the exact cubic factorization `2 / (3 √3) - t (1 - t²) = (t - 1/√3)² (t + 2/√3)`. -/
theorem inv_quad_peak_bound {D h r : ℝ} (hD : 0 < D) (hh : 0 < h) (hr : 0 < r) :
    h⁻¹ * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ 2 * D / (3 * Real.sqrt 3 * r) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases hneg : 1 - r ^ 2 / (D ^ 2 * h ^ 2) ≤ 0
  · rw [max_eq_left hneg, mul_zero]
    positivity
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    set t : ℝ := r / (D * h)
    have ht_pos : 0 < t := div_pos hr (mul_pos hD hh)
    have hfac : 2 / (3 * Real.sqrt 3) - t * (1 - t ^ 2) =
        (t - 1 / Real.sqrt 3) ^ 2 * (t + 2 / Real.sqrt 3) := by
      have hne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
      have hexp : (t - 1 / Real.sqrt 3) ^ 2 * (t + 2 / Real.sqrt 3) =
          t ^ 3 - 3 * t / (Real.sqrt 3 ^ 2) + 2 / (Real.sqrt 3 ^ 2 * Real.sqrt 3) := by
        field [hne]
      rw [hexp, hs3_sq]
      field [hne]
    have hpoly_nn : 0 ≤ 2 / (3 * Real.sqrt 3) - t * (1 - t ^ 2) := by
      rw [hfac]
      positivity
    have hscale : 0 < D / r := div_pos hD hr
    have hmul : (D / r) * (t * (1 - t ^ 2)) ≤ (D / r) * (2 / (3 * Real.sqrt 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hscale)
    have hlhs : (D / r) * (t * (1 - t ^ 2)) = h⁻¹ * (1 - r ^ 2 / (D ^ 2 * h ^ 2)) := by
      dsimp only [t]
      field [hD.ne', hh.ne', hr.ne']
    have hrhs : (D / r) * (2 / (3 * Real.sqrt 3)) = 2 * D / (3 * Real.sqrt 3 * r) := by
      ring
    linarith

/-- Left-boundary dominance for `h ∈ [b₀, 1]` when `0 ≤ r ≤ D b₀ / √3`. -/
theorem inv_quad_left_bound {D b₀ h r : ℝ} (hD : 0 < D) (hb₀ : 0 < b₀) (hbh : b₀ ≤ h)
    (hr0 : 0 ≤ r) (hr : r ≤ D * b₀ / Real.sqrt 3) :
    h⁻¹ * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2)) := by
  have hh : 0 < h := lt_of_lt_of_le hb₀ hbh
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 ≤ D ^ 2 * b₀ ^ 2 / 3 := by
    have h1 : r ^ 2 ≤ (D * b₀ / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    rw [div_pow, mul_pow, hs3_sq] at h1
    exact h1
  have hrhs_nn : 0 ≤ b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2)) := by
    have hdiv : r ^ 2 / (D ^ 2 * b₀ ^ 2) ≤ 1 := by
      have hDb2 : 0 < D ^ 2 * b₀ ^ 2 := by positivity
      exact (div_le_one₀ hDb2).mpr (by linarith)
    have h1 : 0 ≤ 1 - r ^ 2 / (D ^ 2 * b₀ ^ 2) := sub_nonneg.mpr hdiv
    positivity
  by_cases hneg : 1 - r ^ 2 / (D ^ 2 * h ^ 2) ≤ 0
  · rw [max_eq_left hneg, mul_zero]
    exact hrhs_nn
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    have hdiff : b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2)) - h⁻¹ * (1 - r ^ 2 / (D ^ 2 * h ^ 2)) =
        (h - b₀) * (D ^ 2 * b₀ ^ 2 * h ^ 2 - r ^ 2 * (b₀ ^ 2 + b₀ * h + h ^ 2)) /
          (D ^ 2 * b₀ ^ 3 * h ^ 3) := by
      field [hD.ne', hb₀.ne', hh.ne']
    have hquad : b₀ ^ 2 + b₀ * h + h ^ 2 ≤ 3 * h ^ 2 := by
      have h1 : b₀ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (le_of_lt hb₀) hbh 2
      have h2 : b₀ * h ≤ h * h := mul_le_mul_of_nonneg_right hbh (le_of_lt hh)
      linarith
    have hprod : r ^ 2 * (b₀ ^ 2 + b₀ * h + h ^ 2) ≤ (D ^ 2 * b₀ ^ 2 / 3) * (3 * h ^ 2) :=
      mul_le_mul hr2 hquad (by positivity) (by positivity)
    have hnum_nn : 0 ≤ D ^ 2 * b₀ ^ 2 * h ^ 2 - r ^ 2 * (b₀ ^ 2 + b₀ * h + h ^ 2) := by
      linarith
    have hhb : 0 ≤ h - b₀ := sub_nonneg.mpr hbh
    have hnn : 0 ≤ (h - b₀) * (D ^ 2 * b₀ ^ 2 * h ^ 2 - r ^ 2 * (b₀ ^ 2 + b₀ * h + h ^ 2)) /
        (D ^ 2 * b₀ ^ 3 * h ^ 3) := by
      positivity
    linarith

/-- Right-boundary dominance for `h ∈ (0, 1]` when `D / √3 ≤ r ≤ D`. -/
theorem inv_quad_right_bound {D h r : ℝ} (hD : 0 < D) (hh : 0 < h) (hh1 : h ≤ 1)
    (hr_lo : D / Real.sqrt 3 ≤ r) (hr_hi : r ≤ D) :
    h⁻¹ * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ 1 - r ^ 2 / D ^ 2 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_nn : 0 ≤ D / Real.sqrt 3 := div_nonneg (le_of_lt hD) (le_of_lt hs3_pos)
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hD hs3_pos) hr_lo
  have hr2_lo : D ^ 2 / 3 ≤ r ^ 2 := by
    have h1 : (D / Real.sqrt 3) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr_nn hr_lo 2
    rw [div_pow, hs3_sq] at h1
    exact h1
  have hrhs_nn : 0 ≤ 1 - r ^ 2 / D ^ 2 := by
    have hr2_hi : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_hi 2
    have hdiv : r ^ 2 / D ^ 2 ≤ 1 := (div_le_one₀ (sq_pos_of_pos hD)).mpr hr2_hi
    linarith
  by_cases hneg : 1 - r ^ 2 / (D ^ 2 * h ^ 2) ≤ 0
  · rw [max_eq_left hneg, mul_zero]
    exact hrhs_nn
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    have hdiff : (1 - r ^ 2 / D ^ 2) - h⁻¹ * (1 - r ^ 2 / (D ^ 2 * h ^ 2)) =
        (1 - h) * (r ^ 2 * (1 + h + h ^ 2) - D ^ 2 * h ^ 2) / (D ^ 2 * h ^ 3) := by
      field [hD.ne', hh.ne']
    have hquad : 3 * h ^ 2 ≤ 1 + h + h ^ 2 := by
      have h1 : h ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (le_of_lt hh) hh1 2
        linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
      have h2 : h ^ 2 ≤ h := by
        have := mul_le_mul_of_nonneg_left hh1 (le_of_lt hh)
        linarith
      linarith
    have hprod : (D ^ 2 / 3) * (3 * h ^ 2) ≤ r ^ 2 * (1 + h + h ^ 2) :=
      mul_le_mul hr2_lo hquad (by positivity) (by positivity)
    have hnum_nn : 0 ≤ r ^ 2 * (1 + h + h ^ 2) - D ^ 2 * h ^ 2 := by linarith
    have h1h : 0 ≤ 1 - h := sub_nonneg.mpr hh1
    have hnn : 0 ≤ (1 - h) * (r ^ 2 * (1 + h + h ^ 2) - D ^ 2 * h ^ 2) / (D ^ 2 * h ^ 3) := by
      positivity
    linarith

/-- **Pointwise peak bound for `h⁻³ (1 - r² / (D² h²))_+`:**
Unconditionally for all `h, D, r > 0`, `h⁻³ max(0, 1 - r² / (D² h²)) ≤ D³ M₀ / r³`,
proved via the exact degree-5 factorization
`M₀ - t³ (1 - t²) = (t - s)² (t³ + 2 s t² + (4/5) t + (2/5) s)` with `s = √(3/5)`. -/
theorem inv_cube_quad_peak_bound {D h r : ℝ} (hD : 0 < D) (hh : 0 < h) (hr : 0 < r) :
    h⁻¹ ^ 3 * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ D ^ 3 * M0Const / r ^ 3 := by
  set s : ℝ := Real.sqrt ((3 : ℝ) / 5)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
  by_cases hneg : 1 - r ^ 2 / (D ^ 2 * h ^ 2) ≤ 0
  · rw [max_eq_left hneg, mul_zero]
    have hM0 : 0 < M0Const := M0Const_pos
    positivity
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    set t : ℝ := r / (D * h)
    have ht_pos : 0 < t := div_pos hr (mul_pos hD hh)
    have hfac : M0Const - t ^ 3 * (1 - t ^ 2) =
        (t - s) ^ 2 * (t ^ 3 + 2 * s * t ^ 2 + (4 / 5 : ℝ) * t + (2 / 5 : ℝ) * s) := by
      unfold M0Const
      have hs3 : s ^ 3 = (3 / 5 : ℝ) * s := by
        calc s ^ 3 = s ^ 2 * s := by ring
          _ = (3 / 5 : ℝ) * s := by rw [hs_sq]
      have hclean : (t - s) ^ 2 * (t ^ 3 + 2 * s * t ^ 2 + (4 / 5 : ℝ) * t + (2 / 5 : ℝ) * s) =
          t ^ 5 + (4 / 5 - 3 * s ^ 2) * t ^ 3 + (2 * s ^ 2 - 6 / 5) * s * t ^ 2 +
            (2 / 5) * s ^ 3 := by
        ring
      rw [hclean, hs_sq, hs3]
      ring
    have hpoly_nn : 0 ≤ M0Const - t ^ 3 * (1 - t ^ 2) := by
      rw [hfac]
      positivity
    have hscale : 0 < D ^ 3 / r ^ 3 := div_pos (pow_pos hD 3) (pow_pos hr 3)
    have hmul : (D ^ 3 / r ^ 3) * (t ^ 3 * (1 - t ^ 2)) ≤ (D ^ 3 / r ^ 3) * M0Const :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hscale)
    have hlhs : (D ^ 3 / r ^ 3) * (t ^ 3 * (1 - t ^ 2)) =
        h⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * h ^ 2)) := by
      dsimp only [t]
      field [hD.ne', hh.ne', hr.ne']
    have hrhs : (D ^ 3 / r ^ 3) * M0Const = D ^ 3 * M0Const / r ^ 3 := by ring
    linarith

/-- Left-boundary dominance for `h ≥ 1` when `0 ≤ r ≤ D √(3/5)`:
`h⁻³ (1 - r² / (D² h²))_+ ≤ 1 - r² / D²`. -/
theorem inv_cube_quad_left_bound {D h r : ℝ} (hD : 0 < D) (hh1 : 1 ≤ h)
    (hr0 : 0 ≤ r) (hr : r ≤ D * Real.sqrt ((3 : ℝ) / 5)) :
    h⁻¹ ^ 3 * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ 1 - r ^ 2 / D ^ 2 := by
  have hh : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have hs_sq : Real.sqrt ((3 : ℝ) / 5) ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 ≤ (3 / 5 : ℝ) * D ^ 2 := by
    have h1 : r ^ 2 ≤ (D * Real.sqrt ((3 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    rw [mul_pow, hs_sq] at h1
    linarith
  have hrhs_nn : 0 ≤ 1 - r ^ 2 / D ^ 2 := by
    have hdiv : r ^ 2 / D ^ 2 ≤
      1 := (div_le_one₀ (sq_pos_of_pos hD)).mpr (by linarith [sq_nonneg D])
    linarith
  by_cases hneg : 1 - r ^ 2 / (D ^ 2 * h ^ 2) ≤ 0
  · rw [max_eq_left hneg, mul_zero]
    exact hrhs_nn
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    have hdiff : (1 - r ^ 2 / D ^ 2) - h⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * h ^ 2)) =
        (h - 1) * (D ^ 2 * h ^ 2 * (h ^ 2 + h + 1) - r ^ 2 * (h ^ 4 + h ^ 3 + h ^ 2 + h + 1)) /
          (D ^ 2 * h ^ 5) := by
      field [hD.ne', hh.ne']
    have hpoly : 3 * (h ^ 4 + h ^ 3 + h ^ 2 + h + 1) ≤ 5 * h ^ 2 * (h ^ 2 + h + 1) := by
      have hid : 5 * h ^ 2 * (h ^ 2 + h + 1) - 3 * (h ^ 4 + h ^ 3 + h ^ 2 + h + 1) =
          (h - 1) * (2 * h ^ 3 + 4 * h ^ 2 + 6 * h + 3) := by
        ring
      have h1 : 0 ≤ h - 1 := sub_nonneg.mpr hh1
      have hnn : 0 ≤ (h - 1) * (2 * h ^ 3 + 4 * h ^ 2 + 6 * h + 3) := by positivity
      linarith
    have hprod : r ^ 2 * (h ^ 4 + h ^ 3 + h ^ 2 + h + 1) ≤
        ((3 / 5 : ℝ) * D ^ 2) * ((5 / 3 : ℝ) * h ^ 2 * (h ^ 2 + h + 1)) :=
      mul_le_mul hr2 (by linarith) (by positivity) (by positivity)
    have hnum_nn : 0 ≤ D ^ 2 * h ^ 2 * (h ^ 2 + h + 1) -
        r ^ 2 * (h ^ 4 + h ^ 3 + h ^ 2 + h + 1) := by
      linarith
    have h1 : 0 ≤ h - 1 := sub_nonneg.mpr hh1
    have hnn : 0 ≤ (h - 1) * (D ^ 2 * h ^ 2 * (h ^ 2 + h + 1) -
        r ^ 2 * (h ^ 4 + h ^ 3 + h ^ 2 + h + 1)) / (D ^ 2 * h ^ 5) := by
      positivity
    linarith

/-- Right-boundary dominance for `h ∈ (0, c₀]` when `D c₀ √(3/5) ≤ r ≤ D c₀`:
`h⁻³ (1 - r² / (D² h²))_+ ≤ c₀⁻³ (1 - r² / (D² c₀²))`. -/
theorem inv_cube_quad_right_bound {D c₀ h r : ℝ} (hD : 0 < D) (hh : 0 < h) (hhc : h ≤ c₀)
    (hr_lo : D * c₀ * Real.sqrt ((3 : ℝ) / 5) ≤ r) (hr_hi : r ≤ D * c₀) :
    h⁻¹ ^ 3 * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤
      c₀⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * c₀ ^ 2)) := by
  have hc₀ : 0 < c₀ := lt_of_lt_of_le hh hhc
  have hs_pos : 0 < Real.sqrt ((3 : ℝ) / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt ((3 : ℝ) / 5) ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  have hr2_lo : (3 / 5 : ℝ) * D ^ 2 * c₀ ^ 2 ≤ r ^ 2 := by
    have h1 : (D * c₀ * Real.sqrt ((3 : ℝ) / 5)) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr_lo 2
    rw [mul_pow, mul_pow, hs_sq] at h1
    linarith
  have hrhs_nn : 0 ≤ c₀⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * c₀ ^ 2)) := by
    have hr2_hi : r ^ 2 ≤ D ^ 2 * c₀ ^ 2 := by
      have h1 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_hi 2
      rw [mul_pow] at h1
      exact h1
    have hdiv : r ^ 2 / (D ^ 2 * c₀ ^ 2) ≤ 1 := (div_le_one₀ (by positivity)).mpr hr2_hi
    have h1 : 0 ≤ 1 - r ^ 2 / (D ^ 2 * c₀ ^ 2) := sub_nonneg.mpr hdiv
    positivity
  by_cases hneg : 1 - r ^ 2 / (D ^ 2 * h ^ 2) ≤ 0
  · rw [max_eq_left hneg, mul_zero]
    exact hrhs_nn
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    set q : ℝ := c₀ / h
    have hq1 : 1 ≤ q := (one_le_div₀ hh).mpr hhc
    have hdiff : c₀⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * c₀ ^ 2)) -
        h⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * h ^ 2)) =
        c₀⁻¹ ^ 3 * ((q - 1) * (r ^ 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) -
          D ^ 2 * c₀ ^ 2 * (q ^ 2 + q + 1))) / (D ^ 2 * c₀ ^ 2) := by
      dsimp only [q]
      field [hD.ne', hc₀.ne', hh.ne']
    have hpoly : 5 * (q ^ 2 + q + 1) ≤ 3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
      have hid : 3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) - 5 * (q ^ 2 + q + 1) =
          (q - 1) * (3 * q ^ 3 + 6 * q ^ 2 + 4 * q + 2) := by
        ring
      have hq0 : 0 ≤ q := le_trans zero_le_one hq1
      have hq1' : 0 ≤ q - 1 := sub_nonneg.mpr hq1
      have hnn : 0 ≤ (q - 1) * (3 * q ^ 3 + 6 * q ^ 2 + 4 * q + 2) := by positivity
      linarith
    have hq0 : 0 ≤ q := le_trans zero_le_one hq1
    have hprod : ((3 / 5 : ℝ) * D ^ 2 * c₀ ^ 2) * ((5 / 3 : ℝ) * (q ^ 2 + q + 1)) ≤
        r ^ 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) :=
      mul_le_mul hr2_lo (by linarith) (by positivity) (by positivity)
    have hnum_nn : 0 ≤ r ^ 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) -
        D ^ 2 * c₀ ^ 2 * (q ^ 2 + q + 1) := by
      linarith
    have hq1' : 0 ≤ q - 1 := sub_nonneg.mpr hq1
    have hnn : 0 ≤ c₀⁻¹ ^ 3 * ((q - 1) * (r ^ 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) -
        D ^ 2 * c₀ ^ 2 * (q ^ 2 + q + 1))) / (D ^ 2 * c₀ ^ 2) := by
      positivity
    linarith

/-- Piecewise 5-branch envelope `envA0` majorizing `sup_{h ∈ [b₀, c₀]} min(h⁻¹, h⁻³) (1 - r²/(D²
    h²))_+`
on `(0, D c₀]`. -/
noncomputable def envA0 (D b₀ c₀ r : ℝ) : ℝ :=
  if r ≤ D * b₀ / Real.sqrt 3 then b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2))
  else if r ≤ D / Real.sqrt 3 then 2 * D / (3 * Real.sqrt 3 * r)
  else if r ≤ D * Real.sqrt ((3 : ℝ) / 5) then 1 - r ^ 2 / D ^ 2
  else if r ≤ D * c₀ * Real.sqrt ((3 : ℝ) / 5) then D ^ 3 * M0Const / r ^ 3
  else c₀⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * c₀ ^ 2))

/-- **Pointwise dominance of `envA0` over ALL `h ∈ [b₀, c₀]` and ALL `r ∈ (0, D c₀]` (Lemma 5.1):**
`min(h⁻¹, h⁻³) * max(0, 1 - r² / (D² h²)) ≤ envA0 D b₀ c₀ r`. -/
theorem A0_pointwise_envelope_le {D b₀ c₀ h r : ℝ}
    (hD : 0 < D) (hb₀ : 0 < b₀) (hb₀1 : b₀ ≤ 1) (_hc₀1 : 1 ≤ c₀)
    (hh_lo : b₀ ≤ h) (hh_hi : h ≤ c₀)
    (hr_pos : 0 < r) (hr_hi : r ≤ D * c₀) :
    min h⁻¹ (h⁻¹ ^ 3) * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ envA0 D b₀ c₀ r := by
  have hh_pos : 0 < h := lt_of_lt_of_le hb₀ hh_lo
  have hmax_nn : 0 ≤ max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) := le_max_left _ _
  have hs3_lt_s35 : 1 / Real.sqrt 3 < Real.sqrt ((3 : ℝ) / 5) := by
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs35 : 0 < Real.sqrt ((3 : ℝ) / 5) := Real.sqrt_pos.mpr (by norm_num)
    have hsq1 : (1 / Real.sqrt 3) ^ 2 = (1 : ℝ) / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hsq2 : (Real.sqrt ((3 : ℝ) / 5)) ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
    by_contra hle
    push Not at hle
    have hsq := pow_le_pow_left₀ (le_of_lt hs35) hle 2
    linarith
  have hs35_lt_1 : Real.sqrt ((3 : ℝ) / 5) < 1 := by
    have hsq : Real.sqrt ((3 : ℝ) / 5) ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ zero_le_one hle 2
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
  unfold envA0
  split_ifs with h1 h2 h3 h4
  · rcases le_or_gt h 1 with hh1 | hh1
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmax_nn)
        (inv_quad_left_bound hD hb₀ hh_lo (le_of_lt hr_pos) h1)
    · have hr_le_s35 : r ≤ D * Real.sqrt ((3 : ℝ) / 5) := by
        have hstep1 : D * b₀ / Real.sqrt 3 ≤ D * (1 / Real.sqrt 3) := by
          have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          have hDb : D * b₀ ≤ D * 1 := mul_le_mul_of_nonneg_left hb₀1 (le_of_lt hD)
          have hdiv := div_le_div_of_nonneg_right hDb (le_of_lt hs3)
          have hrew : D * 1 / Real.sqrt 3 = D * (1 / Real.sqrt 3) := by ring
          linarith
        have hstep2 : D * (1 / Real.sqrt 3) ≤ D * Real.sqrt ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left (le_of_lt hs3_lt_s35) (le_of_lt hD)
        linarith
      have hcube_bd := inv_cube_quad_left_bound hD (le_of_lt hh1) (le_of_lt hr_pos) hr_le_s35
      have h1_le_b0 : 1 - r ^ 2 / D ^ 2 ≤ b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2)) := by
        have htmp := inv_quad_left_bound hD hb₀ hb₀1 (le_of_lt hr_pos) h1
        have hpos1 : 0 ≤ 1 - r ^ 2 / D ^ 2 := by
          have hr_le_D : r ≤ D := le_trans hr_le_s35 <| by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (le_of_lt hs35_lt_1) (le_of_lt hD)
          have hr2 : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le_D 2
          have hdiv : r ^ 2 / D ^ 2 ≤ 1 := (div_le_one₀ (sq_pos_of_pos hD)).mpr hr2
          linarith
        have hrew : (1 : ℝ)⁻¹ * max 0 (1 - r ^ 2 / (D ^ 2 * 1 ^ 2)) = 1 - r ^ 2 / D ^ 2 := by
          rw [inv_one, one_mul, one_pow, mul_one, max_eq_right hpos1]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmax_nn)
        (le_trans hcube_bd h1_le_b0)
  · rcases le_or_gt h 1 with _hh1 | hh1
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmax_nn)
        (inv_quad_peak_bound hD hh_pos hr_pos)
    · have hr_le_s35 : r ≤ D * Real.sqrt ((3 : ℝ) / 5) := by
        have hstep : D / Real.sqrt 3 = D * (1 / Real.sqrt 3) := by ring
        have hstep2 : D * (1 / Real.sqrt 3) ≤ D * Real.sqrt ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left (le_of_lt hs3_lt_s35) (le_of_lt hD)
        linarith
      have hcube_bd := inv_cube_quad_left_bound hD (le_of_lt hh1) (le_of_lt hr_pos) hr_le_s35
      have h1_le_peak : 1 - r ^ 2 / D ^ 2 ≤ 2 * D / (3 * Real.sqrt 3 * r) := by
        have hpk := inv_quad_peak_bound hD zero_lt_one hr_pos
        have hr_le_D : r ≤ D := le_trans hr_le_s35 <| by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (le_of_lt hs35_lt_1) (le_of_lt hD)
        have hpos1 : 0 ≤ 1 - r ^ 2 / D ^ 2 := by
          have hr2 : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le_D 2
          have hdiv : r ^ 2 / D ^ 2 ≤ 1 := (div_le_one₀ (sq_pos_of_pos hD)).mpr hr2
          linarith
        have hrew : (1 : ℝ)⁻¹ * max 0 (1 - r ^ 2 / (D ^ 2 * 1 ^ 2)) = 1 - r ^ 2 / D ^ 2 := by
          rw [inv_one, one_mul, one_pow, mul_one, max_eq_right hpos1]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmax_nn)
        (le_trans hcube_bd h1_le_peak)
  · push Not at h2
    have hr_le_D : r ≤ D := by
      have : D * Real.sqrt ((3 : ℝ) / 5) ≤ D * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hs35_lt_1) (le_of_lt hD)
      linarith
    rcases le_or_gt h 1 with hh1 | hh1
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmax_nn)
        (inv_quad_right_bound hD hh_pos hh1 (le_of_lt h2) hr_le_D)
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmax_nn)
        (inv_cube_quad_left_bound hD (le_of_lt hh1) (le_of_lt hr_pos) h3)
  · push Not at h3
    rcases le_or_gt h 1 with hh1 | _hh1
    · have h1_bd : h⁻¹ * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ D ^ 3 * M0Const / r ^ 3 := by
        by_cases hrD : r ≤ D
        · have h2' : D / Real.sqrt 3 ≤ r := by
            have hstep : D / Real.sqrt 3 = D * (1 / Real.sqrt 3) := by ring
            have hstep2 : D * (1 / Real.sqrt 3) ≤ D * Real.sqrt ((3 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_left (le_of_lt hs3_lt_s35) (le_of_lt hD)
            linarith
          have hr1 := inv_quad_right_bound hD hh_pos hh1 h2' hrD
          have hpk := inv_cube_quad_peak_bound hD zero_lt_one hr_pos
          have hpos1 : 0 ≤ 1 - r ^ 2 / D ^ 2 := by
            have hr2 : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hrD 2
            have hdiv : r ^ 2 / D ^ 2 ≤ 1 := (div_le_one₀ (sq_pos_of_pos hD)).mpr hr2
            linarith
          have hrew : (1 : ℝ)⁻¹ ^ 3 * max 0 (1 - r ^ 2 / (D ^ 2 * 1 ^ 2)) = 1 - r ^ 2 / D ^ 2 := by
            rw [inv_one, one_pow, one_mul, one_pow, mul_one, max_eq_right hpos1]
          linarith
        · push Not at hrD
          have hDh : D * h ≤ D := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hh1 (le_of_lt hD)
          have hr2 : D ^ 2 * h ^ 2 ≤ r ^ 2 := by
            have h1' : (D * h) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            rw [mul_pow] at h1'
            exact h1'
          have hdiv : 1 ≤ r ^ 2 / (D ^ 2 * h ^ 2) := (one_le_div₀ (by positivity)).mpr hr2
          rw [max_eq_left (by linarith), mul_zero]
          have hM0 := M0Const_pos
          positivity
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmax_nn) h1_bd
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmax_nn)
        (inv_cube_quad_peak_bound hD hh_pos hr_pos)
  · push Not at h4
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmax_nn)
      (inv_cube_quad_right_bound hD hh_pos hh_hi (le_of_lt h4) hr_hi)

/-- **Exact Closed-Form Evaluation of the 5-Piece `A₀^new` Integral (Lemma 5.1, eq. 5.1):**
The sum of the five exact `intervalIntegral` pieces of `3 r² · envA0(D, b₀, c₀, r)` across
`[0, D b₀ / √3]`, `[D b₀ / √3, D / √3]`, `[D / √3, D √(3/5)]`, `[D √(3/5), D c₀ √(3/5)]`,
and `[D c₀ √(3/5), D c₀]` equals `A0New D b₀ c₀` identically. -/
theorem A0_integral_eq_closed_form {D b₀ c₀ : ℝ}
    (hD : 0 < D) (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) :
    (∫ r in (0 : ℝ)..(D * b₀ / Real.sqrt 3),
        3 * r ^ 2 * (b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2)))) +
      (∫ r in (D * b₀ / Real.sqrt 3)..(D / Real.sqrt 3),
        3 * r ^ 2 * (2 * D / (3 * Real.sqrt 3 * r))) +
      (∫ r in (D / Real.sqrt 3)..(D * Real.sqrt ((3 : ℝ) / 5)),
        3 * r ^ 2 * (1 - r ^ 2 / D ^ 2)) +
      (∫ r in (D * Real.sqrt ((3 : ℝ) / 5))..(D * c₀ * Real.sqrt ((3 : ℝ) / 5)),
        3 * r ^ 2 * (D ^ 3 * M0Const / r ^ 3)) +
      (∫ r in (D * c₀ * Real.sqrt ((3 : ℝ) / 5))..(D * c₀),
        3 * r ^ 2 * (c₀⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * c₀ ^ 2)))) =
      A0New D b₀ c₀ := by
  unfold A0New
  set s3 : ℝ := Real.sqrt 3
  set s35 : ℝ := Real.sqrt ((3 : ℝ) / 5)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : s3 ^ 3 = 3 * s3 := by
    calc s3 ^ 3 = s3 ^ 2 * s3 := by ring
      _ = 3 * s3 := by rw [hs3_sq]
  have hs3_5 : s3 ^ 5 = 9 * s3 := by
    calc s3 ^ 5 = (s3 ^ 2) ^ 2 * s3 := by ring
      _ = 9 * s3 := by rw [hs3_sq]; ring
  have hs35_pos : 0 < s35 := Real.sqrt_pos.mpr (by norm_num)
  have hI1 :
      (∫ r in (0 : ℝ)..(D * b₀ / s3), 3 * r ^ 2 * (b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2)))) =
        D ^ 3 * b₀ ^ 2 * (4 / (15 * s3)) := by
    have hrew : (fun r : ℝ => 3 * r ^ 2 * (b₀⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₀ ^ 2)))) =
        (fun r : ℝ => (3 * b₀⁻¹) * r ^ 2 - (3 / (D ^ 2 * b₀ ^ 3)) * r ^ 4) := by
      funext r; ring
    rw [hrew, intervalIntegral.integral_sub
        (((continuous_pow 2).const_mul _).intervalIntegrable _ _)
        (((continuous_pow 4).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have hp3 : (D * b₀ / s3) ^ (2 + 1) = D ^ 3 * b₀ ^ 3 / (3 * s3) := by
      rw [show (2 + 1 : ℕ) = 3 from rfl, div_pow, mul_pow, hs3_3]
    have hp5 : (D * b₀ / s3) ^ (4 + 1) = D ^ 5 * b₀ ^ 5 / (9 * s3) := by
      rw [show (4 + 1 : ℕ) = 5 from rfl, div_pow, mul_pow, hs3_5]
    rw [hp3, hp5]
    push_cast
    field [hD.ne', hb₀.ne', hs3_pos.ne']
  have hI2 :
      (∫ r in (D * b₀ / s3)..(D / s3), 3 * r ^ 2 * (2 * D / (3 * s3 * r))) =
        D ^ 3 * (1 - b₀ ^ 2) / (3 * s3) := by
    have hcongr : ∀ r ∈ Set.uIcc (D * b₀ / s3) (D / s3),
        3 * r ^ 2 * (2 * D / (3 * s3 * r)) = (2 * D / s3) * r := by
      intro r hr
      have hr_pos : 0 < r := by
        rcases le_total (D * b₀ / s3) (D / s3) with hle | hle
        · rw [Set.uIcc_of_le hle] at hr
          exact lt_of_lt_of_le (by positivity) hr.1
        · rw [Set.uIcc_of_ge hle] at hr
          exact lt_of_lt_of_le (by positivity) hr.1
      field [hs3_pos.ne', hr_pos.ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id,
      div_pow, div_pow, mul_pow, hs3_sq]
    field [hs3_pos.ne']
  have hI3 :
      (∫ r in (D / s3)..(D * s35), 3 * r ^ 2 * (1 - r ^ 2 / D ^ 2)) =
        D ^ 3 * (s35 ^ 3 - (3 / 5 : ℝ) * s35 ^ 5) - D ^ 3 * (4 / (15 * s3)) := by
    have hrew : (fun r : ℝ => 3 * r ^ 2 * (1 - r ^ 2 / D ^ 2)) =
        (fun r : ℝ => 3 * r ^ 2 - (3 / D ^ 2) * r ^ 4) := by
      funext r; ring
    rw [hrew, intervalIntegral.integral_sub
        (((continuous_pow 2).const_mul _).intervalIntegrable _ _)
        (((continuous_pow 4).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have hp3 : (D / s3) ^ (2 + 1) = D ^ 3 / (3 * s3) := by
      rw [show (2 + 1 : ℕ) = 3 from rfl, div_pow, hs3_3]
    have hp5 : (D / s3) ^ (4 + 1) = D ^ 5 / (9 * s3) := by
      rw [show (4 + 1 : ℕ) = 5 from rfl, div_pow, hs3_5]
    rw [hp3, hp5]
    push_cast
    field [hD.ne', hs3_pos.ne']
  have hI4 :
      (∫ r in (D * s35)..(D * c₀ * s35), 3 * r ^ 2 * (D ^ 3 * M0Const / r ^ 3)) =
        3 * D ^ 3 * M0Const * Real.log c₀ := by
    have hcongr : ∀ r ∈ Set.uIcc (D * s35) (D * c₀ * s35),
        3 * r ^ 2 * (D ^ 3 * M0Const / r ^ 3) = (3 * D ^ 3 * M0Const) * (1 / r) := by
      intro r hr
      have hr_pos : 0 < r := by
        rcases le_total (D * s35) (D * c₀ * s35) with hle | hle
        · rw [Set.uIcc_of_le hle] at hr
          exact lt_of_lt_of_le (by positivity) hr.1
        · rw [Set.uIcc_of_ge hle] at hr
          exact lt_of_lt_of_le (by positivity) hr.1
      field [hr_pos.ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_one_div_of_pos (by positivity) (by positivity)]
    have hrat : D * c₀ * s35 / (D * s35) = c₀ := by
      field [hD.ne', hs35_pos.ne']
    rw [hrat]
  have hI5 :
      (∫ r in (D * c₀ * s35)..(D * c₀), 3 * r ^ 2 * (c₀⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * c₀ ^ 2)))) =
        D ^ 3 * ((2 / 5 : ℝ) - s35 ^ 3 + (3 / 5 : ℝ) * s35 ^ 5) := by
    have hrew : (fun r : ℝ => 3 * r ^ 2 * (c₀⁻¹ ^ 3 * (1 - r ^ 2 / (D ^ 2 * c₀ ^ 2)))) =
        (fun r : ℝ => (3 * c₀⁻¹ ^ 3) * r ^ 2 - (3 / (D ^ 2 * c₀ ^ 5)) * r ^ 4) := by
      funext r; ring
    rw [hrew, intervalIntegral.integral_sub
        (((continuous_pow 2).const_mul _).intervalIntegrable _ _)
        (((continuous_pow 4).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    push_cast
    field [hD.ne', hc₀.ne']
  rw [hI1, hI2, hI3, hI4, hI5]
  field [hs3_pos.ne']

/-- **Monotone rational upper bound on `A₀^new` matching `lts/run.py`:**
Replacing `√3` with a rational lower bound `0 < s3_lo ≤ √3`, `M₀` with `M0_hi ≥ M₀`, and
`log c₀` with `log_c0_hi ≥ log c₀` gives a sound upper bound on `A0New D b₀ c₀`. -/
theorem A0New_le_rational_bound {D b₀ c₀ s3_lo M0_hi log_c0_hi : ℝ}
    (hD : 0 < D) (hb₀0 : 0 ≤ b₀) (hb₀1 : b₀ ≤ 1) (hc₀1 : 1 ≤ c₀)
    (hs3_pos : 0 < s3_lo) (hs3_le : s3_lo ≤ Real.sqrt 3)
    (hM0_le : M0Const ≤ M0_hi) (hlog_le : Real.log c₀ ≤ log_c0_hi) :
    A0New D b₀ c₀ ≤
      D ^ 3 * ((2 : ℝ) / 5 + (1 - b₀ ^ 2) / (15 * s3_lo) + 3 * M0_hi * log_c0_hi) := by
  unfold A0New
  have h1b : 0 ≤ 1 - b₀ ^ 2 := by
    have h := pow_le_pow_left₀ hb₀0 hb₀1 2
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
  have hterm1 : (1 - b₀ ^ 2) / (15 * Real.sqrt 3) ≤ (1 - b₀ ^ 2) / (15 * s3_lo) :=
    div_le_div_of_nonneg_left h1b (by positivity) (by linarith)
  have hlog_nn : 0 ≤ Real.log c₀ := Real.log_nonneg hc₀1
  have hM0_nn : 0 ≤ M0_hi := le_trans (le_of_lt M0Const_pos) hM0_le
  have hterm2 : 3 * M0Const * Real.log c₀ ≤ 3 * M0_hi * log_c0_hi := by
    have hm := mul_le_mul hM0_le hlog_le hlog_nn hM0_nn
    linarith
  have hD3 : 0 ≤ D ^ 3 := pow_nonneg (le_of_lt hD) 3
  exact mul_le_mul_of_nonneg_left (by linarith) hD3

/-- Piecewise 3-branch envelope `envA2` majorizing `sup_{h ∈ [b₂, 1]} h⁻¹ (1 - r²/(D² h²))_+`
on `(0, D]`. -/
noncomputable def envA2 (D b₂ r : ℝ) : ℝ :=
  if r ≤ D * b₂ / Real.sqrt 3 then b₂⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₂ ^ 2))
  else if r ≤ D / Real.sqrt 3 then 2 * D / (3 * Real.sqrt 3 * r)
  else 1 - r ^ 2 / D ^ 2

/-- **Pointwise dominance of `envA2` over ALL `h ∈ [b₂, 1]` and ALL `r ∈ (0, D]` (Lemma 5.1):**
`h⁻¹ max(0, 1 - r² / (D² h²)) ≤ envA2 D b₂ r`. -/
theorem A2_pointwise_envelope_le {D b₂ h r : ℝ}
    (hD : 0 < D) (hb₂ : 0 < b₂) (hh_lo : b₂ ≤ h) (hh_hi : h ≤ 1)
    (hr_pos : 0 < r) (hr_hi : r ≤ D) :
    h⁻¹ * max 0 (1 - r ^ 2 / (D ^ 2 * h ^ 2)) ≤ envA2 D b₂ r := by
  have hh_pos : 0 < h := lt_of_lt_of_le hb₂ hh_lo
  unfold envA2
  split_ifs with h1 h2
  · exact inv_quad_left_bound hD hb₂ hh_lo (le_of_lt hr_pos) h1
  · exact inv_quad_peak_bound hD hh_pos hr_pos
  · push Not at h2
    exact inv_quad_right_bound hD hh_pos hh_hi (le_of_lt h2) hr_hi

/-- **Exact Closed-Form Logarithm-Free Evaluation of the 3-Piece `A₂^new` Integral (Lemma 5.1, eq.
    5.1):**
The sum of the three exact `intervalIntegral` pieces of `r⁴ · envA2(D, b₂, r)` across
`[0, D b₂ / √3]`, `[D b₂ / √3, D / √3]`, and `[D / √3, D]` equals `A2New D b₂` identically. -/
theorem A2_integral_eq_closed_form {D b₂ : ℝ} (hD : 0 < D) (hb₂ : 0 < b₂) :
    (∫ r in (0 : ℝ)..(D * b₂ / Real.sqrt 3),
        r ^ 4 * (b₂⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₂ ^ 2)))) +
      (∫ r in (D * b₂ / Real.sqrt 3)..(D / Real.sqrt 3),
        r ^ 4 * (2 * D / (3 * Real.sqrt 3 * r))) +
      (∫ r in (D / Real.sqrt 3)..D,
        r ^ 4 * (1 - r ^ 2 / D ^ 2)) =
      A2New D b₂ := by
  unfold A2New
  set s3 : ℝ := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_4 : s3 ^ 4 = 9 := by
    calc s3 ^ 4 = (s3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hs3_sq]; norm_num
  have hs3_5 : s3 ^ 5 = 9 * s3 := by
    calc s3 ^ 5 = s3 ^ 4 * s3 := by ring
      _ = 9 * s3 := by rw [hs3_4]
  have hs3_7 : s3 ^ 7 = 27 * s3 := by
    calc s3 ^ 7 = s3 ^ 4 * s3 ^ 2 * s3 := by ring
      _ = 27 * s3 := by rw [hs3_4, hs3_sq]; ring
  have hK1 :
      (∫ r in (0 : ℝ)..(D * b₂ / s3), r ^ 4 * (b₂⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₂ ^ 2)))) =
        D ^ 5 * b₂ ^ 4 * (16 / (945 * s3)) := by
    have hrew : (fun r : ℝ => r ^ 4 * (b₂⁻¹ * (1 - r ^ 2 / (D ^ 2 * b₂ ^ 2)))) =
        (fun r : ℝ => b₂⁻¹ * r ^ 4 - (1 / (D ^ 2 * b₂ ^ 3)) * r ^ 6) := by
      funext r; ring
    rw [hrew, intervalIntegral.integral_sub
        (((continuous_pow 4).const_mul _).intervalIntegrable _ _)
        (((continuous_pow 6).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have hp5 : (D * b₂ / s3) ^ (4 + 1) = D ^ 5 * b₂ ^ 5 / (9 * s3) := by
      rw [show (4 + 1 : ℕ) = 5 from rfl, div_pow, mul_pow, hs3_5]
    have hp7 : (D * b₂ / s3) ^ (6 + 1) = D ^ 7 * b₂ ^ 7 / (27 * s3) := by
      rw [show (6 + 1 : ℕ) = 7 from rfl, div_pow, mul_pow, hs3_7]
    rw [hp5, hp7]
    push_cast
    field [hD.ne', hb₂.ne', hs3_pos.ne']
  have hK2 :
      (∫ r in (D * b₂ / s3)..(D / s3), r ^ 4 * (2 * D / (3 * s3 * r))) =
        D ^ 5 * (1 - b₂ ^ 4) / (54 * s3) := by
    have hcongr : ∀ r ∈ Set.uIcc (D * b₂ / s3) (D / s3),
        r ^ 4 * (2 * D / (3 * s3 * r)) = (2 * D / (3 * s3)) * r ^ 3 := by
      intro r hr
      have hr_pos : 0 < r := by
        rcases le_total (D * b₂ / s3) (D / s3) with hle | hle
        · rw [Set.uIcc_of_le hle] at hr
          exact lt_of_lt_of_le (by positivity) hr.1
        · rw [Set.uIcc_of_ge hle] at hr
          exact lt_of_lt_of_le (by positivity) hr.1
      field [hs3_pos.ne', hr_pos.ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
    have hp4a : (D / s3) ^ (3 + 1) = D ^ 4 / 9 := by
      rw [show (3 + 1 : ℕ) = 4 from rfl, div_pow, hs3_4]
    have hp4b : (D * b₂ / s3) ^ (3 + 1) = D ^ 4 * b₂ ^ 4 / 9 := by
      rw [show (3 + 1 : ℕ) = 4 from rfl, div_pow, mul_pow, hs3_4]
    rw [hp4a, hp4b]
    push_cast
    field [hs3_pos.ne']
  have hK3 :
      (∫ r in (D / s3)..D, r ^ 4 * (1 - r ^ 2 / D ^ 2)) =
        (2 / 35 : ℝ) * D ^ 5 - D ^ 5 * (16 / (945 * s3)) := by
    have hrew : (fun r : ℝ => r ^ 4 * (1 - r ^ 2 / D ^ 2)) =
        (fun r : ℝ => r ^ 4 - (1 / D ^ 2) * r ^ 6) := by
      funext r; ring
    rw [hrew, intervalIntegral.integral_sub
        ((continuous_pow 4).intervalIntegrable _ _)
        (((continuous_pow 6).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    have hp5 : (D / s3) ^ (4 + 1) = D ^ 5 / (9 * s3) := by
      rw [show (4 + 1 : ℕ) = 5 from rfl, div_pow, hs3_5]
    have hp7 : (D / s3) ^ (6 + 1) = D ^ 7 / (27 * s3) := by
      rw [show (6 + 1 : ℕ) = 7 from rfl, div_pow, hs3_7]
    rw [hp5, hp7]
    push_cast
    field [hD.ne', hs3_pos.ne']
  rw [hK1, hK2, hK3]
  field [hs3_pos.ne']

/-- **Monotone rational upper bound on `A₂^new` matching `lts/run.py`:**
Replacing `√3` with a rational lower bound `0 < s3_lo ≤ √3` yields a sound upper bound. -/
theorem A2New_le_rational_bound {D b₂ s3_lo : ℝ}
    (hD : 0 < D) (hb₂0 : 0 ≤ b₂) (hb₂1 : b₂ ≤ 1)
    (hs3_pos : 0 < s3_lo) (hs3_le : s3_lo ≤ Real.sqrt 3) :
    A2New D b₂ ≤ D ^ 5 * ((2 : ℝ) / 35 + (1 - b₂ ^ 4) / (630 * s3_lo)) := by
  unfold A2New
  have h1b : 0 ≤ 1 - b₂ ^ 4 := by
    have h := pow_le_pow_left₀ hb₂0 hb₂1 4
    linarith [show (1 : ℝ) ^ 4 = 1 by norm_num]
  have hterm : (1 - b₂ ^ 4) / (630 * Real.sqrt 3) ≤ (1 - b₂ ^ 4) / (630 * s3_lo) :=
    div_le_div_of_nonneg_left h1b (by positivity) (by linarith)
  have hD5 : 0 ≤ D ^ 5 := pow_nonneg (le_of_lt hD) 5
  exact mul_le_mul_of_nonneg_left (by linarith) hD5

/-! ### 3. Lens Segment Young Split and Closed-Form `C_X`, `C_E^new` Integrals (Lemma 5.2) -/

/-- **Lens segment Young split (Lemma 5.2, eq. 5.7):**
For any `β > 0`, `m > 0`, and `q_y, q_v ≥ 0`,
`q_y⁴ / m³ ≤ (1 + β) q_v⁴ / m³ + (1 + 1 / β) max(0, q_y² - q_v²)² / m³`. -/
theorem lens_young_split {β m qy qv : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (_hqy : 0 ≤ qy) (_hqv : 0 ≤ qv) :
    qy ^ 4 / m ^ 3 ≤
      (1 + β) * (qv ^ 4 / m ^ 3) + (1 + 1 / β) * (max 0 (qy ^ 2 - qv ^ 2) ^ 2 / m ^ 3) := by
  have hm3 : 0 < m ^ 3 := pow_pos hm 3
  have hnum : qy ^ 4 ≤ (1 + β) * qv ^ 4 + (1 + 1 / β) * max 0 (qy ^ 2 - qv ^ 2) ^ 2 := by
    by_cases hle : qy ^ 2 - qv ^ 2 ≤ 0
    · rw [max_eq_left hle]
      have hq4 : qy ^ 4 ≤ qv ^ 4 := by
        have h := pow_le_pow_left₀ (sq_nonneg qy) (by linarith : qy ^ 2 ≤ qv ^ 2) 2
        linarith [show (qy ^ 2) ^ 2 = qy ^ 4 by ring, show (qv ^ 2) ^ 2 = qv ^ 4 by ring]
      have hterm : 0 ≤ β * qv ^ 4 := by positivity
      linarith [show (0 : ℝ) ^ 2 = 0 by ring]
    · push Not at hle
      rw [max_eq_right (le_of_lt hle)]
      have hdiff : ((1 + β) * qv ^ 4 + (1 + 1 / β) * (qy ^ 2 - qv ^ 2) ^ 2) - qy ^ 4 =
          (β * qv ^ 2 - (qy ^ 2 - qv ^ 2)) ^ 2 / β := by
        field [hβ.ne']
      have hnn : 0 ≤ (β * qv ^ 2 - (qy ^ 2 - qv ^ 2)) ^ 2 / β := by positivity
      linarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hm3)
  have hrhs : ((1 + β) * qv ^ 4 + (1 + 1 / β) * max 0 (qy ^ 2 - qv ^ 2) ^ 2) / m ^ 3 =
      (1 + β) * (qv ^ 4 / m ^ 3) + (1 + 1 / β) * (max 0 (qy ^ 2 - qv ^ 2) ^ 2 / m ^ 3) := by
    ring
  linarith

/-- **Closed-form radial integral for `C_X` (Lemma 5.2, eq. 5.6):**
For `ℓ > 0`, `p > 0`, `W₀ > 1`, splitting at `r₀ = ℓ p / W₀`:
`∫_0^{ℓ p} 3 r² (max (p / W₀) (r / ℓ))⁻³ dr = ℓ³ (1 + 3 log W₀)`. -/
theorem CX_radial_integral_eq {ell p W₀ : ℝ} (hell : 0 < ell) (hp : 0 < p) (hW₀ : 1 < W₀) :
    ∫ r in (0 : ℝ)..(ell * p), 3 * r ^ 2 * (max (p / W₀) (r / ell))⁻¹ ^ 3 =
      ell ^ 3 * (1 + 3 * Real.log W₀) := by
  have hW₀_pos : 0 < W₀ := lt_trans zero_lt_one hW₀
  set r₀ : ℝ := ell * p / W₀
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ ell * p := by
    have h1 : 1 / W₀ ≤ 1 := (div_le_one₀ hW₀_pos).mpr (le_of_lt hW₀)
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hell hp))
    have hrew : ell * p * (1 / W₀) = ell * p / W₀ := by ring
    dsimp only [r₀]
    linarith
  have hleft_eq : ∀ r ∈ Set.uIcc (0 : ℝ) r₀,
      3 * r ^ 2 * (max (p / W₀) (r / ell))⁻¹ ^ 3 = (3 * (W₀ / p) ^ 3) * r ^ 2 := by
    intro r hr
    rw [Set.uIcc_of_le (le_of_lt hr₀_pos)] at hr
    have hmax : max (p / W₀) (r / ell) = p / W₀ := by
      apply max_eq_left
      rw [div_le_iff₀ hell]
      have h1 : r ≤ ell * p / W₀ := hr.2
      have h2 : p / W₀ * ell = ell * p / W₀ := by ring
      linarith
    rw [hmax, inv_div]
    ring
  have hright_eq : ∀ r ∈ Set.uIcc r₀ (ell * p),
      3 * r ^ 2 * (max (p / W₀) (r / ell))⁻¹ ^ 3 = (3 * ell ^ 3) * (1 / r) := by
    intro r hr
    rw [Set.uIcc_of_le hr₀_le] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr.1
    have hmax : max (p / W₀) (r / ell) = r / ell := by
      apply max_eq_right
      rw [le_div_iff₀ hell]
      have h1 : ell * p / W₀ ≤ r := hr.1
      have h2 : p / W₀ * ell = ell * p / W₀ := by ring
      linarith
    rw [hmax, inv_div]
    field [hr_pos.ne']
  have hint_left : IntervalIntegrable
      (fun r => 3 * r ^ 2 * (max (p / W₀) (r / ell))⁻¹ ^ 3) MeasureTheory.volume 0 r₀ := by
    have hbase : IntervalIntegrable (fun r => (3 * (W₀ / p) ^ 3) * r ^ 2)
        MeasureTheory.volume 0 r₀ :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    exact (intervalIntegrable_congr (fun r hr =>
      (hleft_eq r (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self
        (by rwa [Set.uIoc_of_le (le_of_lt hr₀_pos)] at hr)))).symm)).mp hbase
  have hint_right : IntervalIntegrable
      (fun r => 3 * r ^ 2 * (max (p / W₀) (r / ell))⁻¹ ^ 3) MeasureTheory.volume r₀ (ell * p) := by
    have hcont : ContinuousOn (fun r : ℝ => (3 * ell ^ 3) * (1 / r)) (Set.Icc r₀ (ell * p)) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun r hr => ne_of_gt (lt_of_lt_of_le hr₀_pos hr.1)))
    have hbase : IntervalIntegrable (fun r : ℝ => (3 * ell ^ 3) * (1 / r))
        MeasureTheory.volume r₀ (ell * p) :=
      hcont.intervalIntegrable_of_Icc hr₀_le
    exact (intervalIntegrable_congr (fun r hr =>
      (hright_eq r (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self
        (by rwa [Set.uIoc_of_le hr₀_le] at hr)))).symm)).mp hbase
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    intervalIntegral.integral_congr hleft_eq, intervalIntegral.integral_congr hright_eq,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_one_div_of_pos hr₀_pos (mul_pos hell hp)]
  have hlog_arg : ell * p / r₀ = W₀ := by
    dsimp only [r₀]
    field [hell.ne', hp.ne', hW₀_pos.ne']
  rw [hlog_arg]
  dsimp only [r₀]
  rw [show (2 + 1 : ℕ) = 3 from rfl]
  push_cast
  field [hp.ne', hW₀_pos.ne']

/-- **Closed-form logarithm-free radial integral for `C_E^new` (Lemma 5.2, eq. 5.6):**
For `ℓ > 0`, `p > 0`, `W₀ > 1`, splitting at `r₀ = ℓ p / W₀`:
`∫_0^{ℓ p} (r⁴ / p²) (max (p / W₀) (r / ℓ))⁻³ dr = ℓ⁵ (1/2 - 3 / (10 W₀²))`. -/
theorem CE_new_radial_integral_eq {ell p W₀ : ℝ} (hell : 0 < ell) (hp : 0 < p) (hW₀ : 1 < W₀) :
    ∫ r in (0 : ℝ)..(ell * p), (r ^ 4 / p ^ 2) * (max (p / W₀) (r / ell))⁻¹ ^ 3 =
      ell ^ 5 * ((1 : ℝ) / 2 - 3 / (10 * W₀ ^ 2)) := by
  have hW₀_pos : 0 < W₀ := lt_trans zero_lt_one hW₀
  set r₀ : ℝ := ell * p / W₀
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ ell * p := by
    have h1 : 1 / W₀ ≤ 1 := (div_le_one₀ hW₀_pos).mpr (le_of_lt hW₀)
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hell hp))
    have hrew : ell * p * (1 / W₀) = ell * p / W₀ := by ring
    dsimp only [r₀]
    linarith
  have hleft_eq : ∀ r ∈ Set.uIcc (0 : ℝ) r₀,
      (r ^ 4 / p ^ 2) * (max (p / W₀) (r / ell))⁻¹ ^ 3 = (W₀ ^ 3 / p ^ 5) * r ^ 4 := by
    intro r hr
    rw [Set.uIcc_of_le (le_of_lt hr₀_pos)] at hr
    have hmax : max (p / W₀) (r / ell) = p / W₀ := by
      apply max_eq_left
      rw [div_le_iff₀ hell]
      have h1 : r ≤ ell * p / W₀ := hr.2
      have h2 : p / W₀ * ell = ell * p / W₀ := by ring
      linarith
    rw [hmax, inv_div]
    ring
  have hright_eq : ∀ r ∈ Set.uIcc r₀ (ell * p),
      (r ^ 4 / p ^ 2) * (max (p / W₀) (r / ell))⁻¹ ^ 3 = (ell ^ 3 / p ^ 2) * r := by
    intro r hr
    rw [Set.uIcc_of_le hr₀_le] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr.1
    have hmax : max (p / W₀) (r / ell) = r / ell := by
      apply max_eq_right
      rw [le_div_iff₀ hell]
      have h1 : ell * p / W₀ ≤ r := hr.1
      have h2 : p / W₀ * ell = ell * p / W₀ := by ring
      linarith
    rw [hmax, inv_div]
    field [hr_pos.ne', hp.ne']
  have hint_left : IntervalIntegrable
      (fun r => (r ^ 4 / p ^ 2) * (max (p / W₀) (r / ell))⁻¹ ^ 3) MeasureTheory.volume 0 r₀ := by
    have hbase : IntervalIntegrable (fun r => (W₀ ^ 3 / p ^ 5) * r ^ 4)
        MeasureTheory.volume 0 r₀ :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    exact (intervalIntegrable_congr (fun r hr =>
      (hleft_eq r (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self
        (by rwa [Set.uIoc_of_le (le_of_lt hr₀_pos)] at hr)))).symm)).mp hbase
  have hint_right : IntervalIntegrable
      (fun r => (r ^ 4 / p ^ 2) * (max (p / W₀) (r / ell))⁻¹ ^ 3)
      MeasureTheory.volume r₀ (ell * p) := by
    have hbase : IntervalIntegrable (fun r => (ell ^ 3 / p ^ 2) * r)
        MeasureTheory.volume r₀ (ell * p) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    exact (intervalIntegrable_congr (fun r hr =>
      (hright_eq r (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self
        (by rwa [Set.uIoc_of_le hr₀_le] at hr)))).symm)).mp hbase
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    intervalIntegral.integral_congr hleft_eq, intervalIntegral.integral_congr hright_eq,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  dsimp only [r₀]
  rw [show (4 + 1 : ℕ) = 5 from rfl]
  push_cast
  field [hp.ne', hW₀_pos.ne']

/-! ### 4. 3D Blichfeldt Centroid / Packing Ratio and Contracted Full/Half Lenses (Lemma 5.2) -/

/-- Vector addition on `Vec3`. -/
def add3 (u v : Vec3) : Vec3 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- Finite sum of `Vec3` vectors. -/
def sum3 {ι : Type*} (s : Finset ι) (f : ι → Vec3) : Vec3 :=
  (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2.1, ∑ i ∈ s, (f i).2.2)

/-- 1D scalar centroid-variance identity:
`k ∑_i (a_i - y)² = (∑_i (a_i - y))² + (1/2) ∑_i ∑_j (a_i - a_j)²`. -/
lemma scalar_blichfeldt_identity {k : ℕ} (a : Fin k → ℝ) (y : ℝ) :
    (k : ℝ) * ∑ i : Fin k, (a i - y) ^ 2 =
      (∑ i : Fin k, (a i - y)) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 := by
  have hexp : ∀ i j : Fin k,
      (a i - a j) ^ 2 = (a i - y) ^ 2 - 2 * ((a i - y) * (a j - y)) + (a j - y) ^ 2 := by
    intro i j; ring
  have hsum :
      ∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 =
        (∑ i : Fin k, ∑ _j : Fin k, (a i - y) ^ 2) -
        2 * (∑ i : Fin k, ∑ j : Fin k, (a i - y) * (a j - y)) +
        (∑ _i : Fin k, ∑ j : Fin k, (a j - y) ^ 2) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ i : Fin k, ∑ _j : Fin k, (a i - y) ^ 2) =
      (k : ℝ) * ∑ i : Fin k, (a i - y) ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : (∑ _i : Fin k, ∑ j : Fin k, (a j - y) ^ 2) =
      (k : ℝ) * ∑ j : Fin k, (a j - y) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (∑ i : Fin k, ∑ j : Fin k, (a i - y) * (a j - y)) =
      (∑ i : Fin k, (a i - y)) ^ 2 := by
    have hrow : ∀ i : Fin k,
        (∑ j : Fin k, (a i - y) * (a j - y)) = (a i - y) * ∑ j : Fin k, (a j - y) := fun i =>
      (Finset.mul_sum Finset.univ (fun j => a j - y) (a i - y)).symm
    simp_rw [hrow, ← Finset.sum_mul, sq]
  rw [hsum, h1, h2, h3]
  ring

/-- **3D Blichfeldt Centroid Identity (Lemma 5.2):**
For any `k` points `x : Fin k → Vec3` and center `y : Vec3`:
`k ∑_i ‖x_i - y‖² = ‖∑_i (x_i - y)‖² + (1/2) ∑_i ∑_j ‖x_i - x_j‖²`. -/
theorem blichfeldt_centroid_identity {k : ℕ} (x : Fin k → Vec3) (y : Vec3) :
    (k : ℝ) * ∑ i : Fin k, normSq3 (sub3 (x i) y) =
      normSq3 (sum3 Finset.univ (fun i => sub3 (x i) y)) +
        (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, normSq3 (sub3 (x i) (x j)) := by
  have h1 := scalar_blichfeldt_identity (fun i => (x i).1) y.1
  have h2 := scalar_blichfeldt_identity (fun i => (x i).2.1) y.2.1
  have h3 := scalar_blichfeldt_identity (fun i => (x i).2.2) y.2.2
  have hlhs : (k : ℝ) * ∑ i : Fin k, normSq3 (sub3 (x i) y) =
      (k : ℝ) * ∑ i : Fin k, ((x i).1 - y.1) ^ 2 +
      (k : ℝ) * ∑ i : Fin k, ((x i).2.1 - y.2.1) ^ 2 +
      (k : ℝ) * ∑ i : Fin k, ((x i).2.2 - y.2.2) ^ 2 := by
    unfold normSq3 sub3
    simp_rw [Finset.sum_add_distrib]
    ring
  have hrhs_dbl : ∑ i : Fin k, ∑ j : Fin k, normSq3 (sub3 (x i) (x j)) =
      (∑ i : Fin k, ∑ j : Fin k, ((x i).1 - (x j).1) ^ 2) +
      (∑ i : Fin k, ∑ j : Fin k, ((x i).2.1 - (x j).2.1) ^ 2) +
      (∑ i : Fin k, ∑ j : Fin k, ((x i).2.2 - (x j).2.2) ^ 2) := by
    unfold normSq3 sub3
    simp_rw [Finset.sum_add_distrib]
  have hrhs_cent : normSq3 (sum3 Finset.univ (fun i => sub3 (x i) y)) =
      (∑ i : Fin k, ((x i).1 - y.1)) ^ 2 +
      (∑ i : Fin k, ((x i).2.1 - y.2.1)) ^ 2 +
      (∑ i : Fin k, ((x i).2.2 - y.2.2)) ^ 2 := by
    rfl
  rw [hlhs, hrhs_dbl, hrhs_cent]
  linarith

/-- Symmetric zero-diagonal double sum equals twice the strictly upper-triangular sum. -/
lemma double_sum_symm_eq_two_mul_lt {k : ℕ} (g : Fin k → Fin k → ℝ)
    (hsym : ∀ i j, g j i = g i j) (hdiag : ∀ i, g i i = 0) :
    ∑ i : Fin k, ∑ j : Fin k, g i j =
      2 * ∑ i : Fin k, ∑ j : Fin k, (if i < j then g i j else 0) := by
  have hsplit : ∀ i j : Fin k,
      g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_left hij, ite_eq_right (not_lt.mpr (le_of_lt hij)), add_zero]
    · rw [ite_eq_right (lt_irrefl i), hdiag i, add_zero]
    · rw [ite_eq_right (not_lt.mpr (le_of_lt hji)), ite_eq_left hji, zero_add]
  have hsum : ∑ i : Fin k, ∑ j : Fin k, g i j =
      (∑ i : Fin k, ∑ j : Fin k, (if i < j then g i j else 0)) +
      (∑ i : Fin k, ∑ j : Fin k, (if j < i then g i j else 0)) := by
    calc ∑ i : Fin k, ∑ j : Fin k, g i j
        = ∑ i : Fin k, ∑ j : Fin k, ((if i < j then g i j else 0) + (if j < i then g i j else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = (∑ i : Fin k, ∑ j : Fin k, (if i < j then g i j else 0)) +
          (∑ i : Fin k, ∑ j : Fin k, (if j < i then g i j else 0)) := by
          simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin k, ∑ j : Fin k, (if j < i then g i j else 0)) =
      ∑ i : Fin k, ∑ j : Fin k, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact hsym j i
    · rfl
  rw [hsum, hswap]
  ring

/-- Number of ordered pairs `i < j` in `Fin k` equals `k (k - 1) / 2`. -/
lemma card_pairs_lt (k : ℕ) :
    ∑ i : Fin k, ∑ j : Fin k, (if i < j then (1 : ℝ) else 0) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  let g : Fin k → Fin k → ℝ := fun i j => if i = j then 0 else 1
  have hsym : ∀ i j : Fin k, g j i = g i j := by
    intro i j; dsimp only [g]; by_cases h : i = j <;> simp [h, eq_comm]
  have hdiag : ∀ i : Fin k, g i i = 0 := by intro i; simp [g]
  have h2 := double_sum_symm_eq_two_mul_lt g hsym hdiag
  have hlt : ∑ i : Fin k, ∑ j : Fin k, (if i < j then g i j else 0) =
      ∑ i : Fin k, ∑ j : Fin k, (if i < j then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_left h]; dsimp only [g]; rw [ite_eq_right (ne_of_lt h)]
    · rw [ite_eq_right h, ite_eq_right h]
  have hrow : ∀ i : Fin k, ∑ j : Fin k, g i j = (k : ℝ) - 1 := by
    intro i
    have hadd : (∑ j : Fin k, g i j) + (∑ j : Fin k, if i = j then (1 : ℝ) else 0) =
        ∑ _j : Fin k, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]
      split_ifs <;> ring
    have hdelta : (∑ j : Fin k, if i = j then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    have htot : (∑ _j : Fin k, (1 : ℝ)) = (k : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hdbl : ∑ i : Fin k, ∑ j : Fin k, g i j = (k : ℝ) * ((k : ℝ) - 1) := by
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlt] at h2
  linarith

/-- **Blichfeldt Quadratic Packing Inequality (Lemma 5.2):**
For `k ≥ 2` active sites `x : Fin k → Vec3`, center `y : Vec3`, `m > 0`, `a > 0`, `D > 0` with
`D² ≤ 2 a²`,
`(∑_i (1 - ‖x_i - y‖² / (D² m²))) - 1 ≤ ∑_{i < j} (2 / k) max(0, 1 - ‖x_i - x_j‖² / (4 a² m²))`. -/
theorem blichfeldt_packing_ineq {k : ℕ} (hk : 2 ≤ k) (x : Fin k → Vec3) (y : Vec3)
    {D a m : ℝ} (hD : 0 < D) (ha : 0 < a) (hm : 0 < m) (hDa : D ^ 2 ≤ 2 * a ^ 2) :
    (∑ i : Fin k, (1 - normSq3 (sub3 (x i) y) / (D ^ 2 * m ^ 2))) - 1 ≤
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j then
          (2 / (k : ℝ)) * max 0 (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2 * m ^ 2))
        else 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hk)
  have hcent := blichfeldt_centroid_identity x y
  have hcent_nn : 0 ≤ normSq3 (sum3 Finset.univ (fun i => sub3 (x i) y)) := normSq3_nonneg _
  have hsym : ∀ i j : Fin k, normSq3 (sub3 (x j) (x i)) = normSq3 (sub3 (x i) (x j)) := by
    intro i j; unfold normSq3 sub3; ring
  have hdiag : ∀ i : Fin k, normSq3 (sub3 (x i) (x i)) = 0 := by
    intro i; unfold normSq3 sub3; ring
  have hdbl := double_sum_symm_eq_two_mul_lt (fun i j => normSq3 (sub3 (x i) (x j))) hsym hdiag
  have hpair_le :
      (∑ i : Fin k, ∑ j : Fin k, if i < j then normSq3 (sub3 (x i) (x j)) else 0) ≤
        (k : ℝ) * ∑ i : Fin k, normSq3 (sub3 (x i) y) := by
    linarith
  have hsum_nn : 0 ≤ ∑ i : Fin k, normSq3 (sub3 (x i) y) :=
    Finset.sum_nonneg fun i _ => normSq3_nonneg _
  have hDm_le : D ^ 2 * m ^ 2 ≤ 2 * a ^ 2 * m ^ 2 := by
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have := mul_le_mul_of_nonneg_right hDa hm2
    linarith
  have hdiv_step :
      (∑ i : Fin k, normSq3 (sub3 (x i) y)) / (2 * a ^ 2 * m ^ 2) ≤
        (∑ i : Fin k, normSq3 (sub3 (x i) y)) / (D ^ 2 * m ^ 2) :=
    div_le_div_of_nonneg_left hsum_nn (by positivity) hDm_le
  have hpair_div :
      (∑ i : Fin k, ∑ j : Fin k, if i < j then normSq3 (sub3 (x i) (x j)) else 0) /
          (2 * (k : ℝ) * a ^ 2 * m ^ 2) ≤
        (∑ i : Fin k, normSq3 (sub3 (x i) y)) / (2 * a ^ 2 * m ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hpair_le (show (0 : ℝ) ≤
      2 * (k : ℝ) * a ^ 2 * m ^ 2 by positivity)
    have hrhs_eq : (k : ℝ) * (∑ i : Fin k, normSq3 (sub3 (x i) y)) /
        (2 * (k : ℝ) * a ^ 2 * m ^ 2) =
        (∑ i : Fin k, normSq3 (sub3 (x i) y)) / (2 * a ^ 2 * m ^ 2) := by
      field [hk_pos.ne']
    linarith
  have hlhs_eq :
      (∑ i : Fin k, (1 - normSq3 (sub3 (x i) y) / (D ^ 2 * m ^ 2))) - 1 =
        ((k : ℝ) - 1) - (∑ i : Fin k, normSq3 (sub3 (x i) y)) / (D ^ 2 * m ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  have hmid_eq :
      ∑ i : Fin k, ∑ j : Fin k,
          (if i < j then (2 / (k : ℝ)) * (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2 * m ^ 2))
           else 0) =
        ((k : ℝ) - 1) -
          (∑ i : Fin k, ∑ j : Fin k, if i < j then normSq3 (sub3 (x i) (x j)) else 0) /
            (2 * (k : ℝ) * a ^ 2 * m ^ 2) := by
    have hrew : ∀ i j : Fin k,
        (if i < j then (2 / (k : ℝ)) * (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2 * m ^ 2))
         else 0) =
        (2 / (k : ℝ)) * (if i < j then (1 : ℝ) else 0) -
          (1 / (2 * (k : ℝ) * a ^ 2 * m ^ 2)) *
            (if i < j then normSq3 (sub3 (x i) (x j)) else 0) := by
      intro i j
      split_ifs
      · field [hk_pos.ne', ha.ne', hm.ne']
      · ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [card_pairs_lt k]
    field [hk_pos.ne']
  have hmono :
      ∑ i : Fin k, ∑ j : Fin k,
          (if i < j then (2 / (k : ℝ)) * (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2 * m ^ 2))
           else 0) ≤
      ∑ i : Fin k, ∑ j : Fin k,
          (if i < j then (2 / (k : ℝ)) * max 0 (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2 * m ^
          2))
           else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · exact le_rfl
  linarith

/-- **Pointwise Blichfeldt Packing Ratio Assembly (Lemma 5.2):**
Given a certified lens ratio `C_* > 0` such that `max(0, 1 - s_{ij}² / a²) ≤ C_* · vol_{ij}`
for every pair `i < j`, Blichfeldt's packing inequality immediately yields
`∑_i (1 - ‖x_i - y‖² / (D² m²)) ≤ 1 + C_* ∑_{i < j} (2 / k) vol_{ij}`. -/
theorem blichfeldt_lens_ratio_assembly {k : ℕ} (hk : 2 ≤ k) (x : Fin k → Vec3) (y : Vec3)
    {D a m C_star : ℝ} (hD : 0 < D) (ha : 0 < a) (hm : 0 < m) (hDa : D ^ 2 ≤ 2 * a ^ 2)
    (vol : Fin k → Fin k → ℝ)
    (hratio : ∀ i j : Fin k, i < j →
      max 0 (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2 * m ^ 2)) ≤ C_star * vol i j) :
    ∑ i : Fin k, (1 - normSq3 (sub3 (x i) y) / (D ^ 2 * m ^ 2)) ≤
      1 + C_star * ∑ i : Fin k, ∑ j : Fin k, if i < j then (2 / (k : ℝ)) * vol i j else 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hk)
  have hpack := blichfeldt_packing_ineq hk x y hD ha hm hDa
  have hstep :
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j then
          (2 / (k : ℝ)) * max 0 (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2 * m ^ 2))
        else 0) ≤
      C_star * ∑ i : Fin k, ∑ j : Fin k, if i < j then (2 / (k : ℝ)) * vol i j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · have h1 := mul_le_mul_of_nonneg_left (hratio i j hij) (show (0 : ℝ) ≤
      2 / (k : ℝ) by positivity)
      linarith
    · rw [mul_zero]
  linarith

/-! ### 5. Exact 3D Lens Geometry and Contracted Full / Half Lens Inequalities (Lemma 5.2) -/

/-- **3D Parallelogram Law for Lens Midpoint (Lemma 5.2):**
For `o = (1/2) (xᵢ + xⱼ)` and half-separation squared `s² = (1/4) ‖xᵢ - xⱼ‖²`,
`‖y - o‖² = (1/2)(‖y - xᵢ‖² + ‖y - xⱼ‖²) - (1/4) ‖xᵢ - xⱼ‖²`. -/
theorem lens_midpoint_dist_sq (xi xj y : Vec3) :
    normSq3 (sub3 y (smul3 ((1 : ℝ) / 2) (add3 xi xj))) =
      ((1 : ℝ) / 2) * (normSq3 (sub3 y xi) + normSq3 (sub3 y xj)) -
        ((1 : ℝ) / 4) * normSq3 (sub3 xi xj) := by
  unfold normSq3 sub3 smul3 add3
  ring

/-- **Lens Circumscribed Ball (Lemma 5.2):**
Every point `v` in the unit-ball lens `L_{ij} = B̄(xᵢ, 1) ∩ B̄(xⱼ, 1)` satisfies
`‖v - o‖² ≤ 1 - s²`, where `s² = (1/4) ‖xᵢ - xⱼ‖²`. -/
theorem lens_circumscribed_ball {xi xj v : Vec3}
    (hvi : normSq3 (sub3 v xi) ≤ 1) (hvj : normSq3 (sub3 v xj) ≤ 1) :
    normSq3 (sub3 v (smul3 ((1 : ℝ) / 2) (add3 xi xj))) ≤
      1 - ((1 : ℝ) / 4) * normSq3 (sub3 xi xj) := by
  rw [lens_midpoint_dist_sq xi xj v]
  linarith

/-- **Lens Inscribed Ball (Lemma 5.2):**
For `s = (1/2) √‖xᵢ - xⱼ‖² ≤ 1`, every point `v` with `√‖v - o‖² ≤ 1 - s` lies in the unit-ball
lens `L_{ij}` (`‖v - xᵢ‖² ≤ 1` and `‖v - xⱼ‖² ≤ 1`). -/
theorem lens_inscribed_ball {xi xj v : Vec3} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs_eq : normSq3 (sub3 xi xj) = 4 * s ^ 2)
    (hvo : Real.sqrt (normSq3 (sub3 v (smul3 ((1 : ℝ) / 2) (add3 xi xj)))) ≤ 1 - s) :
    normSq3 (sub3 v xi) ≤ 1 ∧ normSq3 (sub3 v xj) ≤ 1 := by
  let _ := hs1
  set o : Vec3 := smul3 ((1 : ℝ) / 2) (add3 xi xj)
  set d : Vec3 := smul3 ((1 : ℝ) / 2) (sub3 xi xj)
  have hd_sq : normSq3 d = s ^ 2 := by
    have h : normSq3 d = ((1 : ℝ) / 4) * normSq3 (sub3 xi xj) := by
      dsimp only [d]; unfold normSq3 smul3 sub3; ring
    rw [h, hs_eq]; ring
  have hd_sqrt : Real.sqrt (normSq3 d) = s := by
    rw [hd_sq, Real.sqrt_sq hs0]
  have hvo_nn : 0 ≤ Real.sqrt (normSq3 (sub3 v o)) := Real.sqrt_nonneg _
  have hvo_sq : normSq3 (sub3 v o) = Real.sqrt (normSq3 (sub3 v o)) ^ 2 :=
    (Real.sq_sqrt (normSq3_nonneg _)).symm
  have htri : ∀ u w : Vec3, normSq3 (add3 u w) ≤ (Real.sqrt (normSq3 u) +
    Real.sqrt (normSq3 w)) ^ 2 := by
    intro u w
    have hexp : normSq3 (add3 u w) = normSq3 u + 2 * dot3 u w + normSq3 w := by
      unfold normSq3 add3 dot3; ring
    have hcs := dot3_le_sqrt_mul_sqrt u w
    have hsu := Real.sq_sqrt (normSq3_nonneg u)
    have hsw := Real.sq_sqrt (normSq3_nonneg w)
    have hrhs : (Real.sqrt (normSq3 u) + Real.sqrt (normSq3 w)) ^ 2 =
        Real.sqrt (normSq3 u) ^ 2 + 2 * (Real.sqrt (normSq3 u) * Real.sqrt (normSq3 w)) +
          Real.sqrt (normSq3 w) ^ 2 := by ring
    rw [hexp, hrhs, hsu, hsw]
    linarith
  have h1 : sub3 v xi = add3 (sub3 v o) (smul3 (-1) d) := by
    dsimp only [o,
      d]; unfold sub3 add3 smul3; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have h2 : sub3 v xj = add3 (sub3 v o) d := by
    dsimp only [o,
      d]; unfold sub3 add3 smul3; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hneg_d : normSq3 (smul3 (-1) d) = normSq3 d := by
    unfold normSq3 smul3; ring
  constructor
  · rw [h1]
    have hstep := htri (sub3 v o) (smul3 (-1) d)
    rw [hneg_d, hd_sqrt] at hstep
    have hsum_le : Real.sqrt (normSq3 (sub3 v o)) + s ≤ 1 := by linarith
    have hsq : (Real.sqrt (normSq3 (sub3 v o)) + s) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum_le 2
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
  · rw [h2]
    have hstep := htri (sub3 v o) d
    rw [hd_sqrt] at hstep
    have hsum_le : Real.sqrt (normSq3 (sub3 v o)) + s ≤ 1 := by linarith
    have hsq : (Real.sqrt (normSq3 (sub3 v o)) + s) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum_le 2
    linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]

/-- **Exact Normalized Lens Volume Formula (Lemma 5.2):**
In `dν = (3 / (4 π)) d³x`, the intersection volume of two unit balls at center distance `2 s`
equals `2 · (3 / (4 π)) ∫_s^1 π (1 - z²) dz = (3/2) ∫_s^1 (1 - z²) dz = (1/2)(2 + s)(1 - s)²`. -/
theorem lens_volume_integral_eq (s : ℝ) :
    ((3 : ℝ) / 2) * ∫ z in s..(1 : ℝ), (1 - z ^ 2) = ((2 + s) * (1 - s) ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_pow]
  push_cast
  ring

/-- **Convexity of unit balls in `Vec3`:**
If `‖u - x‖² ≤ 1` and `‖v - x‖² ≤ 1` and `t ∈ [0, 1]`, then `‖((1 - t) u + t v) - x‖² ≤ 1`. -/
lemma unit_ball_convex_vec3 {u v x : Vec3} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : normSq3 (sub3 u x) ≤ 1) (hv : normSq3 (sub3 v x) ≤ 1) :
    normSq3 (sub3 (add3 (smul3 (1 - t) u) (smul3 t v)) x) ≤ 1 := by
  have hexp : normSq3 (sub3 (add3 (smul3 (1 - t) u) (smul3 t v)) x) =
      (1 - t) * normSq3 (sub3 u x) + t * normSq3 (sub3 v x) -
        (1 - t) * t * normSq3 (sub3 u v) := by
    unfold normSq3 sub3 add3 smul3
    ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hnn : 0 ≤ (1 - t) * t * normSq3 (sub3 u v) :=
    mul_nonneg (mul_nonneg h1t ht0) (normSq3_nonneg _)
  have hmu : (1 - t) * normSq3 (sub3 u x) ≤ (1 - t) * 1 :=
    mul_le_mul_of_nonneg_left hu h1t
  have hmv : t * normSq3 (sub3 v x) ≤ t * 1 :=
    mul_le_mul_of_nonneg_left hv ht0
  linarith

/-- **Contracted Full Lens Containment in BOTH `L_{ij}` AND `B(y, ℓ)` (Lemma 5.2):**
For `v ∈ L_{ij}`, contraction `t₁ ∈ [0, 1]`, and translated center `c` obtained by shifting `o`
toward `y` along `[o, y]` by `min(‖y - o‖, (1 - t₁)(1 - s))`:
1. `w = c + t₁ (v - o)` remains inside the unit-ball lens `L_{ij}` (convexity of `L_{ij}`).
2. `‖w - y‖ ≤ ℓ` whenever `max(0, x_hi - (1 - t₁)(1 - h)) + t₁ r_hi ≤ ℓ` with `‖y - o‖ ≤ x_hi`,
   `s ≤ h`, and `‖v - o‖ ≤ r_hi`. -/
theorem contracted_full_lens_containment {xi xj v y c : Vec3} {s h t₁ x_hi r_hi ell : ℝ}
    (ht0 : 0 ≤ t₁) (ht1 : t₁ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsh : s ≤ h)
    (hs_eq : normSq3 (sub3 xi xj) = 4 * s ^ 2)
    (hvi : normSq3 (sub3 v xi) ≤ 1) (hvj : normSq3 (sub3 v xj) ≤ 1)
    (hu_def : ∃ u : Vec3,
      c = add3 (smul3 (1 - t₁) u) (smul3 t₁ (smul3 ((1 : ℝ) / 2) (add3 xi xj))) ∧
      Real.sqrt (normSq3 (sub3 u (smul3 ((1 : ℝ) / 2) (add3 xi xj)))) ≤ 1 - s)
    (hcy : Real.sqrt (normSq3 (sub3 c y)) ≤ max 0 (x_hi - (1 - t₁) * (1 - s)))
    (hvo : Real.sqrt (normSq3 (sub3 v (smul3 ((1 : ℝ) / 2) (add3 xi xj)))) ≤ r_hi)
    (hcert : max 0 (x_hi - (1 - t₁) * (1 - h)) + t₁ * r_hi ≤ ell) :
    let o : Vec3 := smul3 ((1 : ℝ) / 2) (add3 xi xj)
    let w : Vec3 := add3 c (smul3 t₁ (sub3 v o))
    normSq3 (sub3 w xi) ≤ 1 ∧ normSq3 (sub3 w xj) ≤ 1 ∧
      Real.sqrt (normSq3 (sub3 w y)) ≤ ell := by
  set o : Vec3 := smul3 ((1 : ℝ) / 2) (add3 xi xj)
  set w : Vec3 := add3 c (smul3 t₁ (sub3 v o))
  obtain ⟨u, hc_eq, hu_in⟩ := hu_def
  obtain ⟨hui, huj⟩ := lens_inscribed_ball hs0 hs1 hs_eq hu_in
  have hw_conv : w = add3 (smul3 (1 - t₁) u) (smul3 t₁ v) := by
    dsimp only [w]; rw [hc_eq]; unfold add3 smul3 sub3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hwi : normSq3 (sub3 w xi) ≤ 1 := by
    rw [hw_conv]; exact unit_ball_convex_vec3 ht0 ht1 hui hvi
  have hwj : normSq3 (sub3 w xj) ≤ 1 := by
    rw [hw_conv]; exact unit_ball_convex_vec3 ht0 ht1 huj hvj
  have hwy : Real.sqrt (normSq3 (sub3 w y)) ≤ ell := by
    have hsplit : sub3 w y = add3 (sub3 c y) (smul3 t₁ (sub3 v o)) := by
      dsimp only [w]; unfold sub3 add3 smul3
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hexp : normSq3 (sub3 w y) =
        normSq3 (sub3 c y) + 2 * t₁ * dot3 (sub3 c y) (sub3 v o) + t₁ ^ 2 * normSq3 (sub3 v o) := by
      rw [hsplit]; unfold normSq3 add3 smul3 dot3; ring
    have hcs := dot3_le_sqrt_mul_sqrt (sub3 c y) (sub3 v o)
    have hsq1 := Real.sq_sqrt (normSq3_nonneg (sub3 c y))
    have hsq2 := Real.sq_sqrt (normSq3_nonneg (sub3 v o))
    have hle_sq : normSq3 (sub3 w y) ≤
        (Real.sqrt (normSq3 (sub3 c y)) + t₁ * Real.sqrt (normSq3 (sub3 v o))) ^ 2 := by
      have hmul_cs : 2 * t₁ * dot3 (sub3 c y) (sub3 v o) ≤
          2 * t₁ * (Real.sqrt (normSq3 (sub3 c y)) * Real.sqrt (normSq3 (sub3 v o))) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
      have hrhs : (Real.sqrt (normSq3 (sub3 c y)) + t₁ * Real.sqrt (normSq3 (sub3 v o))) ^ 2 =
          Real.sqrt (normSq3 (sub3 c y)) ^ 2 +
            2 * t₁ * (Real.sqrt (normSq3 (sub3 c y)) * Real.sqrt (normSq3 (sub3 v o))) +
            t₁ ^ 2 * Real.sqrt (normSq3 (sub3 v o)) ^ 2 := by ring
      rw [hexp, hrhs, hsq1, hsq2]
      linarith
    have hsum_nn : 0 ≤ Real.sqrt (normSq3 (sub3 c y)) + t₁ * Real.sqrt (normSq3 (sub3 v o)) :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg ht0 (Real.sqrt_nonneg _))
    have htri_w : Real.sqrt (normSq3 (sub3 w y)) ≤
        Real.sqrt (normSq3 (sub3 c y)) + t₁ * Real.sqrt (normSq3 (sub3 v o)) := by
      calc Real.sqrt (normSq3 (sub3 w y))
          ≤ Real.sqrt ((Real.sqrt (normSq3 (sub3 c y)) + t₁ *
            Real.sqrt (normSq3 (sub3 v o))) ^ 2) :=
            Real.sqrt_le_sqrt hle_sq
        _ = Real.sqrt (normSq3 (sub3 c y)) + t₁ * Real.sqrt (normSq3 (sub3 v o)) :=
            Real.sqrt_sq hsum_nn
    have hmax_mono : max 0 (x_hi - (1 - t₁) * (1 - s)) ≤ max 0 (x_hi - (1 - t₁) * (1 - h)) := by
      have h1 : (1 - t₁) * (1 - h) ≤ (1 - t₁) * (1 - s) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht1)
      exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
    have htv : t₁ * Real.sqrt (normSq3 (sub3 v o)) ≤ t₁ * r_hi :=
      mul_le_mul_of_nonneg_left hvo ht0
    linarith
  exact ⟨hwi, hwj, hwy⟩

/-- **Contracted Facing Half-Lens Containment in BOTH `L_{ij}` AND `B(y, ℓ)` (Lemma 5.2):**
For `v ∈ L_{ij}` on the facing half-lens (`⟨c - y, v - o⟩ ≤ 0`), contraction `t₂ ∈ [0, 1]`,
and `c_dist² + t₂² (1 - l²) ≤ ℓ²` with `‖c - y‖² ≤ c_dist²` and `l ≤ s`:
1. `w = c + t₂ (v - o)` remains inside the unit-ball lens `L_{ij}`.
2. `‖w - y‖² ≤ ℓ²` (exploiting the nonpositive cross term `2 t₂ ⟨c - y, v - o⟩ ≤ 0`). -/
theorem contracted_half_lens_containment {xi xj v y c : Vec3} {s l t₂ c_dist ell : ℝ}
    (ht0 : 0 ≤ t₂) (ht1 : t₂ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hl0 : 0 ≤ l) (hls : l ≤ s)
    (hs_eq : normSq3 (sub3 xi xj) = 4 * s ^ 2)
    (hvi : normSq3 (sub3 v xi) ≤ 1) (hvj : normSq3 (sub3 v xj) ≤ 1)
    (hu_def : ∃ u : Vec3,
      c = add3 (smul3 (1 - t₂) u) (smul3 t₂ (smul3 ((1 : ℝ) / 2) (add3 xi xj))) ∧
      Real.sqrt (normSq3 (sub3 u (smul3 ((1 : ℝ) / 2) (add3 xi xj)))) ≤ 1 - s)
    (hface : dot3 (sub3 c y) (sub3 v (smul3 ((1 : ℝ) / 2) (add3 xi xj))) ≤ 0)
    (hcy_sq : normSq3 (sub3 c y) ≤ c_dist ^ 2)
    (hcert : c_dist ^ 2 + t₂ ^ 2 * (1 - l ^ 2) ≤ ell ^ 2) :
    let o : Vec3 := smul3 ((1 : ℝ) / 2) (add3 xi xj)
    let w : Vec3 := add3 c (smul3 t₂ (sub3 v o))
    normSq3 (sub3 w xi) ≤ 1 ∧ normSq3 (sub3 w xj) ≤ 1 ∧
      normSq3 (sub3 w y) ≤ ell ^ 2 := by
  set o : Vec3 := smul3 ((1 : ℝ) / 2) (add3 xi xj)
  set w : Vec3 := add3 c (smul3 t₂ (sub3 v o))
  obtain ⟨u, hc_eq, hu_in⟩ := hu_def
  obtain ⟨hui, huj⟩ := lens_inscribed_ball hs0 hs1 hs_eq hu_in
  have hw_conv : w = add3 (smul3 (1 - t₂) u) (smul3 t₂ v) := by
    dsimp only [w]; rw [hc_eq]; unfold add3 smul3 sub3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hwi : normSq3 (sub3 w xi) ≤ 1 := by
    rw [hw_conv]; exact unit_ball_convex_vec3 ht0 ht1 hui hvi
  have hwj : normSq3 (sub3 w xj) ≤ 1 := by
    rw [hw_conv]; exact unit_ball_convex_vec3 ht0 ht1 huj hvj
  have hwy : normSq3 (sub3 w y) ≤ ell ^ 2 := by
    have hsplit : sub3 w y = add3 (sub3 c y) (smul3 t₂ (sub3 v o)) := by
      dsimp only [w]; unfold sub3 add3 smul3
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hexp : normSq3 (sub3 w y) =
        normSq3 (sub3 c y) + 2 * t₂ * dot3 (sub3 c y) (sub3 v o) + t₂ ^ 2 * normSq3 (sub3 v o) := by
      rw [hsplit]; unfold normSq3 add3 smul3 dot3; ring
    have hcirc : normSq3 (sub3 v o) ≤ 1 - s ^ 2 := by
      have hc := lens_circumscribed_ball hvi hvj
      rw [hs_eq] at hc
      linarith
    have hl2s2 : l ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hl0 hls 2
    have hvo_le : normSq3 (sub3 v o) ≤ 1 - l ^ 2 := by linarith
    have ht2_vo : t₂ ^ 2 * normSq3 (sub3 v o) ≤ t₂ ^ 2 * (1 - l ^ 2) :=
      mul_le_mul_of_nonneg_left hvo_le (sq_nonneg t₂)
    have hcross : 2 * t₂ * dot3 (sub3 c y) (sub3 v o) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hface
    linarith
  exact ⟨hwi, hwj, hwy⟩

end LiebOxford

end

end Papers.lieb_oxford_screening
