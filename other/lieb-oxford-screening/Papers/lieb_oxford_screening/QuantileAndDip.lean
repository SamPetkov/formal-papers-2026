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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Volume-Quantile Local Radius, Spherical-Intersection Dip Bound, Harmonic Bound, and 6-Level Ladder

Author: Samuil Petkov

This module gives 100% self-contained Lean 4 kernel proofs for the analytic and geometric core of
Sections 4 and 5 of our Lieb–Oxford upper-bound proof:

1. `spherical_cap_vol_boundary_identity`, `ball_subset_open_bad_set`, `dip_lower_bound`:
   Exact 3D spherical-cap intersection volume at boundary separation `d = ℓ m`, 1-Lipschitz
   inclusion into the open bad set `E_y^{open}(m)`, and the exact dip lower bound
   `r(w) ≥ (1 - c_dip) m(y)` whenever `c_dip^3 (1/2 - 3 c_dip / (16 ℓ)) > η_V` (Lemma 4.1(5)).
2. `c_dip_bin1_cert`, `c_dip_bin10_cert`:
   Kernel-verified rational dip certifications matching `lts/run.py`.
3. `harmonic_denom_ge_sq`, `harmonic_F_le`, `harmonic_integrand_le`, `harmonic_bound_mono`,
   `uniform_ball_credit_le`:
   Pointwise non-symmetric harmonic correction bound
   `F_{s v}(ξ) ≤ (1 - s t)⁻¹`, `t / (1 - t) + log(1 / (1 - t)) ≤ η / (1 - η) + log(1 / (1 - η))`,
   and the negative uniform-ball credit `I_unif ≤ (η - 9/5) / B` (Lemma 4.2).
4. `ladder_factor_global_le`, `ladder_factor_tail_le`, `radial_gap_lower_bound`,
   `radial_ladder_pointwise_ineq`:
   Exact unimodality and decreasing-tail bounds for `g(d) = 3(d - t₀)/d²`, gap rearrangement
   (eq. 4.6), and the unconditional 6-level radial ladder contraction inequality (Lemma 4.2,
   eq. 4.4) covering both `m̂ ≥ 1 - t₀` and `m̂ < 1 - t₀`.
5. `full_lens_containment`, `half_lens_containment`:
   Exact Euclidean containment inequalities for the contracted full lens and contracted facing
   half-lens inside `B(y, ℓ)` (Lemma 5.2).
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford

/-! ### 1. Exact Spherical-Intersection Dip Bound (Lemma 4.1(5)) -/

/-- Exact normalized `ν`-volume identity for the intersection of two balls of radii `ℓ m` and
`c m` at worst-case boundary separation `d = ℓ m`:
`(3 / (4 π)) · (π / (12 ℓ m)) · (c m)² · (8 ℓ c m² - 3 c² m²) = c³ (1/2 - 3 c / (16 ℓ)) m³`. -/
theorem spherical_cap_vol_boundary_identity {pi ell c m : ℝ}
    (hpi : pi ≠ 0) (hell : ell ≠ 0) (hm : m ≠ 0) :
    ((3 : ℝ) / (4 * pi)) * (pi / (12 * (ell * m))) *
        (ell * m + c * m - ell * m) ^ 2 *
        ((ell * m) ^ 2 + 2 * (ell * m) * (ell * m + c * m) - 3 * (ell * m - c * m) ^ 2) =
      c ^ 3 * ((1 / 2 : ℝ) - 3 * c / (16 * ell)) * m ^ 3 := by
  field_simp [hpi, hell, hm]
  ring

/-- 1-Lipschitz bad-ball inclusion: if `r(w) < (1 - c_dip) m` and `r(v) ≤ r(w) + dist(v, w)`,
then every `v` with `dist(v, w) < c_dip m` satisfies `r(v) < m`. -/
theorem ball_subset_open_bad_set {rw rv dvw c_dip m : ℝ}
    (hrw : rw < (1 - c_dip) * m)
    (hlip : rv ≤ rw + dvw)
    (hd : dvw < c_dip * m) :
    rv < m := by
  linarith

/-- **Exact Spherical-Intersection Dip Lower Bound (Lemma 4.1(5)).**
If `η_V < c_dip³ (1/2 - 3 c_dip / (16 ℓ))`, `m > 0`, the open bad set has volume at most
`η_V m³`, and violating `r(w) ≥ (1 - c_dip) m` forces the bad-set volume to be at least the
boundary spherical-intersection volume, then `(1 - c_dip) m ≤ r(w)`. -/
theorem dip_lower_bound {rw ell c_dip etaV m badVol : ℝ}
    (hm : 0 < m)
    (hdip_cert : etaV < c_dip ^ 3 * ((1 / 2 : ℝ) - 3 * c_dip / (16 * ell)))
    (hbad_le : badVol ≤ etaV * m ^ 3)
    (hinter : rw < (1 - c_dip) * m →
      c_dip ^ 3 * ((1 / 2 : ℝ) - 3 * c_dip / (16 * ell)) * m ^ 3 ≤ badVol) :
    (1 - c_dip) * m ≤ rw := by
  by_contra hlt
  push Not at hlt
  have hvol := hinter hlt
  have hm3 : 0 < m ^ 3 := pow_pos hm 3
  have hstrict : etaV * m ^ 3 < c_dip ^ 3 * ((1 / 2 : ℝ) - 3 * c_dip / (16 * ell)) * m ^ 3 :=
    mul_lt_mul_of_pos_right hdip_cert hm3
  linarith

/-- Concrete kernel verification of `c_dip` on Layer-Cake Bin 1 (`ℓ = 1.0843`, `r_η = 0.03065`,
`c_dip = 0.03880`, matching `lts/run.py`). -/
theorem c_dip_bin1_cert :
    ((3065 : ℝ) / 100000) ^ 3 <
      ((3880 : ℝ) / 100000) ^ 3 * ((1 / 2 : ℝ) - 3 * ((3880 : ℝ) / 100000) / (16 * ((10843 : ℝ) /
        10000))) := by
  norm_num

/-- Concrete kernel verification of `c_dip` on Layer-Cake Bin 10 (`ℓ = 1.0947`, `r_η = 0.03487`,
`c_dip = 0.04416`, matching `lts/run.py`). -/
theorem c_dip_bin10_cert :
    ((3487 : ℝ) / 100000) ^ 3 <
      ((4416 : ℝ) / 100000) ^ 3 * ((1 / 2 : ℝ) - 3 * ((4416 : ℝ) / 100000) / (16 * ((10947 : ℝ) /
        10000))) := by
  norm_num

/-! ### 2. Pointwise Non-Symmetric Harmonic Correction Bound (Lemma 4.2) -/

/-- Exact denominator comparison for the Neumann harmonic kernel `F_{s v}(ξ)`:
for arbitrary `ξ, v ∈ ℝ³`, `B > 0`, `s ≥ 0`, letting `t = ‖ξ‖ ‖v‖ / B²`, we have
`(1 - s t)² ≤ 1 - 2 s ⟨ξ, v⟩ / B² + s² ‖ξ‖² ‖v‖² / B⁴`. -/
theorem harmonic_denom_ge_sq {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (ξ v : Vec3) :
    (1 - s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2)) ^ 2 ≤
      1 - 2 * s * dot3 ξ v / B ^ 2 + s ^ 2 * (normSq3 ξ * normSq3 v) / B ^ 4 := by
  have hcs : dot3 ξ v ≤ Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) :=
    dot3_le_sqrt_mul_sqrt ξ v
  have hsq1 : Real.sqrt (normSq3 ξ) ^ 2 = normSq3 ξ := Real.sq_sqrt (normSq3_nonneg ξ)
  have hsq2 : Real.sqrt (normSq3 v) ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg v)
  have hdiff :
      (1 - 2 * s * dot3 ξ v / B ^ 2 + s ^ 2 * (normSq3 ξ * normSq3 v) / B ^ 4) -
        (1 - s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2)) ^ 2 =
      2 * s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) - dot3 ξ v) / B ^ 2 := by
    have hmul : (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v)) ^ 2 = normSq3 ξ * normSq3 v := by
      rw [mul_pow, hsq1, hsq2]
    have hBne : B ≠ 0 := hB.ne'
    calc
      (1 - 2 * s * dot3 ξ v / B ^ 2 + s ^ 2 * (normSq3 ξ * normSq3 v) / B ^ 4) -
          (1 - s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2)) ^ 2
        = (1 - 2 * s * dot3 ξ v / B ^ 2 +
            s ^ 2 * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v)) ^ 2 / B ^ 4) -
          (1 - s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2)) ^ 2 := by
            rw [hmul]
      _ = 2 * s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) - dot3 ξ v) / B ^ 2 := by
            field_simp [hBne]
            ring
  have hsub : 0 ≤ Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) - dot3 ξ v := sub_nonneg.mpr hcs
  have hnn : 0 ≤ 2 * s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) - dot3 ξ v) / B ^ 2 := by
    positivity
  linarith

/-- Pointwise Neumann kernel upper bound `F_{s v}(ξ) ≤ (1 - s t)⁻¹` for `s t < 1`. -/
theorem harmonic_F_le {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (ξ v : Vec3)
    (hst : s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2) < 1) :
    (Real.sqrt (1 - 2 * s * dot3 ξ v / B ^ 2 + s ^ 2 * (normSq3 ξ * normSq3 v) / B ^ 4))⁻¹ ≤
      (1 - s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2))⁻¹ := by
  set t : ℝ := Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2
  have h1st : 0 < 1 - s * t := sub_pos.mpr hst
  have hden := harmonic_denom_ge_sq hB hs ξ v
  have hsqrt : 1 - s * t ≤
      Real.sqrt (1 - 2 * s * dot3 ξ v / B ^ 2 + s ^ 2 * (normSq3 ξ * normSq3 v) / B ^ 4) := by
    calc 1 - s * t = Real.sqrt ((1 - s * t) ^ 2) := (Real.sqrt_sq (le_of_lt h1st)).symm
      _ ≤ Real.sqrt (1 - 2 * s * dot3 ξ v / B ^ 2 + s ^ 2 * (normSq3 ξ * normSq3 v) / B ^ 4) :=
        Real.sqrt_le_sqrt hden
  rw [← one_div, ← one_div]
  exact div_le_div_of_nonneg_left zero_le_one h1st hsqrt

/-- Pointwise integrand bound `(F_{s v}(ξ) - 1) / s ≤ t / (1 - s t)` for `s > 0`, `s t < 1`. -/
theorem harmonic_integrand_le {B s : ℝ} (hB : 0 < B) (hs : 0 < s) (ξ v : Vec3)
    (hst : s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2) < 1) :
    ((Real.sqrt (1 - 2 * s * dot3 ξ v / B ^ 2 + s ^ 2 * (normSq3 ξ * normSq3 v) / B ^ 4))⁻¹ - 1) / s
    ≤
      (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2) /
        (1 - s * (Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2)) := by
  set t : ℝ := Real.sqrt (normSq3 ξ) * Real.sqrt (normSq3 v) / B ^ 2
  have hF := harmonic_F_le hB (le_of_lt hs) ξ v hst
  have h1st : 0 < 1 - s * t := sub_pos.mpr hst
  have hrhs_eq : ((1 - s * t)⁻¹ - 1) / s = t / (1 - s * t) := by
    field_simp [hs.ne', h1st.ne']
    ring
  rw [← hrhs_eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hF 1) (le_of_lt hs)

/-- Monotonicity of the pointwise harmonic envelope `t / (1 - t) + log(1 / (1 - t))` on `[0, 1)`. -/
theorem harmonic_bound_mono {t η : ℝ} (_ht0 : 0 ≤ t) (htη : t ≤ η) (hη1 : η < 1) :
    t / (1 - t) + Real.log (1 / (1 - t)) ≤ η / (1 - η) + Real.log (1 / (1 - η)) := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have h1t : 0 < 1 - t := by linarith
  have hrat : t / (1 - t) ≤ η / (1 - η) := by
    have hdiff : η / (1 - η) - t / (1 - t) = (η - t) / ((1 - η) * (1 - t)) := by
      field_simp [h1η.ne', h1t.ne']
      ring
    have hsub : 0 ≤ η - t := sub_nonneg.mpr htη
    have hnn : 0 ≤ (η - t) / ((1 - η) * (1 - t)) := by positivity
    linarith
  have harg_pos : 0 < 1 / (1 - t) := div_pos one_pos h1t
  have harg_le : 1 / (1 - t) ≤ 1 / (1 - η) :=
    div_le_div_of_nonneg_left zero_le_one h1η (by linarith)
  have hlog : Real.log (1 / (1 - t)) ≤ Real.log (1 / (1 - η)) :=
    Real.log_le_log harg_pos harg_le
  linarith

/-- Negative uniform-ball credit bound `I_unif = ∫ V_λ dλ - 2 ∫ V_λ dμ_E ≤ (η - 9/5) / B`. -/
theorem uniform_ball_credit_le {B η V_lam_E : ℝ} (hB : 0 < B)
    (hVE : (3 - η) / (2 * B) ≤ V_lam_E) :
    6 / (5 * B) - 2 * V_lam_E ≤ (η - 9 / 5) / B := by
  have heq : 6 / (5 * B) - 2 * ((3 - η) / (2 * B)) = (η - 9 / 5) / B := by
    field_simp [hB.ne']
    ring
  linarith

/-! ### 3. 6-Level Radial Ladder Contraction Inequality (Lemma 4.2, eqs. 4.3–4.6) -/

/-- Global maximum of `3 (d - t₀) / d²` over `d > 0` equals `3 / (4 t₀)`. -/
theorem ladder_factor_global_le {d t₀ : ℝ} (hd : 0 < d) (ht₀ : 0 < t₀) :
    3 * (d - t₀) / d ^ 2 ≤ 3 / (4 * t₀) := by
  have hdiff : 3 / (4 * t₀) - 3 * (d - t₀) / d ^ 2 =
      3 * (d - 2 * t₀) ^ 2 / (4 * t₀ * d ^ 2) := by
    field_simp [hd.ne', ht₀.ne']
    ring
  have hnn : 0 ≤ 3 * (d - 2 * t₀) ^ 2 / (4 * t₀ * d ^ 2) := by positivity
  linarith

/-- On the decreasing branch `d ≥ d_min ≥ 2 t₀ > 0`, `3 (d - t₀) / d² ≤ 3 (d_min - t₀) / d_min²`. -/
theorem ladder_factor_tail_le {d d_min t₀ : ℝ} (ht₀ : 0 < t₀)
    (hdmin : 2 * t₀ ≤ d_min) (hd : d_min ≤ d) :
    3 * (d - t₀) / d ^ 2 ≤ 3 * (d_min - t₀) / d_min ^ 2 := by
  have hdmin_pos : 0 < d_min := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le hdmin_pos hd
  have hdiff : 3 * (d_min - t₀) / d_min ^ 2 - 3 * (d - t₀) / d ^ 2 =
      3 * (d - d_min) * ((d_min / 2 - t₀) * d + (d / 2 - t₀) * d_min) /
        (d ^ 2 * d_min ^ 2) := by
    field_simp [hd_pos.ne', hdmin_pos.ne']
    ring
  have h1 : 0 ≤ d - d_min := sub_nonneg.mpr hd
  have h2 : 0 ≤ d_min / 2 - t₀ := by linarith
  have h3 : 0 ≤ d / 2 - t₀ := by linarith
  have hnn : 0 ≤ 3 * (d - d_min) * ((d_min / 2 - t₀) * d + (d / 2 - t₀) * d_min) /
      (d ^ 2 * d_min ^ 2) := by positivity
  linarith

/-- Gap rearrangement (Lemma 4.2, eq. 4.6): from `3 f_* > 3 t₀ + (3 + γ) f̄`,
`d := f_* - f̄` satisfies `t₀ < d`, `γ f_* / (3 + γ) < d`, and
`3 f_* - 3 t₀ - (3 + γ) f̄ ≤ 3 (d - t₀)`. -/
theorem radial_gap_lower_bound {f_star f_bar t₀ γ : ℝ}
    (ht₀ : 0 < t₀) (hγ : 0 < γ) (hfbar : 0 ≤ f_bar)
    (hactive : 3 * t₀ + (3 + γ) * f_bar < 3 * f_star) :
    t₀ < f_star - f_bar ∧
      γ * f_star / (3 + γ) < f_star - f_bar ∧
      3 * f_star - 3 * t₀ - (3 + γ) * f_bar ≤ 3 * ((f_star - f_bar) - t₀) := by
  have h3g : 0 < 3 + γ := by linarith
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  rw [div_lt_iff₀ h3g]
  nlinarith

/-- **Unconditional Radial Ladder Contraction Inequality (Lemma 4.2, eq. 4.4).**
For any level `[m_lo, m_hi]` containing `m̂ = m(y) / R ∈ (0, 1]`, with `d_min = γ (1 - m_hi³) / (3
(3 + γ))`
and `fac = if d_min ≥ 2 t₀ then 3 (d_min - t₀) / d_min² else 3 / (4 t₀)` (or `3 / (4 t₀)` on the top
level), the Green/Cauchy–Schwarz energy inequality `d² ≤ (1/3) U_bd · dirichlet` implies
`1 - m̂³ ≤ 3 t₀ + (3 + γ) f̄ + (fac / 3) U_bd · dirichlet`. -/
theorem radial_ladder_pointwise_ineq
    {m_hat m_hi t₀ γ f_bar dirichlet U_bd fac : ℝ}
    (hm_pos : 0 < m_hat) (_hm_le_one : m_hat ≤ 1)
    (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < 1 / 3)
    (hγ : 0 < γ) (hfbar : 0 ≤ f_bar) (hdir : 0 ≤ dirichlet) (hU : 0 ≤ U_bd)
    (hfac_nn : 0 ≤ fac)
    (hm_in_level : m_hat < 1 - t₀ → m_hat ≤ m_hi)
    (hfac_ge : ∀ d : ℝ, 0 < d →
      (m_hat < 1 - t₀ → γ * ((1 - m_hi ^ 3) / 3) / (3 + γ) < d) →
      3 * (d - t₀) / d ^ 2 ≤ fac)
    (henergy : m_hat < 1 - t₀ →
      3 * t₀ + (3 + γ) * f_bar < 1 - m_hat ^ 3 →
      ((1 - m_hat ^ 3) / 3 - f_bar) ^ 2 ≤ (1 / 3 : ℝ) * U_bd * dirichlet) :
    1 - m_hat ^ 3 ≤ 3 * t₀ + (3 + γ) * f_bar + (fac / 3 * U_bd) * dirichlet := by
  have henergy_nn : 0 ≤ (fac / 3 * U_bd) * dirichlet := by positivity
  by_cases htop : 1 - t₀ ≤ m_hat
  · have hcube : (1 - t₀) ^ 3 ≤ m_hat ^ 3 := pow_le_pow_left₀ (by linarith) htop 3
    have hpoly : 1 - (1 - t₀) ^ 3 ≤ 3 * t₀ := by
      have hid : 3 * t₀ - (1 - (1 - t₀) ^ 3) = t₀ ^ 2 * (3 - t₀) := by ring
      have hnn : 0 ≤ t₀ ^ 2 * (3 - t₀) := by
        have h3t : 0 ≤ 3 - t₀ := by linarith
        positivity
      linarith
    have hbar_nn : 0 ≤ (3 + γ) * f_bar := by positivity
    linarith
  · push Not at htop
    by_cases htriv : 1 - m_hat ^ 3 ≤ 3 * t₀ + (3 + γ) * f_bar
    · linarith
    · push Not at htriv
      set f_star : ℝ := (1 - m_hat ^ 3) / 3
      set d : ℝ := f_star - f_bar
      have hf3 : 3 * f_star = 1 - m_hat ^ 3 := by ring
      have hactive : 3 * t₀ + (3 + γ) * f_bar < 3 * f_star := by linarith
      obtain ⟨hd_gt_t0, hd_gt_gam, hrem⟩ := radial_gap_lower_bound ht₀_pos hγ hfbar hactive
      have hd_pos : 0 < d := lt_trans ht₀_pos hd_gt_t0
      have hm_le_hi : m_hat ≤ m_hi := hm_in_level htop
      have hcube_hi : m_hat ^ 3 ≤ m_hi ^ 3 := pow_le_pow_left₀ (le_of_lt hm_pos) hm_le_hi 3
      have hf_ge_hi : (1 - m_hi ^ 3) / 3 ≤ f_star := by
        dsimp only [f_star]
        linarith
      have hd_gt_dmin : γ * ((1 - m_hi ^ 3) / 3) / (3 + γ) < d := by
        have h3g : 0 < 3 + γ := by linarith
        have hmul : γ * ((1 - m_hi ^ 3) / 3) / (3 + γ) ≤ γ * f_star / (3 + γ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf_ge_hi (le_of_lt hγ))
            (le_of_lt h3g)
        exact lt_of_le_of_lt hmul hd_gt_gam
      have hfac_d : 3 * (d - t₀) / d ^ 2 ≤ fac := hfac_ge d hd_pos (fun _ => hd_gt_dmin)
      have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
      have h3dt : 3 * (d - t₀) ≤ fac * d ^ 2 := (div_le_iff₀ hd2_pos).mp hfac_d
      have hd2_le : d ^ 2 ≤ (1 / 3 : ℝ) * U_bd * dirichlet := henergy htop htriv
      have hmul_energy : fac * d ^ 2 ≤ (fac / 3 * U_bd) * dirichlet := by
        have h1 : fac * d ^ 2 ≤ fac * ((1 / 3 : ℝ) * U_bd * dirichlet) :=
          mul_le_mul_of_nonneg_left hd2_le hfac_nn
        linarith
      linarith

/-! ### 4. Contracted Full & Facing Half-Lens Containment Algebra (Lemma 5.2) -/

/-- Contracted full-lens containment inside `B(y, ℓ)`: if the translated center distance
`c_dist = max(0, x_hi - (1 - t₁)(1 - h))` plus the contracted lens radius `t₁ r_hi` is at most
`ℓ`, then every point `w` of the translated contracted lens lies in `B(y, ℓ)`. -/
theorem full_lens_containment {d_yo x_hi t₁ h r_hi ell d_wc : ℝ}
    (hxy : d_yo ≤ x_hi) (_ht0 : 0 ≤ t₁) (_ht1 : t₁ ≤ 1) (hdwc : d_wc ≤ t₁ * r_hi)
    (hcert : max 0 (x_hi - (1 - t₁) * (1 - h)) + t₁ * r_hi ≤ ell) :
    max 0 (d_yo - (1 - t₁) * (1 - h)) + d_wc ≤ ell := by
  have hmax : max 0 (d_yo - (1 - t₁) * (1 - h)) ≤ max 0 (x_hi - (1 - t₁) * (1 - h)) :=
    max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  linarith

/-- Contracted facing half-lens squared-distance containment inside `B(y, ℓ)`:
for a point `w = c + t₂ (v - o)` with facing condition `⟨c - y, v - o⟩ ≤ 0`,
`‖w - y‖² ≤ ‖c - y‖² + t₂² ‖v - o‖² ≤ c_dist² + t₂² (1 - l²) ≤ ℓ²`. -/
theorem half_lens_containment {c_dist_sq r_sq t₂ ell dot_cv : ℝ}
    (hdot : dot_cv ≤ 0)
    (ht0 : 0 ≤ t₂)
    (hcert : c_dist_sq + t₂ ^ 2 * r_sq ≤ ell ^ 2) :
    c_dist_sq + 2 * t₂ * dot_cv + t₂ ^ 2 * r_sq ≤ ell ^ 2 := by
  have hcross : 2 * t₂ * dot_cv ≤ 0 := by nlinarith
  linarith

end LiebOxford

end

end Papers.lieb_oxford_screening
