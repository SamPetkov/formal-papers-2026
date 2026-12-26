module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Non-Frobenius Schatten-p Triangle Constants for the Arithmetic Symmetric
Modulus: Universal Upper Bounds, Fixed-Dimension All-p Lower Bounds, Parity Monotonicity, and a
Rank-One Pitchfork Bifurcation at Dimension Three",
Hexagon 2612.01739v1 (2026), https://hexagonmath.org/2612.01739v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/mi09-schatten-p-triangle-lean/tree/2ca647b91a4c42ac19665d06b14e366490ddf1fd
-/

public import Papers.mi09_schatten_p_triangle.OperatorWords

/-!
# MI-09 Upper Bounds: Integer Scalar Optimization and Real Calculus Helpers (Part 1)
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open Matrix BigOperators Complex Finset
open scoped ComplexOrder

namespace MI09.Upper


/-! ## Part 3: Unconditional Scalar Optimization Bounds for Theorem 2 (`p = 3, 4, 5`) -/

/-- Exact closed-form algebraic characterization at `p = 3`:
for any `M > 1` with `3 M (M - 1)^2 ≥ 4` and any `u ≥ 0`,
`((1 + √u)^3 + (1 - √u)^3) / (2 + 6 u^3) = (1 + 3 u) / (1 + 3 u^3) ≤ M`. -/
theorem thm2_scalar_p3_closed_form {u M : ℝ} (hu : 0 ≤ u) (hM : 1 < M)
    (hchar : 4 ≤ 3 * M * (M - 1) ^ 2) :
    ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) / (2 + 6 * u ^ 3) ≤ M := by
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hnum : (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3 = 2 * (1 + 3 * u) := by
    calc (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3
        = 2 + 6 * (Real.sqrt u) ^ 2 := by ring
      _ = 2 * (1 + 3 * u) := by rw [hsq]; ring
  rw [hnum]
  have hden : 0 < 2 + 6 * u ^ 3 := by positivity
  rw [div_le_iff₀ hden]
  -- Reduce to 3-term AM-GM: (3 M u^3) + ((M-1)/2) + ((M-1)/2) ≥ 3 u!
  set a := (3 * M) ^ ((1 : ℝ) / 3) * u
  set b := ((M - 1) / 2) ^ ((1 : ℝ) / 3)
  have h3M : 0 ≤ 3 * M := by linarith
  have hM1 : 0 ≤ (M - 1) / 2 := by linarith
  have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg h3M _) hu
  have hb0 : 0 ≤ b := Real.rpow_nonneg hM1 _
  have ha3 : a ^ 3 = 3 * M * u ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((3 * M) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul h3M]; norm_num
  have hb3 : b ^ 3 = (M - 1) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM1]; norm_num
  have hamgm : 3 * a * b ^ 2 ≤ a ^ 3 + 2 * b ^ 3 := by
    nlinarith [sq_nonneg (a - b), mul_nonneg (sq_nonneg (a - b)) (show 0 ≤ a + 2 * b by linarith)]
  have hcoeff : 1 ≤ (3 * M) ^ ((1 : ℝ) / 3) * (((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 2 := by
    have hcube : (1 : ℝ) ^ 3 ≤ ((3 * M) ^ ((1 : ℝ) / 3) * (((M - 1) / 2) ^ ((1 : ℝ) /
      3)) ^ 2) ^ 3 := by
      have h1 : (((3 * M) ^ ((1 : ℝ) / 3)) ^ 3) = 3 * M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h3M]; norm_num
      have h2 : ((((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 3) = (M - 1) / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM1]; norm_num
      calc (1 : ℝ) ^ 3 = 1 := by norm_num
        _ ≤ 3 * M * ((M - 1) / 2) ^ 2 := by linarith
        _ = ((3 * M) ^ ((1 : ℝ) / 3)) ^ 3 * ((((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 := by
            rw [h1, h2]
        _ = ((3 * M) ^ ((1 : ℝ) / 3) * (((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
  have hab : 3 * u ≤ 3 * a * b ^ 2 := by
    have : 3 * a * b ^ 2 = 3 * u * ((3 * M) ^ ((1 : ℝ) / 3) * b ^ 2) := by
      simp only [a]; ring
    rw [this]; nlinarith
  rw [ha3, hb3] at hamgm
  linarith

/-- Explicit unconditional `p = 3` constant `1.227413 < √2`. -/
theorem thm2_scalar_p3 {u : ℝ} (hu : 0 ≤ u) :
    ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) / (2 + 6 * u ^ 3) ≤
      (1227413 / 1000000 : ℝ) ^ 3 ∧ (1227413 / 1000000 : ℝ) < Real.sqrt 2 := by
  constructor
  · exact thm2_scalar_p3_closed_form hu (by norm_num) (by norm_num)
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Explicit unconditional `p = 4` constant `1.320219 < √2` via exact two-square SOS. -/
theorem thm2_scalar_p4 {u : ℝ} (hu : 0 ≤ u) :
    ((1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4) / (2 + 14 * u ^ 4) ≤
      (1320219 / 1000000 : ℝ) ^ 4 ∧ (1320219 / 1000000 : ℝ) < Real.sqrt 2 := by
  constructor
  · have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hnum : (1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4 = 2 * (1 + 6 * u + u ^ 2) := by
      calc (1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4
          = 2 + 12 * (Real.sqrt u) ^ 2 + 2 * ((Real.sqrt u) ^ 2) ^ 2 := by ring
        _ = 2 * (1 + 6 * u + u ^ 2) := by rw [hsq]; ring
    rw [hnum]
    have hden : 0 < 2 + 14 * u ^ 4 := by positivity
    rw [div_le_iff₀ hden]
    set M : ℝ := (1320219 / 1000000 : ℝ) ^ 4
    set a : ℝ := 1867 / 10000
    have hcoeff : 0 < 14 * M * a - 1 := by simp only [M, a]; norm_num
    have hrem : 0 < M - 1 - 7 * M * a ^ 2 - 9 / (14 * M * a - 1) := by simp only [M, a]; norm_num
    have hid : M * (1 + 7 * u ^ 4) - (1 + 6 * u + u ^ 2) =
        7 * M * (u ^ 2 - a) ^ 2
        + (14 * M * a - 1) * (u - 3 / (14 * M * a - 1)) ^ 2
        + (M - 1 - 7 * M * a ^ 2 - 9 / (14 * M * a - 1)) := by
      have hne : 14 * M * a - 1 ≠ 0 := hcoeff.ne'
      field_simp [hne]; ring
    have hnonneg : 0 ≤ M * (1 + 7 * u ^ 4) - (1 + 6 * u + u ^ 2) := by
      rw [hid]; positivity
    linarith
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Explicit unconditional `p = 5` constant `1.385484 < √2` via exact positive tangent
    factorization. -/
theorem thm2_scalar_p5 {u : ℝ} (hu : 0 ≤ u) :
    ((1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5) / (2 + 30 * u ^ 5) ≤
      (1385484 / 1000000 : ℝ) ^ 5 ∧ (1385484 / 1000000 : ℝ) < Real.sqrt 2 := by
  constructor
  · have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hnum : (1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5 = 2 * (1 + 10 * u + 5 * u ^ 2) := by
      calc (1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5
          = 2 + 20 * (Real.sqrt u) ^ 2 + 10 * ((Real.sqrt u) ^ 2) ^ 2 := by ring
        _ = 2 * (1 + 10 * u + 5 * u ^ 2) := by rw [hsq]; ring
    rw [hnum]
    have hden : 0 < 2 + 30 * u ^ 5 := by positivity
    rw [div_le_iff₀ hden]
    set M : ℝ := (1385484 / 1000000 : ℝ) ^ 5
    set r : ℝ := 440407 / 1000000
    have h1 : 0 ≤ u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5 := by
      have : u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5 =
          (u - r) ^ 2 * (u ^ 3 + 2 * r * u ^ 2 + 3 * r ^ 2 * u + 4 * r ^ 3) := by ring
      rw [this]; positivity
    have h2 : 0 ≤ 2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5 := by
      have : 2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5 =
          (u - r) ^ 2 * (2 * u ^ 3 + 4 * r * u ^ 2 + 6 * r ^ 2 * u + 3 * r ^ 3) := by ring
      rw [this]; positivity
    have hs1 : 2 / r ^ 3 + 2 / r ^ 4 ≤ 15 * M := by simp only [M, r]; norm_num
    have hs2 : 3 * r ^ 2 + 8 * r ≤ M - 1 := by simp only [M, r]; norm_num
    have hcomb : 0 ≤ (1 / r ^ 3) * (2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5)
        + (2 / r ^ 4) * (u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5) := by positivity
    have hrew : (1 / r ^ 3) * (2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5)
        + (2 / r ^ 4) * (u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5) =
        (2 / r ^ 3 + 2 / r ^ 4) * u ^ 5 + (3 * r ^ 2 + 8 * r) - (5 * u ^ 2 + 10 * u) := by
      have hr0 : r ≠ 0 := by simp [r]
      field_simp [hr0]; ring
    rw [hrew] at hcomb
    have hu5 : 0 ≤ u ^ 5 := pow_nonneg hu 5
    have hmul := mul_le_mul_of_nonneg_right hs1 hu5
    have hgoal_eq : M * (2 + 30 * u ^ 5) = 2 * M + 2 * (15 * M * u ^ 5) := by ring
    have hsum : (2 / r ^ 3 + 2 / r ^ 4) * u ^ 5 + (3 * r ^ 2 + 8 * r) ≤
        15 * M * u ^ 5 + (M - 1) := add_le_add hmul hs2
    have hfinal : 5 * u ^ 2 + 10 * u ≤ 15 * M * u ^ 5 + (M - 1) :=
      le_trans (sub_nonneg.mp hcomb) hsum
    have hmul2 : 2 * (1 + 10 * u + 5 * u ^ 2) ≤ 2 * M + 2 * (15 * M * u ^ 5) := by
      have h2 := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h2]
    rwa [hgoal_eq]
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-! ## Part 4: Reusable Elementary `rpow` Convexity, Power-Mean Monotonicity, & Taylor Bounds -/

section RealCalculusHelpers

/-- Tangent lower bound for convex `t ↦ t^q` (`q ≥ 1`, `m > 0`, `t ≥ 0`). -/
lemma rpow_ge_tangent {q m t : ℝ} (hq : 1 ≤ q) (hm : 0 < m) (ht : 0 ≤ t) :
    m ^ q + q * m ^ (q - 1) * (t - m) ≤ t ^ q := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [Real.zero_rpow (by linarith : q ≠ 0)]
    have h1 : m ^ (q - 1) * m = m ^ q := by
      rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
    have hm_nonneg : 0 ≤ m ^ q := Real.rpow_nonneg hm.le q
    nlinarith
  · rcases lt_trichotomy t m with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc t m) :=
        fun x hx => (Real.continuousAt_rpow_const x q (Or.inl
          (lt_of_lt_of_le htpos hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo t m, HasDerivAt (fun y : ℝ => y ^ q) (q * x ^ (q - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans htpos hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ q)
        (fun x => q * x ^ (q - 1)) hlt hcont hderiv
      have hcle : c ^ (q - 1) ≤ m ^ (q - 1) :=
        Real.rpow_le_rpow (lt_trans htpos hc.1).le hc.2.le (by linarith)
      have hq0 : 0 ≤ q := by linarith
      have hmt : 0 < m - t := by linarith
      have heq : m ^ q - t ^ q = q * c ^ (q - 1) * (m - t) := by
        rw [eq_div_iff hmt.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hq0) hmt.le
      linarith
    · simp
    · have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc m t) :=
        fun x hx => (Real.continuousAt_rpow_const x q (Or.inl
          (lt_of_lt_of_le hm hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo m t, HasDerivAt (fun y : ℝ => y ^ q) (q * x ^ (q - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ q)
        (fun x => q * x ^ (q - 1)) hgt hcont hderiv
      have hcle : m ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow hm.le hc.1.le (by linarith)
      have hq0 : 0 ≤ q := by linarith
      have htm : 0 < t - m := by linarith
      have heq : t ^ q - m ^ q = q * c ^ (q - 1) * (t - m) := by
        rw [eq_div_iff htm.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hq0) htm.le
      linarith

/-- Tangent upper bound for concave `t ↦ t^r` (`0 < r ≤ 1`, `m > 0`, `t ≥ 0`). -/
lemma rpow_le_tangent {r m t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hm : 0 < m) (ht : 0 ≤ t) :
    t ^ r ≤ m ^ r + r * m ^ (r - 1) * (t - m) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [Real.zero_rpow hr0.ne']
    have h1 : m ^ (r - 1) * m = m ^ r := by
      rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
    have hm_nonneg : 0 ≤ m ^ r := Real.rpow_nonneg hm.le r
    nlinarith
  · rcases lt_trichotomy t m with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc t m) :=
        fun x hx => (Real.continuousAt_rpow_const x r (Or.inl
          (lt_of_lt_of_le htpos hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo t m, HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans htpos hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ r)
        (fun x => r * x ^ (r - 1)) hlt hcont hderiv
      have hcle : m ^ (r - 1) ≤ c ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans htpos hc.1) hc.2.le (by linarith)
      have hmt : 0 < m - t := by linarith
      have heq : m ^ r - t ^ r = r * c ^ (r - 1) * (m - t) := by
        rw [eq_div_iff hmt.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hr0.le) hmt.le
      linarith
    · simp
    · have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc m t) :=
        fun x hx => (Real.continuousAt_rpow_const x r (Or.inl
          (lt_of_lt_of_le hm hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo m t, HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ r)
        (fun x => r * x ^ (r - 1)) hgt hcont hderiv
      have hcle : c ^ (r - 1) ≤ m ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos hm hc.1.le (by linarith)
      have htm : 0 < t - m := by linarith
      have heq : t ^ r - m ^ r = r * c ^ (r - 1) * (t - m) := by
        rw [eq_div_iff htm.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hr0.le) htm.le
      linarith

/-- Two-term Jensen inequality: `((x + y)/2)^q ≤ (x^q + y^q)/2` for `q ≥ 1, x, y ≥ 0`. -/
lemma rpow_midpoint_le {q x y : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x + y) / 2) ^ q ≤ (x ^ q + y ^ q) / 2 := by
  rcases eq_or_lt_of_le (show 0 ≤ (x + y) / 2 by linarith) with h0 | hm
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hx0, hy0]; simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · have h1 := rpow_ge_tangent hq hm hx
    have h2 := rpow_ge_tangent hq hm hy
    linarith

/-- Two-term power-mean monotonicity: for `0 < p1 ≤ p2` and `a, b ≥ 0`,
`((a^p1 + b^p1)/2)^{1/p1} ≤ ((a^p2 + b^p2)/2)^{1/p2}`. -/
lemma powerMean_mono {p1 p2 a b : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a ^ p1 + b ^ p1) / 2) ^ (1 / p1) ≤ ((a ^ p2 + b ^ p2) / 2) ^ (1 / p2) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  have hq : 1 ≤ p2 / p1 := (one_le_div hp1).mpr hp12
  have hj := rpow_midpoint_le hq (Real.rpow_nonneg ha p1) (Real.rpow_nonneg hb p1)
  have hap : (a ^ p1) ^ (p2 / p1) = a ^ p2 := by
    rw [← Real.rpow_mul ha, mul_div_cancel₀ p2 hp1.ne']
  have hbp : (b ^ p1) ^ (p2 / p1) = b ^ p2 := by
    rw [← Real.rpow_mul hb, mul_div_cancel₀ p2 hp1.ne']
  rw [hap, hbp] at hj
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hj (one_div_nonneg.mpr hp2.le)
  rw [← Real.rpow_mul (by positivity)] at hpow
  have hexp : p2 / p1 * (1 / p2) = 1 / p1 := by field_simp [hp1.ne', hp2.ne']
  rwa [hexp] at hpow

/-- Two-term `ℓ_p` norm antitonicity: for `0 < p1 ≤ p2` and `a, b ≥ 0`,
`(a^p2 + b^p2)^{1/p2} ≤ (a^p1 + b^p1)^{1/p1}`. -/
lemma lpNorm_anti {p1 p2 a b : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ p2 + b ^ p2) ^ (1 / p2) ≤ (a ^ p1 + b ^ p1) ^ (1 / p1) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  set S := a ^ p1 + b ^ p1
  have hS0 : 0 ≤ S := by positivity
  rcases eq_or_lt_of_le hS0 with hSeq | hSpos
  · have hSeq' : a ^ p1 + b ^ p1 = 0 := hSeq.symm
    have ha0 : a ^ p1 = 0 := by linarith [Real.rpow_nonneg ha p1, Real.rpow_nonneg hb p1]
    have hb0 : b ^ p1 = 0 := by linarith [Real.rpow_nonneg ha p1, Real.rpow_nonneg hb p1]
    have ha' : a = 0 := (Real.rpow_eq_zero ha hp1.ne').mp ha0
    have hb' : b = 0 := (Real.rpow_eq_zero hb hp1.ne').mp hb0
    rw [← hSeq, ha', hb', Real.zero_rpow hp2.ne', add_zero,
      Real.zero_rpow (one_div_pos.mpr hp2).ne', Real.zero_rpow (one_div_pos.mpr hp1).ne']
  · have hq : 1 ≤ p2 / p1 := (one_le_div hp1).mpr hp12
    have hu0 : 0 ≤ a ^ p1 / S := div_nonneg (Real.rpow_nonneg ha p1) hSpos.le
    have hv0 : 0 ≤ b ^ p1 / S := div_nonneg (Real.rpow_nonneg hb p1) hSpos.le
    have hu1 : a ^ p1 / S ≤ 1 := (div_le_one hSpos).mpr (by linarith [Real.rpow_nonneg hb p1])
    have hv1 : b ^ p1 / S ≤ 1 := (div_le_one hSpos).mpr (by linarith [Real.rpow_nonneg ha p1])
    have huq : (a ^ p1 / S) ^ (p2 / p1) ≤ a ^ p1 / S := Real.rpow_le_self_of_le_one hu0 hu1 hq
    have hvq : (b ^ p1 / S) ^ (p2 / p1) ≤ b ^ p1 / S := Real.rpow_le_self_of_le_one hv0 hv1 hq
    have hsum : (a ^ p1 / S) ^ (p2 / p1) + (b ^ p1 / S) ^ (p2 / p1) ≤ 1 := by
      have : a ^ p1 / S + b ^ p1 / S = 1 := by rw [← add_div, div_self hSpos.ne']
      linarith
    rw [Real.div_rpow (Real.rpow_nonneg ha p1) hSpos.le,
        Real.div_rpow (Real.rpow_nonneg hb p1) hSpos.le,
        ← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_div_cancel₀ p2 hp1.ne',
        ← add_div, div_le_one (Real.rpow_pos_of_pos hSpos _)] at hsum
    have hpow := Real.rpow_le_rpow (by positivity) hsum (one_div_nonneg.mpr hp2.le)
    rw [← Real.rpow_mul hSpos.le] at hpow
    have hexp : p2 / p1 * (1 / p2) = 1 / p1 := by field_simp [hp1.ne', hp2.ne']
    rwa [hexp] at hpow

/-- Convexity of `u ↦ (1 + √u)^p + (1 - √u)^p` on `[0, 1]` for `p ≥ 3`. -/
lemma sym_sqrt_rpow_convex {p : ℝ} (hp : 3 ≤ p) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) := by
  let h : ℝ → ℝ := fun u => (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p
  let dh : ℝ → ℝ := fun u =>
    p / (2 * Real.sqrt u) * ((1 + Real.sqrt u) ^ (p - 1) - (1 - Real.sqrt u) ^ (p - 1))
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact ContinuousOn.rpow_const (continuousOn_const.add Real.continuous_sqrt.continuousOn)
        (fun _ _ => Or.inr (by linarith))
    · exact ContinuousOn.rpow_const (continuousOn_const.sub Real.continuous_sqrt.continuousOn)
        (fun _ _ => Or.inr (by linarith))
  have hderiv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt h (dh u) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := hu.1
    have hs0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hs1 : Real.sqrt u < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [hu.2]
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
      have hr := Real.hasDerivAt_rpow_const (x := u) (p := (1 / 2 : ℝ)) (Or.inl hu0.ne')
      have hev : Real.sqrt =ᶠ[nhds u] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu0) (fun x _ => Real.sqrt_eq_rpow x)
      have hr' := hr.congr_of_eventuallyEq hev
      have hval : (1 / 2 : ℝ) * u ^ ((1 / 2 : ℝ) - 1) = 1 / (2 * Real.sqrt u) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu0.le,
          ← Real.sqrt_eq_rpow]
        field_simp [hs0.ne']
      rwa [hval] at hr'
    have h1 : HasDerivAt (fun x => (1 + Real.sqrt x) ^ p)
        (p * (1 + Real.sqrt u) ^ (p - 1) * (1 / (2 * Real.sqrt u))) u := by
      have ha : HasDerivAt (fun x => 1 + Real.sqrt x) (1 / (2 * Real.sqrt u)) u :=
        hsq.const_add 1
      convert ha.rpow_const (p := p) (Or.inl (by linarith : 1 + Real.sqrt u ≠ 0)) using 1
      ring
    have h2 : HasDerivAt (fun x => (1 - Real.sqrt x) ^ p)
        (p * (1 - Real.sqrt u) ^ (p - 1) * (-(1 / (2 * Real.sqrt u)))) u := by
      have ha : HasDerivAt (fun x => 1 - Real.sqrt x) (-(1 / (2 * Real.sqrt u))) u :=
        hsq.const_sub 1
      convert ha.rpow_const (p := p) (Or.inl (by linarith : 1 - Real.sqrt u ≠ 0)) using 1
      ring
    convert h1.add h2 using 1
    simp only [dh]; ring
  -- Show dh is MonotoneOn (0, 1) by showing s ↦ ((1+s)^{p-1} - (1-s)^{p-1}) / s is monotone on (0,
  -- 1)!
  have hmono_s : MonotoneOn (fun s : ℝ => ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) /
    s) (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · refine ContinuousOn.div ?_ continuousOn_id (fun x hx => hx.1.ne')
      exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        (fun _ _ => Or.inr (by linarith))).sub
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun _ _ => Or.inr (by linarith)))
    · intro s hs
      rw [interior_Ioo] at hs
      have h1 : HasDerivAt (fun x => (1 + x) ^ (p - 1)) ((p - 1) * (1 + s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.1] : 1 + s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      have h2 : HasDerivAt (fun x => (1 - x) ^ (p - 1)) (-(p - 1) * (1 - s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.2] : 1 - s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      exact ((h1.sub h2).div (hasDerivAt_id s) hs.1.ne').differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      have h1 : HasDerivAt (fun x => (1 + x) ^ (p - 1)) ((p - 1) * (1 + s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.1] : 1 + s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      have h2 : HasDerivAt (fun x => (1 - x) ^ (p - 1)) (-(p - 1) * (1 - s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.2] : 1 - s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      have hd : HasDerivAt (fun x => ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1)) / x)
          ((((p - 1) * (1 + s) ^ (p - 2) - -(p - 1) * (1 - s) ^ (p - 2)) * s -
            ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) * 1) / s ^ 2) s :=
        (h1.sub h2).div (hasDerivAt_id s) hs.1.ne'
      rw [hd.deriv]
      -- Numerator g(s) = (p-1)*s*((1+s)^(p-2)+(1-s)^(p-2)) - ((1+s)^(p-1)-(1-s)^(p-1)) ≥ 0 on [0,
      -- 1]!
      let g : ℝ → ℝ := fun x =>
        (p - 1) * x * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2))
        - ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1))
      have hg0 : g 0 = 0 := by simp [g]
      have hg_mono : MonotoneOn g (Set.Icc 0 s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        · refine ContinuousOn.sub ?_ ?_
          · exact (continuousOn_const.mul continuousOn_id).mul
              ((ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
                (fun _ _ => Or.inr (by linarith))).add
               (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                (fun _ _ => Or.inr (by linarith))))
          · exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
                (fun _ _ => Or.inr (by linarith))).sub
               (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                (fun _ _ => Or.inr (by linarith)))
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : x < 1 := lt_trans hx.2 hs.2
          have ha : HasDerivAt (fun t => (1 + t) ^ (p - 2)) ((p - 2) * (1 + x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hb : HasDerivAt (fun t => (1 - t) ^ (p - 2)) (-(p - 2) * (1 - x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hc : HasDerivAt (fun t => (1 + t) ^ (p - 1)) ((p - 1) * (1 + x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have hd' : HasDerivAt (fun t => (1 - t) ^ (p - 1)) (-(p - 1) * (1 - x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have hl := ((hasDerivAt_id x).const_mul (p - 1)).mul (ha.add hb)
          exact (hl.sub (hc.sub hd')).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : x < 1 := lt_trans hx.2 hs.2
          have ha : HasDerivAt (fun t => (1 + t) ^ (p - 2)) ((p - 2) * (1 + x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hb : HasDerivAt (fun t => (1 - t) ^ (p - 2)) (-(p - 2) * (1 - x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hc : HasDerivAt (fun t => (1 + t) ^ (p - 1)) ((p - 1) * (1 + x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have hd' : HasDerivAt (fun t => (1 - t) ^ (p - 1)) (-(p - 1) * (1 - x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have htot : HasDerivAt g
              ((p - 1) * 1 * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2)) +
                (p - 1) * x * ((p - 2) * (1 + x) ^ (p - 3) + -(p - 2) * (1 - x) ^ (p - 3)) -
                ((p - 1) * (1 + x) ^ (p - 2) - -(p - 1) * (1 - x) ^ (p - 2))) x :=
            (((hasDerivAt_id x).const_mul (p - 1)).mul (ha.add hb)).sub (hc.sub hd')
          rw [htot.deriv]
          have hsimp : (p - 1) * 1 * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2)) +
              (p - 1) * x * ((p - 2) * (1 + x) ^ (p - 3) + -(p - 2) * (1 - x) ^ (p - 3)) -
              ((p - 1) * (1 + x) ^ (p - 2) - -(p - 1) * (1 - x) ^ (p - 2)) =
              (p - 1) * (p - 2) * x * ((1 + x) ^ (p - 3) - (1 - x) ^ (p - 3)) := by ring
          rw [hsimp]
          have hpow : (1 - x) ^ (p - 3) ≤ (1 + x) ^ (p - 3) :=
            Real.rpow_le_rpow (by linarith) (by linarith [hx.1]) (by linarith)
          have hp1 : 0 ≤ p - 1 := by linarith
          have hp2 : 0 ≤ p - 2 := by linarith
          have hx0 : 0 ≤ x := hx.1.le
          have hd0 : 0 ≤ (1 + x) ^ (p - 3) - (1 - x) ^ (p - 3) := sub_nonneg.mpr hpow
          positivity
      have hgs : 0 ≤ g s := hg0 ▸ hg_mono ⟨le_refl 0, hs.1.le⟩ ⟨hs.1.le, le_refl s⟩ hs.1.le
      have hnum_eq : ((p - 1) * (1 + s) ^ (p - 2) - -(p - 1) * (1 - s) ^ (p - 2)) * s -
          ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) * 1 = g s := by simp only [g]; ring
      rw [hnum_eq]
      exact div_nonneg hgs (sq_nonneg s)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont ?_ ?_
  · intro u hu; exact (hderiv u hu).differentiableAt.differentiableWithinAt
  · intro u hu v hv huv
    rw [(hderiv u hu).deriv, (hderiv v hv).deriv]
    rw [interior_Icc] at hu hv
    have hsu : Real.sqrt u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hu.1, (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hu.2])⟩
    have hsv : Real.sqrt v ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hv.1, (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hv.2])⟩
    have hle := hmono_s hsu hsv (Real.sqrt_le_sqrt huv)
    have hp2 : 0 ≤ p / 2 := by linarith
    have h1 : dh u = (p / 2) * (((1 + Real.sqrt u) ^ (p - 1) - (1 - Real.sqrt u) ^ (p - 1)) /
      Real.sqrt u) := by
      simp only [dh]; ring
    have h2 : dh v = (p / 2) * (((1 + Real.sqrt v) ^ (p - 1) - (1 - Real.sqrt v) ^ (p - 1)) /
      Real.sqrt v) := by
      simp only [dh]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hle hp2

/-- Degree-1/2 fast exponential Taylor bounds for binary-table 
pow certificates. -/
noncomputable def tay2 (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2
/-- Auxiliary def `tay2Hi`. -/
noncomputable def tay2Hi (x : ℝ) : ℝ := tay2 x + x ^ 3 / 4
/-- Auxiliary def `quadExpHi`. -/
noncomputable def quadExpHi (x : ℝ) : ℝ := 1 + x + x ^ 2 * 3 / 4

lemma tay2_le_exp {x : ℝ} (hx : 0 ≤ x) : tay2 x ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  have heq : tay2 x = ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) := by
    simp only [tay2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  rwa [heq]

lemma exp_le_tay2Hi {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ tay2Hi x := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 3)
  have hle : x ^ 3 * ((3 : ℕ) + 1) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) ≤ x ^ 3 / 4 := by
    have : (0 : ℝ) ≤ x ^ 3 := pow_nonneg h0 3
    simp only [Nat.factorial]; push_cast; linarith
  have hsum : tay2 x = ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) := by
    simp only [tay2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  simp only [tay2Hi]; linarith

lemma exp_le_quadExpHi {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ quadExpHi x := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 2)
  have heq : quadExpHi x = ∑ k ∈ Finset.range 2, x ^ k / (k.factorial : ℝ) +
      x ^ 2 * ((2 : ℕ) + 1) / ((Nat.factorial 2 : ℝ) * (2 : ℕ)) := by
    simp only [quadExpHi, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  rwa [heq]

lemma exp_sq_bounds {x a b c d : ℝ} (ha0 : 0 ≤ a) (h : a ≤ Real.exp x ∧ Real.exp x ≤ b)
    (hc : c ≤ a ^ 2) (hd : b ^ 2 ≤ d) : c ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ d := by
  have hexp : Real.exp (2 * x) = (Real.exp x) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [hexp]
  exact ⟨le_trans hc (pow_le_pow_left₀ ha0 h.1 2),
         le_trans (pow_le_pow_left₀ (Real.exp_pos x).le h.2 2) hd⟩

lemma exp_add_lo {x y a1 a2 c : ℝ} (ha2 : 0 ≤ a2)
    (hx : a1 ≤ Real.exp x) (hy : a2 ≤ Real.exp y) (hc : c ≤ a1 * a2) :
    c ≤ Real.exp (x + y) := by
  rw [Real.exp_add]
  exact le_trans hc (mul_le_mul hx hy ha2 (Real.exp_pos x).le)

lemma exp_add_hi {x y b1 b2 d : ℝ} (hb1 : 0 ≤ b1)
    (hx : Real.exp x ≤ b1) (hy : Real.exp y ≤ b2) (hd : b1 * b2 ≤ d) :
    Real.exp (x + y) ≤ d := by
  rw [Real.exp_add]
  exact le_trans (mul_le_mul hx hy (Real.exp_pos y).le hb1) hd

lemma rpow_gt_of_log_gt {base q la xa vlo : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hla : Real.exp la < base)
    (hxa : xa ≤ q * la) (hlo : vlo < Real.exp xa) : vlo < base ^ q := by
  have hlog : la < Real.log base := (Real.lt_log_iff_exp_lt hbase).mpr hla
  rw [Real.rpow_def_of_pos hbase, mul_comm]
  exact lt_of_lt_of_le hlo (Real.exp_le_exp.mpr (le_trans hxa
    (mul_le_mul_of_nonneg_left hlog.le hq)))

lemma rpow_lt_of_log_lt {base q lb xb vhi : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hlb : base < Real.exp lb)
    (hxb : q * lb ≤ xb) (hhi : Real.exp xb < vhi) : base ^ q < vhi := by
  have hlog : Real.log base < lb := (Real.log_lt_iff_lt_exp hbase).mpr hlb
  rw [Real.rpow_def_of_pos hbase, mul_comm]
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (le_trans
    (mul_le_mul_of_nonneg_left hlog.le hq) hxb)) hhi

lemma rpow_gt_of_inv_log_lt {base q lb xb vlo : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hvlo : 0 < vlo)
    (hlb : base⁻¹ < Real.exp lb) (hxb : q * lb ≤ xb) (hhi : Real.exp xb < vlo⁻¹) :
    vlo < base ^ q := by
  have h1 : (base⁻¹) ^ q < vlo⁻¹ := rpow_lt_of_log_lt (inv_pos.mpr hbase) hq hlb hxb hhi
  rw [Real.inv_rpow hbase.le] at h1
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hbase q) hvlo).mp h1

lemma rpow_lt_of_inv_log_gt {base q la xa vhi : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hvhi : 0 < vhi)
    (hla : Real.exp la < base⁻¹) (hxa : xa ≤ q * la) (hlo : vhi⁻¹ < Real.exp xa) :
    base ^ q < vhi := by
  have h1 : vhi⁻¹ < (base⁻¹) ^ q := rpow_gt_of_log_gt (inv_pos.mpr hbase) hq hla hxa hlo
  rw [Real.inv_rpow hbase.le] at h1
  exact (inv_lt_inv₀ hvhi (Real.rpow_pos_of_pos hbase q)).mp h1

lemma exp_inv16384 : (100006103701889 / 100000000000000 : ℝ) ≤ Real.exp (1 / 16384 : ℝ) ∧
  Real.exp (1 / 16384 : ℝ) ≤ (12500762962737 / 12500000000000 : ℝ) :=
  ⟨le_trans (by norm_num [tay2]) (tay2_le_exp (by norm_num)),
   le_trans (exp_le_tay2Hi (by norm_num) (by norm_num)) (by norm_num [tay2Hi, tay2])⟩

lemma exp_inv8192 : (100012207776329 / 100000000000000 : ℝ) ≤ Real.exp (1 / 8192 : ℝ) ∧
  Real.exp (1 / 8192 : ℝ) ≤ (12501525972043 / 12500000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv16384 (c := (100012207776329 /
    100000000000000 : ℝ)) (d := (12501525972043 / 12500000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 16384 : ℝ) = (1 / 8192 : ℝ) by norm_num] at h; exact h

lemma exp_inv4096 : (25006104260739 / 25000000000000 : ℝ) ≤ Real.exp (1 / 4096 : ℝ) ∧
  Real.exp (1 / 4096 : ℝ) ≤ (100024417042987 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv8192 (c := (25006104260739 /
    25000000000000 : ℝ)) (d := (100024417042987 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 8192 : ℝ) = (1 / 4096 : ℝ) by norm_num] at h; exact h

lemma exp_inv2048 : (100048840047831 / 100000000000000 : ℝ) ≤ Real.exp (1 / 2048 : ℝ) ∧
  Real.exp (1 / 2048 : ℝ) ≤ (50024420023947 / 50000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv4096 (c := (100048840047831 /
    100000000000000 : ℝ)) (d := (50024420023947 / 50000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 4096 : ℝ) = (1 / 2048 : ℝ) by norm_num] at h; exact h

lemma exp_inv1024 : (25024425987291 / 25000000000000 : ℝ) ≤ Real.exp (1 / 1024 : ℝ) ∧
  Real.exp (1 / 1024 : ℝ) ≤ (100097703949291 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv2048 (c := (25024425987291 /
    25000000000000 : ℝ)) (d := (100097703949291 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 2048 : ℝ) = (1 / 1024 : ℝ) by norm_num] at h; exact h

lemma exp_inv512 : (3131109479967 / 3125000000000 : ℝ) ≤ Real.exp (1 / 512 : ℝ) ∧
  Real.exp (1 / 512 : ℝ) ≤ (125244379199 / 125000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv1024 (c := (3131109479967 /
    3125000000000 : ℝ)) (d := (125244379199 / 125000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 1024 : ℝ) = (1 / 512 : ℝ) by norm_num] at h; exact h

lemma exp_inv256 : (100391388933521 / 100000000000000 : ℝ) ≤ Real.exp (1 / 256 : ℝ) ∧
  Real.exp (1 / 256 : ℝ) ≤ (20078277786807 / 20000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv512 (c := (100391388933521 /
    100000000000000 : ℝ)) (d := (20078277786807 / 20000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 512 : ℝ) = (1 / 256 : ℝ) by norm_num] at h; exact h

lemma exp_inv128 : (50392154860007 / 50000000000000 : ℝ) ≤ Real.exp (1 / 128 : ℝ) ∧
  Real.exp (1 / 128 : ℝ) ≤ (100784309721047 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv256 (c := (50392154860007 /
    50000000000000 : ℝ)) (d := (100784309721047 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 256 : ℝ) = (1 / 128 : ℝ) by norm_num] at h; exact h

lemma exp_inv64 : (101574770857397 / 100000000000000 : ℝ) ≤ Real.exp (1 / 64 : ℝ) ∧
  Real.exp (1 / 64 : ℝ) ≤ (2539369271487 / 2500000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv128 (c := (101574770857397 /
    100000000000000 : ℝ)) (d := (2539369271487 / 2500000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 128 : ℝ) = (1 / 64 : ℝ) by norm_num] at h; exact h

lemma exp_inv32 : (103174340747327 / 100000000000000 : ℝ) ≤ Real.exp (1 / 32 : ℝ) ∧
  Real.exp (1 / 32 : ℝ) ≤ (103174340751559 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv64 (c := (103174340747327 /
    100000000000000 : ℝ)) (d := (103174340751559 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 64 : ℝ) = (1 / 32 : ℝ) by norm_num] at h; exact h

lemma exp_inv16 : (21289889177291 / 20000000000000 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧
  Real.exp (1 / 16 : ℝ) ≤ (106449445895189 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv32 (c := (21289889177291 /
    20000000000000 : ℝ)) (d := (106449445895189 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 32 : ℝ) = (1 / 16 : ℝ) by norm_num] at h; exact h

lemma exp_inv8 : (113314845295333 / 100000000000000 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧
  Real.exp (1 / 8 : ℝ) ≤ (14164355664241 / 12500000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv16 (c := (113314845295333 /
    100000000000000 : ℝ)) (d := (14164355664241 / 12500000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 16 : ℝ) = (1 / 8 : ℝ) by norm_num] at h; exact h

lemma exp_inv4 : (32100635410763 / 25000000000000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
  Real.exp (1 / 4 : ℝ) ≤ (25680508337039 / 20000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv8 (c := (32100635410763 /
    25000000000000 : ℝ)) (d := (25680508337039 / 20000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 8 : ℝ) = (1 / 4 : ℝ) by norm_num] at h; exact h

lemma exp_inv2 : (164872127003957 / 100000000000000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧
  Real.exp (1 / 2 : ℝ) ≤ (164872127112183 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv4 (c := (164872127003957 /
    100000000000000 : ℝ)) (d := (164872127112183 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num] at h; exact h

lemma exp_inv1 : (271828182628089 / 100000000000000 : ℝ) ≤ Real.exp (1 / 1 : ℝ) ∧
  Real.exp (1 / 1 : ℝ) ≤ (271828182984959 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv2 (c := (271828182628089 /
    100000000000000 : ℝ)) (d := (271828182984959 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = (1 / 1 : ℝ) by norm_num] at h; exact h

lemma exp_pow2 : (738905608708897 / 100000000000000 : ℝ) ≤ Real.exp (2 : ℝ) ∧
  Real.exp (2 : ℝ) ≤ (184726402662261 / 25000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv1 (c := (738905608708897 /
    100000000000000 : ℝ)) (d := (184726402662261 / 25000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 1 : ℝ) = (2 : ℝ) by norm_num] at h; exact h

lemma exp_pow4 : (42654804576677 / 781250000000 : ℝ) ≤ Real.exp (4 / 1 : ℝ) ∧
  Real.exp (4 / 1 : ℝ) ≤ (5459815014486367 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_pow2 (c := (42654804576677 /
    781250000000 : ℝ)) (d := (5459815014486367 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (2 : ℝ) = (4 / 1 : ℝ) by norm_num] at h; exact h

lemma log_2_lo : Real.exp (69314717 / 100000000 : ℝ) < (2 : ℝ) := by
  have h0 : Real.exp (51097 / 1600000000 : ℝ) ≤ (100003193639 /
    100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (220861 / 800000000 : ℝ) ≤ (50013805731 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (50013805731 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (51097 / 1600000000 : ℝ) + (1 / 4096 : ℝ) =
      (220861 / 800000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (305743 / 400000000 : ℝ) ≤ (25019116249 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (25019116249 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (220861 / 800000000 : ℝ) + (1 / 2048 : ℝ) =
      (305743 / 400000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (43523 / 25000000 : ℝ) ≤ (20034848731 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (20034848731 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (305743 / 400000000 : ℝ) + (1 / 1024 : ℝ) =
      (43523 / 25000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (564717 / 100000000 : ℝ) ≤ (314269733 / 312500000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (314269733 /
      312500000 : ℝ)) (by norm_num)
    rw [show (43523 / 25000000 : ℝ) + (1 / 256 : ℝ) =
      (564717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (6814717 / 100000000 : ℝ) ≤ (107052284607 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv16.2 (d := (107052284607 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (564717 / 100000000 : ℝ) + (1 / 16 : ℝ) =
      (6814717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (19314717 / 100000000 : ℝ) ≤ (30326532677 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv8.2 (d := (30326532677 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (6814717 / 100000000 : ℝ) + (1 / 8 : ℝ) =
      (19314717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (69314717 / 100000000 : ℝ) ≤ (3124999969 / 1562500000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv2.2 (d := (3124999969 /
      1562500000 : ℝ)) (by norm_num)
    rw [show (19314717 / 100000000 : ℝ) + (1 / 2 : ℝ) =
      (69314717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

lemma log_2_hi : (2 : ℝ) < Real.exp (693147191 / 1000000000 : ℝ) := by
  have h0 : (8000255653 / 8000000000 : ℝ) ≤ Real.exp (255653 / 8000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (255653 / 8000000000 : ℝ)]
  have h1 : (20005522697 / 20000000000 : ℝ) ≤ Real.exp (1104389 / 4000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (20005522697 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (255653 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (1104389 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (100076467019 / 100000000000 : ℝ) ≤ Real.exp (1528757 / 2000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (100076467019 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1104389 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
      (1528757 / 2000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (100174245679 / 100000000000 : ℝ) ≤ Real.exp (1740941 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100174245679 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1528757 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
      (1740941 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (10056631659 / 10000000000 : ℝ) ≤ Real.exp (5647191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv256.1 (c := (10056631659 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (1740941 / 1000000000 : ℝ) + (1 / 256 : ℝ) =
      (5647191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (53526143379 / 50000000000 : ℝ) ≤ Real.exp (68147191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv16.1 (c := (53526143379 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (5647191 / 1000000000 : ℝ) + (1 / 16 : ℝ) =
      (68147191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (30326533281 / 25000000000 : ℝ) ≤ Real.exp (193147191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv8.1 (c := (30326533281 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (68147191 / 1000000000 : ℝ) + (1 / 8 : ℝ) =
      (193147191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (200000001867 / 100000000000 : ℝ) ≤ Real.exp (693147191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv2.1 (c := (200000001867 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (193147191 / 1000000000 : ℝ) + (1 / 2 : ℝ) =
      (693147191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h7

lemma log_A_lo : Real.exp (20257279 / 40000000 : ℝ) < (10371 / 6250 : ℝ) := by
  have h0 : Real.exp (29803 / 1280000000 : ℝ) ≤ (100002328401 /
    100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (13491 / 160000000 : ℝ) ≤ (50004216123 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (50004216123 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (29803 / 1280000000 : ℝ) + (1 / 16384 : ℝ) =
      (13491 / 160000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (2863 / 5000000 : ℝ) ≤ (100057276413 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (100057276413 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (13491 / 160000000 : ℝ) + (1 / 2048 : ℝ) =
      (2863 / 5000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (101029 / 40000000 : ℝ) ≤ (401011567 / 400000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (401011567 /
      400000000 : ℝ)) (by norm_num)
    rw [show (2863 / 5000000 : ℝ) + (1 / 512 : ℝ) =
      (101029 / 40000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (257279 / 40000000 : ℝ) ≤ (4025810819 / 4000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (4025810819 /
      4000000000 : ℝ)) (by norm_num)
    rw [show (101029 / 40000000 : ℝ) + (1 / 256 : ℝ) =
      (257279 / 40000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (20257279 / 40000000 : ℝ) ≤ (16593599827 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv2.2 (d := (16593599827 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (257279 / 40000000 : ℝ) + (1 / 2 : ℝ) =
      (20257279 / 40000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

lemma log_A_hi : (10371 / 6250 : ℝ) < Real.exp (126607999 / 250000000 : ℝ) := by
  have h0 : (32000745747 / 32000000000 : ℝ) ≤ Real.exp (745747 / 32000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (745747 / 32000000000 : ℝ)]
  have h1 : (100008434303 / 100000000000 : ℝ) ≤ Real.exp (337359 / 4000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100008434303 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (745747 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
      (337359 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (10005727847 / 10000000000 : ℝ) ≤ Real.exp (572621 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (10005727847 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (337359 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
      (572621 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (10025289381 / 10000000000 : ℝ) ≤ Real.exp (1262873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (10025289381 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (572621 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
      (1262873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (100645272541 / 100000000000 : ℝ) ≤ Real.exp (1607999 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv256.1 (c := (100645272541 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1262873 / 500000000 : ℝ) + (1 / 256 : ℝ) =
      (1607999 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (165936001567 / 100000000000 : ℝ) ≤ Real.exp (126607999 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv2.1 (c := (165936001567 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1607999 / 250000000 : ℝ) + (1 / 2 : ℝ) =
      (126607999 / 250000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

end RealCalculusHelpers

end MI09.Upper

end

end Papers.mi09_schatten_p_triangle
