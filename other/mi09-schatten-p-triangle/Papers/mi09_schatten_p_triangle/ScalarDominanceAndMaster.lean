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

public import Papers.mi09_schatten_p_triangle.RealCalculusPart3

/-!
# MI-09 Upper Bounds: Non-Integer Scalar Dominance and Master Theorem 2 Assembly
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open Matrix BigOperators Complex Finset
open scoped ComplexOrder

namespace MI09.Upper


/-! ## Part 5: Unconditional Non-Integer Theorem 2 Scalar Dominance over Zhang -/

/-- Exact monotonicity in `p ∈ [1, 2]` of Theorem 2(1) divided by Zhang's `2^{p-1}`:
for every fixed `u ∈ [0, 1]`, `p ↦ 2(1 + u^{p/2}) / (2^{p-1}((1+u)^p + (1-u)^p))` is nonincreasing.
-/
theorem thm2_lt2_ratio_anti {p1 p2 u : ℝ} (hp1 : 1 ≤ p1) (hp12 : p1 ≤ p2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 * (1 + u ^ (p2 / 2)) / (2 ^ (p2 - 1) * ((1 + u) ^ p2 + (1 - u) ^ p2)) ≤
      2 * (1 + u ^ (p1 / 2)) / (2 ^ (p1 - 1) * ((1 + u) ^ p1 + (1 - u) ^ p1)) := by
  have hp1_pos : 0 < p1 := by linarith
  have hp2_pos : 0 < p2 := by linarith
  have hnum : 2 * (1 + u ^ (p2 / 2)) ≤ 2 * (1 + u ^ (p1 / 2)) := by
    have : u ^ (p2 / 2) ≤ u ^ (p1 / 2) := by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      · exact Real.rpow_le_rpow_of_exponent_ge hupos hu1 (by linarith)
    linarith
  have hden : 2 ^ (p1 - 1) * ((1 + u) ^ p1 + (1 - u) ^ p1) ≤
      2 ^ (p2 - 1) * ((1 + u) ^ p2 + (1 - u) ^ p2) := by
    -- Rewrite 2^{p-1}*((1+u)^p+(1-u)^p) = ((2+2u)^p + (2-2u)^p)/2!
    have hrew : ∀ p : ℝ, 0 < p →
        2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p) =
        ((2 + 2 * u) ^ p + (2 - 2 * u) ^ p) / 2 := by
      intro p hp
      have h2p : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have h1 : (2 : ℝ) ^ p * (1 + u) ^ p = (2 + 2 * u) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
      have h2 : (2 : ℝ) ^ p * (1 - u) ^ p = (2 - 2 * u) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
      rw [h2p]; linarith
    rw [hrew p1 hp1_pos, hrew p2 hp2_pos]
    have hpm := powerMean_mono hp1_pos hp12 (by linarith : 0 ≤ 2 + 2 * u) (by linarith : 0 ≤
      2 - 2 * u)
    have hge1 : 1 ≤ ((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2 := by
      have hj := rpow_midpoint_le hp1 (by linarith : 0 ≤ 2 + 2 * u) (by linarith : 0 ≤ 2 - 2 * u)
      have hmid : (2 + 2 * u + (2 - 2 * u)) / 2 = 2 := by ring
      rw [hmid] at hj
      have h2ge1 : (1 : ℝ) ≤ 2 ^ p1 := Real.one_le_rpow (by norm_num) hp1_pos.le
      linarith
    have hb1 : 0 ≤ ((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2 := by linarith
    have hb2 : 0 ≤ ((2 + 2 * u) ^ p2 + (2 - 2 * u) ^ p2) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
        (by norm_num)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hb1 _) hpm hp2_pos.le
    rw [← Real.rpow_mul hb1, ← Real.rpow_mul hb2,
        one_div_mul_cancel hp2_pos.ne', Real.rpow_one] at hpow
    have hstep : ((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2 ≤
        (((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2) ^ (1 / p1 * p2) := by
      have hexp : 1 ≤ 1 / p1 * p2 := by
        rw [one_div_mul_eq_div]; exact (one_le_div hp1_pos).mpr hp12
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hexp
    exact le_trans hstep hpow
  have hden1_pos : 0 < 2 ^ (p1 - 1) * ((1 + u) ^ p1 + (1 - u) ^ p1) := by
    have : 0 < (1 + u) ^ p1 := Real.rpow_pos_of_pos (by linarith) p1
    have : 0 ≤ (1 - u) ^ p1 := Real.rpow_nonneg (by linarith) p1
    have : 0 < (2 : ℝ) ^ (p1 - 1) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  exact div_le_div₀ (by positivity) hnum hden1_pos hden

/-- Pure abstract linear interpolation identity for the single-tangent proof. -/
private lemma lin_interp_tangent (P A B U p u0 u : ℝ)
    (hne1 : 1 + u0 ≠ 0) (hne2 : 1 - u0 ≠ 0) (hne3 : u0 ≠ 0) :
    (1 - u) * (P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) - 2 + (p - 2) * U)
      + u * (P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) - 2 + (-2 - p * (1 - u0) / u0) *
      U) =
    P * ((A + p * (A / (1 + u0)) * (u - u0)) + (B + p * (B / (1 - u0)) * (u0 - u)))
      - 2 * (1 + (U + (p / 2) * (U / u0) * (u - u0))) := by
  field_simp [hne1, hne2, hne3]; ring

/-- Single-tangent convexity proof at `p = 154073/100000`:
`2(1 + u^{p/2}) < 2^{p-1}((1+u)^p + (1-u)^p)` for EVERY `u ∈ [0, 1]`. -/
lemma thm2_lt2_base_154073 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := 154073 / 100000
    2 * (1 + u ^ (p / 2)) < 2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p) := by
  intro p
  set u0 : ℝ := 4121 / 6250
  have hU_le : u ^ (p / 2) ≤ u0 ^ (p / 2) + (p / 2) * u0 ^ (p / 2 - 1) * (u - u0) :=
    rpow_le_tangent (by dsimp only [p]; norm_num) (by dsimp only [p]; norm_num)
      (by dsimp only [u0]; norm_num) hu0
  have hA_ge : (1 + u0) ^ p + p * (1 + u0) ^ (p - 1) * (u - u0) ≤ (1 + u) ^ p := by
    have h := rpow_ge_tangent (by dsimp only [p]; norm_num : 1 ≤ p)
      (by dsimp only [u0]; norm_num : 0 < 1 + u0) (by linarith only [hu0] : 0 ≤ 1 + u)
    rwa [show (1 + u) - (1 + u0) = u - u0 by ring] at h
  have hB_ge : (1 - u0) ^ p + p * (1 - u0) ^ (p - 1) * (u0 - u) ≤ (1 - u) ^ p := by
    have h := rpow_ge_tangent (by dsimp only [p]; norm_num : 1 ≤ p)
      (by dsimp only [u0]; norm_num : 0 < 1 - u0) (by linarith only [hu1] : 0 ≤ 1 - u)
    rwa [show (1 - u) - (1 - u0) = u0 - u by ring] at h
  have hU1 : u0 ^ (p / 2 - 1) = u0 ^ (p / 2) / u0 := by
    rw [Real.rpow_sub (by dsimp only [u0]; norm_num), Real.rpow_one]
  have hA1 : (1 + u0) ^ (p - 1) = (1 + u0) ^ p / (1 + u0) := by
    rw [Real.rpow_sub (by dsimp only [u0]; norm_num), Real.rpow_one]
  have hB1 : (1 - u0) ^ (p - 1) = (1 - u0) ^ p / (1 - u0) := by
    rw [Real.rpow_sub (by dsimp only [u0]; norm_num), Real.rpow_one]
  set P := (2 : ℝ) ^ (p - 1)
  set A := (1 + u0) ^ p
  set B := (1 - u0) ^ p
  set U := u0 ^ (p / 2)
  have hP : (145470829 / 100000000 : ℝ) < P := by
    dsimp only [P, p]; rw [show (154073 / 100000 : ℝ) - 1 =
      54073 / 100000 by norm_num]; exact rpow_P73
  have hA : (10910359 / 5000000 : ℝ) < A := by
    dsimp only [A, p, u0]; rw [show (1 : ℝ) + 4121 / 6250 =
      10371 / 6250 by norm_num]; exact rpow_A73
  have hB : (1902803 / 10000000 : ℝ) < B ∧ B < (3805607 / 20000000 : ℝ) := by
    dsimp only [B, p, u0]; rw [show (1 : ℝ) - 4121 / 6250 = 2129 / 6250 by norm_num]; exact rpow_B73
  have hU : U < (14510701 / 20000000 : ℝ) := by
    dsimp only [U, p, u0]; rw [show (154073 / 100000 : ℝ) / 2 =
      154073 / 200000 by norm_num]; exact rpow_U73
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (by norm_num) _
  have hL0 : 0 < P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) - 2 + (p - 2) *
    U := by
    have hcA : (775557 / 2000000 : ℝ) < 1 - p * u0 / (1 + u0) := by dsimp only [p, u0]; norm_num
    have hcB : (9955787 / 2500000 : ℝ) < 1 + p * u0 / (1 - u0) := by dsimp only [p, u0]; norm_num
    have hcU : p - 2 = (-45927 / 100000 : ℝ) := by dsimp only [p]; norm_num
    have hAt : (1692321 / 2000000 : ℝ) < A * (1 - p * u0 / (1 + u0)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hA hcA (by norm_num) (by norm_num))
    have hBt : (189439 / 250000 : ℝ) < B * (1 + p * u0 / (1 - u0)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hB.1 hcB (by norm_num) (by norm_num))
    have hS0 : (3207833 / 2000000 : ℝ) < A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 -
      u0)) :=
      lt_of_eq_of_lt (by norm_num) (add_lt_add hAt hBt)
    have hPS : (11666153 / 5000000 : ℝ) < P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 -
      u0))) :=
      lt_trans (by norm_num) (mul_lt_mul'' hP hS0 (by norm_num) (by norm_num))
    have hUm : (-666433 / 2000000 : ℝ) < (p - 2) * U := by
      rw [hcU]; exact lt_trans (by norm_num) (mul_lt_mul_of_neg_left hU (by norm_num))
    have hgt2 : (2 : ℝ) < P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) + (p -
      2) * U :=
      lt_trans (by norm_num) (add_lt_add hPS hUm)
    rw [sub_add_eq_add_sub]; exact sub_pos.mpr hgt2
  have hL1 : 0 < P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) - 2
      + (-2 - p * (1 - u0) / u0) * U := by
    have hcA : (13162871 / 10000000 : ℝ) < 1 + p * (1 - u0) / (1 + u0) := by
      dsimp only [p, u0]; norm_num
    have hcB : 1 - p = (-54073 / 100000 : ℝ) := by dsimp only [p]; norm_num
    have hcU : (-27959753 / 10000000 : ℝ) < -2 - p * (1 - u0) / u0 := by
      dsimp only [p, u0]; norm_num
    have hAt : (28722329 / 10000000 : ℝ) < A * (1 + p * (1 - u0) / (1 + u0)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hA hcA (by norm_num) (by norm_num))
    have hBt : (-1028903 / 10000000 : ℝ) < B * (1 - p) := by
      rw [hcB]; exact lt_trans (by norm_num) (mul_lt_mul_of_neg_right hB.2 (by norm_num))
    have hS1 : (13846713 / 5000000 : ℝ) < A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p) :=
      lt_of_eq_of_lt (by norm_num) (add_lt_add hAt hBt)
    have hPS : (1258933 / 312500 : ℝ) < P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hP hS1 (by norm_num) (by norm_num))
    have hUpos : 0 < U := Real.rpow_pos_of_pos (by dsimp only [u0]; norm_num) _
    have hUm1 : (-27959753 / 10000000 : ℝ) * (14510701 / 20000000 : ℝ) <
      (-27959753 / 10000000 : ℝ) * U :=
      mul_lt_mul_of_neg_left hU (by norm_num)
    have hUm2 : (-27959753 / 10000000 : ℝ) * U < (-2 - p * (1 - u0) / u0) * U :=
      mul_lt_mul_of_pos_right hcU hUpos
    have hUm : (-20285781 / 10000000 : ℝ) < (-2 - p * (1 - u0) / u0) * U :=
      lt_trans (lt_trans (by norm_num) hUm1) hUm2
    have hgt2 : (2 : ℝ) < P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) +
        (-2 - p * (1 - u0) / u0) * U :=
      lt_trans (by norm_num) (add_lt_add hPS hUm)
    rw [sub_add_eq_add_sub]; exact sub_pos.mpr hgt2
  have hlin := lin_interp_tangent P A B U p u0 u
    (by dsimp only [u0]; norm_num) (by dsimp only [u0]; norm_num) (by dsimp only [u0]; norm_num)
  have hpos_lin : 0 < (1 - u) * (P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) -
    2 + (p - 2) * U)
      + u * (P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) - 2 + (-2 - p * (1 - u0) / u0) *
        U) := by
    by_cases hu_eq : u = 0
    · rw [hu_eq, sub_zero, one_mul, zero_mul, add_zero]; exact hL0
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu1) hL0.le) (mul_pos hupos hL1)
  rw [hlin] at hpos_lin
  rw [hU1] at hU_le; rw [hA1] at hA_ge; rw [hB1] at hB_ge
  have hAB : (A + p * (A / (1 + u0)) * (u - u0)) + (B + p * (B / (1 - u0)) * (u0 - u)) ≤
      (1 + u) ^ p + (1 - u) ^ p := add_le_add hA_ge hB_ge
  have hPAB := mul_le_mul_of_nonneg_left hAB hP_pos.le
  have hU2 : 2 * (1 + u ^ (p / 2)) ≤ 2 * (1 + (U + p / 2 * (U / u0) * (u - u0))) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hU_le) (by norm_num)
  exact lt_of_le_of_lt hU2 (lt_of_lt_of_le (sub_pos.mp hpos_lin) hPAB)

/-- **Unconditional Theorem 2(1) Scalar Dominance (`p ∈ [1.54073, 2)`):**
For EVERY real `p ∈ [154073/100000, 2)` and EVERY `u ∈ [0, 1]`, Theorem 2(1) strictly beats
Zhang's bound `2^{1 - 1/p}`! -/
theorem thm2_scalar_lt2_beats_zhang {p u : ℝ} (hp1 : (154073 / 100000 : ℝ) ≤ p)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p)) ^ (1 / p) < 2 ^ (1 - 1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hden_pos : 0 < (1 + u) ^ p + (1 - u) ^ p := by
    have : 0 < (1 + u) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have : 0 ≤ (1 - u) ^ p := Real.rpow_nonneg (by linarith) p
    linarith
  have hbase := thm2_lt2_base_154073 hu0 hu1
  have hanti := thm2_lt2_ratio_anti (by norm_num : (1 : ℝ) ≤ 154073 / 100000) hp1 hu0 hu1
  have hden0_pos : 0 < (2 : ℝ) ^ ((154073 / 100000 : ℝ) - 1) *
      ((1 + u) ^ (154073 / 100000 : ℝ) + (1 - u) ^ (154073 / 100000 : ℝ)) := by
    have : 0 < (1 + u) ^ (154073 / 100000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 ≤ (1 - u) ^ (154073 / 100000 : ℝ) := Real.rpow_nonneg (by linarith) _
    have : 0 < (2 : ℝ) ^ ((154073 / 100000 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hlt1 : 2 * (1 + u ^ (p / 2)) / (2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p)) < 1 :=
    lt_of_le_of_lt hanti ((div_lt_one hden0_pos).mpr hbase)
  have h2p_pos : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt_pow : 2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p) < 2 ^ (p - 1) := by
    rw [div_lt_iff₀ hden_pos]
    exact (div_lt_one (mul_pos h2p_pos hden_pos)).mp hlt1
  have hrpow := Real.rpow_lt_rpow (by positivity) hlt_pow (one_div_pos.mpr hp_pos)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
  have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by field_simp [hp_pos.ne']
  rwa [hexp] at hrpow

/-- Lower crossover bracket: at `p = 154072/100000` and `u = 4121/6250`, Theorem 2(1) exceeds
Zhang's `2^{1 - 1/p}`, proving `p_lo ∈ (1.54072, 1.54073)`. -/
theorem thm2_scalar_lt2_crossover_lower :
    let p : ℝ := 154072 / 100000
    let u : ℝ := 4121 / 6250
    2 ^ (1 - 1 / p) < (2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p)) ^ (1 / p) := by
  intro p u
  have hP : (2 : ℝ) ^ (p - 1) < (72734921 / 50000000 : ℝ) := by
    dsimp only [p]; rw [show (154072 / 100000 : ℝ) - 1 = 6759 / 12500 by norm_num]; exact rpow_P72
  have hA : (1 + u) ^ p < (43641227 / 20000000 : ℝ) := by
    dsimp only [p, u]; rw [show (1 : ℝ) + 4121 / 6250 = 10371 / 6250 by norm_num,
      show (154072 / 100000 : ℝ) = 19259 / 12500 by norm_num]; exact rpow_A72
  have hB : (1 - u) ^ p < (19028241 / 100000000 : ℝ) := by
    dsimp only [p, u]; rw [show (1 : ℝ) - 4121 / 6250 = 2129 / 6250 by norm_num,
      show (154072 / 100000 : ℝ) = 19259 / 12500 by norm_num]; exact rpow_B72
  have hU : (36276821 / 50000000 : ℝ) < u ^ (p / 2) := by
    dsimp only [p, u]; rw [show (154072 / 100000 : ℝ) / 2 =
      19259 / 25000 by norm_num]; exact rpow_U72
  have hden_pos : 0 < (1 + u) ^ p + (1 - u) ^ p :=
    add_pos (Real.rpow_pos_of_pos (by dsimp only [u]; norm_num) p)
      (Real.rpow_pos_of_pos (by dsimp only [u]; norm_num) p)
  have hgt : (2 : ℝ) ^ (p - 1) < 2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p) := by
    rw [lt_div_iff₀ hden_pos]
    have hP0 : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hAB : (1 + u) ^ p + (1 - u) ^ p < 43641227 / 20000000 + 19028241 /
      100000000 := add_lt_add hA hB
    have hmul := mul_lt_mul'' hP hAB hP0.le hden_pos.le
    have hnum : (72734921 / 50000000 : ℝ) * (43641227 / 20000000 + 19028241 / 100000000) <
        2 * (1 + (36276821 / 50000000 : ℝ)) := by norm_num
    have hrhs : 2 * (1 + (36276821 / 50000000 : ℝ)) < 2 * (1 + u ^ (p / 2)) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hU) (by norm_num)
    exact lt_trans (lt_trans hmul hnum) hrhs
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hgt
    (by dsimp only [p]; norm_num : (0 : ℝ) < 1 / p)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
  have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by dsimp only [p]; norm_num
  rwa [hexp] at hrpow

/-- Monotonicity of Theorem 2(2) Branch 1 in `p`: nondecreasing in `p > 0` for fixed `u ∈ [0, 1]`.
-/
lemma thm2_gt2_branch1_mono {p1 p2 u : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (((1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1) / (2 + 2 * u ^ p1)) ^ (1 / p1) ≤
      (((1 + Real.sqrt u) ^ p2 + (1 - Real.sqrt u) ^ p2) / (2 + 2 * u ^ p2)) ^ (1 / p2) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hs1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu1
  have hrew : ∀ p : ℝ, 0 < p →
      (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p)) ^ (1 / p) =
      (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / 2) ^ (1 / p) /
        ((1 : ℝ) ^ p + u ^ p) ^ (1 / p) := by
    intro p _
    have hnum0 : 0 ≤ ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
        (by norm_num)
    have hden0 : 0 ≤ (1 : ℝ) + u ^ p := add_nonneg zero_le_one (Real.rpow_nonneg hu0 _)
    rw [Real.one_rpow, ← Real.div_rpow hnum0 hden0]
    congr 1; rw [div_div, show (2 : ℝ) * (1 + u ^ p) = 2 + 2 * u ^ p by ring]
  rw [hrew p1 hp1, hrew p2 hp2]
  have hnum := powerMean_mono hp1 hp12 (by linarith : 0 ≤ 1 + Real.sqrt u) (by linarith : 0 ≤
    1 - Real.sqrt u)
  have hden := lpNorm_anti hp1 hp12 (by norm_num : (0 : ℝ) ≤ 1) hu0
  have hden2 : 0 < ((1 : ℝ) ^ p2 + u ^ p2) ^ (1 / p2) :=
    Real.rpow_pos_of_pos (by rw [Real.one_rpow]; positivity) _
  have hnum2_0 : 0 ≤ (((1 + Real.sqrt u) ^ p2 + (1 - Real.sqrt u) ^ p2) / 2) ^ (1 / p2) :=
    Real.rpow_nonneg (div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _)) (by norm_num)) _
  exact div_le_div₀ hnum2_0 hnum hden2 hden

/-- Monotonicity of Theorem 2(2) Branch 2: nonincreasing in `p > 0` AND nonincreasing in `u ∈ (0,
    1]`. -/
lemma thm2_gt2_branch2_anti {p1 p2 u1 u2 : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2)
    (hu1 : 0 < u1) (hu12 : u1 ≤ u2) (hu2 : u2 ≤ 1) :
    ((1 + Real.sqrt u2) ^ p2 + (1 - Real.sqrt u2) ^ p2) ^ (1 / p2) / (2 * u2) ≤
      ((1 + Real.sqrt u1) ^ p1 + (1 - Real.sqrt u1) ^ p1) ^ (1 / p1) / (2 * u1) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  have hu2_pos : 0 < u2 := lt_of_lt_of_le hu1 hu12
  have hs1_pos : 0 < Real.sqrt u1 := Real.sqrt_pos.mpr hu1
  have hs2_pos : 0 < Real.sqrt u2 := Real.sqrt_pos.mpr hu2_pos
  have hs12 : Real.sqrt u1 ≤ Real.sqrt u2 := Real.sqrt_le_sqrt hu12
  have hs2_le : Real.sqrt u2 ≤ 1 := Real.sqrt_le_one.mpr hu2
  have hstep_p : ((1 + Real.sqrt u2) ^ p2 + (1 - Real.sqrt u2) ^ p2) ^ (1 / p2) / (2 * u2) ≤
      ((1 + Real.sqrt u2) ^ p1 + (1 - Real.sqrt u2) ^ p1) ^ (1 / p1) / (2 * u2) :=
    div_le_div_of_nonneg_right
      (lpNorm_anti hp1 hp12 (by linarith) (by linarith)) (by linarith)
  refine le_trans hstep_p ?_
  -- Show ((1+s)/s^2) and ((1-s)/s^2) are both nonincreasing in s ∈ (0, 1]!
  have hpull : ∀ u : ℝ, 0 < u → u ≤ 1 →
      ((1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1) ^ (1 / p1) / (2 * u) =
      (((1 + Real.sqrt u) / u) ^ p1 + ((1 - Real.sqrt u) / u) ^ p1) ^ (1 / p1) / 2 := by
    intro u hu0 hu1'
    have h1 : ((1 + Real.sqrt u) / u) ^ p1 + ((1 - Real.sqrt u) / u) ^ p1 =
        ((1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1) / u ^ p1 := by
      rw [Real.div_rpow (by positivity) hu0.le,
          Real.div_rpow (by linarith [Real.sqrt_le_one.mpr hu1']) hu0.le, add_div]
    have hnum_nn : 0 ≤ (1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1 :=
      add_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by linarith [Real.sqrt_le_one.mpr hu1']) _)
    rw [h1, Real.div_rpow hnum_nn (Real.rpow_nonneg hu0.le p1),
        ← Real.rpow_mul hu0.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
    ring
  rw [hpull u2 hu2_pos hu2, hpull u1 hu1 (le_trans hu12 hu2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h2_nn : 0 ≤ ((1 + Real.sqrt u2) / u2) ^ p1 + ((1 - Real.sqrt u2) / u2) ^ p1 :=
    add_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (div_nonneg (by linarith) hu2_pos.le) _)
  apply Real.rpow_le_rpow h2_nn _ (one_div_nonneg.mpr hp1.le)
  have ha : (1 + Real.sqrt u2) / u2 ≤ (1 + Real.sqrt u1) / u1 := by
    rw [div_le_div_iff₀ hu2_pos hu1]
    have hq1 : Real.sqrt u1 * Real.sqrt u1 = u1 := Real.mul_self_sqrt hu1.le
    have hq2 : Real.sqrt u2 * Real.sqrt u2 = u2 := Real.mul_self_sqrt hu2_pos.le
    have hdiff : (1 + Real.sqrt u1) * u2 - (1 + Real.sqrt u2) * u1 =
        (Real.sqrt u2 - Real.sqrt u1) * (Real.sqrt u1 + Real.sqrt u2 + Real.sqrt u1 *
          Real.sqrt u2) := by
      set s1 := Real.sqrt u1
      set s2 := Real.sqrt u2
      rw [← hq1, ← hq2]; ring
    have hge0 : 0 ≤ (Real.sqrt u2 - Real.sqrt u1) * (Real.sqrt u1 + Real.sqrt u2 + Real.sqrt u1 *
      Real.sqrt u2) :=
      mul_nonneg (sub_nonneg.mpr hs12) (by positivity)
    linarith
  have hb : (1 - Real.sqrt u2) / u2 ≤ (1 - Real.sqrt u1) / u1 := by
    rw [div_le_div_iff₀ hu2_pos hu1]
    have hq1 : Real.sqrt u1 * Real.sqrt u1 = u1 := Real.mul_self_sqrt hu1.le
    have hq2 : Real.sqrt u2 * Real.sqrt u2 = u2 := Real.mul_self_sqrt hu2_pos.le
    -- Need (1 - s2)*s1^2 ≤ (1 - s1)*s2^2 ⇔ (s2 - s1)*(s1 + s2 - s1*s2) ≥ 0!
    have hs1_le : Real.sqrt u1 ≤ 1 := le_trans hs12 hs2_le
    nlinarith [mul_nonneg (sub_nonneg.mpr hs12) (show 0 ≤
      Real.sqrt u1 + Real.sqrt u2 - Real.sqrt u1 * Real.sqrt u2 by nlinarith)]
  exact add_le_add
    (Real.rpow_le_rpow (by positivity) ha hp1.le)
    (Real.rpow_le_rpow (div_nonneg (by linarith) hu2_pos.le) hb hp1.le)

/-- Reusable chord-vs-tangent convexity certificate on `[a, b] ⊆ [0, 1]` for Branch 1 (`p ≥ 3`):
if the tangent to `2^{p/2 + 1}(1 + u^p)` at `m > 0` lies strictly above `(1+√u)^p + (1-√u)^p`
at BOTH endpoints `a` and `b`, then Branch 1 `< √2` on ALL of `[a, b]`! -/
lemma branch1_lt_sqrt2_on_Icc {p a b m : ℝ} (hp : 3 ≤ p) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hm : 0 < m)
    (hga : (1 + Real.sqrt a) ^ p + (1 - Real.sqrt a) ^ p <
      2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
    (hgb : (1 + Real.sqrt b) ^ p + (1 - Real.sqrt b) ^ p <
      2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m)))
    {u : ℝ} (hua : a ≤ u) (hub : u ≤ b) :
    (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p)) ^ (1 / p) <
      Real.sqrt 2 := by
  have hp_pos : 0 < p := by linarith
  have hu0 : 0 ≤ u := le_trans ha0 hua
  have hconv := sym_sqrt_rpow_convex hp
  set t := (u - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hu_comb : (1 - t) • a + t • b = u := by
    simp only [smul_eq_mul, t]; field_simp [(by linarith : b - a ≠ 0)]; ring
  have hchord := hconv.2 ⟨ha0, le_trans hab.le hb1⟩ ⟨le_trans ha0 hab.le, hb1⟩ ht1 ht0 hsum
  rw [hu_comb] at hchord
  simp only [smul_eq_mul] at hchord
  have htan := rpow_ge_tangent (by linarith : 1 ≤ p) hm hu0
  have hc2_pos : 0 < (2 : ℝ) ^ (p / 2 + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hstrict : (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p <
      2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) := by
    have hlin : (1 - t) * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
        + t * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m))) =
        2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) := by
      have : (1 - t) * a + t * b = u := by simpa [smul_eq_mul] using hu_comb
      calc (1 - t) * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
            + t * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m)))
          = 2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (((1 - t) * a + t * b) - m)) := by ring
        _ = 2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) := by rw [this]
    have hcomb : (1 - t) * ((1 + Real.sqrt a) ^ p + (1 - Real.sqrt a) ^ p)
        + t * ((1 + Real.sqrt b) ^ p + (1 - Real.sqrt b) ^ p) <
        (1 - t) * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
        + t * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m))) := by
      by_cases ht_eq : t = 0
      · rw [ht_eq]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hga
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have h1 := mul_le_mul_of_nonneg_left hga.le ht1
        have h2 := mul_lt_mul_of_pos_left hgb htpos
        linarith
    linarith
  have hlt_pow : ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p) <
    2 ^ (p / 2) := by
    have hden_pos : 0 < 2 + 2 * u ^ p := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h2 : (2 : ℝ) ^ (p / 2 + 1) = (2 : ℝ) ^ (p / 2) * 2 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have hge : 2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) ≤
        2 ^ (p / 2) * (2 + 2 * u ^ p) := by
      rw [h2]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p / 2)]
    linarith
  have hnum_nn : 0 ≤ ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p) :=
    div_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr (le_trans hub hb1))) _))
        (by positivity)
  have hrpow := Real.rpow_lt_rpow hnum_nn hlt_pow (one_div_pos.mpr hp_pos)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
  have hexp : p / 2 * (1 / p) = 1 / 2 := by field_simp [hp_pos.ne']
  rw [hexp, ← Real.sqrt_eq_rpow] at hrpow
  exact hrpow

/-- Pure cubic proof that Branch 1 at `p = 3` is `< √2` for ALL `u ∈ [0, 1]`. -/
lemma thm2_gt2_branch1_p3 {u : ℝ} (hu0 : 0 ≤ u) :
    (((1 + Real.sqrt u) ^ (3 : ℝ) + (1 - Real.sqrt u) ^ (3 : ℝ)) / (2 + 2 * u ^ (3 : ℝ))) ^ (1 / (3
    : ℝ)) <
      Real.sqrt 2 := by
  have h3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x => Real.rpow_natCast x 3
  rw [h3, h3, h3]
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0
  have hnum : (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3 = 2 * (1 + 3 * u) := by
    calc (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3
        = 2 + 6 * (Real.sqrt u) ^ 2 := by ring
      _ = 2 * (1 + 3 * u) := by rw [hsq]; ring
  rw [hnum]
  have hlt : 2 * (1 + 3 * u) / (2 + 2 * u ^ 3) < (Real.sqrt 2) ^ 3 := by
    have hden : 0 < 2 + 2 * u ^ 3 := by positivity
    rw [div_lt_iff₀ hden]
    -- Show 1 + 3u ≤ (13/5) * (1 + u^3) < (2√2) * (1 + u^3)!
    have hcub : 1 + 3 * u ≤ (13 / 5 : ℝ) * (1 + u ^ 3) := by
      have h1 : 0 ≤ (u - 7 / 10) ^ 2 * (13 * u + 91 / 5) := by positivity
      nlinarith
    have hrt : (13 / 5 : ℝ) < (Real.sqrt 2) ^ 3 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq_lt : (13 / 5 : ℝ) ^ 2 < ((Real.sqrt 2) ^ 3) ^ 2 := by
        calc (13 / 5 : ℝ) ^ 2 = 169 / 25 := by norm_num
          _ < 8 := by norm_num
          _ = ((Real.sqrt 2) ^ 2) ^ 3 := by rw [h2]; ring
          _ = ((Real.sqrt 2) ^ 3) ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg 2, pow_nonneg (Real.sqrt_nonneg 2) 3]
    nlinarith
  have hpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_natCast (Real.sqrt 2) 3, ← Real.rpow_mul (Real.sqrt_nonneg 2)] at hpow
  simpa using hpow

/-- Pure cubic proof that Branch 2 at `p = 3`, `u = (3987/5000)^2` is `< √2`. -/
lemma thm2_gt2_branch2_p3 :
    let s : ℝ := 3987 / 5000
    let u : ℝ := s ^ 2
    ((1 + Real.sqrt u) ^ (3 : ℝ) + (1 - Real.sqrt u) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) / (2 * u) <
      Real.sqrt 2 := by
  intro s u
  have hs : Real.sqrt u = s := Real.sqrt_sq (by dsimp only [s]; norm_num)
  have h3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x => Real.rpow_natCast x 3
  rw [hs, h3, h3]
  have hu_pos : 0 < 2 * u := by dsimp only [u, s]; norm_num
  rw [div_lt_iff₀ hu_pos]
  have hlt : (1 + s) ^ 3 + (1 - s) ^ 3 < (Real.sqrt 2 * (2 * u)) ^ 3 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_lt : ((1 + s) ^ 3 + (1 - s) ^ 3) ^ 2 < ((Real.sqrt 2 * (2 * u)) ^ 3) ^ 2 := by
      have hrhs : ((Real.sqrt 2 * (2 * u)) ^ 3) ^ 2 = 8 * (2 * u) ^ 6 := by
        calc ((Real.sqrt 2 * (2 * u)) ^ 3) ^ 2 = ((Real.sqrt 2) ^ 2) ^ 3 * (2 * u) ^ 6 := by ring
          _ = 8 * (2 * u) ^ 6 := by rw [h2]; norm_num
      rw [hrhs]; simp only [u, s]; norm_num
    have hnn1 : 0 ≤ (Real.sqrt 2 * (2 * u)) ^ 3 := pow_nonneg (mul_nonneg
      (Real.sqrt_nonneg 2) hu_pos.le) 3
    have hnn2 : 0 ≤ (1 + s) ^ 3 + (1 - s) ^ 3 := by dsimp only [s]; norm_num
    nlinarith
  have hpow := Real.rpow_lt_rpow (by dsimp only [s]; norm_num) hlt (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_natCast (Real.sqrt 2 * (2 * u)) 3,
      ← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le)] at hpow
  simpa using hpow

/-- Helper: integer-power `rpow` bounds `vlo < base ^ (a / b) < vhi` for `a, b : ℕ` (`b > 0`). -/
lemma rpow_rat_bounds {base vlo vhi : ℝ} {a b : ℕ} (hbase : 0 < base) (hb : 0 < b)
    (hvhi0 : 0 ≤ vhi) (hlo : vlo ^ b < base ^ a) (hhi : base ^ a < vhi ^ b) :
    vlo < base ^ ((a : ℝ) / (b : ℝ)) ∧ base ^ ((a : ℝ) / (b : ℝ)) < vhi := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hpow : (base ^ ((a : ℝ) / (b : ℝ))) ^ b = base ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le, div_mul_cancel₀ _ hbR.ne', Real.rpow_natCast]
  constructor
  · exact lt_of_pow_lt_pow_left₀ b (Real.rpow_nonneg hbase.le _) (by rwa [hpow])
  · exact lt_of_pow_lt_pow_left₀ b hvhi0 (by rwa [hpow])

/-- Branch 1 `< √2` at `p = 7/2` on `[0, (3987/5000)^2]` (pure algebraic integer-power bounds!). -/
lemma thm2_gt2_branch1_p35 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (3987 / 5000 : ℝ) ^ 2) :
    (((1 + Real.sqrt u) ^ (7 / 2 : ℝ) + (1 - Real.sqrt u) ^ (7 / 2 : ℝ)) /
      (2 + 2 * u ^ (7 / 2 : ℝ))) ^ (1 / (7 / 2 : ℝ)) < Real.sqrt 2 := by
  have hc2 : (672717 / 100000 : ℝ) < (2 : ℝ) ^ ((7 / 2 : ℝ) / 2 + 1) := by
    have h := (rpow_rat_bounds (base := 2) (a := 11) (b := 4)
      (vlo := 672717 / 100000) (vhi := 672718 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    simpa [show ((7 / 2 : ℝ) / 2 + 1) = (11 : ℝ) / 4 by norm_num] using h
  have h17 : (17 / 10 : ℝ) ^ (7 / 2 : ℝ) < 64058 / 10000 :=
    (rpow_rat_bounds (base := 17 / 10) (a := 7) (b := 2)
      (vlo := 64057 / 10000) (vhi := 64058 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h03 : (3 / 10 : ℝ) ^ (7 / 2 : ℝ) < 15 / 1000 :=
    (rpow_rat_bounds (base := 3 / 10) (a := 7) (b := 2)
      (vlo := 14 / 1000) (vhi := 15 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  by_cases hmid : u ≤ 49 / 100
  · have hm1 : (253 / 10000 : ℝ) < (7 / 20 : ℝ) ^ (7 / 2 : ℝ) ∧
        (7 / 20 : ℝ) ^ (7 / 2 : ℝ) < 254 / 10000 :=
      rpow_rat_bounds (base := 7 / 20) (a := 7) (b := 2)
        (vlo := 253 / 10000) (vhi := 254 / 10000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hm1' : (7 / 20 : ℝ) ^ ((7 / 2 : ℝ) - 1) = (7 / 20 : ℝ) ^ (7 / 2 : ℝ) / (7 / 20) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 7 / 2) (a := 0) (b := 49 / 100) (m := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ hu0 hmid
    · rw [Real.sqrt_zero, add_zero, sub_zero, Real.one_rpow, hm1']
      have hrew : ∀ x : ℝ, 1 + x + 7 / 2 * (x / (7 / 20)) * (0 - 7 / 20) = 1 - (5 / 2 : ℝ) * x := by
        intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) - (5 / 2 : ℝ) * (254 / 10000) <
        1 - (5 / 2 : ℝ) * (7 / 20 : ℝ) ^ (7 / 2 : ℝ) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_left hm1.2 (by norm_num)) 1
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (by norm_num) hmul
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hm1']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : ∀ x : ℝ, 1 + x + 7 / 2 * (x / (7 / 20)) * (49 / 100 - 7 / 20) =
        1 + (12 / 5 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) + (12 / 5 : ℝ) * (253 / 10000) <
        1 + (12 / 5 : ℝ) * (7 / 20 : ℝ) ^ (7 / 2 : ℝ) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hm1.1 (by norm_num : (0 : ℝ) <
          12 / 5))
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hmul
  · push Not at hmid
    set s : ℝ := 3987 / 5000
    have hue : (20499 / 100000 : ℝ) < (s ^ 2) ^ (7 / 2 : ℝ) ∧
        (s ^ 2) ^ (7 / 2 : ℝ) < 20500 / 100000 := by
      have hpow : (s ^ 2) ^ (7 / 2 : ℝ) = s ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num),
            show ((2 : ℕ) : ℝ) * (7 / 2) = (7 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hpow]; simp only [s]; constructor <;> norm_num
    have hsp : (1 + s) ^ (7 / 2 : ℝ) < 77850 / 10000 :=
      (rpow_rat_bounds (base := 1 + s) (a := 7) (b := 2)
        (vlo := 77849 / 10000) (vhi := 77850 / 10000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    have hsm : (1 - s) ^ (7 / 2 : ℝ) < 38 / 10000 :=
      (rpow_rat_bounds (base := 1 - s) (a := 7) (b := 2)
        (vlo := 37 / 10000) (vhi := 38 / 10000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    have hue' : (s ^ 2) ^ ((7 / 2 : ℝ) - 1) = (s ^ 2) ^ (7 / 2 : ℝ) / s ^ 2 := by
      rw [Real.rpow_sub (by dsimp only [s]; norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 7 / 2) (a := 49 / 100) (b := s ^ 2) (m := s ^ 2)
      (by norm_num) (by norm_num) (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)
      (by dsimp only [s]; norm_num) _ _ hmid.le hu1
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hue']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hfac : (19719 / 100000 : ℝ) < 1 + (7 / 2 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2 := by
        dsimp only [s]; norm_num
      have hrew : 1 + (s ^ 2) ^ (7 / 2 : ℝ) + 7 / 2 * ((s ^ 2) ^ (7 / 2 : ℝ) / s ^ 2) * (49 / 100 -
        s ^ 2) =
          1 + (s ^ 2) ^ (7 / 2 : ℝ) * (1 + (7 / 2 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) := by
        have : s ^ 2 ≠ 0 := by dsimp only [s]; norm_num
        field_simp [this]; ring
      rw [hrew]
      have hlo_inner : 1 + (20499 / 100000 : ℝ) * (19719 / 100000 : ℝ) <
          1 + (s ^ 2) ^ (7 / 2 : ℝ) * (1 + (7 / 2 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul'' hue.1 hfac (by norm_num) (by norm_num))
      have hprod := mul_lt_mul'' hc2 hlo_inner (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hprod
    · rw [Real.sqrt_sq (by dsimp only [s]; norm_num), sub_self, mul_zero, add_zero]
      have hmul := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt (le_refl (1 : ℝ)) hue.1) (by norm_num)
        (by norm_num)
      exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul

/-- Branch 2 `< √2` at `p = 7/2`, `u = (1993/2500)^2` (pure algebraic integer-power bounds!). -/
lemma thm2_gt2_branch2_p35 :
    let s : ℝ := 1993 / 2500
    let u : ℝ := s ^ 2
    ((1 + Real.sqrt u) ^ (7 / 2 : ℝ) + (1 - Real.sqrt u) ^ (7 / 2 : ℝ)) ^ (1 / (7 / 2 : ℝ)) /
      (2 * u) < Real.sqrt 2 := by
  intro s u
  have hs : Real.sqrt u = s := Real.sqrt_sq (by dsimp only [s]; norm_num)
  rw [hs]
  have hu_pos : 0 < 2 * u := by dsimp only [u, s]; norm_num
  rw [div_lt_iff₀ hu_pos]
  have hc3 : (380546 / 10000 : ℝ) < (2 : ℝ) ^ (21 / 4 : ℝ) :=
    (rpow_rat_bounds (base := 2) (a := 21) (b := 4)
      (vlo := 380546 / 10000) (vhi := 380547 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hsp : (1 + s) ^ (7 / 2 : ℝ) < 77820 / 10000 :=
    (rpow_rat_bounds (base := 1 + s) (a := 7) (b := 2)
      (vlo := 77819 / 10000) (vhi := 77820 / 10000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
  have hsm : (1 - s) ^ (7 / 2 : ℝ) < 38 / 10000 :=
    (rpow_rat_bounds (base := 1 - s) (a := 7) (b := 2)
      (vlo := 37 / 10000) (vhi := 38 / 10000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
  have hup : (2046307 / 10000000 : ℝ) < u ^ (7 / 2 : ℝ) := by
    have : u ^ (7 / 2 : ℝ) = s ^ (7 : ℕ) := by
      simp only [u]
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num),
          show ((2 : ℕ) : ℝ) * (7 / 2) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    rw [this]; simp [s]; norm_num
  have hlt : (1 + s) ^ (7 / 2 : ℝ) + (1 - s) ^ (7 / 2 : ℝ) <
    (Real.sqrt 2 * (2 * u)) ^ (7 / 2 : ℝ) := by
    have hrhs : (Real.sqrt 2 * (2 * u)) ^ (7 / 2 : ℝ) =
      (2 : ℝ) ^ (21 / 4 : ℝ) * u ^ (7 / 2 : ℝ) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) hu_pos.le,
        Real.mul_rpow (by norm_num) (by dsimp only [u]; positivity),
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hrhs]
    have hmul := mul_lt_mul'' hc3 hup (by norm_num)
      (by norm_num); exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul
  have hpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / (7 / 2))
  rw [← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le)] at hpow
  simpa using hpow

/-- Split-integer small-exponent `rpow` bounds: `base^k * vlo < base^(k + a/b) < base^k * vhi`. -/
lemma rpow_split_rat_bounds {base vlo vhi : ℝ} {k a b : ℕ} (hbase : 0 < base) (hb : 0 < b)
    (hvhi0 : 0 ≤ vhi) (hlo : vlo ^ b < base ^ a) (hhi : base ^ a < vhi ^ b) :
    base ^ k * vlo < base ^ ((k : ℝ) + (a : ℝ) / (b : ℝ)) ∧
    base ^ ((k : ℝ) + (a : ℝ) / (b : ℝ)) < base ^ k * vhi := by
  have hfrac := rpow_rat_bounds hbase hb hvhi0 hlo hhi
  rw [Real.rpow_add hbase, Real.rpow_natCast]
  have hbk : 0 < base ^ k := pow_pos hbase k
  exact ⟨mul_lt_mul_of_pos_left hfrac.1 hbk, mul_lt_mul_of_pos_left hfrac.2 hbk⟩

/-- Branch 1 `< √2` at `p = 18/5` on `[0, (1993/2500)^2]` (pure small-exponent 5th-root bounds!). -/
lemma thm2_gt2_branch1_p36 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (1993 / 2500 : ℝ) ^ 2) :
    (((1 + Real.sqrt u) ^ (18 / 5 : ℝ) + (1 - Real.sqrt u) ^ (18 / 5 : ℝ)) /
      (2 + 2 * u ^ (18 / 5 : ℝ))) ^ (1 / (18 / 5 : ℝ)) < Real.sqrt 2 := by
  have hc2 : (696440 / 100000 : ℝ) < (2 : ℝ) ^ ((18 / 5 : ℝ) / 2 + 1) := by
    have h := (rpow_split_rat_bounds (base := 2) (k := 2) (a := 4) (b := 5)
      (vlo := 1741101 / 1000000) (vhi := 870551 / 500000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [show ((18 / 5 : ℝ) / 2 + 1) = (2 : ℕ) + (4 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans (by norm_num) h
  have h17 : (17 / 10 : ℝ) ^ (18 / 5 : ℝ) < 67549 / 10000 := by
    have h := (rpow_split_rat_bounds (base := 17 / 10) (k := 3) (a := 3) (b := 5)
      (vlo := 687447 / 500000) (vhi := 274979 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans h (by norm_num)
  have h03 : (3 / 10 : ℝ) ^ (18 / 5 : ℝ) < 132 / 10000 := by
    have h := (rpow_split_rat_bounds (base := 3 / 10) (k := 3) (a := 3) (b := 5)
      (vlo := 485593 / 1000000) (vhi := 242797 / 500000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans h (by norm_num)
  by_cases hmid : u ≤ 49 / 100
  · have hm1 : (228 / 10000 : ℝ) < (7 / 20 : ℝ) ^ (18 / 5 : ℝ) ∧
        (7 / 20 : ℝ) ^ (18 / 5 : ℝ) < 229 / 10000 := by
      have h := rpow_split_rat_bounds (base := 7 / 20) (k := 3) (a := 3) (b := 5)
        (vlo := 66581 / 125000) (vhi := 532649 / 1000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
      exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩
    have hm1' : (7 / 20 : ℝ) ^ ((18 / 5 : ℝ) - 1) = (7 / 20 : ℝ) ^ (18 / 5 : ℝ) / (7 / 20) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 18 / 5) (a := 0) (b := 49 / 100) (m := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ hu0 hmid
    · rw [Real.sqrt_zero, add_zero, sub_zero, Real.one_rpow, hm1']
      have hrew : ∀ x : ℝ, 1 + x + 18 / 5 * (x / (7 / 20)) * (0 - 7 / 20) =
        1 - (13 / 5 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) - (13 / 5 : ℝ) * (229 / 10000) <
        1 - (13 / 5 : ℝ) * (7 / 20 : ℝ) ^ (18 / 5 : ℝ) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_left hm1.2 (by norm_num)) 1
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (by norm_num) hmul
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hm1']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : ∀ x : ℝ, 1 + x + 18 / 5 * (x / (7 / 20)) * (49 / 100 - 7 / 20) =
        1 + (61 / 25 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) + (61 / 25 : ℝ) * (228 / 10000) <
        1 + (61 / 25 : ℝ) * (7 / 20 : ℝ) ^ (18 / 5 : ℝ) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hm1.1 (by norm_num : (0 : ℝ) <
          61 / 25))
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hmul
  · push Not at hmid
    set s : ℝ := 1993 / 2500
    have hue : (19556 / 100000 : ℝ) < (s ^ 2) ^ (18 / 5 : ℝ) := by
      have hpow : (s ^ 2) ^ (18 / 5 : ℝ) = s ^ ((7 : ℕ) + (1 : ℕ) / (5 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num)]
        norm_num
      rw [hpow]
      have h := (rpow_split_rat_bounds (base := s) (k := 7) (a := 1) (b := 5)
        (vlo := 477841 / 500000) (vhi := 955683 / 1000000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).1
      have hnum : (19556 / 100000 : ℝ) < s ^ 7 * (477841 / 500000) := by dsimp only [s]; norm_num
      exact lt_trans hnum h
    have hsp : (1 + s) ^ (18 / 5 : ℝ) < 82518 / 10000 := by
      have h := (rpow_split_rat_bounds (base := 1 + s) (k := 3) (a := 3) (b := 5)
        (vlo := 284307 / 200000) (vhi := 44423 / 31250)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
      rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
      have hnum : (1 + s) ^ 3 * (44423 / 31250) < 82518 / 10000 := by dsimp only [s]; norm_num
      exact lt_trans h hnum
    have hsm : (1 - s) ^ (18 / 5 : ℝ) < 33 / 10000 := by
      have h := (rpow_split_rat_bounds (base := 1 - s) (k := 3) (a := 3) (b := 5)
        (vlo := 4799 / 12500) (vhi := 383921 / 1000000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
      rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
      have hnum : (1 - s) ^ 3 * (383921 / 1000000) < 33 / 10000 := by dsimp only [s]; norm_num
      exact lt_trans h hnum
    have hue' : (s ^ 2) ^ ((18 / 5 : ℝ) - 1) = (s ^ 2) ^ (18 / 5 : ℝ) / s ^ 2 := by
      rw [Real.rpow_sub (by dsimp only [s]; norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 18 / 5) (a := 49 / 100) (b := s ^ 2) (m := s ^ 2)
      (by norm_num) (by norm_num) (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)
      (by dsimp only [s]; norm_num) _ _ hmid.le hu1
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hue']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : 1 + (s ^ 2) ^ (18 / 5 : ℝ) + 18 / 5 * ((s ^ 2) ^ (18 / 5 : ℝ) / s ^ 2) * (49 /
        100 - s ^ 2) =
          1 + (s ^ 2) ^ (18 / 5 : ℝ) * (1 + (18 / 5 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) := by
        have : s ^ 2 ≠ 0 := by dsimp only [s]; norm_num
        field_simp [this]; ring
      rw [hrew]
      have hfac : (17564 / 100000 : ℝ) < 1 + (18 / 5 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2 := by
        dsimp only [s]; norm_num
      have hlo_inner : 1 + (19556 / 100000 : ℝ) * (17564 / 100000 : ℝ) <
          1 + (s ^ 2) ^ (18 / 5 : ℝ) * (1 + (18 / 5 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul'' hue hfac (by norm_num) (by norm_num))
      have hprod := mul_lt_mul'' hc2 hlo_inner (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hprod
    · rw [Real.sqrt_sq (by dsimp only [s]; norm_num), sub_self, mul_zero, add_zero]
      have hmul := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt (le_refl (1 : ℝ)) hue) (by norm_num)
        (by norm_num)
      exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul

/-- Branch 2 `< √2` at `p = 18/5`, `u = (19929/25000)^2` (pure small-exponent 5th-root bounds!). -/
lemma thm2_gt2_branch2_p36 :
    let s : ℝ := 19929 / 25000
    let u : ℝ := s ^ 2
    ((1 + Real.sqrt u) ^ (18 / 5 : ℝ) + (1 - Real.sqrt u) ^ (18 / 5 : ℝ)) ^ (1 / (18 / 5 : ℝ)) /
      (2 * u) < Real.sqrt 2 := by
  intro s u
  have hs : Real.sqrt u = s := Real.sqrt_sq (by dsimp only [s]; norm_num)
  rw [hs]
  have hu_pos : 0 < 2 * u := by dsimp only [u, s]; norm_num
  rw [div_lt_iff₀ hu_pos]
  have hc3 : (4222422 / 100000 : ℝ) < (2 : ℝ) ^ (27 / 5 : ℝ) := by
    have h := (rpow_split_rat_bounds (base := 2) (k := 5) (a := 2) (b := 5)
      (vlo := 1319507 / 1000000) (vhi := 329877 / 250000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [show (27 / 5 : ℝ) = (5 : ℕ) + (2 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans (by norm_num) h
  have hsp : (1 + s) ^ (18 / 5 : ℝ) < 825111 / 100000 := by
    have h := (rpow_split_rat_bounds (base := 1 + s) (k := 3) (a := 3) (b := 5)
      (vlo := 355379 / 250000) (vhi := 1421517 / 1000000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    have hnum : (1 + s) ^ 3 * (1421517 / 1000000) < 825111 / 100000 := by dsimp only [s]; norm_num
    exact lt_trans h hnum
  have hsm : (1 - s) ^ (18 / 5 : ℝ) < 321 / 100000 := by
    have h := (rpow_split_rat_bounds (base := 1 - s) (k := 3) (a := 3) (b := 5)
      (vlo := 76793 / 200000) (vhi := 191983 / 500000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    have hnum : (1 - s) ^ 3 * (191983 / 500000) < 321 / 100000 := by dsimp only [s]; norm_num
    exact lt_trans h hnum
  have hup : (195491 / 1000000 : ℝ) < u ^ (18 / 5 : ℝ) := by
    have : u ^ (18 / 5 : ℝ) = s ^ ((7 : ℕ) + (1 : ℕ) / (5 : ℕ) : ℝ) := by
      simp only [u]
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num)]; norm_num
    rw [this]
    have h := (rpow_split_rat_bounds (base := s) (k := 7) (a := 1) (b := 5)
      (vlo := 119459 / 125000) (vhi := 955673 / 1000000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).1
    have hnum : (195491 / 1000000 : ℝ) < s ^ 7 * (119459 / 125000) := by dsimp only [s]; norm_num
    exact lt_trans hnum h
  have hlt : (1 + s) ^ (18 / 5 : ℝ) + (1 - s) ^ (18 / 5 : ℝ) <
    (Real.sqrt 2 * (2 * u)) ^ (18 / 5 : ℝ) := by
    have hrhs : (Real.sqrt 2 * (2 * u)) ^ (18 / 5 : ℝ) =
      (2 : ℝ) ^ (27 / 5 : ℝ) * u ^ (18 / 5 : ℝ) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) hu_pos.le,
        Real.mul_rpow (by norm_num) (by dsimp only [u]; positivity),
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hrhs]
    have hmul := mul_lt_mul'' hc3 hup (by norm_num)
      (by norm_num); exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul
  have hpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / (18 / 5))
  rw [← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le)] at hpow
  simpa using hpow

/-- Branch 1 `< √2` at `p = 9069/2500 = 3.6276` on `[0, (19929/25000)^2]`. -/
lemma thm2_gt2_branch1_p36276 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (19929 / 25000 : ℝ) ^ 2) :
    (((1 + Real.sqrt u) ^ (9069 / 2500 : ℝ) + (1 - Real.sqrt u) ^ (9069 / 2500 : ℝ)) /
      (2 + 2 * u ^ (9069 / 2500 : ℝ))) ^ (1 / (9069 / 2500 : ℝ)) < Real.sqrt 2 := by
  have hc2 : (21972941 / 3125000 : ℝ) < (2 : ℝ) ^ ((9069 / 2500 : ℝ) / 2 + 1) := by
    rw [show ((9069 / 2500 : ℝ) / 2 + 1) = 14069 / 5000 by norm_num]; exact rpow_c2_76
  have h17 : (17 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (685451223 / 100000000 : ℝ) := rpow_17_76
  have h03 : (3 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (1268251 / 100000000 : ℝ) := rpow_03_76
  by_cases hmid : u ≤ 49 / 100
  · have hm1 : (554627 / 25000000 : ℝ) < (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) ∧
        (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) < (221851 / 10000000 : ℝ) := rpow_m1_76
    have hm1' : (7 / 20 : ℝ) ^ ((9069 / 2500 : ℝ) - 1) =
      (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) / (7 / 20) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 9069 / 2500) (a := 0) (b := 49 / 100) (m := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ hu0 hmid
    · rw [Real.sqrt_zero, add_zero, sub_zero, Real.one_rpow, hm1']
      have hrew : ∀ x : ℝ, 1 + x + 9069 / 2500 * (x / (7 / 20)) * (0 - 7 / 20) =
        1 - (6569 / 2500 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) - (6569 / 2500 : ℝ) * (221851 / 10000000) <
        1 - (6569 / 2500 : ℝ) * (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_left hm1.2 (by norm_num)) 1
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (by norm_num) hmul
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hm1']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : ∀ x : ℝ, 1 + x + 9069 / 2500 * (x / (7 / 20)) * (49 / 100 - 7 / 20) =
        1 + (30638 / 12500 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) + (30638 / 12500 : ℝ) * (554627 / 25000000) <
        1 + (30638 / 12500 : ℝ) * (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hm1.1 (by norm_num : (0 : ℝ) <
          30638 / 12500))
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hmul
  · push Not at hmid
    set s : ℝ := 19929 / 25000
    have hue : (2413253 / 12500000 : ℝ) < (s ^ 2) ^ (9069 / 2500 : ℝ) := by
      dsimp only [s]; rw [show (19929 / 25000 : ℝ) ^ 2 =
        397165041 / 625000000 by norm_num]; exact rpow_ue_76
    have hsp : (1 + s) ^ (9069 / 2500 : ℝ) < (209642301 / 25000000 : ℝ) := by
      dsimp only [s]; rw [show (1 : ℝ) + 19929 / 25000 =
        44929 / 25000 by norm_num]; exact rpow_1ps_76
    have hsm : (1 - s) ^ (9069 / 2500 : ℝ) < (153321 / 50000000 : ℝ) := by
      dsimp only [s]; rw [show (1 : ℝ) - 19929 / 25000 =
        5071 / 25000 by norm_num]; exact rpow_1ms_76
    have hue' : (s ^ 2) ^ ((9069 / 2500 : ℝ) - 1) = (s ^ 2) ^ (9069 / 2500 : ℝ) / s ^ 2 := by
      rw [Real.rpow_sub (by dsimp only [s]; norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 9069 / 2500) (a := 49 / 100) (b := s ^ 2) (m := s ^ 2)
      (by norm_num) (by norm_num) (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)
      (by dsimp only [s]; norm_num) _ _ hmid.le hu1
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hue']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : 1 + (s ^ 2) ^ (9069 / 2500 : ℝ)
            + 9069 / 2500 * ((s ^ 2) ^ (9069 / 2500 : ℝ) / s ^ 2) * (49 / 100 - s ^ 2) =
          1 + (s ^ 2) ^ (9069 / 2500 : ℝ) * (1 + (9069 / 2500 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) /
            s ^ 2) := by
        have : s ^ 2 ≠ 0 := by dsimp only [s]; norm_num
        field_simp [this]; ring
      rw [hrew]
      have hfac : (16960 / 100000 : ℝ) < 1 + (9069 / 2500 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) /
        s ^ 2 := by dsimp only [s]; norm_num
      have hlo_inner : 1 + (2413253 / 12500000 : ℝ) * (16960 / 100000 : ℝ) <
          1 + (s ^ 2) ^ (9069 / 2500 : ℝ) * (1 + (9069 / 2500 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) /
            s ^ 2) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul'' hue hfac (by norm_num) (by norm_num))
      have hprod := mul_lt_mul'' hc2 hlo_inner (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hprod
    · rw [Real.sqrt_sq (by dsimp only [s]; norm_num), sub_self, mul_zero, add_zero]
      have hprod := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt (le_refl (1 : ℝ)) hue) (by norm_num)
        (by norm_num)
      have hnum_cmp : (209642301 / 25000000 : ℝ) + (153321 / 50000000 : ℝ) <
          (21972941 / 3125000 : ℝ) * (1 + (2413253 / 12500000 : ℝ)) := by norm_num
      exact lt_trans (lt_trans (add_lt_add hsp hsm) hnum_cmp) hprod

/-- **Unconditional Theorem 2(2) Scalar Dominance (`p ∈ [2, 3.6276]`):**
For EVERY real `p ∈ [2, 9069/2500]` and EVERY `u ∈ [0, 1]`, Theorem 2(2) strictly beats
Zhang's bound `√2`! -/
theorem thm2_scalar_gt2_beats_zhang {p u : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 9069 / 2500)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) < Real.sqrt 2 := by
  have hp_pos : 0 < p := by linarith
  have hnum_nn : 0 ≤ (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p :=
    add_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hu1)) _)
  have hB1_le : ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) ≤
      (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p)) ^ (1 / p) := by
    rw [Real.div_rpow hnum_nn (by positivity)]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hnum_nn _)
      (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
  have hB2_le : 0 < u → ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) ≤
      ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) / (2 * u) := fun hupos =>
    div_le_div_of_nonneg_left (Real.rpow_nonneg hnum_nn _) (by linarith) (le_max_right _ _)
  by_cases hp3 : p ≤ 3
  · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp3 hu0 hu1))
      (thm2_gt2_branch1_p3 hu0)
  · push Not at hp3
    by_cases hp35 : p ≤ 7 / 2
    · by_cases hu_s : u ≤ (3987 / 5000 : ℝ) ^ 2
      · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp35 hu0 hu1))
          (thm2_gt2_branch1_p35 hu0 hu_s)
      · push Not at hu_s
        have hupos : 0 < u := lt_trans (by norm_num) hu_s
        exact lt_of_le_of_lt
          (le_trans (hB2_le hupos) (thm2_gt2_branch2_anti (by norm_num) hp3.le
            (by norm_num) hu_s.le hu1))
          thm2_gt2_branch2_p3
    · push Not at hp35
      by_cases hp36 : p ≤ 18 / 5
      · by_cases hu_s : u ≤ (1993 / 2500 : ℝ) ^ 2
        · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp36 hu0 hu1))
            (thm2_gt2_branch1_p36 hu0 hu_s)
        · push Not at hu_s
          have hupos : 0 < u := lt_trans (by norm_num) hu_s
          exact lt_of_le_of_lt
            (le_trans (hB2_le hupos) (thm2_gt2_branch2_anti (by norm_num) hp35.le
              (by norm_num) hu_s.le hu1))
            thm2_gt2_branch2_p35
      · push Not at hp36
        by_cases hu_s : u ≤ (19929 / 25000 : ℝ) ^ 2
        · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp_hi hu0 hu1))
            (thm2_gt2_branch1_p36276 hu0 hu_s)
        · push Not at hu_s
          have hupos : 0 < u := lt_trans (by norm_num) hu_s
          exact lt_of_le_of_lt
            (le_trans (hB2_le hupos) (thm2_gt2_branch2_anti (by norm_num) hp36.le
              (by norm_num) hu_s.le hu1))
            thm2_gt2_branch2_p36

private lemma rpow_two_half_factor (x y : ℝ) :
    (2 : ℝ) ^ (x / 2) * (2 + 2 * y) = (2 : ℝ) ^ (x / 2 + 1) * (1 + y) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring

private lemma rpow_sqrt2_two_mul (x y : ℝ) (hy : 0 ≤ y) :
    (Real.sqrt 2 * (2 * y)) ^ x = (2 : ℝ) ^ (3 * x / 2) * y ^ x := by
  rw [Real.mul_rpow (Real.sqrt_nonneg 2) (mul_nonneg (by norm_num) hy),
      Real.mul_rpow (by norm_num) hy,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : (1 / 2 : ℝ) * x + x = 3 * x / 2 := by ring
  rw [hexp]

/-- Upper crossover bracket: at `p = 36277/10000` and `u = (15943/20000)^2`, Theorem 2(2) exceeds
`√2`, proving `p_hi ∈ (3.6276, 3.6277)`. -/
theorem thm2_scalar_gt2_crossover_upper :
    let p : ℝ := 36277 / 10000
    let u : ℝ := (15943 / 20000 : ℝ) ^ 2
    Real.sqrt 2 < ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) := by
  intro p u
  set s : ℝ := 15943 / 20000
  have hs : Real.sqrt u = s := Real.sqrt_sq (by norm_num)
  rw [hs]
  have hc2 : (2 : ℝ) ^ (p / 2 + 1) < (87894823 / 12500000 : ℝ) := by
    dsimp only [p]; rw [show (36277 / 10000 : ℝ) / 2 + 1 =
      56277 / 20000 by norm_num]; exact rpow_c2_77
  have hc3 : (2 : ℝ) ^ (3 * p / 2) < (543225081 / 12500000 : ℝ) := by
    dsimp only [p]; rw [show 3 * (36277 / 10000 : ℝ) / 2 =
      108831 / 20000 by norm_num]; exact rpow_c3_77
  have hup : u ^ p < (4825849 / 25000000 : ℝ) := by
    dsimp only [u, p]; rw [show (15943 / 20000 : ℝ) ^ 2 =
      254179249 / 400000000 by norm_num]; exact rpow_up_77
  have hsp : (838601241 / 100000000 : ℝ) < (1 + s) ^ p := by
    dsimp only [s, p]; rw [show (1 : ℝ) + 15943 / 20000 =
      35943 / 20000 by norm_num]; exact rpow_1ps_77
  have hsm : (306647 / 100000000 : ℝ) < (1 - s) ^ p := by
    dsimp only [s, p]; rw [show (1 : ℝ) - 15943 / 20000 =
      4057 / 20000 by norm_num]; exact rpow_1ms_77
  have hu0 : 0 ≤ u := by dsimp only [u]; norm_num
  have h2u0 : 0 ≤ 2 * u := by dsimp only [u]; norm_num
  have hup0 : 0 ≤ u ^ p := Real.rpow_nonneg hu0 p
  have hmax_pos : 0 < max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) :=
    lt_of_lt_of_le (by dsimp only [u]; norm_num) (le_max_right _ _)
  rw [lt_div_iff₀ hmax_pos]
  have hb1 : Real.sqrt 2 * (2 + 2 * u ^ p) ^ (1 / p) < ((1 + s) ^ p + (1 - s) ^ p) ^ (1 / p) := by
    have hlt : 2 ^ (p / 2) * (2 + 2 * u ^ p) < (1 + s) ^ p + (1 - s) ^ p := by
      rw [rpow_two_half_factor p (u ^ p)]
      have hc2_0 : 0 ≤ (2 : ℝ) ^ (p / 2 + 1) := Real.rpow_nonneg (by norm_num) _
      have hmul := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt le_rfl hup) hc2_0
        (add_nonneg zero_le_one hup0)
      exact lt_trans (lt_trans hmul (by norm_num)) (add_lt_add hsp hsm)
    have hbase_nn : 0 ≤ (2 : ℝ) ^ (p / 2) * (2 + 2 * u ^ p) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg (by norm_num)
        (mul_nonneg (by norm_num) hup0))
    have hpow := Real.rpow_lt_rpow hbase_nn hlt (by dsimp only [p]; norm_num : (0 : ℝ) < 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) hup0)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show p / 2 * (1 / p) = 1 / 2 by dsimp only [p]; norm_num, ← Real.sqrt_eq_rpow] at hpow
    exact hpow
  have hb2 : Real.sqrt 2 * (2 * u) < ((1 + s) ^ p + (1 - s) ^ p) ^ (1 / p) := by
    have hlt : (Real.sqrt 2 * (2 * u)) ^ p < (1 + s) ^ p + (1 - s) ^ p := by
      rw [rpow_sqrt2_two_mul p u hu0]
      have hc3_0 : 0 ≤ (2 : ℝ) ^ (3 * p / 2) := Real.rpow_nonneg (by norm_num) _
      have hmul := mul_lt_mul'' hc3 hup hc3_0 hup0
      exact lt_trans (lt_trans hmul (by norm_num)) (add_lt_add hsp hsm)
    have hbase_nn : 0 ≤ Real.sqrt 2 * (2 * u) := mul_nonneg (Real.sqrt_nonneg 2) h2u0
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn p) hlt
      (by dsimp only [p]; norm_num : (0 : ℝ) < 1 / p)
    rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel (by dsimp only [p]; norm_num),
        Real.rpow_one] at hpow
    exact hpow
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg 2)]
  exact max_lt hb1 hb2

/-! ## Part 6: Master Assembly Theorems for Theorem 2 (`p ≠ 2`) with Explicit `G = 0` Branch -/

section MasterTheorem2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Clean named `Prop` packaging the classical operator-inequality inputs for Theorem 2 at `p ∈ (1,
    2)`:
(King 2003 Thm. 1 lower bound on `H_{PQ}`, McCarthy–Clarkson upper bound on `H_S`,
Horn–Hölder + ALT cross-term bound, and trivial `G = 0 ⇒ S(T) = 0`).
No custom `axiom` is declared! -/
structure Theorem2Lt2Inputs (p : ℝ) (ST D P Q : Matrix n n ℂ)
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (crossNorm : ℝ) : Prop where
  cross_nonneg : 0 ≤ crossNorm
  cross_le_G : crossNorm ≤ Real.sqrt (schattenP hP p * schattenP hQ p)
  zero_branch : Real.sqrt (schattenP hP p * schattenP hQ p) = 0 → schattenP hST p = 0
  num_mccarthy_clarkson :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (2 * schattenP hST p) ^ p ≤ 2 * (G ^ p + G ^ (p / 2) * crossNorm ^ (p / 2))
  den_king_2003 :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (G + crossNorm) ^ p + (G - crossNorm) ^ p ≤ (2 * schattenP hD p) ^ p

/-- Clean named `Prop` packaging the classical operator-inequality inputs for Theorem 2 at `p ≥ 2`
(King 2003 Thm. 1 upper bound on `H_S`, diagonal-pinching + McCarthy superadditivity and
Bhatia–Kittaneh AM-GM on `H_{PQ}`, and trivial `G = 0 ⇒ S(T) = 0`). No custom `axiom`! -/
structure Theorem2Gt2Inputs (p : ℝ) (ST D P Q : Matrix n n ℂ)
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (crossNorm : ℝ) : Prop where
  cross_nonneg : 0 ≤ crossNorm
  cross_le_G : crossNorm ≤ Real.sqrt (schattenP hP p * schattenP hQ p)
  zero_branch : Real.sqrt (schattenP hP p * schattenP hQ p) = 0 → schattenP hST p = 0
  num_king_2003 :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (2 * schattenP hST p) ^ p ≤
      (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p
  den_pinching_mccarthy :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    2 * G ^ p + 2 * crossNorm ^ p ≤ (2 * schattenP hD p) ^ p
  den_bhatia_kittaneh :
    2 * crossNorm ≤ 2 * schattenP hD p

/-- Clean named `Prop` packaging King (2003) numerator + integer `(2^p - 2)` denominator
(which is proved unconditionally for `p = 4` in `word_ineq_p4_unconditional` and with ALT for
`p = 3, 5` in `word_ineq_p3`, `word_ineq_p5`) plus trivial `G = 0` branch. No custom `axiom`! -/
structure Theorem2IntInputs (p : ℕ) (ST D P Q : Matrix n n ℂ)
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (crossNorm : ℝ) : Prop where
  cross_nonneg : 0 ≤ crossNorm
  cross_le_G : crossNorm ≤ Real.sqrt (schattenP hP p * schattenP hQ p)
  zero_branch : Real.sqrt (schattenP hP p * schattenP hQ p) = 0 → schattenP hST p = 0
  num_king_2003 :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (2 * schattenP hST p) ^ p ≤
      (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p
  den_word_expansion :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    2 * G ^ p + ((2 : ℝ) ^ p - 2) * crossNorm ^ p ≤ (2 * schattenP hD p) ^ p

/-- **Theorem 2 (`p = 3`) Master Assembly** (explicitly handling BOTH `G = 0` and `G > 0` branches):
`‖S(T)‖_3 ≤ 1.227413 * ‖D‖_3` (with `1.227413 < √2`). -/
theorem mi09_thm2_p3 {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2IntInputs 3 ST D P Q hST hD hP hQ crossNorm) :
    schattenP hST 3 ≤ (1227413 / 1000000 : ℝ) * schattenP hD 3 := by
  set G := Real.sqrt (schattenP hP 3 * schattenP hQ 3)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hsc := (thm2_scalar_p3 hu0).1
    have hden_pos : 0 < 2 + 6 * u ^ 3 := by positivity
    have hsc' : (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3 ≤
        (1227413 / 1000000 : ℝ) ^ 3 * (2 + 6 * u ^ 3) := (div_le_iff₀ hden_pos).mp hsc
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ 3 + (G - Real.sqrt (G * crossNorm)) ^ 3 =
        G ^ 3 * ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) := by rw [hrt]; ring
    have hden_eq : 2 * G ^ 3 + ((2 : ℝ) ^ 3 - 2) * crossNorm ^ 3 = G ^ 3 * (2 + 6 * u ^ 3) := by
      rw [hGu]; ring
    have hpow : (2 * schattenP hST 3) ^ 3 ≤ ((1227413 / 1000000 : ℝ) * (2 *
      schattenP hD 3)) ^ 3 := by
      have h1 := hIn.num_king_2003
      have h2 := hIn.den_word_expansion
      change (2 * schattenP hST 3) ^ 3 ≤ (G + Real.sqrt (G * crossNorm)) ^ 3 +
        (G - Real.sqrt (G * crossNorm)) ^ 3 at h1
      change 2 * G ^ 3 + ((2 : ℝ) ^ 3 - 2) * crossNorm ^ 3 ≤ (2 * schattenP hD 3) ^ 3 at h2
      rw [hnum_eq] at h1; rw [hden_eq] at h2
      have hG3 : 0 ≤ G ^ 3 := pow_nonneg hGpos.le 3
      have hM0 : 0 ≤ (1227413 / 1000000 : ℝ) ^ 3 := by positivity
      calc (2 * schattenP hST 3) ^ 3
          ≤ G ^ 3 * ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) := h1
        _ ≤ G ^ 3 * ((1227413 / 1000000 : ℝ) ^ 3 * (2 + 6 * u ^ 3)) :=
            mul_le_mul_of_nonneg_left hsc' hG3
        _ = (1227413 / 1000000 : ℝ) ^ 3 * (G ^ 3 * (2 + 6 * u ^ 3)) := by ring
        _ ≤ (1227413 / 1000000 : ℝ) ^ 3 * (2 * schattenP hD 3) ^ 3 :=
            mul_le_mul_of_nonneg_left h2 hM0
        _ = ((1227413 / 1000000 : ℝ) * (2 * schattenP hD 3)) ^ 3 := (mul_pow _ _ 3).symm
    have hlin := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (schattenP_nonneg hD 3))) hpow
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    have h0 : schattenP hST 3 = 0 := by
      have hz := hIn.zero_branch (by simpa using hGzero)
      simpa using hz
    rw [h0]
    exact mul_nonneg (by norm_num) (schattenP_nonneg hD 3)

/-- **Theorem 2 (`p = 4`) Master Assembly** (explicitly handling BOTH `G = 0` and `G > 0` branches):
`‖S(T)‖_4 ≤ 1.320219 * ‖D‖_4` (with `1.320219 < √2`). -/
theorem mi09_thm2_p4 {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2IntInputs 4 ST D P Q hST hD hP hQ crossNorm) :
    schattenP hST 4 ≤ (1320219 / 1000000 : ℝ) * schattenP hD 4 := by
  set G := Real.sqrt (schattenP hP 4 * schattenP hQ 4)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hsc := (thm2_scalar_p4 hu0).1
    have hden_pos : 0 < 2 + 14 * u ^ 4 := by positivity
    have hsc' : (1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4 ≤
        (1320219 / 1000000 : ℝ) ^ 4 * (2 + 14 * u ^ 4) := (div_le_iff₀ hden_pos).mp hsc
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ 4 + (G - Real.sqrt (G * crossNorm)) ^ 4 =
        G ^ 4 * ((1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4) := by rw [hrt]; ring
    have hden_eq : 2 * G ^ 4 + ((2 : ℝ) ^ 4 - 2) * crossNorm ^ 4 = G ^ 4 * (2 + 14 * u ^ 4) := by
      rw [hGu]; ring
    have hpow : (2 * schattenP hST 4) ^ 4 ≤ ((1320219 / 1000000 : ℝ) * (2 *
      schattenP hD 4)) ^ 4 := by
      have h1 := hIn.num_king_2003
      have h2 := hIn.den_word_expansion
      change (2 * schattenP hST 4) ^ 4 ≤ (G + Real.sqrt (G * crossNorm)) ^ 4 +
        (G - Real.sqrt (G * crossNorm)) ^ 4 at h1
      change 2 * G ^ 4 + ((2 : ℝ) ^ 4 - 2) * crossNorm ^ 4 ≤ (2 * schattenP hD 4) ^ 4 at h2
      rw [hnum_eq] at h1; rw [hden_eq] at h2
      have hG4 : 0 ≤ G ^ 4 := pow_nonneg hGpos.le 4
      have hM0 : 0 ≤ (1320219 / 1000000 : ℝ) ^ 4 := by positivity
      calc (2 * schattenP hST 4) ^ 4
          ≤ G ^ 4 * ((1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4) := h1
        _ ≤ G ^ 4 * ((1320219 / 1000000 : ℝ) ^ 4 * (2 + 14 * u ^ 4)) :=
            mul_le_mul_of_nonneg_left hsc' hG4
        _ = (1320219 / 1000000 : ℝ) ^ 4 * (G ^ 4 * (2 + 14 * u ^ 4)) := by ring
        _ ≤ (1320219 / 1000000 : ℝ) ^ 4 * (2 * schattenP hD 4) ^ 4 :=
            mul_le_mul_of_nonneg_left h2 hM0
        _ = ((1320219 / 1000000 : ℝ) * (2 * schattenP hD 4)) ^ 4 := (mul_pow _ _ 4).symm
    have hlin := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (schattenP_nonneg hD 4))) hpow
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    have h0 : schattenP hST 4 = 0 := by
      have hz := hIn.zero_branch (by simpa using hGzero)
      simpa using hz
    rw [h0]
    exact mul_nonneg (by norm_num) (schattenP_nonneg hD 4)

/-- **Theorem 2 (`p = 5`) Master Assembly** (explicitly handling BOTH `G = 0` and `G > 0` branches):
`‖S(T)‖_5 ≤ 1.385484 * ‖D‖_5` (with `1.385484 < √2`). -/
theorem mi09_thm2_p5 {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2IntInputs 5 ST D P Q hST hD hP hQ crossNorm) :
    schattenP hST 5 ≤ (1385484 / 1000000 : ℝ) * schattenP hD 5 := by
  set G := Real.sqrt (schattenP hP 5 * schattenP hQ 5)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hsc := (thm2_scalar_p5 hu0).1
    have hden_pos : 0 < 2 + 30 * u ^ 5 := by positivity
    have hsc' : (1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5 ≤
        (1385484 / 1000000 : ℝ) ^ 5 * (2 + 30 * u ^ 5) := (div_le_iff₀ hden_pos).mp hsc
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ 5 + (G - Real.sqrt (G * crossNorm)) ^ 5 =
        G ^ 5 * ((1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5) := by rw [hrt]; ring
    have hden_eq : 2 * G ^ 5 + ((2 : ℝ) ^ 5 - 2) * crossNorm ^ 5 = G ^ 5 * (2 + 30 * u ^ 5) := by
      rw [hGu]; ring
    have hpow : (2 * schattenP hST 5) ^ 5 ≤ ((1385484 / 1000000 : ℝ) * (2 *
      schattenP hD 5)) ^ 5 := by
      have h1 := hIn.num_king_2003
      have h2 := hIn.den_word_expansion
      change (2 * schattenP hST 5) ^ 5 ≤ (G + Real.sqrt (G * crossNorm)) ^ 5 +
        (G - Real.sqrt (G * crossNorm)) ^ 5 at h1
      change 2 * G ^ 5 + ((2 : ℝ) ^ 5 - 2) * crossNorm ^ 5 ≤ (2 * schattenP hD 5) ^ 5 at h2
      rw [hnum_eq] at h1; rw [hden_eq] at h2
      have hG5 : 0 ≤ G ^ 5 := pow_nonneg hGpos.le 5
      have hM0 : 0 ≤ (1385484 / 1000000 : ℝ) ^ 5 := by positivity
      calc (2 * schattenP hST 5) ^ 5
          ≤ G ^ 5 * ((1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5) := h1
        _ ≤ G ^ 5 * ((1385484 / 1000000 : ℝ) ^ 5 * (2 + 30 * u ^ 5)) :=
            mul_le_mul_of_nonneg_left hsc' hG5
        _ = (1385484 / 1000000 : ℝ) ^ 5 * (G ^ 5 * (2 + 30 * u ^ 5)) := by ring
        _ ≤ (1385484 / 1000000 : ℝ) ^ 5 * (2 * schattenP hD 5) ^ 5 :=
            mul_le_mul_of_nonneg_left h2 hM0
        _ = ((1385484 / 1000000 : ℝ) * (2 * schattenP hD 5)) ^ 5 := (mul_pow _ _ 5).symm
    have hlin := le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (schattenP_nonneg hD 5))) hpow
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    have h0 : schattenP hST 5 = 0 := by
      have hz := hIn.zero_branch (by simpa using hGzero)
      simpa using hz
    rw [h0]
    exact mul_nonneg (by norm_num) (schattenP_nonneg hD 5)

/-- **Theorem 2 (`p ∈ [1.54073, 2)`) Master Assembly** (explicit `G = 0` branch):
Strictly beats Zhang's `2^{1 - 1/p}` whenever `D ≠ 0` (and holds with `≤` universally). -/
theorem mi09_thm2_lt2_strict_beats_zhang {p : ℝ} (hp1 : (154073 / 100000 : ℝ) ≤ p)
    {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2Lt2Inputs p ST D P Q hST hD hP hQ crossNorm)
    (hDpos : 0 < schattenP hD p) :
    schattenP hST p < 2 ^ (1 - 1 / p) * schattenP hD p := by
  have hp_pos : 0 < p := by linarith
  set G := Real.sqrt (schattenP hP p * schattenP hQ p)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hu1 : u ≤ 1 := (div_le_one hGpos).mpr hIn.cross_le_G
    have hsc := thm2_scalar_lt2_beats_zhang hp1 hu0 hu1
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have h1 := hIn.num_mccarthy_clarkson
    have h2 := hIn.den_king_2003
    change (2 * schattenP hST p) ^ p ≤ 2 * (G ^ p + G ^ (p / 2) * crossNorm ^ (p / 2)) at h1
    change (G + crossNorm) ^ p + (G - crossNorm) ^ p ≤ (2 * schattenP hD p) ^ p at h2
    have hnum_eq : 2 * (G ^ p + G ^ (p / 2) * crossNorm ^ (p / 2)) =
        G ^ p * (2 * (1 + u ^ (p / 2))) := by
      rw [hGu, Real.mul_rpow hGpos.le hu0, ← mul_assoc, ← Real.rpow_add hGpos, add_halves]; ring
    have hden_eq : (G + crossNorm) ^ p + (G - crossNorm) ^ p =
        G ^ p * ((1 + u) ^ p + (1 - u) ^ p) := by
      rw [hGu, show G + G * u = G * (1 + u) by ring, show G - G * u = G * (1 - u) by ring,
          Real.mul_rpow hGpos.le (by linarith), Real.mul_rpow hGpos.le (by linarith)]; ring
    rw [hnum_eq] at h1; rw [hden_eq] at h2
    have hGp_pos : 0 < G ^ p := Real.rpow_pos_of_pos hGpos p
    have hdu_pos : 0 < (1 + u) ^ p + (1 - u) ^ p := by
      have : 0 < (1 + u) ^ p := Real.rpow_pos_of_pos (by linarith) p
      have : 0 ≤ (1 - u) ^ p := Real.rpow_nonneg (by linarith) p
      linarith
    have hlt_pow : 2 * (1 + u ^ (p / 2)) < 2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hsc hp_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (1 - 1 / p) * p = p - 1 by field_simp [hp_pos.ne']] at hpow
      exact (div_lt_iff₀ hdu_pos).mp hpow
    have htot : (2 * schattenP hST p) ^ p < (2 ^ (1 - 1 / p) * (2 * schattenP hD p)) ^ p := by
      have hrhs_eq : (2 ^ (1 - 1 / p) * (2 * schattenP hD p)) ^ p =
          (2 : ℝ) ^ (p - 1) * (2 * schattenP hD p) ^ p := by
        rw [Real.mul_rpow (by positivity) (by linarith),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (1 - 1 / p) * p = p - 1 by field_simp [hp_pos.ne']]
      calc (2 * schattenP hST p) ^ p
          ≤ G ^ p * (2 * (1 + u ^ (p / 2))) := h1
        _ < G ^ p * (2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p)) :=
            mul_lt_mul_of_pos_left hlt_pow hGp_pos
        _ = 2 ^ (p - 1) * (G ^ p * ((1 + u) ^ p + (1 - u) ^ p)) := by ring
        _ ≤ 2 ^ (p - 1) * (2 * schattenP hD p) ^ p :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 ^ (1 - 1 / p) * (2 * schattenP hD p)) ^ p := hrhs_eq.symm
    have hST0 : 0 ≤ 2 * schattenP hST p := mul_nonneg (by norm_num) (schattenP_nonneg hST p)
    have hlin := Real.rpow_lt_rpow (Real.rpow_nonneg hST0 p) htot (one_div_pos.mpr hp_pos)
    rw [← Real.rpow_mul hST0, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hlin
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    rw [hIn.zero_branch hGzero]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hDpos

/-- **Theorem 2 (`p ∈ [2, 3.6276]`) Master Assembly** (explicit `G = 0` branch):
Strictly beats Zhang's `√2` whenever `D ≠ 0`. -/
theorem mi09_thm2_gt2_strict_beats_zhang {p : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 9069 / 2500)
    {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2Gt2Inputs p ST D P Q hST hD hP hQ crossNorm)
    (hDpos : 0 < schattenP hD p) :
    schattenP hST p < Real.sqrt 2 * schattenP hD p := by
  have hp_pos : 0 < p := by linarith
  set G := Real.sqrt (schattenP hP p * schattenP hQ p)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hu1 : u ≤ 1 := (div_le_one hGpos).mpr hIn.cross_le_G
    have hsc := thm2_scalar_gt2_beats_zhang hp2 hp_hi hu0 hu1
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have h1 := hIn.num_king_2003
    have h2 := hIn.den_pinching_mccarthy
    have h3 := hIn.den_bhatia_kittaneh
    change (2 * schattenP hST p) ^ p ≤
      (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p at h1
    change 2 * G ^ p + 2 * crossNorm ^ p ≤ (2 * schattenP hD p) ^ p at h2
    have hST_le : 2 * schattenP hST p ≤ G * ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 /
      p) := by
      have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p =
          G ^ p * ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) := by
        rw [hrt, show G + G * Real.sqrt u = G * (1 + Real.sqrt u) by ring,
            show G - G * Real.sqrt u = G * (1 - Real.sqrt u) by ring,
            Real.mul_rpow hGpos.le (by positivity),
            Real.mul_rpow hGpos.le (by linarith [Real.sqrt_le_one.mpr hu1])]; ring
      rw [hnum_eq] at h1
      have hnum_nn : 0 ≤ (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p :=
        add_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hu1)) _)
      have hST0 : 0 ≤ 2 * schattenP hST p := mul_nonneg (by norm_num) (schattenP_nonneg hST p)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hST0 p) h1 (one_div_nonneg.mpr hp_pos.le)
      rw [← Real.rpow_mul hST0,
          mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) hnum_nn,
          ← Real.rpow_mul hGpos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hD_ge1 : G * (2 + 2 * u ^ p) ^ (1 / p) ≤ 2 * schattenP hD p := by
      have hden_eq : 2 * G ^ p + 2 * crossNorm ^ p = G ^ p * (2 + 2 * u ^ p) := by
        rw [hGu, Real.mul_rpow hGpos.le hu0]; ring
      rw [hden_eq] at h2
      have hpow := Real.rpow_le_rpow (by positivity) h2 (one_div_nonneg.mpr hp_pos.le)
      rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hGpos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hD_ge2 : G * (2 * u) ≤ 2 * schattenP hD p := by
      have : G * (2 * u) = 2 * crossNorm := by rw [hGu]; ring
      linarith
    have hD_ge : G * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) ≤ 2 * schattenP hD p := by
      rw [mul_max_of_nonneg _ _ hGpos.le]; exact max_le hD_ge1 hD_ge2
    have hmax_pos : 0 < max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
    have hsc' : ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) <
        Real.sqrt 2 * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) :=
      (div_lt_iff₀ hmax_pos).mp hsc
    have hstep : 2 * schattenP hST p < Real.sqrt 2 * (2 * schattenP hD p) := by
      calc 2 * schattenP hST p
          ≤ G * ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) := hST_le
        _ < G * (Real.sqrt 2 * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u)) :=
            mul_lt_mul_of_pos_left hsc' hGpos
        _ = Real.sqrt 2 * (G * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u)) := by ring
        _ ≤ Real.sqrt 2 * (2 * schattenP hD p) :=
            mul_le_mul_of_nonneg_left hD_ge (Real.sqrt_nonneg 2)
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    rw [hIn.zero_branch hGzero]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hDpos

end MasterTheorem2

end MI09.Upper

end

end Papers.mi09_schatten_p_triangle
