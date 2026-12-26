module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Inequality and Sub-Pate Permanental Domination for
Rank-One Diagonal Block Matrices Across All m >= 1, k >= 3",
Hexagon 2612.01706v1 (2026), https://hexagonmath.org/2612.01706v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-ext-d-rank1-lean/tree/f59da80a598ec68b4962a5c892969840927b6f9f
-/

public import Papers.marcus_ext_d_rank1.BernsteinRayCertsD

/-!
# Exact Analytic Bridges and Master Scalar Gap Theorems
-/

namespace Papers.marcus_ext_d_rank1

@[expose] public section

open scoped BigOperators
open Real Set

namespace ExtensionD


/-! ### Section 4: Exact Analytic Bridges & Master Scalar Gap Theorems (`k ≥ 4`, `k = 3`, `k = 2`,
All `k ≥ 2`) -/

/-- Exact factor `r(y) / (1 + r(y)) = y^2 / (y^2 + y + 1)`. -/
lemma rOfY_div_one_add {y : ℝ} (hy : 0 < y) :
    rOfY y / (1 + rOfY y) = y ^ 2 / (y ^ 2 + y + 1) := by
  unfold rOfY
  have h1 : (1 + y : ℝ) ≠ 0 := by linarith
  have h2 : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [h1, h2]; ring

lemma one_div_one_add_rOfY {y : ℝ} (hy : 0 < y) :
    1 / (1 + rOfY y) = (1 + y) / (y ^ 2 + y + 1) := by
  unfold rOfY
  have h1 : (1 + y : ℝ) ≠ 0 := by linarith
  have h2 : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [h1, h2]; ring

lemma t0Smooth_div {k : ℕ} {y : ℝ} (hy : 0 < y) :
    t0Smooth k y / (1 + (k : ℝ) * y) = 1 / y := by
  unfold t0Smooth
  have h1 : (1 + (k : ℝ) * y : ℝ) ≠ 0 := by positivity
  field_simp [hy.ne', h1]

/-- Combinatorial falling-factorial bound `k! / ((k - j)! * k^j) ≤ 1` for `j ≤ k`. -/
lemma descFactorial_div_pow_le_one {k j : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k) :
    (k.factorial : ℝ) / (((k - j).factorial : ℝ) * (k : ℝ) ^ j) ≤ 1 := by
  have hnat : k.factorial ≤ (k - j).factorial * k ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : k - j = (k - (j + 1)) + 1 := by omega
      have hfac : (k - j).factorial = (k - j) * (k - (j + 1)).factorial := by
        conv_lhs => rw [h1]
        rw [Nat.factorial_succ, ← h1]
      have hle_k : k - j ≤ k := Nat.sub_le k j
      calc k.factorial
          ≤ (k - j).factorial * k ^ j := ih (by omega)
        _ = (k - j) * (k - (j + 1)).factorial * k ^ j := by rw [hfac]
        _ ≤ k * (k - (j + 1)).factorial * k ^ j :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle_k)
        _ = (k - (j + 1)).factorial * k ^ (j + 1) := by rw [pow_succ']; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((k - j).factorial : ℝ) * (k : ℝ) ^ j := by
    have : (0 : ℝ) < ((k - j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  rw [div_le_one hden_pos]
  exact_mod_cast hnat

/-- For all `k ≥ 1` and `y > 0`, `0 < ZK(ky, t0Smooth k y) < 1 + ky`. -/
theorem Z_k_smooth_bounds {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    0 < ZK k ((k : ℝ) * y) (t0Smooth k y) ∧
    ZK k ((k : ℝ) * y) (t0Smooth k y) < 1 + (k : ℝ) * y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < (k : ℝ) * y := mul_pos hk_pos hy
  have h1x : (0 : ℝ) < 1 + (k : ℝ) * y := by linarith
  have hs0 : t0Smooth k y / (1 + (k : ℝ) * y) = 1 / y := t0Smooth_div hy
  unfold ZK
  rw [hs0]
  set S : ℝ := ∑ j ∈ Finset.Icc 1 k, (k.factorial : ℝ) / (((k - j).factorial : ℝ) *
    (t0Smooth k y) ^ j)
  have hS_nn : 0 ≤ S := by
    refine Finset.sum_nonneg fun j _ => ?_
    have ht0 : 0 < t0Smooth k y := by unfold t0Smooth; positivity
    have hfac : (0 : ℝ) < ((k - j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hS_lt : S < (k : ℝ) * y := by
    set q : ℝ := (k : ℝ) * y / (1 + (k : ℝ) * y)
    have hq0 : 0 < q := div_pos hx_pos h1x
    have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one h1x]; linarith
    have hterm_le : ∀ j ∈ Finset.Icc 1 k,
        (k.factorial : ℝ) / (((k - j).factorial : ℝ) * (t0Smooth k y) ^ j) ≤ q ^ j := by
      intro j hj
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hrew : (k.factorial : ℝ) / (((k - j).factorial : ℝ) * (t0Smooth k y) ^ j) =
          ((k.factorial : ℝ) / (((k - j).factorial : ℝ) * (k : ℝ) ^ j)) * q ^ j := by
        unfold t0Smooth; dsimp [q]
        have hfac : ((k - j).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        rw [div_pow, div_pow, mul_pow]
        field_simp [hy.ne', h1x.ne', hk_pos.ne', hfac]
      rw [hrew]
      have h1 := descFactorial_div_pow_le_one hk hjk
      have hq_nn : 0 ≤ q ^ j := by positivity
      nlinarith
    have hsum_le : S ≤ ∑ j ∈ Finset.Icc 1 k, q ^ j := Finset.sum_le_sum hterm_le
    have hgeom : ∑ j ∈ Finset.Icc 1 k, q ^ j = q * (1 - q ^ k) / (1 - q) := by
      have hshift : ∑ j ∈ Finset.Icc 1 k, q ^ j = ∑ i ∈ Finset.range k, q * q ^ i := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
      rw [hshift, ← Finset.mul_sum, geom_sum_eq hq1.ne]
      have hne1 : q - 1 ≠ 0 := by linarith
      have hne2 : 1 - q ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    have hq_div : q / (1 - q) = (k : ℝ) * y := by
      dsimp [q]; field_simp [h1x.ne']; ring
    have hlt_geom : q * (1 - q ^ k) / (1 - q) < (k : ℝ) * y := by
      rw [← hq_div]
      have hqk : 0 < q ^ k := by positivity
      have hnum : q * (1 - q ^ k) < q := by nlinarith
      exact div_lt_div_of_pos_right hnum (by linarith)
    linarith
  have hexp_pos : 0 < Real.exp (-(1 / y)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-(1 / y)) < 1 := by
    have h1y : 0 < 1 / y := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · have : (k : ℝ) * y * Real.exp (-(1 / y)) < (k : ℝ) * y := by nlinarith
    nlinarith
  · nlinarith

/-- For all `k ≥ 1` and `y > 0`, `BK(k, y) < gK(k, y, t0Smooth k y)`. -/
theorem B_k_lt_g_k_smooth {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    BK (k : ℝ) y < gK k y (t0Smooth k y) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ := Z_k_smooth_bounds hk hy
  have hlog : Real.log (ZK k ((k : ℝ) * y) (t0Smooth k y)) < Real.log (1 + (k : ℝ) * y) :=
    Real.log_lt_log hZ.1 hZ.2
  unfold BK gK PhiK DFn
  rw [t0Smooth_div hy]
  have halg :
      (k : ℝ) * y * (1 - Real.exp (-(1 / y))) + (k : ℝ) * E1 (1 / y) -
        ((k : ℝ) * y - Real.log (1 + (k : ℝ) * y)) * ((1 + y) / (y ^ 2 + y + 1)) -
        Real.log (1 + (k : ℝ) * y) =
      (k : ℝ) * (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y)) -
        (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + (k : ℝ) * y) := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    field_simp [hq]; ring
  have hdiv : ((k : ℝ) * y - Real.log (1 + (k : ℝ) * y)) / (1 + rOfY y) =
      ((k : ℝ) * y - Real.log (1 + (k : ℝ) * y)) * ((1 + y) / (y ^ 2 + y + 1)) := by
    rw [div_eq_mul_one_div, one_div_one_add_rOfY hy]
  rw [hdiv]
  linarith

/-- Derivative `∂BK / ∂k = dBK k y`. -/
lemma hasDerivAt_B_k {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => BK t y) (dBK k y) k := by
  unfold BK dBK
  have h1 : HasDerivAt (fun t : ℝ => t * (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) +
    E1 (1 / y)))
      (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y)) k := by
    simpa using (hasDerivAt_id k).mul_const (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) +
      E1 (1 / y))
  have h1ky : (1 + k * y : ℝ) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t * y)) (y / (1 + k * y)) k := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t * y) y k := by
      simpa using ((hasDerivAt_id k).mul_const y).const_add 1
    exact hlin.log h1ky
  have h2 := hlog.const_mul (y ^ 2 / (y ^ 2 + y + 1))
  convert h1.sub h2 using 1
  have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [hq, h1ky]; ring

/-- Monotonicity of `dBK` in `k`: for `4 ≤ k` and `y > 0`, `dBK 4 y ≤ dBK k y`. -/
lemma dB_k_ge_dB_4 {k y : ℝ} (hk : 4 ≤ k) (hy : 0 < y) : dBK 4 y ≤ dBK k y := by
  unfold dBK
  have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by positivity
  have h4y : (1 + 4 * y : ℝ) ≠ 0 := by positivity
  have hky : (1 + k * y : ℝ) ≠ 0 := by positivity
  have hfrac : 4 / (1 + 4 * y) ≤ k / (1 + k * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrew4 : 4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y)) =
      (y ^ 4 / (y ^ 2 + y + 1)) * (4 / (1 + 4 * y)) := by field_simp [hq, h4y]
  have hrewk : k * y ^ 4 / ((y ^ 2 + y + 1) * (1 + k * y)) =
      (y ^ 4 / (y ^ 2 + y + 1)) * (k / (1 + k * y)) := by field_simp [hq, hky]
  rw [hrew4, hrewk]
  have hc : 0 ≤ y ^ 4 / (y ^ 2 + y + 1) := by positivity
  nlinarith

/-- Helper upper bounds on `y * e^{-1/y} - E₁(1/y)` via Padé and small-`s`. -/
lemma ye_sub_E1_lt_pade3 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < expNegUb6Fn (1 / y) * (y - padeR3 (1 / y)) := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_exp_mul_padeR3 hs
  have hexp := exp_neg_lt_expNegUb hs 6
  have hdiff_pos : 0 < y - padeR3 (1 / y) := by
    unfold padeR3
    have h1 : (1 / y) ^ 3 + 9 * (1 / y) ^ 2 + 18 * (1 / y) + 6 ≠ 0 := by positivity
    have hEq : y - ((1 / y) ^ 2 + 8 * (1 / y) + 11) / ((1 / y) ^ 3 + 9 * (1 / y) ^ 2 + 18 * (1 /
      y) + 6) =
        y * (6 * y ^ 3 + 7 * y ^ 2 + y) / (6 * y ^ 3 + 18 * y ^ 2 + 9 * y + 1) := by
      field_simp [hy.ne', h1]; ring
    rw [hEq]; positivity
  have h1 : y * Real.exp (-(1 / y)) - E1 (1 / y) < Real.exp (-(1 / y)) * (y - padeR3 (1 / y)) := by
    linarith
  have h2 : Real.exp (-(1 / y)) * (y - padeR3 (1 / y)) <
    expNegUb6Fn (1 / y) * (y - padeR3 (1 / y)) :=
    mul_lt_mul_of_pos_right hexp hdiff_pos
  linarith

lemma ye_sub_E1_lt_pade5_8 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < expNegUb8Fn (1 / y) * (y - padeR5 (1 / y)) := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_exp_mul_padeR5 hs
  have hexp := exp_neg_lt_expNegUb hs 8
  have hdiff_pos : 0 < y - padeR5 (1 / y) := by
    unfold padeR5
    have h1 : (1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 /
      y) + 120 ≠ 0 := by
      positivity
    have hEq : y - ((1 / y) ^ 4 + 24 * (1 / y) ^ 3 + 177 * (1 / y) ^ 2 + 444 * (1 / y) + 274) /
        ((1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 / y) +
        120) =
        y * (120 * y ^ 5 + 326 * y ^ 4 + 156 * y ^ 3 + 23 * y ^ 2 + y) /
          (120 * y ^ 5 + 600 * y ^ 4 + 600 * y ^ 3 + 200 * y ^ 2 + 25 * y + 1) := by
      field_simp [hy.ne', h1]; ring
    rw [hEq]; positivity
  have h1 : y * Real.exp (-(1 / y)) - E1 (1 / y) < Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) := by
    linarith
  have h2 : Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) <
    expNegUb8Fn (1 / y) * (y - padeR5 (1 / y)) :=
    mul_lt_mul_of_pos_right hexp hdiff_pos
  linarith

lemma ye_sub_E1_lt_pade5_10 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < expNegUb10Fn (1 / y) * (y - padeR5 (1 / y)) := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_exp_mul_padeR5 hs
  have hexp := exp_neg_lt_expNegUb hs 10
  have hdiff_pos : 0 < y - padeR5 (1 / y) := by
    unfold padeR5
    have h1 : (1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 /
      y) + 120 ≠ 0 := by
      positivity
    have hEq : y - ((1 / y) ^ 4 + 24 * (1 / y) ^ 3 + 177 * (1 / y) ^ 2 + 444 * (1 / y) + 274) /
        ((1 / y) ^ 5 + 25 * (1 / y) ^ 4 + 200 * (1 / y) ^ 3 + 600 * (1 / y) ^ 2 + 600 * (1 / y) +
        120) =
        y * (120 * y ^ 5 + 326 * y ^ 4 + 156 * y ^ 3 + 23 * y ^ 2 + y) /
          (120 * y ^ 5 + 600 * y ^ 4 + 600 * y ^ 3 + 200 * y ^ 2 + 25 * y + 1) := by
      field_simp [hy.ne', h1]; ring
    rw [hEq]; positivity
  have h1 : y * Real.exp (-(1 / y)) - E1 (1 / y) < Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) := by
    linarith
  have h2 : Real.exp (-(1 / y)) * (y - padeR5 (1 / y)) <
    expNegUb10Fn (1 / y) * (y - padeR5 (1 / y)) :=
    mul_lt_mul_of_pos_right hexp hdiff_pos
  linarith

lemma ye_sub_E1_lt_small2 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < yeSmall2Fn (1 / y) - Real.log y := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_smalls_order2 hs
  have hexp := exp_neg_lt_even2 hs
  have hlog : Real.log (1 / y) = -Real.log y := by rw [one_div, Real.log_inv]
  rw [hlog] at hE
  unfold yeSmall2Fn
  have hy_eq : (1 - 1 / y + (1 / y) ^ 2 / 2) / (1 / y) = y * (1 - 1 / y + (1 / y) ^ 2 / 2) := by
    field_simp [hy.ne']
  rw [hy_eq]
  have hm : y * Real.exp (-(1 / y)) < y * (1 - 1 / y + (1 / y) ^ 2 / 2) :=
    mul_lt_mul_of_pos_left hexp hy
  linarith

lemma ye_sub_E1_lt_small4 {y : ℝ} (hy : 0 < y) :
    y * Real.exp (-(1 / y)) - E1 (1 / y) < yeSmall4Fn (1 / y) - Real.log y := by
  have hs : 0 < 1 / y := by positivity
  have hE := E1_gt_smalls_order4 hs
  have hexp := exp_neg_lt_even4 hs
  have hlog : Real.log (1 / y) = -Real.log y := by rw [one_div, Real.log_inv]
  rw [hlog] at hE
  unfold yeSmall4Fn
  have hy_eq : (1 - 1 / y + (1 / y) ^ 2 / 2 - (1 / y) ^ 3 / 6 + (1 / y) ^ 4 / 24) / (1 / y) =
      y * (1 - 1 / y + (1 / y) ^ 2 / 2 - (1 / y) ^ 3 / 6 + (1 / y) ^ 4 / 24) := by
    field_simp [hy.ne']
  rw [hy_eq]
  have hm : y * Real.exp (-(1 / y)) < y * (1 - 1 / y + (1 / y) ^ 2 / 2 - (1 / y) ^ 3 / 6 + (1 /
    y) ^ 4 / 24) :=
    mul_lt_mul_of_pos_left hexp hy
  linarith

/-! #### Regime 1a (`dBK/dk ≥ dB_4 > 0`) & Regime 1b (`k ≥ 4`) Master Theorems -/

theorem regime1a_dB4_pos {y : ℝ} (hy : 0 < y) : 0 < dBK 4 y := by
  unfold dBK
  by_cases h2 : y ≤ 2
  · have hc := cert_01_1a_0_2 hy h2
    have he := ye_sub_E1_lt_pade3 hy
    linarith
  · push Not at h2
    by_cases h4 : y ≤ 4
    · have hc := cert_02_1a_2_4 (le_of_lt h2) h4
      have he := ye_sub_E1_lt_small2 hy
      have hlog : 6931 / 10000 + logLb2 ((y - 2) / 2) < Real.log y := by
        have hmul : Real.log y = Real.log 2 + Real.log (1 + (y - 2) / 2) := by
          rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
        rw [hmul]
        have h1 := log_two_gt
        have h2' := log_one_add_ge_logLb2 (u := (y - 2) / 2) (by linarith)
        linarith
      linarith
    · push Not at h4
      have hc := cert_03_1a_4_oo (le_of_lt h4)
      have he := ye_sub_E1_lt_small2 hy
      have hlog : 13862 / 10000 < Real.log y :=
        lt_of_lt_of_le log_four_gt (Real.log_le_log (by norm_num) (le_of_lt h4))
      linarith

theorem regime1a_B_k_ge_B_4 {k : ℕ} (hk : 4 ≤ k) {y : ℝ} (hy : 0 < y) :
    BK 4 y ≤ BK (k : ℝ) y := by
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmono : MonotoneOn (fun t : ℝ => BK t y) (Ici 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 4)
    · exact fun t ht => (hasDerivAt_B_k
      (by linarith [mem_Ici.mp ht]) hy).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hasDerivAt_B_k
        (by linarith [mem_Ioi.mp ht]) hy).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht4 : (4 : ℝ) ≤ t := le_of_lt (mem_Ioi.mp ht)
      rw [(hasDerivAt_B_k (by linarith) hy).deriv]
      exact le_of_lt (lt_of_lt_of_le (regime1a_dB4_pos hy) (dB_k_ge_dB_4 ht4 hy))
  exact hmono self_mem_Ici hk_r hk_r

theorem regime1b_B4_gt_rhs {y : ℝ} (hy : 0 < y) : rhsTarget y < BK 4 y := by
  unfold rhsTarget BK
  have hr_pos : 0 < rOfY y := by unfold rOfY; positivity
  have hq_pos : 0 < y ^ 2 / (y ^ 2 + y + 1) := by positivity
  by_cases h1 : y ≤ 1 / 2
  · have hc := cert_05_1b_0_half hy h1
    have he := ye_sub_E1_lt_pade3 hy
    have hl1 := log_one_add_lt_logUb2 (u := 4 * y) (by linarith)
    have hl2 := log_one_add_lt_logUb0 (u := rOfY y ^ 2) (by positivity)
    unfold logUb0 at hl2
    have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
        (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (4 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
    linarith
  · push Not at h1
    by_cases h2 : y ≤ 2
    · have hc : 0 < (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn (1 / y) * (y - padeR5 (1 /
      y)))) -
          ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (4 * y))) - ((1 / 2 : ℝ) * logUb2 (rOfY y ^ 2))) := by
        by_cases h11 : y ≤ 1
        · exact cert_06_1b_half_1 (le_of_lt h1) h11
        · exact cert_07_1b_1_2 (le_of_lt (not_le.mp h11)) h2
      have he := ye_sub_E1_lt_pade5_8 hy
      have hl1 := log_one_add_lt_logUb2 (u := 4 * y) (by linarith)
      have hl2 := log_one_add_lt_logUb2 (u := rOfY y ^ 2) (by positivity)
      have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
          (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (4 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
      linarith
    · push Not at h2
      have hy2_gt : 1 + rOfY y ^ 2 < y ^ 2 := by
        have h := cert_04_lemma_y2_gt_1_add_r2 (le_of_lt h2); linarith
      have hrhs_lt : (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2) < Real.log y := by
        have h := Real.log_lt_log (by positivity) hy2_gt
        rw [Real.log_pow] at h; push_cast at h; linarith
      have hlog4y : Real.log (1 + 4 * y) < Real.log y + 13863 / 10000 + 1 / (4 * y) := by
        have hmul : Real.log (1 + 4 * y) = Real.log y + Real.log 4 + Real.log (1 + 1 / (4 *
          y)) := by
          rw [← Real.log_mul hy.ne' (by norm_num), ← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [hy.ne']; ring
        rw [hmul]
        have h4 := log_four_lt
        have hu := log_one_add_lt_logUb0 (u := 1 / (4 * y)) (by positivity)
        unfold logUb0 at hu; linarith
      have hc3_pos : 0 < 3 - y ^ 2 / (y ^ 2 + y + 1) := by
        have hq : 0 < y ^ 2 + y + 1 := by positivity
        rw [sub_pos, div_lt_iff₀ hq]; nlinarith
      by_cases h8 : y ≤ 8
      · have hc : 0 < (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn (1 / y)) +
            ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 ((y - 2) / 2)))) -
            ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) := by
          by_cases h4 : y ≤ 4
          · exact cert_08_1b_2_4 (le_of_lt h2) h4
          · exact cert_09_1b_4_8 (le_of_lt (not_le.mp h4)) h8
        have he := ye_sub_E1_lt_small4 hy
        have hlogy : 6931 / 10000 + logLb2 ((y - 2) / 2) < Real.log y := by
          have hmul : Real.log y = Real.log 2 + Real.log (1 + (y - 2) / 2) := by
            rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
          rw [hmul]
          have h1 := log_two_gt
          have h2' := log_one_add_ge_logLb2 (u := (y - 2) / 2) (by linarith)
          linarith
        have hm1 : (3 - y ^ 2 / (y ^ 2 + y + 1)) * (6931 / 10000 + logLb2 ((y - 2) / 2)) <
            (3 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc3_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 13863 / 10000 + 1 / (4 * y)) :=
          mul_lt_mul_of_pos_left hlog4y hq_pos
        linarith
      · push Not at h8
        have hc := cert_10_1b_8_oo (le_of_lt h8)
        have he := ye_sub_E1_lt_small2 hy
        have hlogy : 20794 / 10000 < Real.log y :=
          lt_of_lt_of_le log_eight_gt (Real.log_le_log (by norm_num) (le_of_lt h8))
        have hm1 : (3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000) <
            (3 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc3_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 4 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 13863 / 10000 + 1 / (4 * y)) :=
          mul_lt_mul_of_pos_left hlog4y hq_pos
        linarith

/-- **Regime 1 Master Theorem (`k ≥ 4`):** for all `k ≥ 4` and all `y > 0`,
    `(1/2) log(1 + r(y)^2) < gK(k, y, t0Smooth k y)`. -/
theorem scalar_gap_kge4 {k : ℕ} (hk : 4 ≤ k) {y : ℝ} (hy : 0 < y) :
    rhsTarget y < gK k y (t0Smooth k y) := by
  have h1 := regime1b_B4_gt_rhs hy
  have h2 := regime1a_B_k_ge_B_4 hk hy
  have h3 := B_k_lt_g_k_smooth (by omega : 1 ≤ k) hy
  linarith

/-! #### Regime 2 (`k = 3`, Exact `Z_3` & `Δ₃`) Master Theorem -/

lemma Z_3_smooth_eq {y : ℝ} (hy : 0 < y) :
    ZK 3 ((3 : ℝ) * y) (t0Smooth 3 y) = (1 + 3 * y) * (1 - Real.exp (-(1 / y)) * Delta3 y) := by
  unfold ZK t0Smooth Delta3
  have h1 : (1 + 3 * y : ℝ) ≠ 0 := by positivity
  have hs0 : (1 + 3 * y) / y / (1 + 3 * y) = 1 / y := by
    field_simp [hy.ne', h1]
  have hsum : ∑ j ∈ Finset.Icc 1 3, ((3 : ℕ).factorial : ℝ) / ((((3 - j : ℕ).factorial : ℝ)) * ((1 +
    (3 : ℕ) * y) / y) ^ j) =
      6 / (2 * ((1 + 3 * y) / y)) + 6 / (1 * ((1 + 3 * y) / y) ^ 2) + 6 / (1 * ((1 + 3 * y) /
        y) ^ 3) := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Nat.factorial]
    ring
  rw [hsum]
  push_cast
  rw [hs0]
  field_simp [hy.ne', h1]
  ring

theorem scalar_gap_k3 {y : ℝ} (hy : 0 < y) : rhsTarget y < gK 3 y (t0Smooth 3 y) := by
  have hZ3 : ZK 3 ((3 : ℝ) * y) (t0Smooth 3 y) = (1 + 3 * y) * (1 - Real.exp (-(1 / y)) *
    Delta3 y) :=
    Z_3_smooth_eq hy
  have hD_pos : 0 < Delta3 y := cert_11_lemma_Delta3_pos hy
  have hD_lt1 : Delta3 y < 1 := by have := cert_12_lemma_Delta3_lt_one (le_of_lt hy); linarith
  have hexp_pos : 0 < Real.exp (-(1 / y)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-(1 / y)) < 1 := by
    have h1y : 0 < 1 / y := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  set z : ℝ := Real.exp (-(1 / y)) * Delta3 y
  have hz0 : 0 < z := mul_pos hexp_pos hD_pos
  have hz1 : z < 1 := by dsimp [z]; nlinarith
  have hg3_eq : gK 3 y (t0Smooth 3 y) = BK 3 y - Real.log (1 - z) := by
    unfold gK PhiK DFn BK
    rw [t0Smooth_div hy]
    push_cast
    rw [hZ3, Real.log_mul (by positivity) (by linarith)]
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    have hdiv : (3 * y - Real.log (1 + 3 * y)) / (1 + rOfY y) =
        (3 * y - Real.log (1 + 3 * y)) * ((1 + y) / (y ^ 2 + y + 1)) := by
      rw [div_eq_mul_one_div, one_div_one_add_rOfY hy]
    rw [hdiv]
    field_simp [hq]; ring
  rw [hg3_eq]
  unfold rhsTarget BK
  have hq_pos : 0 < y ^ 2 / (y ^ 2 + y + 1) := by positivity
  by_cases h1 : y ≤ 1 / 2
  · have hc := cert_13_2_0_half hy h1
    have hlogz : 0 < -Real.log (1 - z) := lt_trans hz0 (neg_log_one_sub_gt_1 hz0 hz1)
    have he := ye_sub_E1_lt_pade3 hy
    have hl1 := log_one_add_lt_logUb2 (u := 3 * y) (by linarith)
    have hl2 := log_one_add_lt_logUb0 (u := rOfY y ^ 2) (by unfold rOfY; positivity)
    unfold logUb0 at hl2
    have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
        (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (3 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
    linarith only [hc, hlogz, he, hl2, hmul]
  · push Not at h1
    by_cases h2 : y ≤ 2
    · have hc : 0 < ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn (1 / y) * (y -
      padeR5 (1 / y)))) +
          ((expHalf2Fn (1 / y) * Delta3 y) + ((1 / 2 : ℝ) * ((expHalf2Fn (1 / y) * Delta3 y) *
          (expHalf2Fn (1 / y) * Delta3 y))))) -
          ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (3 * y))) - ((1 / 2 : ℝ) * logUb2 (rOfY y ^ 2))) := by
        by_cases h11 : y ≤ 1
        · exact cert_15_2_half_1 (le_of_lt h1) h11
        · exact cert_16_2_1_2 (le_of_lt (not_le.mp h11)) h2
      have hu_lo : (0 : ℝ) ≤ 1 / (2 * y) := by positivity
      have hu_hi : 1 / (2 * y) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hbase_pos : 0 < 1 - 1 / (2 * y) + (1 / (2 * y)) ^ 2 / 2 - (1 / (2 * y)) ^ 3 / 6 :=
        cert_14_lemma_exp_half_lb hu_lo hu_hi
      have hbase_lt : 1 - 1 / (2 * y) + (1 / (2 * y)) ^ 2 / 2 - (1 / (2 * y)) ^ 3 / 6 <
        Real.exp (-(1 / (2 * y))) :=
        exp_neg_gt_odd3 (by positivity)
      have hrew1 : 1 - 1 / y / 2 + (1 / y) ^ 2 / 8 - (1 / y) ^ 3 / 48 =
          1 - 1 / (2 * y) + (1 / (2 * y)) ^ 2 / 2 - (1 / (2 * y)) ^ 3 / 6 := by
        field_simp [hy.ne']; ring
      have hexp_pos_half : 0 < expHalf2Fn (1 / y) := by
        unfold expHalf2Fn; rw [hrew1]; exact sq_pos_of_pos hbase_pos
      have hexp_lb : expHalf2Fn (1 / y) < Real.exp (-(1 / y)) := by
        unfold expHalf2Fn
        have hrew2 : Real.exp (-(1 / y)) = Real.exp (-(1 / (2 * y))) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; field_simp [hy.ne']; ring
        rw [hrew1, hrew2]
        nlinarith
      set zlb := expHalf2Fn (1 / y) * Delta3 y
      have hzlb_pos : 0 < zlb := mul_pos hexp_pos_half hD_pos
      have hzlb_lt : zlb < z := mul_lt_mul_of_pos_right hexp_lb hD_pos
      have hlogz : zlb + (1 / 2 : ℝ) * (zlb * zlb) < -Real.log (1 - z) := by
        have h1' := neg_log_one_sub_gt_2 hz0 hz1
        nlinarith only [h1', hzlb_pos, hzlb_lt]
      have he := ye_sub_E1_lt_pade5_10 hy
      have hl1 := log_one_add_lt_logUb2 (u := 3 * y) (by linarith)
      have hl2 := log_one_add_lt_logUb2 (u := rOfY y ^ 2) (by unfold rOfY; positivity)
      have hmul : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
          (y ^ 2 / (y ^ 2 + y + 1)) * logUb2 (3 * y) := mul_lt_mul_of_pos_left hl1 hq_pos
      linarith only [hc, hlogz, he, hl2, hmul]
    · push Not at h2
      have hy2_gt : 1 + rOfY y ^ 2 < y ^ 2 := by
        have h := cert_04_lemma_y2_gt_1_add_r2 (le_of_lt h2); linarith only [h]
      have hlog3y : Real.log (1 + 3 * y) < Real.log y + 10987 / 10000 + 1 / (3 * y) := by
        have hmul : Real.log (1 + 3 * y) = Real.log y + Real.log 3 + Real.log (1 + 1 / (3 *
          y)) := by
          rw [← Real.log_mul hy.ne' (by norm_num), ← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [hy.ne']; ring
        rw [hmul]
        have h3 := log_three_lt
        have hu := log_one_add_lt_logUb0 (u := 1 / (3 * y)) (by positivity)
        unfold logUb0 at hu; linarith only [h3, hu]
      have hc2_pos : 0 < 2 - y ^ 2 / (y ^ 2 + y + 1) := by
        have hq : 0 < y ^ 2 + y + 1 := by positivity
        rw [sub_pos, div_lt_iff₀ hq]; nlinarith only [hy]
      by_cases h16 : y ≤ 16
      · have hc : 0 < (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn (1 / y)) +
            (((expOdd3Fn (1 / y) * Delta3 y) + ((1 / 2 : ℝ) * ((expOdd3Fn (1 / y) * Delta3 y) *
            (expOdd3Fn (1 / y) * Delta3 y)))) +
              ((1 / 3 : ℝ) * (((expOdd3Fn (1 / y) * Delta3 y) * (expOdd3Fn (1 / y) * Delta3 y)) *
              (expOdd3Fn (1 / y) * Delta3 y))))) +
            ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2))) +
            ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 ((y - 2) / 2)))) -
            ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) := by
          by_cases h4 : y ≤ 4
          · exact cert_18_2_2_4 (le_of_lt h2) h4
          · by_cases h8 : y ≤ 8
            · exact cert_19_2_4_8 (le_of_lt (not_le.mp h4)) h8
            · exact cert_20_2_8_16 (le_of_lt (not_le.mp h8)) h16
        have hodd_pos : 0 < expOdd3Fn (1 / y) := cert_17_lemma_exp_inv_y_lb (le_of_lt h2)
        have hodd_lt : expOdd3Fn (1 / y) < Real.exp (-(1 / y)) := by
          unfold expOdd3Fn; exact exp_neg_gt_odd3 (by positivity)
        set z3 := expOdd3Fn (1 / y) * Delta3 y
        have hz3_pos : 0 < z3 := mul_pos hodd_pos hD_pos
        have hz3_lt : z3 < z := mul_lt_mul_of_pos_right hodd_lt hD_pos
        have hlogz : z3 + (1 / 2 : ℝ) * (z3 * z3) + (1 / 3 : ℝ) * ((z3 * z3) * z3) <
          -Real.log (1 - z) := by
          have h1' := neg_log_one_sub_gt_3 hz0 hz1
          have hsq : z3 ^ 2 < z ^ 2 := by nlinarith only [hz3_pos, hz3_lt]
          have hcu : z3 ^ 3 < z ^ 3 := by nlinarith only [hz3_pos, hz3_lt, hsq]
          linarith only [h1', hz3_lt, hsq, hcu]
        set dr : ℝ := (y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2
        have hdr0 : 0 < dr := div_pos (by linarith only [hy2_gt]) (by positivity)
        have hdr1 : dr < 1 := by
          dsimp [dr]; rw [div_lt_one (by positivity)]
          have hpos_r : 0 < 1 + rOfY y ^ 2 := by positivity
          linarith only [hpos_r]
        have hrhs_sharp : (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2) <
          Real.log y - (1 / 2 : ℝ) * dr := by
          have h1mr : 1 - dr = (1 + rOfY y ^ 2) / y ^ 2 := by
            dsimp [dr]; field_simp [hy.ne']; ring
          have hlog_eq : Real.log (1 + rOfY y ^ 2) = 2 * Real.log y + Real.log (1 - dr) := by
            rw [h1mr, Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
          have hd_gt := neg_log_one_sub_gt_1 hdr0 hdr1
          linarith only [hlog_eq, hd_gt]
        have he := ye_sub_E1_lt_small4 hy
        have hlogy : 6931 / 10000 + logLb2 ((y - 2) / 2) < Real.log y := by
          have hmul : Real.log y = Real.log 2 + Real.log (1 + (y - 2) / 2) := by
            rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
          rw [hmul]
          have h1' := log_two_gt
          have h2' := log_one_add_ge_logLb2 (u := (y - 2) / 2) (by linarith)
          linarith only [h1', h2']
        have hm1 : (2 - y ^ 2 / (y ^ 2 + y + 1)) * (6931 / 10000 + logLb2 ((y - 2) / 2)) <
            (2 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc2_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 10987 / 10000 + 1 / (3 * y)) :=
          mul_lt_mul_of_pos_left hlog3y hq_pos
        linarith only [hc, hlogz, hrhs_sharp, he, hm1, hm2]
      · push Not at h16
        have hc := cert_21_2_16_oo (le_of_lt h16)
        have hrhs_lt : (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2) < Real.log y := by
          have h := Real.log_lt_log (by positivity) hy2_gt
          rw [Real.log_pow] at h; push_cast at h; linarith only [h]
        have hlogz : (1 - 1 / y) * Delta3 y < -Real.log (1 - z) := by
          have h1' := neg_log_one_sub_gt_1 hz0 hz1
          have hexp1 := exp_neg_gt_one_sub (s := 1 / y) (by positivity)
          have hmul : (1 - 1 / y) * Delta3 y < Real.exp (-(1 / y)) * Delta3 y :=
            mul_lt_mul_of_pos_right hexp1 hD_pos
          linarith only [h1', hmul]
        have he := ye_sub_E1_lt_small2 hy
        have hlogy : 27724 / 10000 < Real.log y := by
          have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
            have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            rw [this, Real.log_pow]; ring
          have hle := Real.log_le_log (by norm_num) (le_of_lt h16)
          linarith only [h16_eq, hle, log_two_gt]
        have hm1 : (2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000) <
            (2 - y ^ 2 / (y ^ 2 + y + 1)) * Real.log y := mul_lt_mul_of_pos_left hlogy hc2_pos
        have hm2 : (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + 3 * y) <
            (y ^ 2 / (y ^ 2 + y + 1)) * (Real.log y + 10987 / 10000 + 1 / (3 * y)) :=
          mul_lt_mul_of_pos_left hlog3y hq_pos
        linarith only [hc, hrhs_lt, hlogz, he, hm1, hm2]

/-! #### Regime 3 (`k = 2`, Magic Cutoff `v = √(1 + 4y) ∈ (1, ∞)`, `Z_2 ≡ 1 + 2y`) Master Theorem -/

lemma magic_identities {v : ℝ} (hv : 1 < v) :
    t0Magic (yOfV v) = 2 / (v - 1) ∧
    t0Magic (yOfV v) / (1 + 2 * yOfV v) = s0OfV v ∧
    ZK 2 (2 * yOfV v) (t0Magic (yOfV v)) = 1 + 2 * yOfV v ∧
    rOfY (yOfV v) / (1 + rOfY (yOfV v)) = rrOfV v ∧
    1 + 2 * yOfV v = (v ^ 2 + 1) / 2 := by
  have hv1 : (v - 1 : ℝ) ≠ 0 := by linarith
  have hv2 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hrad : 1 + 4 * yOfV v = v ^ 2 := by unfold yOfV; ring
  have ht0 : t0Magic (yOfV v) = 2 / (v - 1) := by
    unfold t0Magic; rw [hrad, Real.sqrt_sq (by linarith)]
  have h12y : 1 + 2 * yOfV v = (v ^ 2 + 1) / 2 := by unfold yOfV; ring
  have hs0 : t0Magic (yOfV v) / (1 + 2 * yOfV v) = s0OfV v := by
    rw [ht0, h12y]; unfold s0OfV; field_simp [hv1, hv2]; ring
  have hZ2 : ZK 2 (2 * yOfV v) (t0Magic (yOfV v)) = 1 + 2 * yOfV v := by
    unfold ZK; rw [ht0]
    have hsum : ∑ j ∈ Finset.Icc 1 2, ((2 : ℕ).factorial : ℝ) / (((2 - j).factorial : ℝ) * (2 / (v -
      1)) ^ j) =
        2 * yOfV v := by
      rw [show Finset.Icc 1 2 = {1, 2} by decide]
      unfold yOfV
      simp [Nat.factorial]
      field_simp [hv1]; ring
    rw [hsum, sub_self, mul_zero, add_zero]
  have hrr : rOfY (yOfV v) / (1 + rOfY (yOfV v)) = rrOfV v := by
    have hy_pos : 0 < yOfV v := by unfold yOfV; nlinarith
    rw [rOfY_div_one_add hy_pos]; unfold yOfV rrOfV
    have hq_rew : ((v ^ 2 - 1) / 4) ^ 2 + (v ^ 2 - 1) / 4 + 1 = (v ^ 4 + 2 * v ^ 2 + 13) / 16 := by
      ring
    rw [hq_rew]
    have hq2 : v ^ 4 + 2 * v ^ 2 + 13 ≠ 0 := by positivity
    field_simp [hq2]; ring
  exact ⟨ht0, hs0, hZ2, hrr, h12y⟩

lemma g2_magic_eq {v : ℝ} (hv : 1 < v) :
    gK 2 (yOfV v) (t0Magic (yOfV v)) =
      (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * rrOfV v +
        2 * (E1 (s0OfV v) - yOfV v * Real.exp (-s0OfV v)) := by
  obtain ⟨_, hs0, hZ2, hrr, _⟩ := magic_identities hv
  have hy_pos : 0 < yOfV v := by unfold yOfV; nlinarith
  have hr_pos : 0 < rOfY (yOfV v) := by unfold rOfY; positivity
  unfold gK PhiK DFn
  push_cast
  rw [hs0, hZ2]
  have h1r : 1 - 1 / (1 + rOfY (yOfV v)) = rrOfV v := by
    rw [← hrr]; field_simp [show (1 + rOfY (yOfV v) : ℝ) ≠ 0 by linarith]; ring
  have hdiv : (2 * yOfV v - Real.log (1 + 2 * yOfV v)) / (1 + rOfY (yOfV v)) =
      (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * (1 - rrOfV v) := by
    rw [← h1r]; field_simp [show (1 + rOfY (yOfV v) : ℝ) ≠ 0 by linarith]; ring
  rw [hdiv]; ring

theorem scalar_gap_k2_of_v {v : ℝ} (hv : 1 < v) :
    rhsTarget (yOfV v) < gK 2 (yOfV v) (t0Magic (yOfV v)) := by
  rw [g2_magic_eq hv]
  unfold rhsTarget
  have hy_pos : 0 < yOfV v := by unfold yOfV; nlinarith
  have hr_pos : 0 < rOfY (yOfV v) := by unfold rOfY; positivity
  have hrr_pos : 0 < rrOfV v := by
    unfold rrOfV; exact div_pos (sq_pos_of_pos (by nlinarith)) (by positivity)
  have hs0_pos : 0 < s0OfV v := by unfold s0OfV; apply div_pos (by norm_num) (mul_pos (by linarith)
    (by positivity))
  by_cases h32 : v ≤ 3 / 2
  · have hc := cert_24_3_1_3half hv h32
    have hyR4 : 0 < yOfV v - padeR4 (s0OfV v) := cert_22_lemma_y_gt_R4 hv
    have hE := E1_gt_exp_mul_padeR4 hs0_pos
    have hexp := exp_neg_lt_expNegUb hs0_pos 6
    have hye : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
        expNegUb6Fn (s0OfV v) * (yOfV v - padeR4 (s0OfV v)) := by
      have h1 : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
          Real.exp (-s0OfV v) * (yOfV v - padeR4 (s0OfV v)) := by linarith
      have h2 : Real.exp (-s0OfV v) * (yOfV v - padeR4 (s0OfV v)) <
          expNegUb6Fn (s0OfV v) * (yOfV v - padeR4 (s0OfV v)) := mul_lt_mul_of_pos_right hexp hyR4
      linarith
    have hl1 := log_one_add_lt_logUb2 (u := 2 * yOfV v) (by linarith)
    have hl2 := log_one_add_lt_logUb0 (u := rOfY (yOfV v) ^ 2) (by positivity)
    unfold logUb0 at hl2
    have hmul : (2 * yOfV v - logUb2 (2 * yOfV v)) * rrOfV v <
        (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * rrOfV v :=
      mul_lt_mul_of_pos_right (by linarith) hrr_pos
    linarith
  · push Not at h32
    by_cases h2 : v ≤ 2
    · have hc := cert_25_3_3half_2 (le_of_lt h32) h2
      have hyR5 : 0 < yOfV v - padeR5 (s0OfV v) := cert_23_lemma_y_gt_R5 hv
      have hE := E1_gt_exp_mul_padeR5 hs0_pos
      have hexp := exp_neg_lt_expNegUb hs0_pos 8
      have hye : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
          expNegUb8Fn (s0OfV v) * (yOfV v - padeR5 (s0OfV v)) := by
        have h1 : yOfV v * Real.exp (-s0OfV v) - E1 (s0OfV v) <
            Real.exp (-s0OfV v) * (yOfV v - padeR5 (s0OfV v)) := by linarith
        have h2' : Real.exp (-s0OfV v) * (yOfV v - padeR5 (s0OfV v)) <
            expNegUb8Fn (s0OfV v) * (yOfV v - padeR5 (s0OfV v)) := mul_lt_mul_of_pos_right hexp hyR5
        linarith
      have hl1 := log_one_add_lt_logUb2 (u := 2 * yOfV v) (by linarith)
      have hl2 := log_one_add_lt_logUb2 (u := rOfY (yOfV v) ^ 2) (by positivity)
      have hmul : (2 * yOfV v - logUb2 (2 * yOfV v)) * rrOfV v <
          (2 * yOfV v - Real.log (1 + 2 * yOfV v)) * rrOfV v :=
        mul_lt_mul_of_pos_right (by linarith) hrr_pos
      linarith
    · push Not at h2
      -- On `[2, ∞)`: combine all logs via `d2OfV v ∈ (0, 1)`
      have hd2_pos : 0 < d2OfV v := cert_26_lemma_d2_pos (le_of_lt h2)
      have hd2_lt1 : d2OfV v < 1 := by
        unfold d2OfV; have : 0 < 16 * (1 + rOfY (yOfV v) ^ 2) / (v ^ 2 + 1) ^ 2 := by positivity
        linarith
      have hlogs_eq :
          -2 * Real.log (s0OfV v) - rrOfV v * Real.log (1 + 2 * yOfV v) - (1 / 2 : ℝ) * Real.log (1
          + rOfY (yOfV v) ^ 2) =
          2 * Real.log (v - 1) + (1 - rrOfV v) * Real.log (v ^ 2 + 1) - (2 - rrOfV v) * Real.log 2 -
            (1 / 2 : ℝ) * Real.log (1 - d2OfV v) := by
        have hs0_log : Real.log (s0OfV v) = 2 * Real.log 2 - Real.log (v - 1) - Real.log (v ^ 2 +
          1) := by
          unfold s0OfV
          rw [Real.log_div (by norm_num) (mul_pos (by linarith) (by positivity)).ne',
              Real.log_mul (by linarith) (by positivity)]
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, Real.log_pow]; ring
          linarith
        have h12y_log : Real.log (1 + 2 * yOfV v) = Real.log (v ^ 2 + 1) - Real.log 2 := by
          rw [(magic_identities hv).2.2.2.2, Real.log_div (by positivity) (by norm_num)]
        have hr2_log : Real.log (1 + rOfY (yOfV v) ^ 2) =
            2 * Real.log (v ^ 2 + 1) - 4 * Real.log 2 + Real.log (1 - d2OfV v) := by
          have h1md : 1 - d2OfV v = 16 * (1 + rOfY (yOfV v) ^ 2) / (v ^ 2 + 1) ^ 2 := by
            unfold d2OfV; ring
          rw [h1md, Real.log_div (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),
              Real.log_pow]
          have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
            have : (16 : ℝ) = 2 ^ 4 := by norm_num
            rw [this, Real.log_pow]; ring
          push_cast; linarith
        linear_combination -2 * hs0_log - rrOfV v * h12y_log - (1 / 2 : ℝ) * hr2_log
      have h1_sub_rr_pos : 0 < 1 - rrOfV v := by
        unfold rrOfV; rw [sub_pos, div_lt_one (by positivity)]; nlinarith [sq_nonneg (v ^ 2 - 1)]
      have h2_sub_rr_pos : 0 < 2 - rrOfV v := by linarith only [h1_sub_rr_pos]
      have hlog2_mul : (2 - rrOfV v) * Real.log 2 < (2 - rrOfV v) * (6932 / 10000) :=
        mul_lt_mul_of_pos_left log_two_lt h2_sub_rr_pos
      have hd2_sharp : logLb3 (d2OfV v / (1 - d2OfV v)) < -Real.log (1 - d2OfV v) := by
        have h1 : 1 + d2OfV v / (1 - d2OfV v) = (1 - d2OfV v)⁻¹ := by
          have hne : (1 - d2OfV v : ℝ) ≠ 0 := by linarith only [hd2_lt1]
          field_simp [hne]; ring
        have hlt := log_one_add_gt_logLb3 (u := d2OfV v / (1 -
          d2OfV v)) (div_pos hd2_pos (by linarith only [hd2_lt1]))
        rwa [h1, Real.log_inv] at hlt
      have hd2_poly : d2OfV v + (1 / 2 : ℝ) * (d2OfV v * d2OfV v) < -Real.log (1 - d2OfV v) := by
        have h := neg_log_one_sub_gt_2 hd2_pos hd2_lt1; linarith only [h]
      have he4 : e1Small4Fn (s0OfV v) - yOfV v * expEven4Fn (s0OfV v) <
          E1 (s0OfV v) + Real.log (s0OfV v) - yOfV v * Real.exp (-s0OfV v) := by
        have h1 := E1_gt_smalls_order4 hs0_pos
        have h2' := exp_neg_lt_even4 hs0_pos
        have hm := mul_lt_mul_of_pos_left h2' hy_pos
        unfold e1Small4Fn expEven4Fn; linarith only [h1, hm]
      have he2 : e1Small2Fn (s0OfV v) - yOfV v * expEven2Fn (s0OfV v) <
          E1 (s0OfV v) + Real.log (s0OfV v) - yOfV v * Real.exp (-s0OfV v) := by
        have h1 := E1_gt_smalls_order2 hs0_pos
        have h2' := exp_neg_lt_even2 hs0_pos
        have hm := mul_lt_mul_of_pos_left h2' hy_pos
        unfold e1Small2Fn expEven2Fn; linarith only [h1, hm]
      by_cases h3 : v ≤ 3
      · have hc := cert_27_3_2_3 (le_of_lt h2) h3
        have hlv1 : logLb3 (v - 2) ≤ Real.log (v - 1) := by
          have h := log_one_add_ge_logLb3 (u := v - 2) (by linarith only [h2])
          rwa [show (1 : ℝ) + (v - 2) = v - 1 by ring] at h
        have hlv2 : 16094 / 10000 + logLb3 ((v ^ 2 - 4) / 5) < Real.log (v ^ 2 + 1) := by
          have hmul : Real.log (v ^ 2 + 1) = Real.log 5 + Real.log (1 + (v ^ 2 - 4) / 5) := by
            rw [← Real.log_mul (by norm_num) (by nlinarith only [h2])]; congr 1; ring
          rw [hmul]
          have h5 := log_five_gt
          have hlb := log_one_add_ge_logLb3 (u := (v ^ 2 - 4) / 5) (by nlinarith only [h2])
          linarith only [h5, hlb]
        have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
        linarith only [hc, hlogs_eq, hlog2_mul, hd2_sharp, he4, hlv1, hmul2]
      · push Not at h3
        by_cases h5 : v ≤ 5
        · have hc : 0 < (((((((2 * yOfV v) * rrOfV v) + ((2 : ℝ) * (e1Small4Fn (s0OfV v) - (yOfV v *
          expEven4Fn (s0OfV v))))) -
              ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * logLb3 (d2OfV v / (1 - d2OfV
              v)))) +
              ((2 : ℝ) * ((6931 / 10000 : ℝ) + logLb3 ((v - 3) / 2)))) +
              ((1 - rrOfV v) * ((23025 / 10000 : ℝ) + logLb3 ((v ^ 2 - 9) / 10)))) := by
            by_cases h4 : v ≤ 4
            · exact cert_28_3_3_4 (le_of_lt h3) h4
            · exact cert_29_3_4_5 (le_of_lt (not_le.mp h4)) h5
          have hlv1 : 6931 / 10000 + logLb3 ((v - 3) / 2) < Real.log (v - 1) := by
            have hmul : Real.log (v - 1) = Real.log 2 + Real.log (1 + (v - 3) / 2) := by
              rw [← Real.log_mul (by norm_num) (by linarith only [h3])]; congr 1; ring
            rw [hmul]
            have hlb := log_one_add_ge_logLb3 (u := (v - 3) / 2) (by linarith only [h3])
            linarith only [hlb, log_two_gt]
          have hlv2 : 23025 / 10000 + logLb3 ((v ^ 2 - 9) / 10) < Real.log (v ^ 2 + 1) := by
            have hmul : Real.log (v ^ 2 + 1) = Real.log 10 + Real.log (1 + (v ^ 2 - 9) / 10) := by
              rw [← Real.log_mul (by norm_num) (by nlinarith only [h3])]; congr 1; ring
            rw [hmul]
            have hlb := log_one_add_ge_logLb3 (u := (v ^ 2 - 9) / 10) (by nlinarith only [h3])
            linarith only [hlb, log_ten_gt]
          have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
          linarith only [hc, hlogs_eq, hlog2_mul, hd2_sharp, he4, hlv1, hmul2]
        · push Not at h5
          by_cases h10 : v ≤ 10
          · have hc := cert_30_3_5_10 (le_of_lt h5) h10
            have hlv1 : logLb3 (v - 2) ≤ Real.log (v - 1) := by
              have h := log_one_add_ge_logLb3 (u := v - 2) (by linarith only [h2])
              rwa [show (1 : ℝ) + (v - 2) = v - 1 by ring] at h
            have hlv2 : 16094 / 10000 + logLb3 ((v ^ 2 - 4) / 5) < Real.log (v ^ 2 + 1) := by
              have hmul : Real.log (v ^ 2 + 1) = Real.log 5 + Real.log (1 + (v ^ 2 - 4) / 5) := by
                rw [← Real.log_mul (by norm_num) (by nlinarith only [h2])]; congr 1; ring
              rw [hmul]
              have hlb := log_one_add_ge_logLb3 (u := (v ^ 2 - 4) / 5) (by nlinarith only [h2])
              linarith only [hlb, log_five_gt]
            have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
            linarith only [hc, hlogs_eq, hlog2_mul, hd2_poly, he4, hlv1, hmul2]
          · push Not at h10
            have hc := cert_31_3_10_oo (le_of_lt h10)
            have hlv1 : 43944 / 10000 < 2 * Real.log (v - 1) := by
              have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
                have : (9 : ℝ) = 3 ^ 2 := by norm_num
                rw [this, Real.log_pow]; ring
              have hle := Real.log_le_log (by norm_num) (show (9 : ℝ) ≤
                v - 1 by linarith only [h10])
              linarith only [h9, hle, log_three_gt]
            have hlv2 : 43944 / 10000 < Real.log (v ^ 2 + 1) := by
              have h81 : Real.log (81 : ℝ) = 4 * Real.log 3 := by
                have : (81 : ℝ) = 3 ^ 4 := by norm_num
                rw [this, Real.log_pow]; ring
              have hle := Real.log_le_log (by norm_num) (show (81 : ℝ) ≤
                v ^ 2 + 1 by nlinarith only [h10])
              linarith only [h81, hle, log_three_gt]
            have hmul2 := mul_lt_mul_of_pos_left hlv2 h1_sub_rr_pos
            linarith only [hc, hlogs_eq, hlog2_mul, hd2_poly, he2, hlv1, hmul2]

/-- **Regime 3 Master Theorem (`k = 2`, Magic Cutoff):** for all `y > 0`,
    `(1/2) log(1 + r(y)^2) < gK(2, y, t0Magic y)`. -/
theorem scalar_gap_k2 {y : ℝ} (hy : 0 < y) : rhsTarget y < gK 2 y (t0Magic y) := by
  set v : ℝ := Real.sqrt (1 + 4 * y)
  have hv : 1 < v := by
    dsimp [v]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hy_eq : yOfV v = y := by
    unfold yOfV; dsimp [v]; rw [Real.sq_sqrt (by linarith)]; ring
  have h := scalar_gap_k2_of_v hv
  rwa [hy_eq] at h

/-- Subharmonic slope-jump admissibility: `0 < t0Opt k y ≤ k (1 + ky) / (ky)` for ALL `k ≥ 2, y >
    0`. -/
theorem t0Opt_valid {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    0 < t0Opt k y ∧ t0Opt k y ≤ (k : ℝ) * (1 + (k : ℝ) * y) / ((k : ℝ) * y) := by
  unfold t0Opt
  split_ifs with h2
  · subst h2
    set v : ℝ := Real.sqrt (1 + 4 * y)
    have hv : 1 < v := by dsimp [v]; rw [Real.lt_sqrt (by norm_num)]; linarith
    have hy_eq : yOfV v = y := by unfold yOfV; dsimp [v]; rw [Real.sq_sqrt (by linarith)]; ring
    have ht0 : t0Magic y = 2 / (v - 1) := by rw [← hy_eq]; exact (magic_identities hv).1
    rw [ht0]
    refine ⟨div_pos (by norm_num) (by linarith), ?_⟩
    rw [← hy_eq]; unfold yOfV; push_cast
    have hden : 0 < (2 : ℝ) * ((v ^ 2 - 1) / 4) := by nlinarith
    rw [div_le_div_iff₀ (by linarith) hden]
    nlinarith [sq_nonneg (v - 1)]
  · unfold t0Smooth
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by positivity, ?_⟩
    have hEq : (k : ℝ) * (1 + (k : ℝ) * y) / ((k : ℝ) * y) = (1 + (k : ℝ) * y) / y := by
      field_simp [hk_pos.ne', hy.ne']
    rw [hEq]

/-- **UNIFIED MASTER SCALAR GAP THEOREM (ALL `k ≥ 2`, ALL `y > 0`):**
    `(1/2) log(1 + r(y)^2) < gK(k, y, t0Opt k y)` unconditionally over `ℚ`! -/
theorem scalar_gap_all_kge2 {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    rhsTarget y < gK k y (t0Opt k y) := by
  unfold t0Opt
  by_cases h2 : k = 2
  · subst h2; simpa using scalar_gap_k2 hy
  · simp only [h2, ↓reduceIte]
    by_cases h3 : k = 3
    · subst h3; exact scalar_gap_k3 hy
    · exact scalar_gap_kge4 (by omega) hy

end ExtensionD

end

end Papers.marcus_ext_d_rank1
