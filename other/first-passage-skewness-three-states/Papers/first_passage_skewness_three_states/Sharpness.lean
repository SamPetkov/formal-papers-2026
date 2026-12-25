module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A sharp lower bound for entropy first-passage skewness in a three-state Markov
ring",
Hexagon 2611.00566v1 (2026), https://hexagonmath.org/2611.00566v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/first-passage-skewness-three-states/tree/010e6ca1e68bab62ab75ab7411cd29762554695e
-/

public import Papers.first_passage_skewness_three_states.EndpointReduction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Fixed-affinity sharpness, attaining families, and the exact infimum theorem

This module formalizes Section 6 and the sharp infimum statement of Theorem 1 of
*A sharp lower bound for entropy first-passage skewness in a three-state Markov ring*
(Samuil Petkov), eqs. (8), (61)–(71):

- Exact `n`-stage cumulant normalization reproducing `s(A / n)` (paper eqs. (62)–(63)).
- Exact three-stage attainment by homogeneous rates `u = (e^(A/3), e^(A/3), e^(A/3))`,
  `w = (1, 1, 1)` (paper eq. (37)), including exact homogeneous parameter identification
  at `x₀` (paper eq. (60)).
- Explicit Lipschitz error bound for `N / (V √V)` on positive bounded denominators.
- One-stage limiting family `u = (M, M, e^A)`, `w = (M, M, 1)` in `R_A` (paper eqs. (64)–(67))
  with exact coefficients, `O(1 / M)` convergence to `s(A)`, and `Filter.Tendsto` along `M = n + 1`.
- Two-stage limiting family `u = (M, 2 e^(A/2), e^(A/2))`, `w = (M, 1, 2)` in `R_A`
  (paper eqs. (68)–(71)) with exact coefficients, verification of the limiting analytic
  root `Λ_∞(z)`, `O(1 / M)` convergence to `s(A / 2)`, and `Filter.Tendsto` along `M = n + 1`.
- **Main Infimum Theorems** (`isGLB_skewnessSet` and `sInf_skewnessSet`):
  `inf { S(Q) | Q ∈ R_A } = min {s(A), s(A/2), s(A/3)}` for every `A > 0`.
- Exact rational counterexample (`coarse_outer_region_insufficient`) from `RESULT.md`
  and `verify_identities.py` showing that the coarse positivity/Cauchy constraint
  `Y < X² / 3` alone does not suffice for the lower envelope.
-/

namespace Papers.first_passage_skewness_three_states

@[expose] public section

noncomputable section

namespace FirstPassageSkewness

/-! ### `n`-stage cumulant normalization (paper eqs. (62)–(63)) -/

/-- For any `n ≥ 1` and `p > q_* > 0` with `p / q_* = exp(A / n)`, the `n`-stage
biased-walk cumulant rates `c₁ = (p - q_*)/n`, `c₂ = (p + q_*)/n²`, `c₃ = (p - q_*)/n³`
produce exact skewness `s(A / n)` (paper Section 6). -/
theorem nstage_skewness_eq_branchS {A p q : ℝ} {n : ℕ} (hA : 0 < A) (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) (hratio : p / q = Real.exp (A / (n : ℝ))) :
    let c₁ := (p - q) / (n : ℝ)
    let c₂ := (p + q) / (n : ℝ) ^ 2
    let c₃ := (p - q) / (n : ℝ) ^ 3
    Real.sqrt A * (3 * c₂ ^ 2 - c₁ * c₃) / (Real.sqrt c₁ * (c₂ * Real.sqrt c₂)) =
      branchS (A / (n : ℝ)) := by
  intro c₁ c₂ c₃
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hAn_pos : 0 < A / (n : ℝ) := div_pos hA hn_pos
  have he_gt : 1 < Real.exp (A / (n : ℝ)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hAn_pos
  have hp_eq : p = q * Real.exp (A / (n : ℝ)) := by
    have h := (div_eq_iff hq.ne').mp hratio
    linarith [mul_comm q (Real.exp (A / (n : ℝ)))]
  have hp_gt_q : q < p := by
    rw [hp_eq]
    nlinarith
  have hc1_pos : 0 < c₁ := div_pos (by linarith) hn_pos
  have hc2_pos : 0 < c₂ := div_pos (by linarith) (sq_pos_of_pos hn_pos)
  have hnum_eq : 3 * c₂ ^ 2 - c₁ * c₃ = 2 * (p ^ 2 + 4 * p * q + q ^ 2) / (n : ℝ) ^ 4 := by
    dsimp only [c₁, c₂, c₃]
    rw [div_pow, div_mul_div_comm]
    have h1 : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
    have h2 : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    rw [h1, h2, ← mul_div_assoc, ← sub_div]
    congr 1; ring
  have hnum_pos : 0 < 3 * c₂ ^ 2 - c₁ * c₃ := by
    rw [hnum_eq]
    have hquad : 0 < p ^ 2 + 4 * p * q + q ^ 2 := by
      linarith [sq_nonneg p, sq_nonneg q, mul_pos hp hq]
    exact div_pos (mul_pos two_pos hquad) (pow_pos hn_pos 4)
  have hlhs_pos : 0 < Real.sqrt A * (3 * c₂ ^ 2 - c₁ * c₃) /
      (Real.sqrt c₁ * (c₂ * Real.sqrt c₂)) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr hA) hnum_pos)
      (mul_pos (Real.sqrt_pos.mpr hc1_pos) (mul_pos hc2_pos (Real.sqrt_pos.mpr hc2_pos)))
  apply eq_of_sq_eq_sq_of_nonneg hlhs_pos.le (branchS_pos hAn_pos).le
  set e := Real.exp (A / (n : ℝ))
  have h2e : Real.exp (2 * (A / (n : ℝ))) = e ^ 2 := by
    rw [show 2 * (A / (n : ℝ)) = A / (n : ℝ) + A / (n : ℝ) by ring, Real.exp_add, sq]
  have hrad : 0 < (e - 1) * (1 + e) ^ 3 := mul_pos (by linarith) (pow_pos (by linarith) 3)
  have hrhs_sq : branchS (A / (n : ℝ)) ^ 2 =
      4 * (A / (n : ℝ)) * (1 + 4 * e + e ^ 2) ^ 2 / ((e - 1) * (1 + e) ^ 3) := by
    unfold branchS
    change (2 * Real.sqrt (A / (n : ℝ)) * (1 + 4 * e + Real.exp (2 * (A / (n : ℝ)))) /
      Real.sqrt ((e - 1) * (1 + e) ^ 3)) ^ 2 = _
    rw [h2e, div_pow, mul_pow, mul_pow, Real.sq_sqrt hAn_pos.le, Real.sq_sqrt hrad.le]
    ring
  have hlhs_sq : (Real.sqrt A * (3 * c₂ ^ 2 - c₁ * c₃) /
      (Real.sqrt c₁ * (c₂ * Real.sqrt c₂))) ^ 2 =
      A * (3 * c₂ ^ 2 - c₁ * c₃) ^ 2 / (c₁ * c₂ ^ 3) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le,
      Real.sq_sqrt hc1_pos.le, Real.sq_sqrt hc2_pos.le]
    ring
  rw [hlhs_sq, hrhs_sq, hnum_eq]
  have hden_c : c₁ * c₂ ^ 3 = (p - q) * (p + q) ^ 3 / (n : ℝ) ^ 7 := by
    dsimp only [c₁, c₂]
    rw [div_pow, div_mul_div_comm]
    congr 1; ring
  rw [hden_c, div_pow]
  have hden1 : (p - q) * (p + q) ^ 3 / (n : ℝ) ^ 7 ≠ 0 :=
    (div_pos (mul_pos (by linarith) (pow_pos (by linarith) 3)) (pow_pos hn_pos 7)).ne'
  rw [div_eq_div_iff hden1 hrad.ne']
  apply mul_right_cancel₀ (pow_pos hn_pos 8).ne'
  have hc1 : (2 * (p ^ 2 + 4 * p * q + q ^ 2)) ^ 2 / ((n : ℝ) ^ 4) ^ 2 * (n : ℝ) ^ 8 =
      (2 * (p ^ 2 + 4 * p * q + q ^ 2)) ^ 2 := by
    rw [show ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ 8 by ring, div_mul_cancel₀ _ (pow_pos hn_pos 8).ne']
  have hc2 : (p - q) * (p + q) ^ 3 / (n : ℝ) ^ 7 * (n : ℝ) ^ 7 = (p - q) * (p + q) ^ 3 :=
    div_mul_cancel₀ _ (pow_pos hn_pos 7).ne'
  have hc3 : A / (n : ℝ) * (n : ℝ) = A := div_mul_cancel₀ _ hn_pos.ne'
  calc A * ((2 * (p ^ 2 + 4 * p * q + q ^ 2)) ^ 2 / ((n : ℝ) ^ 4) ^ 2) *
          ((e - 1) * (1 + e) ^ 3) * (n : ℝ) ^ 8
      = A * ((2 * (p ^ 2 + 4 * p * q + q ^ 2)) ^ 2 / ((n : ℝ) ^ 4) ^ 2 * (n : ℝ) ^ 8) *
          ((e - 1) * (1 + e) ^ 3) := by ring
    _ = A * (2 * (p ^ 2 + 4 * p * q + q ^ 2)) ^ 2 * ((e - 1) * (1 + e) ^ 3) := by rw [hc1]
    _ = A * (2 * ((q * e) ^ 2 + 4 * (q * e) * q + q ^ 2)) ^ 2 * ((e - 1) * (1 + e) ^ 3) := by
        rw [hp_eq]
    _ = 4 * A * (1 + 4 * e + e ^ 2) ^ 2 * ((q * e - q) * (q * e + q) ^ 3) := by ring
    _ = 4 * (A / (n : ℝ) * (n : ℝ)) * (1 + 4 * e + e ^ 2) ^ 2 *
          ((p - q) * (p + q) ^ 3) := by rw [hc3, ← hp_eq]
    _ = 4 * (A / (n : ℝ)) * (1 + 4 * e + e ^ 2) ^ 2 *
          ((p - q) * (p + q) ^ 3 / (n : ℝ) ^ 7 * (n : ℝ) ^ 7) * (n : ℝ) := by rw [hc2]; ring
    _ = 4 * (A / (n : ℝ)) * (1 + 4 * e + e ^ 2) ^ 2 *
          ((p - q) * (p + q) ^ 3 / (n : ℝ) ^ 7) * (n : ℝ) ^ 8 := by ring

/-! ### Homogeneous three-stage family attaining `s(A / 3)` (paper eq. (37) & Section 6) -/

/-- Homogeneous three-state ring rates `uᵢ = exp(A / 3)`, `wᵢ = 1` at affinity `A > 0`. -/
def homogeneousRates (A : ℝ) (hA : 0 < A) : RingRates where
  u₀ := Real.exp (A / 3)
  u₁ := Real.exp (A / 3)
  u₂ := Real.exp (A / 3)
  w₀ := 1
  w₁ := 1
  w₂ := 1
  hu₀ := Real.exp_pos _
  hu₁ := Real.exp_pos _
  hu₂ := Real.exp_pos _
  hw₀ := zero_lt_one
  hw₁ := zero_lt_one
  hw₂ := zero_lt_one
  hU_gt_V := by
    have he : 1 < Real.exp (A / 3) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have h1 : 1 < Real.exp (A / 3) * Real.exp (A / 3) := by nlinarith
    have h2 : 1 < Real.exp (A / 3) * Real.exp (A / 3) * Real.exp (A / 3) := by nlinarith
    linarith

theorem homogeneousRates_affinity {A : ℝ} (hA : 0 < A) :
    (homogeneousRates A hA).affinity = A := by
  unfold RingRates.affinity RingRates.U RingRates.V homogeneousRates
  simp only [mul_one, div_one]
  rw [← Real.exp_add, ← Real.exp_add, Real.log_exp]
  ring

/-- Homogeneous three-stage characteristic root identity. -/
lemma homogeneous_charpoly_root (p q t : ℝ) (ht : t ≠ 0) :
    let h := p * (t - 1) + q * (1 / t - 1)
    h ^ 3 + 3 * (p + q) * h ^ 2 + 3 * (p ^ 2 + p * q + q ^ 2) * h -
      p ^ 3 * (t ^ 3 - 1) - q ^ 3 * (1 / t ^ 3 - 1) = 0 := by
  intro h
  dsimp only [h]
  apply mul_right_cancel₀ (pow_ne_zero 3 ht)
  have h1 : 1 / t * t = 1 := div_mul_cancel₀ _ ht
  have h3 : 1 / t ^ 3 * t ^ 3 = 1 := div_mul_cancel₀ _ (pow_ne_zero 3 ht)
  calc ((p * (t - 1) + q * (1 / t - 1)) ^ 3 +
          3 * (p + q) * (p * (t - 1) + q * (1 / t - 1)) ^ 2 +
          3 * (p ^ 2 + p * q + q ^ 2) * (p * (t - 1) + q * (1 / t - 1)) -
          p ^ 3 * (t ^ 3 - 1) - q ^ 3 * (1 / t ^ 3 - 1)) * t ^ 3
      = (p * (t - 1) * t + q * (1 / t * t - t)) ^ 3 +
          3 * (p + q) * t * (p * (t - 1) * t + q * (1 / t * t - t)) ^ 2 +
          3 * (p ^ 2 + p * q + q ^ 2) * t ^ 2 * (p * (t - 1) * t + q * (1 / t * t - t)) -
          p ^ 3 * (t ^ 3 - 1) * t ^ 3 - q ^ 3 * (1 / t ^ 3 * t ^ 3 - t ^ 3) := by ring
    _ = (p * (t - 1) * t + q * (1 - t)) ^ 3 +
          3 * (p + q) * t * (p * (t - 1) * t + q * (1 - t)) ^ 2 +
          3 * (p ^ 2 + p * q + q ^ 2) * t ^ 2 * (p * (t - 1) * t + q * (1 - t)) -
          p ^ 3 * (t ^ 3 - 1) * t ^ 3 - q ^ 3 * (1 - t ^ 3) := by rw [h1, h3]
    _ = 0 * t ^ 3 := by ring

/-- Exact three-stage attainment: homogeneous rates realize `s(A / 3)` (paper eq. (37),
`eq:uniform`, & Theorem 1). -/
theorem homogeneousRates_skewness {A : ℝ} (hA : 0 < A) :
    (homogeneousRates A hA).skewness = branchS (A / 3) := by
  set Q := homogeneousRates A hA
  set e := Real.exp (A / 3)
  have he_pos : 0 < e := Real.exp_pos _
  have hQ_a : Q.coeffA = 3 * (e + 1) := by
    unfold RingRates.coeffA; dsimp only [Q, homogeneousRates]; ring
  have hQ_b : Q.coeffB = 3 * (e ^ 2 + e + 1) := by
    unfold RingRates.coeffB; dsimp only [Q, homogeneousRates]; ring
  have hQ_D : Q.D = e ^ 3 - 1 := by
    unfold RingRates.D RingRates.U RingRates.V; dsimp only [Q, homogeneousRates]; ring
  have hQ_C : Q.C = e ^ 3 + 1 := by
    unfold RingRates.C RingRates.U RingRates.V; dsimp only [Q, homogeneousRates]; ring
  have hP : 0 < e ^ 2 + e + 1 := by linarith [sq_nonneg e]
  have hb_ne : 3 * (e ^ 2 + e + 1) ≠ 0 := by linarith
  have hc1 : Q.cycleCumulant1 = (e - 1) / 3 := by
    unfold RingRates.cycleCumulant1
    rw [hQ_D, hQ_b, div_eq_div_iff hb_ne (by linarith : (3 : ℝ) ≠ 0)]
    ring
  have hc2 : Q.cycleCumulant2 = (e + 1) / 9 := by
    unfold RingRates.cycleCumulant2
    rw [hc1, hQ_C, hQ_a, hQ_b, div_eq_div_iff hb_ne (by linarith : (9 : ℝ) ≠ 0)]
    ring
  have hc3 : Q.cycleCumulant3 = (e - 1) / 27 := by
    unfold RingRates.cycleCumulant3
    rw [hc1, hc2, hQ_D, hQ_a, hQ_b, div_eq_div_iff hb_ne (by linarith : (27 : ℝ) ≠ 0)]
    ring
  rw [Q.skewness_eq_cycleCumulant_ratio Q.cycleCumulant2_pos,
    homogeneousRates_affinity hA, hc1, hc2, hc3]
  have h := nstage_skewness_eq_branchS (A := A) (p := e) (q := 1) (n := 3)
    hA (by decide) he_pos zero_lt_one (by rw [div_one, Nat.cast_ofNat])
  dsimp only at h
  rw [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by ring, show (3 : ℝ) ^ 3 = 27 by ring] at h
  exact h

/-- Homogeneous parameter identification at `x₀` (paper eq. (60)). -/
theorem homogeneousRates_param_at_xZero {A : ℝ} (hA : 0 < A) :
    let v := Real.exp (A / 6)
    let k := (v ^ 3 - 1) / (v ^ 3 + 1)
    (homogeneousRates A hA).paramAlpha = alphaOfX (xZero v) ∧
    (homogeneousRates A hA).paramDelta = deltaBound k (xZero v) := by
  intro v k
  set Q := homogeneousRates A hA
  have hv_gt : 1 < v := by
    change 1 < Real.exp (A / 6); rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hv2 : v ^ 2 = Real.exp (A / 3) := by
    change Real.exp (A / 6) ^ 2 = Real.exp (A / 3)
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hP : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
  have hB_poly : 0 < v ^ 4 + v ^ 2 + 1 := by linarith [sq_nonneg (v ^ 2), sq_nonneg v]
  have hv3p : 0 < v ^ 3 + 1 := by linarith [pow_pos (by linarith : 0 < v) 3]
  have hv3m : 0 < v ^ 3 - 1 := by
    have : 0 < (v - 1) * (v ^ 2 + v + 1) := mul_pos (by linarith) hP
    linarith [show v ^ 3 - 1 = (v - 1) * (v ^ 2 + v + 1) by ring]
  have hk0 : 0 < k := div_pos hv3m hv3p
  have hx0_pos : 0 < xZero v := xZero_pos hv_gt
  have hx0_lt : xZero v < 1 / 3 := xZero_lt_one_third hv_gt
  have hQa : Q.coeffA = 3 * (v ^ 2 + 1) := by
    unfold RingRates.coeffA; dsimp only [Q, homogeneousRates]; rw [← hv2]; ring
  have hQb : Q.coeffB = 3 * (v ^ 4 + v ^ 2 + 1) := by
    unfold RingRates.coeffB; dsimp only [Q, homogeneousRates]; rw [← hv2]; ring
  have hQD : Q.D = v ^ 6 - 1 := by
    unfold RingRates.D RingRates.U RingRates.V; dsimp only [Q, homogeneousRates]; rw [← hv2]; ring
  constructor
  · apply eq_of_sq_eq_sq_of_nonneg Q.paramAlpha_pos.le (alphaOfX_pos hx0_pos).le
    unfold RingRates.paramAlpha alphaOfX
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt Q.coeffB_pos.le, Real.sq_sqrt hx0_pos.le,
      hQa, hQb]
    unfold xZero
    have hd1 : 3 * (v ^ 4 + v ^ 2 + 1) ≠ 0 := by linarith
    have hd2 : 2 ^ 2 * ((v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))) ≠ 0 :=
      mul_ne_zero (by norm_num) hx0_pos.ne'
    rw [div_eq_div_iff hd1 hd2]
    apply mul_right_cancel₀ (pow_pos (mul_pos (by linarith : (0 : ℝ) < 3) hP) 2).ne'
    set t := (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))
    have ht : t * (3 * (v ^ 2 + v + 1)) = v ^ 2 - v + 1 :=
      div_mul_cancel₀ _ (mul_pos (by linarith : (0 : ℝ) < 3) hP).ne'
    calc (3 * (v ^ 2 + 1)) ^ 2 * (2 ^ 2 * t) * (3 * (v ^ 2 + v + 1)) ^ 2
        = (3 * (v ^ 2 + 1)) ^ 2 * 4 * (t * (3 * (v ^ 2 + v + 1))) * (3 * (v ^ 2 + v + 1)) := by
          ring
      _ = (3 * (v ^ 2 + 1)) ^ 2 * 4 * (v ^ 2 - v + 1) * (3 * (v ^ 2 + v + 1)) := by rw [ht]
      _ = (3 * (v ^ 2 + v + 1) + 3 * (v ^ 2 - v + 1)) ^ 2 * (3 * (v ^ 4 + v ^ 2 + 1)) := by ring
      _ = (3 * (v ^ 2 + v + 1) + 3 * (t * (3 * (v ^ 2 + v + 1)))) ^ 2 *
            (3 * (v ^ 4 + v ^ 2 + 1)) := by rw [← ht]
      _ = (1 + 3 * t) ^ 2 * (3 * (v ^ 4 + v ^ 2 + 1)) * (3 * (v ^ 2 + v + 1)) ^ 2 := by ring
  · apply eq_of_sq_eq_sq_of_nonneg Q.paramDelta_pos.le
      (deltaBound_pos hk0 hx0_pos (by linarith)).le
    unfold RingRates.paramDelta deltaBound
    rw [div_pow, mul_pow, Real.sq_sqrt Q.coeffB_pos.le, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hx0_pos.le, hQD, hQb]
    unfold xZero
    set t := (v ^ 2 - v + 1) / (3 * (v ^ 2 + v + 1))
    have ht : t * (3 * (v ^ 2 + v + 1)) = v ^ 2 - v + 1 :=
      div_mul_cancel₀ _ (mul_pos (by linarith : (0 : ℝ) < 3) hP).ne'
    have hk_mul : k * (v ^ 3 + 1) = v ^ 3 - 1 := div_mul_cancel₀ _ hv3p.ne'
    have hd1 : (3 * (v ^ 4 + v ^ 2 + 1)) ^ 2 * (3 * (v ^ 4 + v ^ 2 + 1)) ≠ 0 :=
      (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)).ne'
    rw [div_eq_div_iff hd1 (by norm_num : (2 : ℝ) ^ 2 ≠ 0)]
    have hscale : (3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_pos (mul_pos (by linarith : (0 : ℝ) < 3) hP) 3).ne' (sq_pos_of_pos hv3p).ne'
    apply mul_right_cancel₀ hscale
    calc (v ^ 6 - 1) ^ 2 * 2 ^ 2 * ((3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 2)
        = (v ^ 3 - 1) ^ 2 * (v ^ 2 - v + 1) * (3 * (v ^ 2 + v + 1) - (v ^ 2 - v + 1)) ^ 2 *
            ((3 * (v ^ 4 + v ^ 2 + 1)) ^ 2 * (3 * (v ^ 4 + v ^ 2 + 1))) := by ring
      _ = (k * (v ^ 3 + 1)) ^ 2 * (t * (3 * (v ^ 2 + v + 1))) *
            (3 * (v ^ 2 + v + 1) - t * (3 * (v ^ 2 + v + 1))) ^ 2 *
            ((3 * (v ^ 4 + v ^ 2 + 1)) ^ 2 * (3 * (v ^ 4 + v ^ 2 + 1))) := by rw [← hk_mul, ← ht]
      _ = k ^ 2 * t * (1 - t) ^ 2 *
            ((3 * (v ^ 4 + v ^ 2 + 1)) ^ 2 * (3 * (v ^ 4 + v ^ 2 + 1))) *
            ((3 * (v ^ 2 + v + 1)) ^ 3 * (v ^ 3 + 1) ^ 2) := by ring

/-! ### Quantitative Lipschitz bound for `N / (V √V)` -/

/-- Explicit Lipschitz error bound for `(N, V) ↦ N / (V √V)` when `0 < m ≤ V, V₀ ≤ B`. -/
lemma abs_div_mul_sqrt_sub_le {N N₀ V V₀ m B : ℝ}
    (hm : 0 < m) (hVm : m ≤ V) (hV₀m : m ≤ V₀) (hVB : V ≤ B) (hV₀B : V₀ ≤ B) :
    |N / (V * Real.sqrt V) - N₀ / (V₀ * Real.sqrt V₀)| ≤
      |N - N₀| / (m * Real.sqrt m) +
      |N₀| * (3 * B) / (2 * m ^ 3 * Real.sqrt m) * |V - V₀| := by
  have hV : 0 < V := hm.trans_le hVm
  have hV₀ : 0 < V₀ := hm.trans_le hV₀m
  have hB : 0 < B := hV.trans_le hVB
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hsV₀ : 0 < Real.sqrt V₀ := Real.sqrt_pos.mpr hV₀
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hW : 0 < V * Real.sqrt V := mul_pos hV hsV
  have hW₀ : 0 < V₀ * Real.sqrt V₀ := mul_pos hV₀ hsV₀
  have hWm : 0 < m * Real.sqrt m := mul_pos hm hsm
  have hsplit : N / (V * Real.sqrt V) - N₀ / (V₀ * Real.sqrt V₀) =
      (N - N₀) / (V * Real.sqrt V) +
      N₀ * (V₀ * Real.sqrt V₀ - V * Real.sqrt V) / ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀)) := by
    apply mul_right_cancel₀ (mul_pos hW hW₀).ne'
    have hc1 : N / (V * Real.sqrt V) * (V * Real.sqrt V) = N := div_mul_cancel₀ _ hW.ne'
    have hc2 : N₀ / (V₀ * Real.sqrt V₀) * (V₀ * Real.sqrt V₀) = N₀ := div_mul_cancel₀ _ hW₀.ne'
    have hc3 : (N - N₀) / (V * Real.sqrt V) * (V * Real.sqrt V) = N - N₀ := div_mul_cancel₀ _ hW.ne'
    have hc4 : N₀ * (V₀ * Real.sqrt V₀ - V * Real.sqrt V) /
        ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀)) * ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀)) =
        N₀ * (V₀ * Real.sqrt V₀ - V * Real.sqrt V) := div_mul_cancel₀ _ (mul_pos hW hW₀).ne'
    calc (N / (V * Real.sqrt V) - N₀ / (V₀ * Real.sqrt V₀)) *
            ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀))
        = (N / (V * Real.sqrt V) * (V * Real.sqrt V)) * (V₀ * Real.sqrt V₀) -
            (N₀ / (V₀ * Real.sqrt V₀) * (V₀ * Real.sqrt V₀)) * (V * Real.sqrt V) := by ring
      _ = N * (V₀ * Real.sqrt V₀) - N₀ * (V * Real.sqrt V) := by rw [hc1, hc2]
      _ = (N - N₀) * (V₀ * Real.sqrt V₀) + N₀ * (V₀ * Real.sqrt V₀ - V * Real.sqrt V) := by ring
      _ = ((N - N₀) / (V * Real.sqrt V) * (V * Real.sqrt V)) * (V₀ * Real.sqrt V₀) +
            N₀ * (V₀ * Real.sqrt V₀ - V * Real.sqrt V) /
              ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀)) *
              ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀)) := by rw [hc3, hc4]
      _ = ((N - N₀) / (V * Real.sqrt V) +
            N₀ * (V₀ * Real.sqrt V₀ - V * Real.sqrt V) /
              ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀))) *
            ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hW, div_le_div_iff₀ hW hWm]
    have hWm_le : m * Real.sqrt m ≤ V * Real.sqrt V :=
      mul_le_mul hVm (Real.sqrt_le_sqrt hVm) hsm.le hV.le
    exact mul_le_mul_of_nonneg_left hWm_le (abs_nonneg _)
  · have hsum_pos : 0 < Real.sqrt V₀ + Real.sqrt V := add_pos hsV₀ hsV
    have hdiff : V₀ * Real.sqrt V₀ - V * Real.sqrt V =
        (V₀ - V) * (V₀ + Real.sqrt V₀ * Real.sqrt V + V) / (Real.sqrt V₀ + Real.sqrt V) := by
      rw [eq_div_iff hsum_pos.ne']
      calc (V₀ * Real.sqrt V₀ - V * Real.sqrt V) * (Real.sqrt V₀ + Real.sqrt V)
          = V₀ * (Real.sqrt V₀ * Real.sqrt V₀) - V * (Real.sqrt V * Real.sqrt V) +
              (V₀ - V) * (Real.sqrt V₀ * Real.sqrt V) := by ring
        _ = V₀ * V₀ - V * V + (V₀ - V) * (Real.sqrt V₀ * Real.sqrt V) := by
            rw [Real.mul_self_sqrt hV₀.le, Real.mul_self_sqrt hV.le]
        _ = (V₀ - V) * (V₀ + Real.sqrt V₀ * Real.sqrt V + V) := by ring
    have hmid_pos : 0 < V₀ + Real.sqrt V₀ * Real.sqrt V + V := by
      linarith [mul_pos hsV₀ hsV]
    have hmid_le : V₀ + Real.sqrt V₀ * Real.sqrt V + V ≤ 3 * B := by
      have hss : Real.sqrt V₀ * Real.sqrt V ≤ B := by
        calc Real.sqrt V₀ * Real.sqrt V ≤ Real.sqrt B * Real.sqrt B :=
              mul_le_mul (Real.sqrt_le_sqrt hV₀B) (Real.sqrt_le_sqrt hVB) hsV.le hsB.le
          _ = B := Real.mul_self_sqrt hB.le
      linarith
    have hsum_ge : 2 * Real.sqrt m ≤ Real.sqrt V₀ + Real.sqrt V := by
      linarith [Real.sqrt_le_sqrt hV₀m, Real.sqrt_le_sqrt hVm]
    have hWprod_ge : m ^ 3 ≤ (V * Real.sqrt V) * (V₀ * Real.sqrt V₀) := by
      have h1 : m * Real.sqrt m ≤ V * Real.sqrt V :=
        mul_le_mul hVm (Real.sqrt_le_sqrt hVm) hsm.le hV.le
      have h2 : m * Real.sqrt m ≤ V₀ * Real.sqrt V₀ :=
        mul_le_mul hV₀m (Real.sqrt_le_sqrt hV₀m) hsm.le hV₀.le
      have h3 : (m * Real.sqrt m) * (m * Real.sqrt m) ≤
          (V * Real.sqrt V) * (V₀ * Real.sqrt V₀) := mul_le_mul h1 h2 hWm.le hW.le
      have hm3 : (m * Real.sqrt m) * (m * Real.sqrt m) = m ^ 3 := by
        calc (m * Real.sqrt m) * (m * Real.sqrt m)
            = m ^ 2 * (Real.sqrt m * Real.sqrt m) := by ring
          _ = m ^ 2 * m := by rw [Real.mul_self_sqrt hm.le]
          _ = m ^ 3 := by ring
      linarith
    have hden_ge : 2 * m ^ 3 * Real.sqrt m ≤
        (Real.sqrt V₀ + Real.sqrt V) * ((V * Real.sqrt V) * (V₀ * Real.sqrt V₀)) := by
      have h := mul_le_mul hsum_ge hWprod_ge (pow_pos hm 3).le hsum_pos.le
      linarith
    rw [hdiff, abs_div, abs_mul, abs_div, abs_mul, abs_of_pos (mul_pos hW hW₀),
      abs_of_pos hmid_pos, abs_of_pos hsum_pos, abs_sub_comm V₀ V]
    rw [← mul_div_assoc, div_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hsum_pos (mul_pos hW hW₀))
        (mul_pos (mul_pos two_pos (pow_pos hm 3)) hsm)]
    have h1 : |N₀| * (|V - V₀| * (V₀ + Real.sqrt V₀ * Real.sqrt V + V)) ≤
        |N₀| * (3 * B) * |V - V₀| := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid_le (abs_nonneg (V - V₀)))
        (abs_nonneg N₀)
      linarith [show |N₀| * (|V - V₀| * (3 * B)) = |N₀| * (3 * B) * |V - V₀| by ring]
    exact mul_le_mul h1 hden_ge (mul_pos (mul_pos two_pos (pow_pos hm 3)) hsm).le
      (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (abs_nonneg _))

private lemma tendsto_atTop_of_abs_le {f : ℕ → ℝ} {L K : ℝ}
    (hbound : ∀ n : ℕ, |f n - L| ≤ K / ((n : ℝ) + 1)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hK_lt : K < ε * ((n : ℝ) + 1) := by
    have h1 : K / ε < (n : ℝ) + 1 := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith [mul_comm ε ((n : ℝ) + 1)]
  have hdiv_lt : K / ((n : ℝ) + 1) < ε := (div_lt_iff₀ hn1).mpr hK_lt
  exact (hbound n).trans_lt hdiv_lt

/-! ### One-stage limiting family approaching `s(A)` (paper Section 6) -/

/-- One-stage positive finite rate family `u = (M, M, exp A)`, `w = (M, M, 1)` at affinity
`A > 0` (paper eqs. (64)–(65)). -/
def oneStageRates (A : ℝ) (hA : 0 < A) (M : ℝ) (hM : 0 < M) : RingRates where
  u₀ := M
  u₁ := M
  u₂ := Real.exp A
  w₀ := M
  w₁ := M
  w₂ := 1
  hu₀ := hM
  hu₁ := hM
  hu₂ := Real.exp_pos A
  hw₀ := hM
  hw₁ := hM
  hw₂ := zero_lt_one
  hU_gt_V := by
    have he : 1 < Real.exp A := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hA
    have hM2 : 0 < M * M := mul_pos hM hM
    nlinarith

theorem oneStageRates_affinity {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    (oneStageRates A hA M hM).affinity = A := by
  unfold RingRates.affinity RingRates.U RingRates.V oneStageRates
  have hM2 : M * M ≠ 0 := (mul_pos hM hM).ne'
  rw [mul_one, show M * M * Real.exp A = Real.exp A * (M * M) by ring,
    mul_div_cancel_right₀ _ hM2, Real.log_exp]

lemma oneStageRates_coeffs {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    let Q := oneStageRates A hA M hM
    let p := Real.exp A
    Q.U = M ^ 2 * p ∧ Q.V = M ^ 2 ∧ Q.coeffA = 4 * M + p + 1 ∧
    Q.coeffB = 3 * M ^ 2 + 3 * M * (p + 1) := by
  intro Q p
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RingRates.U; dsimp only [Q, p, oneStageRates]; ring
  · unfold RingRates.V; dsimp only [Q, oneStageRates]; ring
  · unfold RingRates.coeffA; dsimp only [Q, p, oneStageRates]; ring
  · unfold RingRates.coeffB; dsimp only [Q, p, oneStageRates]; ring

/-- Quantitative `O(1 / M)` convergence of `oneStageRates` to `s(A)`. -/
theorem oneStageRates_abs_sub_le {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (hM : 0 < M), 1 ≤ M →
      |(oneStageRates A hA M hM).skewness - branchS A| ≤ K / M := by
  set p := Real.exp A
  have hp_gt : 1 < p := by
    change 1 < Real.exp A; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hA
  set c := (p + 1) / (p - 1)
  have hc_gt : 1 < c := by dsimp only [c]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hc_pos : 0 < c := by linarith
  set v := Real.exp (A / 6)
  have hv_gt : 1 < v := by
    change 1 < Real.exp (A / 6); rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hv3_gt : 1 < v ^ 3 := by
    have hP : 0 < v ^ 2 + v + 1 := by linarith [sq_nonneg v]
    have : 0 < (v - 1) * (v ^ 2 + v + 1) := mul_pos (by linarith) hP
    linarith [show v ^ 3 - 1 = (v - 1) * (v ^ 2 + v + 1) by ring]
  set k := (v ^ 3 - 1) / (v ^ 3 + 1)
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  have hk1 : k < 1 := by dsimp only [k]; rw [div_lt_iff₀ (by linarith)]; linarith
  set m := (3 - k ^ 2) / (6 * k)
  have hm_pos : 0 < m := denom_lower_bound_pos hk0 hk1
  set N₀ := 3 * c ^ 2 - 1
  set C_ad := 4 * (p - 1) / 9
  set C_d2 := (p - 1) ^ 2 / 27
  set K := Real.sqrt A * ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
      |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad))
  have hC_ad : 0 ≤ C_ad := by dsimp only [C_ad]; linarith
  have hC_d2 : 0 ≤ C_d2 := div_nonneg (sq_nonneg _) (by linarith)
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K]
    apply mul_nonneg (Real.sqrt_nonneg _)
    apply add_nonneg
    · exact div_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hc_pos.le) hC_ad)
          (mul_nonneg (by linarith) hC_d2))
        (mul_pos hm_pos (Real.sqrt_pos.mpr hm_pos)).le
    · exact mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith))
        (mul_pos (mul_pos two_pos (pow_pos hm_pos 3)) (Real.sqrt_pos.mpr hm_pos)).le)
        (by linarith)
  refine ⟨K, hK_nonneg, fun M hM hM1 => ?_⟩
  set Q := oneStageRates A hA M hM
  have hQA : Q.affinity = A := oneStageRates_affinity hA hM
  have hQc : Q.paramC = c := by rw [Q.paramC_eq_exp_ratio, hQA]
  have hQk : Q.paramK = k := by
    rw [Q.paramK_eq_paramV]
    unfold RingRates.paramV
    rw [hQA]
  have hcoeffs := oneStageRates_coeffs hA hM
  have hMp : 0 < M + p + 1 := by linarith
  have hαδ_eq : Q.paramAlpha * Q.paramDelta =
      (p - 1) * (4 * M + p + 1) / (9 * (M + p + 1) ^ 2) := by
    unfold RingRates.paramAlpha RingRates.paramDelta
    have hb := Q.coeffB_pos
    rw [div_mul_div_comm]
    have hden_b : Real.sqrt Q.coeffB * (Q.coeffB * Real.sqrt Q.coeffB) = Q.coeffB ^ 2 := by
      calc Real.sqrt Q.coeffB * (Q.coeffB * Real.sqrt Q.coeffB)
          = Q.coeffB * (Real.sqrt Q.coeffB * Real.sqrt Q.coeffB) := by ring
        _ = Q.coeffB * Q.coeffB := by rw [Real.mul_self_sqrt hb.le]
        _ = Q.coeffB ^ 2 := (sq _).symm
    rw [hden_b, div_eq_div_iff (pow_pos hb 2).ne' (mul_pos (by linarith) (sq_pos_of_pos hMp)).ne']
    have hQD : Q.D = M ^ 2 * (p - 1) := by unfold RingRates.D; rw [hcoeffs.1, hcoeffs.2.1]; ring
    rw [hQD, hcoeffs.2.2.1, hcoeffs.2.2.2]; ring
  have hδ2_eq : Q.paramDelta ^ 2 = M * (p - 1) ^ 2 / (27 * (M + p + 1) ^ 3) := by
    unfold RingRates.paramDelta
    have hb := Q.coeffB_pos
    rw [div_pow, mul_pow, Real.sq_sqrt hb.le,
      div_eq_div_iff (mul_pos (sq_pos_of_pos hb) hb).ne'
        (mul_pos (by linarith) (pow_pos hMp 3)).ne']
    have hQD : Q.D = M ^ 2 * (p - 1) := by unfold RingRates.D; rw [hcoeffs.1, hcoeffs.2.1]; ring
    rw [hQD, hcoeffs.2.2.2]; ring
  have hαδ_pos : 0 < Q.paramAlpha * Q.paramDelta := mul_pos Q.paramAlpha_pos Q.paramDelta_pos
  have hαδ_le : Q.paramAlpha * Q.paramDelta ≤ C_ad / M := by
    rw [hαδ_eq]
    dsimp only [C_ad]
    rw [div_div,
      div_le_div_iff₀ (mul_pos (by linarith) (sq_pos_of_pos hMp)) (mul_pos (by linarith) hM)]
    have hdiff : 4 * (p - 1) * (9 * (M + p + 1) ^ 2) - (p - 1) * (4 * M + p + 1) * (9 * M) =
        9 * (p - 1) * (7 * M * (p + 1) + 4 * (p + 1) ^ 2) := by ring
    have hpos : 0 < 9 * (p - 1) * (7 * M * (p + 1) + 4 * (p + 1) ^ 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
    linarith
  have hδ2_le : Q.paramDelta ^ 2 ≤ C_d2 / M := by
    rw [hδ2_eq]
    dsimp only [C_d2]
    rw [div_div, div_le_div_iff₀ (mul_pos (by linarith) (pow_pos hMp 3)) (mul_pos (by linarith) hM)]
    have hM2_le : M ^ 2 ≤ (M + p + 1) ^ 3 := by
      have h1 : M ≤ M + p + 1 := by linarith
      have h2 : M ^ 2 ≤ (M + p + 1) ^ 2 := by
        rw [sq, sq]; exact mul_le_mul h1 h1 hM.le hMp.le
      have hMp1 : 1 ≤ M + p + 1 := by linarith
      have h3 : (M + p + 1) ^ 2 ≤ (M + p + 1) ^ 3 := by
        have h := mul_le_mul_of_nonneg_left hMp1 (sq_nonneg (M + p + 1))
        linarith [show (M + p + 1) ^ 2 * (M + p + 1) = (M + p + 1) ^ 3 by ring]
      exact h2.trans h3
    have h := mul_le_mul_of_nonneg_left hM2_le
      (mul_pos (by linarith : (0 : ℝ) < 27) (sq_pos_of_pos (by linarith : 0 < p - 1))).le
    linarith [show M * (p - 1) ^ 2 * (27 * M) = 27 * (p - 1) ^ 2 * M ^ 2 by ring,
      show (p - 1) ^ 2 * (27 * (M + p + 1) ^ 3) = 27 * (p - 1) ^ 2 * (M + p + 1) ^ 3 by ring]
  have hVm : m ≤ c - 2 * Q.paramAlpha * Q.paramDelta := by
    rw [← hQc]; have h := Q.paramDenom_ge_lower_bound; rw [hQk] at h; exact h
  have hVc : c - 2 * Q.paramAlpha * Q.paramDelta ≤ c := by rw [mul_assoc 2]; linarith
  have hV₀m : m ≤ c := hVm.trans hVc
  have hS0 : branchS A = Real.sqrt A * (N₀ / (c * Real.sqrt c)) := by
    have h0 := objectiveF_zero_eq_branchS_div_sqrt Q
    rw [hQA, hQc] at h0
    unfold objectiveF at h0
    rw [show 3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * 0 + 6 * 0 ^ 2 = N₀ by dsimp only [N₀]; ring,
      show c - 2 * Q.paramAlpha * 0 = c by ring] at h0
    have hsA := (Real.sqrt_pos.mpr hA).ne'
    rw [h0, mul_comm, div_mul_cancel₀ _ hsA]
  have hSQ : Q.skewness = Real.sqrt A *
      ((3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) /
        ((c - 2 * Q.paramAlpha * Q.paramDelta) *
          Real.sqrt (c - 2 * Q.paramAlpha * Q.paramDelta))) := by
    unfold RingRates.skewness objectiveF
    rw [hQA, hQc]
  rw [hSQ, hS0, ← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hA)]
  have hlip := abs_div_mul_sqrt_sub_le (N := 3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta +
      6 * Q.paramDelta ^ 2) (N₀ := N₀) (V := c - 2 * Q.paramAlpha * Q.paramDelta) (V₀ := c)
      hm_pos hVm hV₀m hVc le_rfl
  have hN_abs :
      |(3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) - N₀| ≤
      (6 * c * C_ad + 6 * C_d2) / M := by
    have hsub : (3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) - N₀ =
        -(6 * c * (Q.paramAlpha * Q.paramDelta)) + 6 * Q.paramDelta ^ 2 := by
      dsimp only [N₀]; ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos (mul_pos (mul_pos (by linarith) hc_pos) hαδ_pos),
      abs_of_pos (mul_pos (by linarith) (sq_pos_of_pos Q.paramDelta_pos))]
    have h1 : 6 * c * (Q.paramAlpha * Q.paramDelta) ≤ 6 * c * (C_ad / M) :=
      mul_le_mul_of_nonneg_left hαδ_le (by linarith)
    have h2 : 6 * Q.paramDelta ^ 2 ≤ 6 * (C_d2 / M) :=
      mul_le_mul_of_nonneg_left hδ2_le (by linarith)
    linarith [show 6 * c * (C_ad / M) + 6 * (C_d2 / M) = (6 * c * C_ad + 6 * C_d2) / M by ring]
  have hV_abs : |(c - 2 * Q.paramAlpha * Q.paramDelta) - c| ≤ (2 * C_ad) / M := by
    rw [show (c - 2 * Q.paramAlpha * Q.paramDelta) - c =
          -(2 * (Q.paramAlpha * Q.paramDelta)) by ring,
      abs_neg, abs_of_pos (mul_pos two_pos hαδ_pos)]
    have h := mul_le_mul_of_nonneg_left hαδ_le two_pos.le
    linarith [show 2 * (C_ad / M) = (2 * C_ad) / M by ring]
  have hstep :
      |(3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) /
          ((c - 2 * Q.paramAlpha * Q.paramDelta) *
            Real.sqrt (c - 2 * Q.paramAlpha * Q.paramDelta)) -
        N₀ / (c * Real.sqrt c)| ≤
      ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
        |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M := by
    have ht1 : |(3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) - N₀| /
        (m * Real.sqrt m) ≤ ((6 * c * C_ad + 6 * C_d2) / M) / (m * Real.sqrt m) :=
      div_le_div_of_nonneg_right hN_abs (mul_pos hm_pos (Real.sqrt_pos.mpr hm_pos)).le
    have ht2 : |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) *
        |(c - 2 * Q.paramAlpha * Q.paramDelta) - c| ≤
        |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * ((2 * C_ad) / M) :=
      mul_le_mul_of_nonneg_left hV_abs
        (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith))
          (mul_pos (mul_pos two_pos (pow_pos hm_pos 3)) (Real.sqrt_pos.mpr hm_pos)).le)
    have hcomb := hlip.trans (add_le_add ht1 ht2)
    have heq : ((6 * c * C_ad + 6 * C_d2) / M) / (m * Real.sqrt m) +
        |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * ((2 * C_ad) / M) =
        ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
          |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg A)
  dsimp only [K]
  linarith [show Real.sqrt A * (((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
      |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M) =
      Real.sqrt A * ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
      |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M by ring]

/-- Continuous-parameter approach of `oneStageRates` to `s(A)` as `M → ∞`. -/
theorem oneStageRates_approaches {A : ℝ} (hA : 0 < A) :
    ∀ ε > 0, ∃ M₀ > 0, ∀ (M : ℝ), M₀ ≤ M → ∀ (hM : 0 < M),
      |(oneStageRates A hA M hM).skewness - branchS A| < ε := by
  obtain ⟨K, _, hbound⟩ := oneStageRates_abs_sub_le hA
  intro ε hε
  refine ⟨max 1 (K / ε + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun M hMge hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hMge
  have hMK : K / ε < M := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hMge)
  have hKlt : K < ε * M := by have := (div_lt_iff₀ hε).mp hMK; linarith [mul_comm ε M]
  exact (hbound M hM hM1).trans_lt ((div_lt_iff₀ hM).mpr hKlt)

/-- Sequential `Filter.Tendsto` convergence `S(Q_M) → s(A)` along `M = n + 1`. -/
theorem oneStageRates_tendsto {A : ℝ} (hA : 0 < A) :
    Filter.Tendsto
      (fun n : ℕ => (oneStageRates A hA ((n : ℝ) + 1) (by positivity)).skewness)
      Filter.atTop (nhds (branchS A)) := by
  obtain ⟨K, _, hbound⟩ := oneStageRates_abs_sub_le hA
  exact tendsto_atTop_of_abs_le fun n =>
    hbound ((n : ℝ) + 1) (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])

/-! ### Two-stage limiting family approaching `s(A / 2)` (paper Section 6) -/

/-- Two-stage positive finite rate family `u = (M, 2 exp(A/2), exp(A/2))`, `w = (M, 1, 2)`
at affinity `A > 0` (paper eqs. (68)–(69)). -/
def twoStageRates (A : ℝ) (hA : 0 < A) (M : ℝ) (hM : 0 < M) : RingRates where
  u₀ := M
  u₁ := 2 * Real.exp (A / 2)
  u₂ := Real.exp (A / 2)
  w₀ := M
  w₁ := 1
  w₂ := 2
  hu₀ := hM
  hu₁ := mul_pos two_pos (Real.exp_pos _)
  hu₂ := Real.exp_pos _
  hw₀ := hM
  hw₁ := zero_lt_one
  hw₂ := two_pos
  hU_gt_V := by
    have hr : 1 < Real.exp (A / 2) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hr2 : 1 < Real.exp (A / 2) * Real.exp (A / 2) := by nlinarith
    have h2M : 0 < 2 * M := mul_pos two_pos hM
    nlinarith

theorem twoStageRates_affinity {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    (twoStageRates A hA M hM).affinity = A := by
  unfold RingRates.affinity RingRates.U RingRates.V twoStageRates
  have h2M : 2 * M ≠ 0 := (mul_pos two_pos hM).ne'
  rw [show M * (2 * Real.exp (A / 2)) * Real.exp (A / 2) =
        (Real.exp (A / 2) * Real.exp (A / 2)) * (2 * M) by ring,
      show M * 1 * 2 = 2 * M by ring,
      mul_div_cancel_right₀ _ h2M, ← Real.exp_add, Real.log_exp]
  ring

lemma twoStageRates_coeffs {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    let Q := twoStageRates A hA M hM
    let r := Real.exp (A / 2)
    Q.U = 2 * M * r ^ 2 ∧ Q.V = 2 * M ∧ Q.coeffA = 2 * M + 3 * (r + 1) ∧
    Q.coeffB = 4 * M * (r + 1) + 2 * (r + 1) ^ 2 := by
  intro Q r
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RingRates.U; dsimp only [Q, r, twoStageRates]; ring
  · unfold RingRates.V; dsimp only [Q, twoStageRates]; ring
  · unfold RingRates.coeffA; dsimp only [Q, r, twoStageRates]; ring
  · unfold RingRates.coeffB; dsimp only [Q, r, twoStageRates]; ring

/-- Verification of the limiting two-stage analytic root `Λ_∞(z) = p(e^(z/2)-1) + q(e^(-z/2)-1)`
(paper eqs. (70)–(71)). -/
lemma twoStage_limiting_root (p q z : ℝ) :
    let Λ := p * (Real.exp (z / 2) - 1) + q * (Real.exp (-(z / 2)) - 1)
    Λ ^ 2 + 2 * (p + q) * Λ = p ^ 2 * (Real.exp z - 1) + q ^ 2 * (Real.exp (-z) - 1) := by
  intro Λ
  dsimp only [Λ]
  have h1 : Real.exp (z / 2) ^ 2 = Real.exp z := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(z / 2)) ^ 2 = Real.exp (-z) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (p * (Real.exp (z / 2) - 1) + q * (Real.exp (-(z / 2)) - 1)) ^ 2 +
          2 * (p + q) * (p * (Real.exp (z / 2) - 1) + q * (Real.exp (-(z / 2)) - 1))
      = p ^ 2 * (Real.exp (z / 2) ^ 2 - 1) + q ^ 2 * (Real.exp (-(z / 2)) ^ 2 - 1) +
          2 * p * q * (Real.exp (z / 2) * Real.exp (-(z / 2)) - 1) := by ring
    _ = p ^ 2 * (Real.exp z - 1) + q ^ 2 * (Real.exp (-z) - 1) := by rw [h1, h2, h3]; ring

private lemma twoStageRates_paramAlpha_mul_paramDelta_abs {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    let r := Real.exp (A / 2)
    let k := (r - 1) / (r + 1)
    let Q := twoStageRates A hA M hM
    |Q.paramAlpha * Q.paramDelta - k / 4| ≤ (r - 1) / 8 / M := by
  intro r k Q
  have hr_gt : 1 < r := by
    change 1 < Real.exp (A / 2); rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hcoeffs := twoStageRates_coeffs hA hM
  have h2Mr : 0 < 2 * M + r + 1 := by linarith
  have hαδ_eq : Q.paramAlpha * Q.paramDelta =
      M * (r - 1) * (2 * M + 3 * r + 3) / (2 * (r + 1) * (2 * M + r + 1) ^ 2) := by
    unfold RingRates.paramAlpha RingRates.paramDelta
    have hb := Q.coeffB_pos
    rw [div_mul_div_comm]
    have hden_b : Real.sqrt Q.coeffB * (Q.coeffB * Real.sqrt Q.coeffB) = Q.coeffB ^ 2 := by
      calc Real.sqrt Q.coeffB * (Q.coeffB * Real.sqrt Q.coeffB)
          = Q.coeffB * (Real.sqrt Q.coeffB * Real.sqrt Q.coeffB) := by ring
        _ = Q.coeffB * Q.coeffB := by rw [Real.mul_self_sqrt hb.le]
        _ = Q.coeffB ^ 2 := (sq _).symm
    rw [hden_b, div_eq_div_iff (pow_pos hb 2).ne'
      (mul_pos (mul_pos two_pos (by linarith)) (sq_pos_of_pos h2Mr)).ne']
    have hQD : Q.D = 2 * M * (r ^ 2 - 1) := by unfold RingRates.D; rw [hcoeffs.1, hcoeffs.2.1]; ring
    rw [hQD, hcoeffs.2.2.1, hcoeffs.2.2.2]; ring
  have hαδ_sub_eq : Q.paramAlpha * Q.paramDelta - k / 4 =
      (r - 1) * (2 * M - (r + 1)) / (4 * (2 * M + r + 1) ^ 2) := by
    rw [hαδ_eq]
    dsimp only [k]
    have hd1 : 2 * (r + 1) * (2 * M + r + 1) ^ 2 ≠ 0 :=
      (mul_pos (mul_pos two_pos (by linarith)) (sq_pos_of_pos h2Mr)).ne'
    have hd2 : (r + 1) * 4 ≠ 0 := by linarith
    have hd3 : 4 * (2 * M + r + 1) ^ 2 ≠ 0 := (mul_pos (by linarith) (sq_pos_of_pos h2Mr)).ne'
    rw [div_div, div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    ring
  rw [hαδ_sub_eq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < r - 1),
    abs_of_pos (mul_pos (by linarith : (0 : ℝ) < 4) (sq_pos_of_pos h2Mr))]
  have hmid : |2 * M - (r + 1)| ≤ 2 * M + r + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : (r - 1) * |2 * M - (r + 1)| / (4 * (2 * M + r + 1) ^ 2) ≤
      (r - 1) * (2 * M + r + 1) / (4 * (2 * M + r + 1) ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by linarith))
      (mul_pos (by linarith : (0 : ℝ) < 4) (sq_pos_of_pos h2Mr)).le
  refine h1.trans ?_
  rw [div_div,
    div_le_div_iff₀ (mul_pos (by linarith) (sq_pos_of_pos h2Mr)) (mul_pos (by linarith) hM)]
  have hdiff : (r - 1) * (4 * (2 * M + r + 1) ^ 2) - (r - 1) * (2 * M + r + 1) * (8 * M) =
      4 * (r - 1) * (2 * M + r + 1) * (r + 1) := by ring
  have hpos : 0 < 4 * (r - 1) * (2 * M + r + 1) * (r + 1) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) h2Mr) (by linarith)
  linarith

/-- Quantitative `O(1 / M)` convergence of `twoStageRates` to `s(A / 2)`. -/
theorem twoStageRates_abs_sub_le {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (hM : 0 < M), 1 ≤ M →
      |(twoStageRates A hA M hM).skewness - branchS (A / 2)| ≤ K / M := by
  set r := Real.exp (A / 2)
  have hr_gt : 1 < r := by
    change 1 < Real.exp (A / 2); rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hv3 : Real.exp (A / 6) ^ 3 = r := by
    change Real.exp (A / 6) ^ 3 = Real.exp (A / 2)
    rw [show Real.exp (A / 6) ^ 3 =
        Real.exp (A / 6) * Real.exp (A / 6) * Real.exp (A / 6) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  set k := (r - 1) / (r + 1)
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  have hk1 : k < 1 := by dsimp only [k]; rw [div_lt_iff₀ (by linarith)]; linarith
  set c := (1 + k ^ 2) / (2 * k)
  have hc_pos : 0 < c := div_pos (by positivity) (mul_pos two_pos hk0)
  set m := (3 - k ^ 2) / (6 * k)
  have hm_pos : 0 < m := denom_lower_bound_pos hk0 hk1
  set N₀ := polyN k 0
  set V₀ := polyV k 0
  set C_ad := (r - 1) / 8
  set C_d2 := (r - 1) ^ 2 / (16 * (r + 1))
  set K := Real.sqrt A * ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
      |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad))
  have hC_ad : 0 ≤ C_ad := by dsimp only [C_ad]; linarith
  have hC_d2 : 0 ≤ C_d2 := div_nonneg (sq_nonneg _) (by linarith)
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K]
    apply mul_nonneg (Real.sqrt_nonneg _)
    apply add_nonneg
    · exact div_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hc_pos.le) hC_ad)
          (mul_nonneg (by linarith) hC_d2))
        (mul_pos hm_pos (Real.sqrt_pos.mpr hm_pos)).le
    · exact mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith))
        (mul_pos (mul_pos two_pos (pow_pos hm_pos 3)) (Real.sqrt_pos.mpr hm_pos)).le)
        (by linarith)
  refine ⟨K, hK_nonneg, fun M hM _hM1 => ?_⟩
  set Q := twoStageRates A hA M hM
  have hQA : Q.affinity = A := twoStageRates_affinity hA hM
  have hQk : Q.paramK = k := by
    rw [Q.paramK_eq_paramV]
    unfold RingRates.paramV
    rw [hQA, hv3]
  have hQc : Q.paramC = c := by rw [Q.paramC_eq_of_paramK, hQk]
  have hcoeffs := twoStageRates_coeffs hA hM
  have h2Mr : 0 < 2 * M + r + 1 := by linarith
  have hαδ_abs : |Q.paramAlpha * Q.paramDelta - k / 4| ≤ C_ad / M :=
    twoStageRates_paramAlpha_mul_paramDelta_abs hA hM
  have hδ2_eq : Q.paramDelta ^ 2 =
      M ^ 2 * (r - 1) ^ 2 / (2 * (r + 1) * (2 * M + r + 1) ^ 3) := by
    unfold RingRates.paramDelta
    have hb := Q.coeffB_pos
    rw [div_pow, mul_pow, Real.sq_sqrt hb.le,
      div_eq_div_iff (mul_pos (sq_pos_of_pos hb) hb).ne'
        (mul_pos (mul_pos two_pos (by linarith)) (pow_pos h2Mr 3)).ne']
    have hQD : Q.D = 2 * M * (r ^ 2 - 1) := by unfold RingRates.D; rw [hcoeffs.1, hcoeffs.2.1]; ring
    rw [hQD, hcoeffs.2.2.2]; ring
  have hδ2_le : Q.paramDelta ^ 2 ≤ C_d2 / M := by
    rw [hδ2_eq]
    dsimp only [C_d2]
    rw [div_div, div_le_div_iff₀ (mul_pos (mul_pos two_pos (by linarith)) (pow_pos h2Mr 3))
      (mul_pos (mul_pos (by linarith) (by linarith)) hM)]
    have h8M3_le : 8 * M ^ 3 ≤ (2 * M + r + 1) ^ 3 := by
      have h1 : 2 * M ≤ 2 * M + r + 1 := by linarith
      have h2 : (2 * M) ^ 3 ≤ (2 * M + r + 1) ^ 3 := by
        have hsq : (2 * M) ^ 2 ≤ (2 * M + r + 1) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hfac := mul_le_mul_of_nonneg_left h8M3_le
      (mul_pos (mul_pos two_pos (by linarith : 0 < r + 1))
        (sq_pos_of_pos (by linarith : 0 < r - 1))).le
    linarith [show M ^ 2 * (r - 1) ^ 2 * (16 * (r + 1) * M) =
        2 * (r + 1) * (r - 1) ^ 2 * (8 * M ^ 3) by ring,
      show (r - 1) ^ 2 * (2 * (r + 1) * (2 * M + r + 1) ^ 3) =
        2 * (r + 1) * (r - 1) ^ 2 * (2 * M + r + 1) ^ 3 by ring]
  have hN₀_eq : N₀ = 3 * c ^ 2 - 1 - 6 * c * (k / 4) := by
    dsimp only [N₀, c]
    unfold polyN
    have h4k2 : 4 * k ^ 2 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 2 hk0.ne')
    have h2k : 2 * k ≠ 0 := (mul_pos two_pos hk0).ne'
    rw [div_pow (1 + k ^ 2) (2 * k), div_eq_iff h4k2]
    have hc1 : (1 + k ^ 2) ^ 2 / (2 * k) ^ 2 * (4 * k ^ 2) = (1 + k ^ 2) ^ 2 := by
      rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, div_mul_cancel₀ _ h4k2]
    have hc2 : (1 + k ^ 2) / (2 * k) * (4 * k ^ 2) = (1 + k ^ 2) * (2 * k) := by
      rw [show 4 * k ^ 2 = (2 * k) * (2 * k) by ring, ← mul_assoc, div_mul_cancel₀ _ h2k]
    calc 6 * k ^ 4 * 0 ^ 3 - 3 * k ^ 4 * 0 ^ 2 + 9 * k ^ 2 * 0 ^ 2 - 6 * k ^ 2 * 0 - k ^ 2 + 3
        = 3 * (1 + k ^ 2) ^ 2 - 4 * k ^ 2 - 6 * ((1 + k ^ 2) * (2 * k)) * (k / 4) := by ring
      _ = 3 * ((1 + k ^ 2) ^ 2 / (2 * k) ^ 2 * (4 * k ^ 2)) - 4 * k ^ 2 -
            6 * ((1 + k ^ 2) / (2 * k) * (4 * k ^ 2)) * (k / 4) := by rw [hc1, hc2]
      _ = (3 * ((1 + k ^ 2) ^ 2 / (2 * k) ^ 2) - 1 - 6 * ((1 + k ^ 2) / (2 * k)) * (k / 4)) *
            (4 * k ^ 2) := by ring
  have hV₀_eq : V₀ = c - 2 * (k / 4) := by
    dsimp only [V₀, c]
    unfold polyV
    have h2k : 2 * k ≠ 0 := (mul_pos two_pos hk0).ne'
    rw [div_eq_iff h2k, sub_mul, div_mul_cancel₀ _ h2k]
    ring
  have hVm : m ≤ c - 2 * Q.paramAlpha * Q.paramDelta := by
    rw [← hQc]; have h := Q.paramDenom_ge_lower_bound; rw [hQk] at h; exact h
  have hVc : c - 2 * Q.paramAlpha * Q.paramDelta ≤ c := by
    rw [mul_assoc 2]; linarith [mul_pos Q.paramAlpha_pos Q.paramDelta_pos]
  have hV₀m : m ≤ V₀ := by
    dsimp only [m, V₀]
    unfold polyV
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : 0 ≤ k ^ 3 := pow_nonneg hk0.le 3
    linarith [show (3 * k ^ 2 * 0 ^ 2 - 2 * k ^ 2 * 0 + 1) * (6 * k) - (3 - k ^ 2) * (2 * k) =
        2 * k ^ 3 by ring]
  have hV₀c : V₀ ≤ c := by rw [hV₀_eq]; linarith
  have hS0 : branchS (A / 2) = Real.sqrt A * (N₀ / (V₀ * Real.sqrt V₀)) := by
    have hH := curveH_zero_eq_branchS_half_div_sqrt hA
    dsimp only at hH
    rw [hv3] at hH
    have hsA := (Real.sqrt_pos.mpr hA).ne'
    have hH' : N₀ / (V₀ * Real.sqrt V₀) = branchS (A / 2) / Real.sqrt A := hH
    rw [hH', mul_comm, div_mul_cancel₀ _ hsA]
  have hSQ : Q.skewness = Real.sqrt A *
      ((3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) /
        ((c - 2 * Q.paramAlpha * Q.paramDelta) *
          Real.sqrt (c - 2 * Q.paramAlpha * Q.paramDelta))) := by
    unfold RingRates.skewness objectiveF
    rw [hQA, hQc]
  rw [hSQ, hS0, ← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hA)]
  have hlip := abs_div_mul_sqrt_sub_le (N := 3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta +
      6 * Q.paramDelta ^ 2) (N₀ := N₀) (V := c - 2 * Q.paramAlpha * Q.paramDelta) (V₀ := V₀)
      hm_pos hVm hV₀m hVc hV₀c
  have hN_abs :
      |(3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) - N₀| ≤
      (6 * c * C_ad + 6 * C_d2) / M := by
    have hsub : (3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) - N₀ =
        -(6 * c * (Q.paramAlpha * Q.paramDelta - k / 4)) + 6 * Q.paramDelta ^ 2 := by
      rw [hN₀_eq]; ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (mul_pos (by linarith : (0 : ℝ) < 6) hc_pos),
      abs_of_pos (mul_pos (by linarith) (sq_pos_of_pos Q.paramDelta_pos))]
    have h1 : 6 * c * |Q.paramAlpha * Q.paramDelta - k / 4| ≤ 6 * c * (C_ad / M) :=
      mul_le_mul_of_nonneg_left hαδ_abs (by linarith)
    have h2 : 6 * Q.paramDelta ^ 2 ≤ 6 * (C_d2 / M) :=
      mul_le_mul_of_nonneg_left hδ2_le (by linarith)
    linarith [show 6 * c * (C_ad / M) + 6 * (C_d2 / M) = (6 * c * C_ad + 6 * C_d2) / M by ring]
  have hV_abs : |(c - 2 * Q.paramAlpha * Q.paramDelta) - V₀| ≤ (2 * C_ad) / M := by
    rw [hV₀_eq, show (c - 2 * Q.paramAlpha * Q.paramDelta) - (c - 2 * (k / 4)) =
        -(2 * (Q.paramAlpha * Q.paramDelta - k / 4)) by ring,
      abs_neg, abs_mul, abs_of_pos two_pos]
    have h := mul_le_mul_of_nonneg_left hαδ_abs two_pos.le
    linarith [show 2 * (C_ad / M) = (2 * C_ad) / M by ring]
  have hstep :
      |(3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) /
          ((c - 2 * Q.paramAlpha * Q.paramDelta) *
            Real.sqrt (c - 2 * Q.paramAlpha * Q.paramDelta)) -
        N₀ / (V₀ * Real.sqrt V₀)| ≤
      ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
        |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M := by
    have ht1 : |(3 * c ^ 2 - 1 - 6 * c * Q.paramAlpha * Q.paramDelta + 6 * Q.paramDelta ^ 2) - N₀| /
        (m * Real.sqrt m) ≤ ((6 * c * C_ad + 6 * C_d2) / M) / (m * Real.sqrt m) :=
      div_le_div_of_nonneg_right hN_abs (mul_pos hm_pos (Real.sqrt_pos.mpr hm_pos)).le
    have ht2 : |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) *
        |(c - 2 * Q.paramAlpha * Q.paramDelta) - V₀| ≤
        |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * ((2 * C_ad) / M) :=
      mul_le_mul_of_nonneg_left hV_abs
        (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith))
          (mul_pos (mul_pos two_pos (pow_pos hm_pos 3)) (Real.sqrt_pos.mpr hm_pos)).le)
    have hcomb := hlip.trans (add_le_add ht1 ht2)
    have heq : ((6 * c * C_ad + 6 * C_d2) / M) / (m * Real.sqrt m) +
        |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * ((2 * C_ad) / M) =
        ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
          |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg A)
  dsimp only [K]
  linarith [show Real.sqrt A * (((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
      |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M) =
      Real.sqrt A * ((6 * c * C_ad + 6 * C_d2) / (m * Real.sqrt m) +
      |N₀| * (3 * c) / (2 * m ^ 3 * Real.sqrt m) * (2 * C_ad)) / M by ring]

/-- Continuous-parameter approach of `twoStageRates` to `s(A / 2)` as `M → ∞`. -/
theorem twoStageRates_approaches {A : ℝ} (hA : 0 < A) :
    ∀ ε > 0, ∃ M₀ > 0, ∀ (M : ℝ), M₀ ≤ M → ∀ (hM : 0 < M),
      |(twoStageRates A hA M hM).skewness - branchS (A / 2)| < ε := by
  obtain ⟨K, _, hbound⟩ := twoStageRates_abs_sub_le hA
  intro ε hε
  refine ⟨max 1 (K / ε + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun M hMge hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hMge
  have hMK : K / ε < M := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hMge)
  have hKlt : K < ε * M := by have := (div_lt_iff₀ hε).mp hMK; linarith [mul_comm ε M]
  exact (hbound M hM hM1).trans_lt ((div_lt_iff₀ hM).mpr hKlt)

/-- Sequential `Filter.Tendsto` convergence `S(Q_M) → s(A / 2)` along `M = n + 1`. -/
theorem twoStageRates_tendsto {A : ℝ} (hA : 0 < A) :
    Filter.Tendsto
      (fun n : ℕ => (twoStageRates A hA ((n : ℝ) + 1) (by positivity)).skewness)
      Filter.atTop (nhds (branchS (A / 2))) := by
  obtain ⟨K, _, hbound⟩ := twoStageRates_abs_sub_le hA
  exact tendsto_atTop_of_abs_le fun n =>
    hbound ((n : ℝ) + 1) (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])

/-! ### Exact fixed-affinity infimum theorem (Paper Theorem 1, eq. (8)) -/

/-- Set of skewness values realized by positive finite three-state ring rate matrices at
fixed cycle affinity `A`. -/
def skewnessSet (A : ℝ) : Set ℝ :=
  { y : ℝ | ∃ Q : RingRates, Q.affinity = A ∧ Q.skewness = y }

/-- **Main Theorem (GLB formulation)** (Paper Theorem 1, eq. (8)): for every fixed `A > 0`,
`min {s(A), s(A/2), s(A/3)}` is the greatest lower bound of `{ S(Q) | Q ∈ R_A }`. -/
theorem isGLB_skewnessSet {A : ℝ} (hA : 0 < A) :
    IsGLB (skewnessSet A) (envelope A) := by
  constructor
  · intro y hy
    rcases hy with ⟨Q, hQA, rfl⟩
    rw [← hQA]
    exact skewness_ge_envelope Q
  · intro b hb
    have hb3 : b ≤ branchS (A / 3) :=
      hb ⟨homogeneousRates A hA, homogeneousRates_affinity hA, homogeneousRates_skewness hA⟩
    have hb1 : b ≤ branchS A := by
      by_contra hlt
      have hε : 0 < b - branchS A := by linarith [lt_of_not_ge hlt]
      obtain ⟨M₀, hM₀, hM⟩ := oneStageRates_approaches hA (b - branchS A) hε
      have hnear := hM M₀ le_rfl hM₀
      have hle : b ≤ (oneStageRates A hA M₀ hM₀).skewness :=
        hb ⟨oneStageRates A hA M₀ hM₀, oneStageRates_affinity hA hM₀, rfl⟩
      linarith [(abs_lt.mp hnear).2]
    have hb2 : b ≤ branchS (A / 2) := by
      by_contra hlt
      have hε : 0 < b - branchS (A / 2) := by linarith [lt_of_not_ge hlt]
      obtain ⟨M₀, hM₀, hM⟩ := twoStageRates_approaches hA (b - branchS (A / 2)) hε
      have hnear := hM M₀ le_rfl hM₀
      have hle : b ≤ (twoStageRates A hA M₀ hM₀).skewness :=
        hb ⟨twoStageRates A hA M₀ hM₀, twoStageRates_affinity hA hM₀, rfl⟩
      linarith [(abs_lt.mp hnear).2]
    unfold envelope
    exact le_min hb1 (le_min hb2 hb3)

/-- **Main Theorem (`sInf` formulation)** (Paper Theorem 1, eq. (8)): for every `A > 0`,
`inf_{Q ∈ R_A} S(Q) = min {s(A), s(A/2), s(A/3)}`. -/
theorem sInf_skewnessSet {A : ℝ} (hA : 0 < A) :
    sInf (skewnessSet A) = envelope A :=
  (isGLB_skewnessSet hA).sInf_eq

/-! ### Coarse outer-region counterexample (`RESULT.md` & `verify_identities.py`) -/

/-- Exact rational counterexample showing that positivity (`X, Y > 0`, `c - 2X > 0`) together
with the coarse inequality `Y < X² / 3` does not imply the lower envelope: at `A = 6 log 2`
(`c = 65/63`), the artificial point `(X, Y) = (199/630, 1/1000)` has squared objective
strictly below all three squared branch values. -/
theorem coarse_outer_region_insufficient :
    let c : ℝ := 65 / 63
    let X : ℝ := 199 / 630
    let Y : ℝ := 1 / 1000
    let d : ℝ := c - 2 * X
    let num : ℝ := 3 * c * d - 1 + 6 * Y
    let S2 : ℝ := num ^ 2 / d ^ 3
    let b1 : ℝ := (3 * (65 / 63 : ℝ) ^ 2 - 1) ^ 2 / (1 * (65 / 63 : ℝ) ^ 3)
    let b2 : ℝ := (3 * (9 / 7 : ℝ) ^ 2 - 1) ^ 2 / (2 * (9 / 7 : ℝ) ^ 3)
    let b3 : ℝ := (3 * (5 / 3 : ℝ) ^ 2 - 1) ^ 2 / (3 * (5 / 3 : ℝ) ^ 3)
    0 < X ∧ 0 < Y ∧ Y < X ^ 2 / 3 ∧ 0 < d ∧ 0 < num ∧ S2 < b1 ∧ S2 < b2 ∧ S2 < b3 := by
  dsimp only
  norm_num

end FirstPassageSkewness

end
end

end Papers.first_passage_skewness_three_states
