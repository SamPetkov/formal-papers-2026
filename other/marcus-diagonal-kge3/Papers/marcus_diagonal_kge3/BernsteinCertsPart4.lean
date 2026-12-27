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

public import Papers.marcus_diagonal_kge3.BernsteinCertsPart3

/-!
# Bernstein Certificates (Part 4: Endpoint Certifications and Master Scalar Theorems)
-/

namespace Papers.marcus_diagonal_kge3

@[expose] public section

open scoped BigOperators Topology
open Real Set

namespace MarcusDiagonal

/-! ### Section 4: Exact Rational Endpoint Certifications & Master Scalar Theorems (`k ≥ 3`) -/

lemma xOfR_lambda_mem : (5 / 3 : ℝ) < xOfR (21 / 20) ∧ xOfR (21 / 20) < 42 / 25 := by
  constructor
  · have h1 : xOfR (rOfX (5 / 3)) = 5 / 3 := xOfR_rOfX (by norm_num)
    rw [← h1]
    apply xOfR_strictMonoOn (by unfold rOfX; norm_num) (by norm_num)
    unfold rOfX; norm_num
  · have h2 : xOfR (rOfX (42 / 25)) = 42 / 25 := xOfR_rOfX (by norm_num)
    rw [← h2]
    apply xOfR_strictMonoOn (by norm_num) (by unfold rOfX; norm_num)
    unfold rOfX; norm_num

/-- Exact rational upper bound `ruhpTay (x(21/20)) < ruhpTay (42/25) < 1817/10000`. -/
lemma ruhpTay_at_lambda_lt : ruhpTay (xOfR (21 / 20)) < 1817 / 10000 := by
  have hmono := ruhpTay_strictMono_ge_one (show (1 : ℝ) ≤
    xOfR (21 / 20) by linarith [xOfR_lambda_mem.1])
    (by norm_num : (1 : ℝ) ≤ 42 / 25) xOfR_lambda_mem.2
  have heval : ruhpTay (42 / 25) < 1817 / 10000 := by
    rw [ruhpTay_eq_rat (by norm_num)]
    norm_num
  linarith

/-- Exact rational upper bound `ruhpTay (5/2) < 2978/10000`. -/
lemma ruhpTay_at_five_halves_lt : ruhpTay (5 / 2) < 2978 / 10000 := by
  rw [ruhpTay_eq_rat (by norm_num)]
  norm_num

/-- Auxiliary Piece-3 lower-bound function `F_3(k, α; x)` on `r ≥ 21/20`. -/
noncomputable def f3Fn (k α x : ℝ) : ℝ :=
  (k / 2) * (591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + rOfX x) / (41 / 20)) +
    (647 / 360 : ℝ) * (1 / (1 + rOfX x) - 20 / 41)) -
  α * ruhpTay x -
  (1 / 2 : ℝ) * Real.log (1 + rOfX x ^ 2)

lemma hasDerivAt_f3Fn {k α x : ℝ} (hx : 0 < x) :
    HasDerivAt (f3Fn k α) (dF3Rat k α x) x := by
  unfold f3Fn
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have hr : 0 < rOfX x := by unfold rOfX; positivity
  have h1r : 0 < 1 + rOfX x := by linarith
  have h1r2 : 0 < 1 + rOfX x ^ 2 := by positivity
  have hdr : HasDerivAt rOfX (x * (x + 2) / (1 + x) ^ 2) x := by
    unfold rOfX
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (hnum.div ((hasDerivAt_id x).const_add 1) h1x).congr_deriv (by dsimp only [id]; ring)
  have hlog1 : HasDerivAt (fun t => Real.log ((1 + rOfX t) / (41 / 20)))
      ((1 / (1 + rOfX x)) * (x * (x + 2) / (1 + x) ^ 2)) x := by
    have hq : HasDerivAt (fun t => (1 + rOfX t) / (41 / 20))
        ((x * (x + 2) / (1 + x) ^ 2) / (41 / 20)) x :=
      (hdr.const_add 1).div_const (41 / 20 : ℝ)
    convert hq.log (by positivity) using 1
    field_simp [h1r.ne']
  have hinv1 : HasDerivAt (fun t => 1 / (1 + rOfX t) - 20 / 41)
      ((-1 / (1 + rOfX x) ^ 2) * (x * (x + 2) / (1 + x) ^ 2)) x := by
    have hfun : (fun t : ℝ => 1 / (1 + rOfX t)) = (fun t => (1 + rOfX t)⁻¹) := funext fun t =>
      one_div _
    have h1 : HasDerivAt (fun t => 1 / (1 + rOfX t))
        ((-(x * (x + 2) / (1 + x) ^ 2)) / (1 + rOfX x) ^ 2) x := by
      rw [hfun]
      simpa [Pi.inv_def] using (hdr.const_add 1).inv h1r.ne'
    convert h1.sub_const (20 / 41 : ℝ) using 1; ring
  have hlog2 : HasDerivAt (fun t => Real.log (1 + rOfX t ^ 2))
      ((2 * rOfX x * (x * (x + 2) / (1 + x) ^ 2)) / (1 + rOfX x ^ 2)) x := by
    have hsq : HasDerivAt (fun t => 1 + rOfX t ^ 2) (2 * rOfX x * (x * (x + 2) / (1 + x) ^ 2)) x :=
      by
      convert (hdr.pow 2).const_add 1 using 1; ring
    exact hsq.log h1r2.ne'
  have hpart1 := (((hlog1.const_mul (14 / 9 : ℝ)).const_add (591 / 2000 : ℝ)).add
      (hinv1.const_mul (647 / 360 : ℝ))).const_mul (k / 2)
  have hpart2 := (hasDerivAt_ruhpTay hx).const_mul α
  have hpart3 := hlog2.const_mul (1 / 2 : ℝ)
  convert (hpart1.sub hpart2).sub hpart3 using 1
  unfold dF3Rat
  ring

/-- Endpoint certification #1: `F_4(x(21/20)) > 0`. -/
theorem endpoint_k4_pos : 0 < f3Fn 4 (5 / 6) (xOfR (21 / 20)) := by
  unfold f3Fn
  rw [rOfX_xOfR (by norm_num)]
  have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
  have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
  have h3 : 1 + (21 / 20 : ℝ) ^ 2 = 841 / 400 := by norm_num
  rw [h1, Real.log_one, h2, h3]
  linarith [ruhpTay_at_lambda_lt, log_841_400_lt]

/-- Endpoint certification #2: `F_5(x(21/20)) > 0`. -/
theorem endpoint_k5_pos : 0 < f3Fn 5 (6 / 5) (xOfR (21 / 20)) := by
  unfold f3Fn
  rw [rOfX_xOfR (by norm_num)]
  have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
  have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
  have h3 : 1 + (21 / 20 : ℝ) ^ 2 = 841 / 400 := by norm_num
  rw [h1, Real.log_one, h2, h3]
  linarith [ruhpTay_at_lambda_lt, log_841_400_lt]

/-- Endpoint certification #3: `F_6(x(21/20)) > 0`. -/
theorem endpoint_k6_pos : 0 < f3Fn 6 (21 / 10) (xOfR (21 / 20)) := by
  unfold f3Fn
  rw [rOfX_xOfR (by norm_num)]
  have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
  have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
  have h3 : 1 + (21 / 20 : ℝ) ^ 2 = 841 / 400 := by norm_num
  rw [h1, Real.log_one, h2, h3]
  linarith [ruhpTay_at_lambda_lt, log_841_400_lt]

/-- Endpoint certification #4: `F_3(5/2) > 0`. -/
theorem endpoint_k3_pos : 0 < f3Fn 3 (29 / 100) (5 / 2) := by
  unfold f3Fn rOfX
  have h1 : (1 + (5 / 2 : ℝ) ^ 2 / (1 + 5 / 2)) / (41 / 20) = (39 / 14 : ℝ) / (41 / 20) := by
    norm_num
  have h2 : 1 / (1 + (5 / 2 : ℝ) ^ 2 / (1 + 5 / 2)) - 20 / 41 = 14 / 39 - 20 / 41 := by norm_num
  have h3 : 1 + ((5 / 2 : ℝ) ^ 2 / (1 + 5 / 2)) ^ 2 = 821 / 196 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), h2, h3]
  linarith [ruhpTay_at_five_halves_lt, log_39_14_gt, log_41_20_lt, log_821_196_lt]

/-- Helper connecting the tangent-line lower bound from Pillar 1 to `(k/2) g(r) - α r u h'(x; u)`.
-/
private lemma scalar_gap_of_alpha {k : ℕ} {c α r : ℝ} (hr : 0 < r)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hα : (k : ℝ) * Real.log (1 / c) ≤ α)
    (hmain : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      ((k : ℝ) / 2) * gFn r - α * (r * uOfR r * hDeriv (xOfR r) (uOfR r))) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (k : ℝ) * hFn (uOfR r + c * r * uOfR r) (uOfR r) := by
  have htan := pillar1_tangent_lower_bound hr hc0 hc1
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmul := mul_le_mul_of_nonneg_left htan hk_nn
  have hru_pos : 0 < r * uOfR r * hDeriv (xOfR r) (uOfR r) := by
    have hu0 : 0 < uOfR r := uOfR_pos hr
    have hu1 : uOfR r < 1 := uOfR_lt_one (le_of_lt hr)
    have hx0 : 0 < xOfR r := xOfR_pos hr
    have hux : uOfR r < xOfR r := by
      have := xOfR_eq_u_add_ru (le_of_lt hr)
      have : 0 < r * uOfR r := mul_pos hr hu0
      linarith
    exact mul_pos (mul_pos hr hu0) (hDeriv_pos hx0 hu0 hu1 hux)
  have hα_mul : (k : ℝ) * Real.log (1 / c) * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) ≤
      α * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) :=
    mul_le_mul_of_nonneg_right hα (le_of_lt hru_pos)
  nlinarith

/-- Helper proving `(1/2) log(1 + r^2) < (k/2) g(r) - α r u h'(x; u)` on `0 < r ≤ 21/20`
    from Pieces 1A, 1B, 2A, 2B. -/
private lemma pieces12_bound {k : ℕ} {α r : ℝ} (hr0 : 0 < r) (hrlam : r ≤ 21 / 20)
    (hα_pos : 0 < α)
    (h1A : ∀ {x : ℝ}, 0 < x → x ≤ 1 / 2 →
      0 < ((k : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - α * ruhpEb0 x - rhsTay x)
    (h1B : ∀ {x : ℝ}, (1 / 2 : ℝ) ≤ x → x ≤ 1 →
      0 < ((k : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - α * ruhpTay x - rhsTay x)
    (h2A : ∀ {x : ℝ}, (1 : ℝ) ≤ x → x ≤ 4 / 3 →
      0 < ((k : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - α * ruhpTay x - rhsTanHalf x)
    (h2B : ∀ {x : ℝ}, (4 / 3 : ℝ) ≤ x → x ≤ 42 / 25 →
      0 < ((k : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - α * ruhpTay x - rhsTanOne x) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      ((k : ℝ) / 2) * gFn r - α * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) := by
  set x := xOfR r
  have hx0 : 0 < x := xOfR_pos hr0
  have hrx : rOfX x = r := rOfX_xOfR (le_of_lt hr0)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hx_half : x ≤ 1 / 2
  · have hr_half : r ≤ 1 / 2 := by
      rw [← hrx]; calc rOfX x ≤ rOfX (1 / 2) :=
        rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (by norm_num) hx_half
        _ ≤ 1 / 2 := by unfold rOfX; norm_num
    have hg := zhang_C2 hr0 hr_half
    have hru := ru_hDeriv_lt_ruhpEb0 hx0
    rw [hrx] at hru
    have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTay x := by
      unfold rhsTay; rw [hrx]; linarith [log_one_add_lt_cubic (y := r ^ 2) (sq_pos_of_pos hr0)]
    have hp := h1A hx0 hx_half; rw [hrx] at hp
    have h1 := mul_lt_mul_of_pos_left hru hα_pos
    have h2 : ((k : ℝ) / 2) * ((9 / 10 : ℝ) * (r / (1 + r)) ^ 2) ≤ ((k : ℝ) / 2) * gFn r :=
      mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
    nlinarith
  · push Not at hx_half
    by_cases hx1 : x ≤ 1
    · have hr_half : r ≤ 1 / 2 := by
        rw [← hrx]; calc rOfX x ≤ rOfX 1 :=
          rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (mem_Ici.mpr zero_le_one) hx1
          _ = 1 / 2 := by unfold rOfX; norm_num
      have hg := zhang_C2 hr0 hr_half
      have hru := ru_hDeriv_lt_ruhpTay hx0
      rw [hrx] at hru
      have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTay x := by
        unfold rhsTay; rw [hrx]; linarith [log_one_add_lt_cubic (y := r ^ 2) (sq_pos_of_pos hr0)]
      have hp := h1B (le_of_lt hx_half) hx1; rw [hrx] at hp
      have h1 := mul_lt_mul_of_pos_left hru hα_pos
      have h2 : ((k : ℝ) / 2) * ((9 / 10 : ℝ) * (r / (1 + r)) ^ 2) ≤ ((k : ℝ) / 2) * gFn r :=
        mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
      nlinarith
    · push Not at hx1
      have hr_ge : 1 / 2 ≤ r := by
        rw [← hrx]; calc (1 / 2 : ℝ) = rOfX 1 := by unfold rOfX; norm_num
          _ ≤ rOfX x :=
            rOfX_strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one) (le_of_lt hx0) (le_of_lt hx1)
      have hg := zhang_C16 hr_ge hrlam
      have hru := ru_hDeriv_lt_ruhpTay hx0
      rw [hrx] at hru
      have h1 := mul_lt_mul_of_pos_left hru hα_pos
      have h2 : ((k : ℝ) / 2) * ((7 / 20 : ℝ) * r - 51 / 700) ≤ ((k : ℝ) / 2) * gFn r :=
        mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
      by_cases hx43 : x ≤ 4 / 3
      · have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTanHalf x := by
          unfold rhsTanHalf; rw [hrx]
          have ht := log_one_add_le_tangent (y := r ^ 2) (y₀ :=
            (1 / 2 : ℝ)) (by linarith [sq_nonneg r]) (by norm_num)
          have hrew : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
          rw [hrew] at ht
          have hlog := log_three_halves_lt
          linarith
        have hp := h2A (le_of_lt hx1) hx43; rw [hrx] at hp
        linarith
      · push Not at hx43
        have hx42 : x ≤ 42 / 25 := by
          have := xOfR_strictMonoOn.monotoneOn (le_of_lt hr0) (by norm_num) hrlam
          linarith [xOfR_lambda_mem.2]
        have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTanOne x := by
          unfold rhsTanOne; rw [hrx]
          have ht := log_one_add_le_tangent (y := r ^ 2) (y₀ :=
            (1 : ℝ)) (by linarith [sq_nonneg r]) (by norm_num)
          have hrew : (1 + (1 : ℝ)) = 2 := by norm_num
          rw [hrew] at ht
          have hlog := log_two_lt
          linarith
        have hp := h2B (le_of_lt hx43) hx42; rw [hrx] at hp
        linarith

/-- Helper proving `(1/2) log(1 + r^2) < (k/2) g(r) - α r u h'(x; u)` on `x ≥ x₀` (with `r ≥ 21/20`)
    from `f3Fn k α x₀ > 0` and `dF3Rat k α > 0` on `[x₀, ∞)`. -/
private lemma piece3_ray_bound {k : ℕ} {α x₀ r : ℝ} (hrlam : 21 / 20 ≤ r)
    (hx₀_pos : 0 < x₀) (hx_ge : x₀ ≤ xOfR r) (hα_pos : 0 < α)
    (hend : 0 < f3Fn k α x₀)
    (hray : ∀ {x : ℝ}, x₀ ≤ x → 0 < dF3Rat k α x) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      ((k : ℝ) / 2) * gFn r - α * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) := by
  set x := xOfR r
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := xOfR_pos hr0
  have hrx : rOfX x = r := rOfX_xOfR (le_of_lt hr0)
  have hmono : MonotoneOn (f3Fn k α) (Ici x₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x₀)
    · exact fun y hy =>
      (hasDerivAt_f3Fn (by linarith [mem_Ici.mp hy])).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Ici] at hy
      exact (hasDerivAt_f3Fn (by linarith [mem_Ioi.mp hy])).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Ici] at hy
      rw [(hasDerivAt_f3Fn (by linarith [mem_Ioi.mp hy])).deriv]
      exact le_of_lt (hray (le_of_lt (mem_Ioi.mp hy)))
  have hF_pos : 0 < f3Fn k α x := lt_of_lt_of_le hend (hmono self_mem_Ici hx_ge hx_ge)
  unfold f3Fn at hF_pos
  rw [hrx] at hF_pos
  have hg := zhang_C4_integrated hrlam
  have hru := ru_hDeriv_lt_ruhpTay hx0
  rw [hrx] at hru
  have h1 := mul_lt_mul_of_pos_left hru hα_pos
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : ((k : ℝ) / 2) * (591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + r) / (41 / 20)) +
      (647 / 360 : ℝ) * (1 / (1 + r) - 20 / 41)) ≤ ((k : ℝ) / 2) * gFn r :=
    mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
  linarith

/-- **Regime `k = 4` Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 4 * h(u(r) + γ_4 r u(r); u(r))`. -/
theorem scalar_gap_k4 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (4 : ℝ) * hFn (uOfR r + gammaStar 4 * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < gammaStar 4 := gammaStar_pos (by omega)
  have hc1 : gammaStar 4 ≤ 1 := gammaStar_le_one (by omega)
  have hα : ((4 : ℕ) : ℝ) * Real.log (1 / gammaStar 4) ≤ 5 / 6 := by
    have hg4 : 1 / gammaStar 4 = Real.sqrt (3 / 2) := by
      unfold gammaStar gammaK
      norm_num
    rw [hg4, Real.log_sqrt (by norm_num)]
    norm_num
    linarith [two_mul_log_three_halves_lt]
  apply scalar_gap_of_alpha (k := 4) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k4 hx0 hx1) (fun hxa hxb => poly1B_k4 hxa hxb)
      (fun hxa hxb => poly2A_k4 hxa hxb) (fun hxa hxb => poly2B_k4 hxa hxb)
  · push Not at hlam
    exact piece3_ray_bound (le_of_lt hlam) (xOfR_pos (by norm_num))
      (xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr) (le_of_lt hlam))
      (by norm_num) endpoint_k4_pos
      (fun hx => poly3ray_k4 (by linarith [xOfR_lambda_mem.1]))

/-- **Regime `k = 5` Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 5 * h(u(r) + γ_5 r u(r); u(r))`. -/
theorem scalar_gap_k5 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (5 : ℝ) * hFn (uOfR r + gammaStar 5 * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < gammaStar 5 := gammaStar_pos (by omega)
  have hc1 : gammaStar 5 ≤ 1 := gammaStar_le_one (by omega)
  have hα : ((5 : ℕ) : ℝ) * Real.log (1 / gammaStar 5) ≤ 6 / 5 := by
    have hg5 : 1 / gammaStar 5 = Real.sqrt (8 / 5) := by
      unfold gammaStar gammaK
      norm_num
    rw [hg5, Real.log_sqrt (by norm_num)]
    norm_num
    linarith [five_halves_mul_log_eight_fifths_lt]
  apply scalar_gap_of_alpha (k := 5) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k5 hx0 hx1) (fun hxa hxb => poly1B_k5 hxa hxb)
      (fun hxa hxb => poly2A_k5 hxa hxb) (fun hxa hxb => poly2B_k5 hxa hxb)
  · push Not at hlam
    exact piece3_ray_bound (le_of_lt hlam) (xOfR_pos (by norm_num))
      (xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr) (le_of_lt hlam))
      (by norm_num) endpoint_k5_pos
      (fun hx => poly3ray_k5 (by linarith [xOfR_lambda_mem.1]))

/-- **Regime `k = 6` (`c = 1 / √2`) Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 6 * h(u(r) + (1 / √2) r u(r); u(r))`. -/
theorem scalar_gap_k6_inv_sqrt2 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (6 : ℝ) * hFn (uOfR r + (1 / Real.sqrt 2) * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < 1 / Real.sqrt 2 := by positivity
  have hc1 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    simp
  have hα : ((6 : ℕ) : ℝ) * Real.log (1 / (1 / Real.sqrt 2)) ≤ 21 / 10 := by
    rw [one_div_one_div, Real.log_sqrt (by norm_num)]
    norm_num
    linarith [three_mul_log_two_lt]
  apply scalar_gap_of_alpha (k := 6) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k6 hx0 hx1) (fun hxa hxb => poly1B_k6 hxa hxb)
      (fun hxa hxb => poly2A_k6 hxa hxb) (fun hxa hxb => poly2B_k6 hxa hxb)
  · push Not at hlam
    exact piece3_ray_bound (le_of_lt hlam) (xOfR_pos (by norm_num))
      (xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr) (le_of_lt hlam))
      (by norm_num) endpoint_k6_pos
      (fun hx => poly3ray_k6 (by linarith [xOfR_lambda_mem.1]))

/-- **Regime `k ≥ 6` Master Scalar Inequality** (explicitly using `h(u + (1/√2) r u; u) > 0`
    from `scalar_gap_k6_inv_sqrt2`). -/
theorem scalar_gap_kge6 {k : ℕ} (hk : 6 ≤ k) {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (k : ℝ) * hFn (uOfR r + gammaStar k * r * uOfR r) (uOfR r) := by
  have h6 := scalar_gap_k6_inv_sqrt2 hr
  have hlog_pos : 0 < (1 / 2 : ℝ) * Real.log (1 + r ^ 2) := by
    have : 1 < 1 + r ^ 2 := by nlinarith
    exact mul_pos (by norm_num) (Real.log_pos this)
  have hh_pos : 0 < hFn (uOfR r + (1 / Real.sqrt 2) * r * uOfR r) (uOfR r) := by linarith
  have hgam_ge : 1 / Real.sqrt 2 ≤ gammaStar k := by
    unfold gammaStar gammaK
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hmono : hFn (uOfR r + (1 / Real.sqrt 2) * r * uOfR r) (uOfR r) ≤
      hFn (uOfR r + gammaStar k * r * uOfR r) (uOfR r) := by
    have hu0 : 0 < uOfR r := uOfR_pos hr
    have hu1 : uOfR r < 1 := uOfR_lt_one (le_of_lt hr)
    have hru : 0 < r * uOfR r := mul_pos hr hu0
    have ht1 : 0 < (1 / Real.sqrt 2) * r * uOfR r := by positivity
    have hle : (1 / Real.sqrt 2) * r * uOfR r ≤ gammaStar k * r * uOfR r := by
      have := mul_le_mul_of_nonneg_right hgam_ge (le_of_lt hru)
      linarith
    exact pillar1_mono_add hu0 hu1 ht1 hle
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Regime `k = 3` Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 3 * h(u(r) + γ_3^* r u(r); u(r))`. -/
theorem scalar_gap_k3 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (3 : ℝ) * hFn (uOfR r + gammaStar 3 * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < gammaStar 3 := gammaStar_pos (by omega)
  have hc1 : gammaStar 3 ≤ 1 := gammaStar_le_one (by omega)
  have hα : ((3 : ℕ) : ℝ) * Real.log (1 / gammaStar 3) ≤ 29 / 100 := by
    have hg3 : 1 / gammaStar 3 = (4 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
      unfold gammaStar gamma3Sharp
      norm_num
      rw [one_div, ← Real.inv_rpow (by norm_num)]
      norm_num
    rw [hg3, Real.log_rpow (by norm_num)]
    norm_num
    linarith [log_four_thirds_lt]
  apply scalar_gap_of_alpha (k := 3) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k3 hx0 hx1) (fun hxa hxb => poly1B_k3 hxa hxb)
      (fun hxa hxb => poly2A_k3 hxa hxb) (fun hxa hxb => poly2B_k3 hxa hxb)
  · push Not at hlam
    set x := xOfR r
    have hx0 : 0 < x := xOfR_pos hr
    have hrx : rOfX x = r := rOfX_xOfR (le_of_lt hr)
    have hx_gt53 : 5 / 3 < x := lt_trans xOfR_lambda_mem.1
      (xOfR_strictMonoOn (by norm_num) (le_of_lt hr) hlam)
    by_cases hx52 : 5 / 2 ≤ x
    · exact piece3_ray_bound (le_of_lt hlam) (by norm_num) hx52 (by norm_num) endpoint_k3_pos
        (fun hx => poly3ray_k3 hx)
    · push Not at hx52
      -- Compact middle subintervals `[5/3, 2]`, `[2, 9/4]`, `[9/4, 5/2]`
      have hmid_helper : ∀ (xa xb ra rb la lb ym lym : ℝ),
          xa ≤ x → x ≤ xb → 0 < xa → xa < xb →
          rOfX xa = ra → rOfX xb = rb → ra < rb →
          la < Real.log (1 + ra) → lb < Real.log (1 + rb) →
          Real.log (1 + ym) < lym → 0 < ym →
          0 < f3MidRat ra rb la lb ym lym x →
          (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
            ((3 : ℝ) / 2) * gFn r - (29 / 100 : ℝ) * (r * uOfR r * hDeriv x (uOfR r)) := by
        intro xa xb ra rb la lb ym lym hxa hxb hxa0 hxab hra hrb hrab hla hlb hlym hym0 hpoly
        have hrar : ra ≤ r := by
          rw [← hra, ← hrx]; exact rOfX_strictMonoOn.monotoneOn (le_of_lt hxa0) (le_of_lt hx0) hxa
        have hrrb : r ≤ rb := by
          rw [← hrb, ← hrx]
          exact rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (mem_Ici.mpr (by linarith)) hxb
        have hra0 : 0 < ra := by rw [← hra]; unfold rOfX; positivity
        have hchord1 : la + (lb - la) * (r - ra) / (rb - ra) ≤
            Real.log (1 + ra) + (Real.log (1 + rb) - Real.log (1 + ra)) * (r - ra) / (rb - ra) := by
          set s : ℝ := (r - ra) / (rb - ra)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hrar) (le_of_lt (sub_pos.mpr hrab))
          have hs1 : 0 ≤ 1 - s := by
            dsimp [s]; rw [sub_nonneg, div_le_one (sub_pos.mpr hrab)]; linarith
          have hL : la + (lb - la) * (r - ra) / (rb - ra) = (1 - s) * la + s * lb := by
            dsimp [s]; field_simp [(sub_pos.mpr hrab).ne']; ring
          have hR : Real.log (1 + ra) + (Real.log (1 + rb) - Real.log (1 + ra)) * (r - ra) / (rb -
            ra) =
              (1 - s) * Real.log (1 + ra) + s * Real.log (1 + rb) := by
            dsimp [s]; field_simp [(sub_pos.mpr hrab).ne']; ring
          rw [hL, hR]; nlinarith
        have hchord2 := log_one_add_ge_chord (a := ra) (b := rb) (r :=
          r) (by linarith) hrab hrar hrrb
        have hlog_div : la + (lb - la) * (r - ra) / (rb - ra) - 7179 / 10000 <
            Real.log ((1 + r) / (41 / 20)) := by
          rw [Real.log_div (by linarith) (by norm_num)]
          linarith [log_41_20_lt]
        have htan := log_one_add_le_tangent (y := r ^ 2) (y₀ :=
          ym) (by linarith [sq_nonneg r]) (by linarith)
        have hlog_ub : Real.log (1 + r ^ 2) < lym + (r ^ 2 - ym) / (1 + ym) := by linarith
        have hg := zhang_C4_integrated (le_of_lt hlam)
        have hru := ru_hDeriv_lt_ruhpTay hx0
        rw [hrx] at hru
        unfold f3MidRat at hpoly
        rw [hrx] at hpoly
        linarith
      by_cases hx2 : x ≤ 2
      · exact hmid_helper (5 / 3) 2 (25 / 24) (4 / 3) (7137 / 10000) (1059 / 1250) (1649 / 1152)
          (1777 / 2000)
          (le_of_lt hx_gt53) hx2 (by norm_num) (by norm_num)
          (by unfold rOfX; norm_num) (by unfold rOfX; norm_num) (by norm_num)
          (by norm_num; exact log_49_24_gt) (by norm_num; exact log_7_3_gt)
          (by norm_num; exact log_2801_1152_lt) (by norm_num)
          (poly3_mid1 (le_of_lt hx_gt53) hx2)
      · push Not at hx2
        by_cases hx94 : x ≤ 9 / 4
        · exact hmid_helper 2 (9 / 4) (4 / 3) (81 / 52) (1059 / 1250) (9391 / 10000)
            (102313 / 48672) (11321 / 10000)
            (le_of_lt hx2) hx94 (by norm_num) (by norm_num)
            (by unfold rOfX; norm_num) (by unfold rOfX; norm_num) (by norm_num)
            (by norm_num; exact log_7_3_gt) (by norm_num; exact log_133_52_gt)
            (by norm_num; exact log_150985_48672_lt) (by norm_num)
            (poly3_mid2 (le_of_lt hx2) hx94)
        · push Not at hx94
          exact hmid_helper (9 / 4) (5 / 2) (81 / 52) (25 / 14) (9391 / 10000) (2049 / 2000)
            (743989 / 264992) (1337 / 1000)
            (le_of_lt hx94) (le_of_lt hx52) (by norm_num) (by norm_num)
            (by unfold rOfX; norm_num) (by unfold rOfX; norm_num) (by norm_num)
            (by norm_num; exact log_133_52_gt) (by norm_num; exact log_39_14_gt)
            (by norm_num; exact log_1008981_264992_lt) (by norm_num)
            (poly3_mid3 (le_of_lt hx94) (le_of_lt hx52))

/-- **Unified Master Scalar Theorem for ALL `k ≥ 3` and ALL `r > 0`:**
    `(1/2) log(1 + r^2) < k * h(u(r) + γ_k^* r u(r); u(r))`. -/
theorem scalar_gap_all_kge3 {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (k : ℝ) * hFn (uOfR r + gammaStar k * r * uOfR r) (uOfR r) := by
  by_cases h3 : k = 3
  · subst h3; exact scalar_gap_k3 hr
  · by_cases h4 : k = 4
    · subst h4; exact scalar_gap_k4 hr
    · by_cases h5 : k = 5
      · subst h5; exact scalar_gap_k5 hr
      · exact scalar_gap_kge6 (by omega) hr


end MarcusDiagonal

end

end Papers.marcus_diagonal_kge3
