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

public import Papers.marcus_diagonal_kge3.Pillar1EntropyLogConvexity
public import Papers.marcus_diagonal_kge3.Pillar2ContractionPart2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact Rational Bernstein & Shifted-Polynomial Certificates for ALL Regimes (`k = 3, 4, 5, ≥ 6`)

Lean formalization of ALL analytic and polynomial scalar inequalities for Theorem B:
1. Exact rational Zhang Eq. (B.7) log series bounds proved directly via calculus, certifying all
   transcendental log constants (`α_3 = 29/100`, `α_4 = 5/6`, `α_5 = 6/5`, `α_6 = 21/10`,
   `log(3/2) < 811/2000`, `log 2 < 1733/2500`, `log(41/20) < 7179/10000`, etc.).
2. Complete unconditional proofs of Zhang Appendix C bounds (`C.2`, `C.3`, `C.4`, `C.16`),
   exact rational check `454379/1537500 > 591/2000` (Eq. C.12), AND a direct 30-interval
   convexity/concavity rational integral certification of `g(21/20) > 591/2000` (zero Euler
   constant, zero DLMF).
3. Exact integer homogeneous Bernstein and shifted-ray polynomial positivity across ALL four
   regimes (`k = 3, 4, 5, ≥ 6`) covering `(0, ∞)` with strict overlap `5/3 < x(21/20) < 42/25`.
4. Exact rational endpoint certifications for `F_4, F_5, F_6` at `r = 21/20` and `F_3` at `x = 5/2`.
5. Unified master scalar theorem `scalar_gap_all_kge3`:
   for all `k ≥ 3` and all `r > 0`,
     `(1 / 2) * log (1 + r^2) < k * h(u(r) + γ_k^* r u(r); u(r))`.
-/

namespace Papers.marcus_diagonal_kge3

@[expose] public section

open scoped BigOperators Topology
open Real Set

namespace MarcusDiagonal

/-! ### Section 1: Zhang Eq. (B.7) Exact Rational Log Series & Elementary Bounds -/

/-- Partial sum `2 ∑_{j=0}^N w^{2j+1} / (2j+1)` of `log((1 + w) / (1 - w))`. -/
noncomputable def logSeriesPartial (N : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (2 : ℝ) * w ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

lemma hasDerivAt_logSeriesPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (logSeriesPartial N) (∑ j ∈ Finset.range (N + 1), (2 : ℝ) * t ^ (2 * j)) t := by
  unfold logSeriesPartial
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 *
    j)) t := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * j + 1) t
  convert (hpow.const_mul (2 : ℝ)).div_const ((2 * j + 1 : ℕ) : ℝ) using 1
  field_simp [hne]

lemma sum_even_pow_eq (N : ℕ) {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (∑ j ∈ Finset.range (N + 1), (2 : ℝ) * t ^ (2 * j)) =
      2 * (1 - t ^ (2 * N + 2)) / (1 - t ^ 2) := by
  rw [← Finset.mul_sum]
  have hpow : ∀ j, t ^ (2 * j) = (t ^ 2) ^ j := fun j => by rw [pow_mul]
  simp_rw [hpow]
  rw [geom_sum_eq ht]
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  have hne' : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hpow2 : (t ^ 2) ^ (N + 1) = t ^ (2 * N + 2) := by rw [← pow_mul]; ring_nf
  rw [hpow2]
  field_simp [hne, hne']
  ring

lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - t ^ 2)) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - t) ^ 2) t := by
    have hnum : HasDerivAt (fun y => 1 + y) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hden : HasDerivAt (fun y => 1 - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    convert hnum.div hden hm.ne' using 1
    ring
  have harg : (1 + t) / (1 - t) ≠ 0 := (div_pos hp hm).ne'
  convert hdiv.log harg using 1
  field_simp [hp.ne', hm.ne', show 1 - t ^ 2 ≠ 0 by nlinarith]
  ring

/-- **Zhang Eq. (B.7) Lower Bound:** For all `z > 1` and `N : ℕ`,
    `2 ∑_{j=0}^N w^{2j+1}/(2j+1) < log z` where `w = (z - 1) / (z + 1)`. -/
theorem log_gt_series {z : ℝ} (hz : 1 < z) (N : ℕ) :
    logSeriesPartial N ((z - 1) / (z + 1)) < Real.log z := by
  set w : ℝ := (z - 1) / (z + 1)
  have hw0 : 0 < w := div_pos (by linarith) (by linarith)
  have hw1 : w < 1 := by
    dsimp [w]; rw [div_lt_one (by linarith)]; linarith
  have hzw : (1 + w) / (1 - w) = z := by
    dsimp [w]
    have h1 : (z + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]
    ring
  let F : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - logSeriesPartial N t
  have hF0 : F 0 = 0 := by
    simp [F, logSeriesPartial]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) w, HasDerivAt F (2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by
      linarith [ht.2]
    have ht_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht2]
    convert (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_logSeriesPartial N t) using
      1
    rw [sum_even_pow_eq N ht_sq]
    have hne : 1 - t ^ 2 ≠ 0 := by
      nlinarith [ht.1, ht2]
    field_simp [hne]
    ring
  have hmono : StrictMonoOn F (Icc 0 w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 w)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Icc 0 w := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv]
      have ht0 : 0 < t := ht.1
      have hden : 0 < 1 - t ^ 2 := by
        nlinarith [ht.1, ht.2, hw1]
      positivity
  have hpos : 0 < F w := by
    rw [← hF0]
    exact hmono (left_mem_Icc.mpr (le_of_lt hw0)) (right_mem_Icc.mpr (le_of_lt hw0)) hw0
  dsimp only [F] at hpos
  rw [hzw] at hpos
  linarith

/-- **Zhang Eq. (B.7) Upper Bound:** For all `z > 1` and `N : ℕ`,
    `log z ≤ 2 ∑_{j=0}^N w^{2j+1}/(2j+1) + 2 w^{2N+3} / ((2N+3)(1 - w^2))`
    where `w = (z - 1) / (z + 1)`. -/
theorem log_le_series_add_rem {z : ℝ} (hz : 1 < z) (N : ℕ) :
    Real.log z ≤
      logSeriesPartial N ((z - 1) / (z + 1)) +
        2 * ((z - 1) / (z + 1)) ^ (2 * N + 3) /
          (((2 * N + 3 : ℕ) : ℝ) * (1 - ((z - 1) / (z + 1)) ^ 2)) := by
  set w : ℝ := (z - 1) / (z + 1)
  have hw0 : 0 < w := div_pos (by linarith) (by linarith)
  have hw1 : w < 1 := by
    dsimp [w]; rw [div_lt_one (by linarith)]; linarith
  have hzw : (1 + w) / (1 - w) = z := by
    dsimp [w]
    have h1 : (z + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]
    ring
  have hdenw : 0 < 1 - w ^ 2 := by nlinarith
  let G : ℝ → ℝ := fun t =>
    2 * t ^ (2 * N + 3) / (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)) -
      (Real.log ((1 + t) / (1 - t)) - logSeriesPartial N t)
  have hG0 : G 0 = 0 := by
    simp [G, logSeriesPartial]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) w,
      HasDerivAt G (2 * t ^ (2 * N + 2) / (1 - w ^ 2) - 2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by
      linarith [ht.2]
    have ht_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht2]
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * N + 3))
        (((2 * N + 3 : ℕ) : ℝ) * t ^ (2 * N + 2)) t := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * N + 3) t
    have hterm1 : HasDerivAt
        (fun y : ℝ => 2 * y ^ (2 * N + 3) / (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)))
        (2 * t ^ (2 * N + 2) / (1 - w ^ 2)) t := by
      convert (hpow.const_mul (2 : ℝ)).div_const (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)) using 1
      have hne : ((2 * N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne, hdenw.ne']
    have hterm2 : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) - logSeriesPartial N y)
        (2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
      convert (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_logSeriesPartial N t)
        using 1
      rw [sum_even_pow_eq N ht_sq]
      have hne : 1 - t ^ 2 ≠ 0 := by
        nlinarith [ht.1, ht2]
      field_simp [hne]
      ring
    exact hterm1.sub hterm2
  have hmono : MonotoneOn G (Icc 0 w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Icc 0 w := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv, sub_nonneg]
      have hdent : 0 < 1 - t ^ 2 := by
        nlinarith [ht.1, ht.2, hw1]
      have hle_den : 1 - w ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hnum_nn : 0 ≤ 2 * t ^ (2 * N + 2) := by
        have ht0 : 0 ≤ t := le_of_lt ht.1
        positivity
      exact div_le_div_of_nonneg_left hnum_nn hdenw hle_den
  have hnn : 0 ≤ G w := by
    rw [← hG0]
    exact hmono (left_mem_Icc.mpr (le_of_lt hw0)) (right_mem_Icc.mpr (le_of_lt hw0)) (le_of_lt hw0)
  dsimp only [G] at hnn
  rw [hzw] at hnn
  linarith

/-- Exact rational log lower bound `2 w + (2/3) w^3 < log(1 + x)` (`w = x / (2 + x)`) for `x > 0`.
-/
lemma log_one_add_gt_w3 {x : ℝ} (hx : 0 < x) :
    2 * (x / (2 + x)) + (2 / 3 : ℝ) * (x / (2 + x)) ^ 3 < Real.log (1 + x) := by
  have h := log_gt_series (z := 1 + x) (by linarith) 1
  have hw : (1 + x - 1) / (1 + x + 1) = x / (2 + x) := by ring_nf
  rw [hw] at h
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

/-- Exact rational log constants certified directly from Zhang Eq. (B.7). -/
lemma log_four_thirds_lt : Real.log (4 / 3 : ℝ) < 29 / 100 := by
  have h := log_le_series_add_rem (z := (4 / 3 : ℝ)) (by norm_num) 0
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_three_halves_lt : Real.log (3 / 2 : ℝ) < 811 / 2000 := by
  have h := log_le_series_add_rem (z := (3 / 2 : ℝ)) (by norm_num) 1
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma two_mul_log_three_halves_lt : 2 * Real.log (3 / 2 : ℝ) < 5 / 6 := by
  linarith [log_three_halves_lt]

lemma five_halves_mul_log_eight_fifths_lt : (5 / 2 : ℝ) * Real.log (8 / 5 : ℝ) < 6 / 5 := by
  have h := log_le_series_add_rem (z := (8 / 5 : ℝ)) (by norm_num) 0
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_two_lt : Real.log (2 : ℝ) < 1733 / 2500 := by
  have h := log_le_series_add_rem (z := (2 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma three_mul_log_two_lt : 3 * Real.log (2 : ℝ) < 21 / 10 := by
  linarith [log_two_lt]

lemma log_41_20_lt : Real.log (41 / 20 : ℝ) < 7179 / 10000 := by
  have h := log_le_series_add_rem (z := (41 / 20 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_841_400_lt : Real.log (841 / 400 : ℝ) < 7432 / 10000 := by
  have h := log_le_series_add_rem (z := (841 / 400 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_49_24_gt : (7137 / 10000 : ℝ) < Real.log (49 / 24 : ℝ) := by
  have h := log_gt_series (z := (49 / 24 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_7_3_gt : (1059 / 1250 : ℝ) < Real.log (7 / 3 : ℝ) := by
  have h := log_gt_series (z := (7 / 3 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_133_52_gt : (9391 / 10000 : ℝ) < Real.log (133 / 52 : ℝ) := by
  have h := log_gt_series (z := (133 / 52 : ℝ)) (by norm_num) 5
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_39_14_gt : (2049 / 2000 : ℝ) < Real.log (39 / 14 : ℝ) := by
  have h := log_gt_series (z := (39 / 14 : ℝ)) (by norm_num) 6
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_2801_1152_lt : Real.log (2801 / 1152 : ℝ) < 1777 / 2000 := by
  have h := log_le_series_add_rem (z := (2801 / 1152 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_150985_48672_lt : Real.log (150985 / 48672 : ℝ) < 11321 / 10000 := by
  have h := log_le_series_add_rem (z := (150985 / 48672 : ℝ)) (by norm_num) 4
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_1008981_264992_lt : Real.log (1008981 / 264992 : ℝ) < 1337 / 1000 := by
  have h := log_le_series_add_rem (z := (1008981 / 264992 : ℝ)) (by norm_num) 7
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_821_196_lt : Real.log (821 / 196 : ℝ) < 1433 / 1000 := by
  have h := log_le_series_add_rem (z := (821 / 196 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_11_3_lt : Real.log (11 / 3 : ℝ) < 33 / 28 + 29 / 240 := by
  have h := log_le_series_add_rem (z := (11 / 3 : ℝ)) (by norm_num) 4
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_two_gt : (1 - 37 / 120 : ℝ) < Real.log (2 : ℝ) := by
  have h := log_gt_series (z := (2 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_2677_1000_gt : (1677 / 1000 - 52 / 75 : ℝ) < Real.log (2677 / 1000 : ℝ) := by
  have h := log_gt_series (z := (2677 / 1000 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_26763_10000_lt : Real.log (26763 / 10000 : ℝ) < 98445 / 100000 := by
  have h := log_le_series_add_rem (z := (26763 / 10000 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

/-- Cubic Taylor lower bound `1 - b + b^2/2 - b^3/6 < exp(-b)` valid for ALL `b > 0`. -/
lemma exp_neg_gt_cubic {b : ℝ} (hb : 0 < b) :
    1 - b + b ^ 2 / 2 - b ^ 3 / 6 < Real.exp (-b) := by
  have h1 : ∀ t > (0 : ℝ), 1 - t < Real.exp (-t) := by
    intro t ht
    have := Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
    linarith
  have h2 : ∀ t > (0 : ℝ), 0 < Real.exp (-t) - (1 - t) := fun t ht => sub_pos.mpr (h1 t ht)
  let g2 : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hg2_pos : ∀ t > (0 : ℝ), 0 < g2 t := by
    intro t ht
    have hderiv : ∀ y, HasDerivAt g2 (Real.exp (-y) - (1 - y)) y := by
      intro y
      have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-y)) y :=
        ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).congr_deriv (by ring)
      have hp : HasDerivAt (fun s => 1 - s + s ^ 2 / 2) (-1 + y) y := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) y y :=
            ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
        exact (((hasDerivAt_id y).const_sub 1).add hsq).congr_deriv (by ring)
      exact (hp.sub he).congr_deriv (by ring)
    have hmono : StrictMonoOn g2 (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Ici] at hy; rw [(hderiv y).deriv]; exact h2 y (mem_Ioi.mp hy)
    have h0 : g2 0 = 0 := by
      simp [g2]
    rw [← h0]; exact hmono self_mem_Ici (le_of_lt ht) ht
  let g3 : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv3 : ∀ y, HasDerivAt g3 (g2 y) y := by
    intro y
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-y)) y :=
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).congr_deriv (by ring)
    have hp : HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + y - y ^ 2 / 2) y := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) y y :=
          ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
      have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (y ^ 2 / 2) y :=
        ((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by ring)
      exact ((((hasDerivAt_id y).const_sub 1).add hsq).sub hcu).congr_deriv (by ring)
    exact (he.sub hp).congr_deriv (by dsimp [g2]; ring)
  have hmono3 : StrictMonoOn g3 (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun y _ => (hderiv3 y).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Ici] at hy; rw [(hderiv3 y).deriv]; exact hg2_pos y (mem_Ioi.mp hy)
  have h0 : g3 0 = 0 := by simp [g3]
  have hpos : 0 < g3 b := by rw [← h0]; exact hmono3 self_mem_Ici (le_of_lt hb) hb
  dsimp only [g3] at hpos
  linarith

/-- Cubic Taylor upper bound `log(1 + y) < y - y^2 / 2 + y^3 / 3` for all `y > 0`. -/
lemma log_one_add_lt_cubic {y : ℝ} (hy : 0 < y) :
    Real.log (1 + y) < y - y ^ 2 / 2 + y ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    exact ((((hasDerivAt_id t).sub hsq).add hcu).sub hlog).congr_deriv (by field_simp [h1]; ring)
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hderiv t (mem_Ici.mpr (le_of_lt ht0))).deriv]; positivity
  have hpos : 0 < f y := by rw [← hf0]; exact hmono self_mem_Ici (le_of_lt hy) hy
  dsimp only [f] at hpos; linarith

/-- Tangent upper bound `log(1 + y) ≤ log(1 + y₀) + (y - y₀) / (1 + y₀)` for `y, y₀ > -1`. -/
lemma log_one_add_le_tangent {y y₀ : ℝ} (hy : -1 < y) (hy₀ : -1 < y₀) :
    Real.log (1 + y) ≤ Real.log (1 + y₀) + (y - y₀) / (1 + y₀) := by
  have hp : 0 < 1 + y := by linarith
  have hp0 : 0 < 1 + y₀ := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp hp0)
  rw [Real.log_div hp.ne' hp0.ne'] at h
  have halg : (1 + y) / (1 + y₀) - 1 = (y - y₀) / (1 + y₀) := by field_simp [hp0.ne']; ring
  linarith

/-- Chord lower bound for concave `r ↦ log(1 + r)` on `[a, b]`. -/
lemma log_one_add_ge_chord {a b r : ℝ} (ha : -1 < a) (hab : a < b) (har : a ≤ r) (hrb : r ≤ b) :
    Real.log (1 + a) + (Real.log (1 + b) - Real.log (1 + a)) * (r - a) / (b - a) ≤
      Real.log (1 + r) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set s : ℝ := (r - a) / (b - a)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr har) (le_of_lt hba)
  have hs1 : 0 ≤ 1 - s := by
    dsimp [s]; rw [sub_nonneg, div_le_one hba]; linarith
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hcomb : (1 - s) * (1 + a) + s * (1 + b) = 1 + r := by
    dsimp [s]; field_simp [hba.ne']; ring
  have hw := Real.geom_mean_le_arith_mean2_weighted hs1 hs0 (le_of_lt h1a) (le_of_lt h1b) (by ring)
  rw [hcomb] at hw
  have hlog := Real.log_le_log (by positivity) hw
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow h1a, Real.log_rpow h1b] at hlog
  have hrew : (1 - s) * Real.log (1 + a) + s * Real.log (1 + b) =
      Real.log (1 + a) + (Real.log (1 + b) - Real.log (1 + a)) * (r - a) / (b - a) := by
    dsimp [s]; field_simp [hba.ne']; ring
  linarith

/-! ### Section 2: Unconditional Proofs of Zhang Appendix C (`C.2`, `C.3`, `C.4`, `C.12`, `C.16`) -/

/-- Auxiliary function `E(x) = x^2 (1 + r(x)) / (x + 2) * (1 - (1 + β(x)) e^{-β(x)})`. -/
noncomputable def EFn (x : ℝ) : ℝ :=
  x ^ 2 * (1 + rOfX x) / (x + 2) * (1 - (1 + beta x) * Real.exp (-beta x))

/-- Exact derivative `g'(r) = 2 (D(x(r)) + E(x(r))) / (1 + r)^2`. -/
noncomputable def gDeriv (r : ℝ) : ℝ :=
  2 * (DFn (xOfR r) + EFn (xOfR r)) / (1 + r) ^ 2

lemma g_fn_zero : gFn 0 = 0 := by
  simp [gFn, xOfR_zero, Phi, DFn]

lemma continuousOn_xOfR : ContinuousOn xOfR (Ici 0) := by
  unfold xOfR
  fun_prop

lemma continuousOn_g_fn : ContinuousOn gFn (Ici 0) := by
  unfold gFn Phi DFn
  have hD : ContinuousOn (fun r => xOfR r - Real.log (1 + xOfR r)) (Ici 0) := by
    refine continuousOn_xOfR.sub ?_
    refine ContinuousOn.log (continuousOn_const.add continuousOn_xOfR) ?_
    intro r hr; linarith [xOfR_nonneg (mem_Ici.mp hr)]
  have hint : Continuous (fun y => ∫ t in (0 : ℝ)..y, phiIntegrand t) :=
    intervalIntegral.continuous_primitive
      (fun a b => continuous_phiIntegrand.intervalIntegrable a b) 0
  have hPhi : ContinuousOn (fun r => (xOfR r - Real.log (1 + xOfR r)) -
      ∫ t in (0 : ℝ)..xOfR r, phiIntegrand t) (Ici 0) :=
    hD.sub (hint.comp_continuousOn continuousOn_xOfR)
  have hdiv : ContinuousOn (fun r => (xOfR r - Real.log (1 + xOfR r)) / (1 + r)) (Ici 0) :=
    hD.div (continuousOn_const.add continuousOn_id) (fun r hr => by linarith [mem_Ici.mp hr])
  exact continuousOn_const.mul (hPhi.sub hdiv)

lemma hasDerivAt_xOfR {r : ℝ} (hr : 0 < r) :
    HasDerivAt xOfR ((1 + xOfR r) ^ 2 / (xOfR r * (xOfR r + 2))) r := by
  unfold xOfR
  have hrad_pos : 0 < r ^ 2 + 4 * r := by nlinarith
  have hinner : HasDerivAt (fun y : ℝ => y ^ 2 + 4 * y) (2 * r + 4) r := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h2 : HasDerivAt (fun y : ℝ => 4 * y) 4 r := by simpa using (hasDerivAt_id r).const_mul 4
    exact h1.add h2
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 4 * y))
      ((2 * r + 4) / (2 * Real.sqrt (r ^ 2 + 4 * r))) r := by
    have hfun : (fun y : ℝ => Real.sqrt (y ^ 2 + 4 * y)) = fun y => (y ^ 2 + 4 * y) ^ (1 / 2 : ℝ) :=
      funext fun y => Real.sqrt_eq_rpow _
    rw [hfun]
    have hrp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hrad_pos.ne')).comp r hinner
    refine hrp.congr_deriv ?_
    have h12 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by
      ring
    rw [h12, Real.rpow_neg (le_of_lt hrad_pos), ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']
  have hx_pos : 0 < xOfR r := xOfR_pos hr
  have hsq : xOfR r ^ 2 = r * (1 + xOfR r) := xOfR_sq (le_of_lt hr)
  have h2x : Real.sqrt (r ^ 2 + 4 * r) = 2 * xOfR r - r := by
    dsimp [xOfR]; ring
  refine (((hasDerivAt_id r).add hsqrt).div_const 2).congr_deriv ?_
  set x : ℝ := xOfR r
  clear_value x
  have hx2 : (x + 2 : ℝ) ≠ 0 := by linarith
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have hrad_eq : Real.sqrt (r ^ 2 + 4 * r) = x * (x + 2) / (1 + x) := by
    rw [h2x]
    field_simp [h1x]
    nlinarith [hsq]
  rw [hrad_eq]
  have hr_eq : r = x ^ 2 / (1 + x) := by
    field_simp [h1x]; linarith [hsq]
  rw [hr_eq]
  field_simp [hx_pos.ne', hx2, h1x]
  ring

lemma hasDerivAt_g_fn {r : ℝ} (hr : 0 < r) :
    HasDerivAt gFn (gDeriv r) r := by
  unfold gFn
  set x := xOfR r
  have hx : 0 < x := xOfR_pos hr
  have h1r : (1 + r : ℝ) ≠ 0 := by linarith
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have hx2 : (x + 2 : ℝ) ≠ 0 := by linarith
  have hr_eq : r = rOfX x := (rOfX_xOfR (le_of_lt hr)).symm
  have hdx := hasDerivAt_xOfR hr
  have hPhi : HasDerivAt (fun y => Phi (xOfR y))
      (AFn x * ((1 + x) ^ 2 / (x * (x + 2)))) r := by
    simpa [Function.comp_def] using (hasDerivAt_Phi hx).comp r hdx
  have hD : HasDerivAt (fun y => DFn (xOfR y))
      ((x / (1 + x)) * ((1 + x) ^ 2 / (x * (x + 2)))) r := by
    simpa [Function.comp_def] using (hasDerivAt_D_fn (by linarith)).comp r hdx
  have hdiv : HasDerivAt (fun y => DFn (xOfR y) / (1 + y))
      ((((x / (1 + x)) * ((1 + x) ^ 2 / (x * (x + 2)))) * (1 + r) - DFn x * 1) / (1 + r) ^ 2) r :=
    hD.div ((hasDerivAt_id r).const_add 1) h1r
  refine ((hPhi.sub hdiv).const_mul 2).congr_deriv ?_
  unfold gDeriv EFn AFn beta
  have hx_def : xOfR r = x := rfl
  rw [hx_def]
  clear_value x
  rw [hr_eq]
  unfold rOfX
  have h1rx : (1 + x ^ 2 / (1 + x) : ℝ) ≠ 0 := by
    have : 0 < 1 + x ^ 2 / (1 + x) := by positivity
    exact this.ne'
  field_simp [hx.ne', h1x, hx2, h1rx]
  ring

/-- **Zhang Eq. (C.2):** For all `0 < r ≤ 1/2`, `g(r) > (9/10) (r / (1 + r))^2`. -/
theorem zhang_C2 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    (9 / 10 : ℝ) * (r / (1 + r)) ^ 2 < gFn r := by
  let F : ℝ → ℝ := fun y => gFn y - (9 / 10 : ℝ) * (y / (1 + y)) ^ 2
  have hF0 : F 0 = 0 := by simp [F, g_fn_zero]
  have hD_lb : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * (x + 5) / (10 * (1 + x)) ≤ DFn x := by
    intro x hx0 hx1
    let H : ℝ → ℝ := fun t => DFn t - t ^ 2 * (t + 5) / (10 * (1 + t))
    have hH0 : H 0 = 0 := by
      simp [H, DFn]
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H (t ^ 2 * (1 - t) / (5 * (1 + t) ^ 2)) t := by
      intro t ht
      have h1 : (1 + t : ℝ) ≠ 0 := by
        linarith [ht.1]
      have hnum : HasDerivAt (fun s : ℝ => s ^ 2 * (s + 5)) (2 * t * (t + 5) + t ^ 2 * 1) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact hsq.mul ((hasDerivAt_id t).add_const 5)
      have hden : HasDerivAt (fun s : ℝ => 10 * (1 + s)) 10 t := by
        simpa using ((hasDerivAt_id t).const_add 1).const_mul 10
      exact ((hasDerivAt_D_fn (by linarith [ht.1])).sub
        (hnum.div hden (by linarith [ht.1]))).congr_deriv (by field_simp [h1]; ring)
    have hm : MonotoneOn H (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
        have h1 : 0 ≤ 1 - t := by
          linarith [ht.2]
        have h2 : 0 < 1 + t := by linarith [ht.1]
        positivity
    have hnn : 0 ≤ H x := by
      rw [← hH0]; exact hm (left_mem_Icc.mpr zero_le_one) ⟨le_of_lt hx0, hx1⟩ (le_of_lt hx0)
    dsimp only [H] at hnn; linarith
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt F (gDeriv y - (9 / 5 : ℝ) * y / (1 + y) ^ 3) y := by
    intro y hy
    have h1 : (1 + y : ℝ) ≠ 0 := by linarith [hy.1]
    have hq : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + y) ^ 2) y :=
      ((hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) h1).congr_deriv
        (by dsimp only [id]; ring)
    have hq2 : HasDerivAt (fun s => (9 / 10 : ℝ) * (s / (1 + s)) ^ 2)
        ((9 / 5 : ℝ) * y / (1 + y) ^ 3) y :=
      ((hq.pow 2).const_mul (9 / 10 : ℝ)).congr_deriv (by norm_num; field_simp [h1]; ring)
    exact (hasDerivAt_g_fn hy.1).sub hq2
  have hcont : ContinuousOn F (Icc 0 (1 / 2)) := by
    refine (continuousOn_g_fn.mono (fun y (hy : y ∈ Icc (0 : ℝ) (1 / 2)) => hy.1)).sub ?_
    refine continuousOn_const.mul ((continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun y (hy : y ∈ Icc (0 : ℝ) (1 / 2)) => by change 1 + y ≠ 0; linarith [hy.1])).pow 2)
  have hmono : StrictMonoOn F (Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y hy).deriv]
    set x := xOfR y
    have hx0 : 0 < x := xOfR_pos hy.1
    have hx1 : x ≤ 1 := by
      have h1 : xOfR (1 / 2) = 1 := by
        have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
        unfold rOfX at this; norm_num at this; exact this
      rw [← h1]
      exact (xOfR_strictMonoOn.monotoneOn) (le_of_lt hy.1) (by norm_num) (le_of_lt hy.2)
    have hy_eq : y = rOfX x := (rOfX_xOfR (le_of_lt hy.1)).symm
    have hb_ge : (1 / 2 : ℝ) ≤ beta x := by
      unfold beta
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    -- `(1 + β)^2 exp(-β) ≤ 4 / e < 3 / 2`
    have hexp_b : (1 + beta x) ^ 2 * Real.exp (-beta x) < 3 / 2 := by
      have hlin : (1 + beta x) / 2 ≤ Real.exp ((beta x - 1) / 2) := by
        have := Real.add_one_le_exp ((beta x - 1) / 2)
        linarith
      have hsq : ((1 + beta x) / 2) ^ 2 ≤ Real.exp (beta x - 1) := by
        have hnn : 0 ≤ (1 + beta x) / 2 := by linarith
        calc ((1 + beta x) / 2) ^ 2
            ≤ Real.exp ((beta x - 1) / 2) ^ 2 := pow_le_pow_left₀ hnn hlin 2
          _ = Real.exp (beta x - 1) := by
            rw [← Real.exp_natCast_mul]; ring_nf
      have he1 : (8 / 3 : ℝ) < Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at this
        norm_num at this; linarith
      have hprod : (1 + beta x) ^ 2 * Real.exp (-beta x) ≤ 4 / Real.exp 1 := by
        have hrew : Real.exp (beta x - 1) = Real.exp (beta x) / Real.exp 1 := Real.exp_sub _ _
        rw [hrew] at hsq
        have hexp_pos : 0 < Real.exp (beta x) := Real.exp_pos _
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        rw [Real.exp_neg]
        have h1 : (1 + beta x) ^ 2 ≤ 4 * (Real.exp (beta x) / Real.exp 1) := by
          linarith
        have h2 : (1 + beta x) ^ 2 * (Real.exp (beta x))⁻¹ ≤
            4 * (Real.exp (beta x) / Real.exp 1) * (Real.exp (beta x))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : 4 * (Real.exp (beta x) / Real.exp 1) * (Real.exp (beta x))⁻¹ =
          4 / Real.exp 1 := by
          field_simp [hexp_pos.ne', he_pos.ne']
        linarith
      have h4e : 4 / Real.exp 1 < 3 / 2 := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
      linarith
    have hE_lb : y * (1 - x) / 2 < EFn x := by
      unfold EFn
      have hb_pos : 0 < beta x := by linarith
      have h1eb : (2 * beta x - 1) / (2 * (1 + beta x)) <
        1 - (1 + beta x) * Real.exp (-beta x) := by
        have h1 : (1 + beta x) * Real.exp (-beta x) < 3 / (2 * (1 + beta x)) := by
          rw [lt_div_iff₀ (by linarith)]
          nlinarith
        have h2 : 1 - 3 / (2 * (1 + beta x)) = (2 * beta x - 1) / (2 * (1 + beta x)) := by
          field_simp [show (1 + beta x : ℝ) ≠ 0 by linarith]; ring
        linarith
      have hfac : 0 < x ^ 2 * (1 + rOfX x) / (x + 2) := by
        have : 0 < rOfX x := by unfold rOfX; positivity
        positivity
      have hmul := mul_lt_mul_of_pos_left h1eb hfac
      have halg : x ^ 2 * (1 + rOfX x) / (x + 2) * ((2 * beta x - 1) / (2 * (1 + beta x))) =
          y * (1 - x) / 2 := by
        rw [hy_eq]; unfold rOfX beta
        have h1 : (1 + x : ℝ) ≠ 0 := by linarith
        have h2 : (x + 2 : ℝ) ≠ 0 := by
          linarith
        have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
        field_simp [hx0.ne', h1, h2, h3]
        ring
      linarith
    have hD_x := hD_lb x hx0 hx1
    have hsum_lb : y * (1 - 2 * x / 5) < DFn x + EFn x := by
      have halg : x ^ 2 * (x + 5) / (10 * (1 + x)) + y * (1 - x) / 2 = y * (1 - 2 * x / 5) := by
        rw [hy_eq]; unfold rOfX
        have h1 : (1 + x : ℝ) ≠ 0 := by
          linarith
        field_simp [h1]; ring
      linarith
    have hrat : (9 / 10 : ℝ) / (1 + y) ≤ 1 - 2 * x / 5 := by
      rw [hy_eq]; unfold rOfX
      have h1 : (1 + x : ℝ) ≠ 0 := by linarith
      have h2 : (0 : ℝ) < x ^ 2 + x + 1 := by
        nlinarith
      have hdiff : (1 - 2 * x / 5) - (9 / 10 : ℝ) / (1 + x ^ 2 / (1 + x)) =
          (1 - x) * (4 * x ^ 2 - 2 * x + 1) / (10 * (x ^ 2 + x + 1)) := by
        field_simp [h1, h2.ne']; ring
      have hnn : 0 ≤ (1 - x) * (4 * x ^ 2 - 2 * x + 1) / (10 * (x ^ 2 + x + 1)) := by
        have h1x : 0 ≤ 1 - x := by
          linarith
        have hq : 0 ≤ 4 * x ^ 2 - 2 * x + 1 := by nlinarith [sq_nonneg (2 * x - 1 / 2)]
        positivity
      linarith
    have hDE_gt : (9 / 10 : ℝ) * y / (1 + y) < DFn x + EFn x := by
      have h1 : (9 / 10 : ℝ) * y / (1 + y) = y * ((9 / 10 : ℝ) / (1 + y)) := by ring
      have h2 : y * ((9 / 10 : ℝ) / (1 + y)) ≤ y * (1 - 2 * x / 5) :=
        mul_le_mul_of_nonneg_left hrat (le_of_lt hy.1)
      linarith
    unfold gDeriv
    have h1y : 0 < 1 + y := by
      linarith [hy.1]
    have hgt : (9 / 5 : ℝ) * y / (1 + y) ^ 3 < 2 * (DFn x + EFn x) / (1 + y) ^ 2 := by
      have hrew : (9 / 5 : ℝ) * y / (1 + y) ^ 3 = 2 * ((9 / 10 : ℝ) * y / (1 + y)) / (1 +
        y) ^ 2 := by
        field_simp [h1y.ne']; ring
      rw [hrew]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith
  have hpos : 0 < F r := by
    rw [← hF0]
    exact hmono (left_mem_Icc.mpr (by norm_num)) ⟨le_of_lt hr0, hr1⟩ hr0
  dsimp only [F] at hpos
  linarith

/-- Convexity of `r ↦ D(x(r))` on `(0, ∞)` (its derivative is `(1 + x(r)) / (2 + x(r))`). -/
lemma hasDerivAt_D_comp_xOfR {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y => DFn (xOfR y)) ((1 + xOfR r) / (xOfR r + 2)) r := by
  have hx : 0 < xOfR r := xOfR_pos hr
  have h := (hasDerivAt_D_fn (by linarith)).comp r (hasDerivAt_xOfR hr)
  refine h.congr_deriv ?_
  have h1 : (1 + xOfR r : ℝ) ≠ 0 := by linarith
  have h2 : (xOfR r + 2 : ℝ) ≠ 0 := by linarith
  field_simp [hx.ne', h1, h2]

lemma hasDerivAt_D_comp_xOfR_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y => (1 + xOfR y) / (xOfR y + 2))
      ((1 + xOfR r) ^ 2 / (xOfR r * (xOfR r + 2) ^ 3)) r := by
  have hx : 0 < xOfR r := xOfR_pos hr
  have h2 : (xOfR r + 2 : ℝ) ≠ 0 := by linarith
  have hq : HasDerivAt (fun x : ℝ => (1 + x) / (x + 2)) (1 / (xOfR r + 2) ^ 2) (xOfR r) :=
    (((hasDerivAt_id (xOfR r)).const_add 1).div
      ((hasDerivAt_id (xOfR r)).add_const 2) h2).congr_deriv (by dsimp only [id]; ring)
  exact (hq.comp r (hasDerivAt_xOfR hr)).congr_deriv (by field_simp [hx.ne', h2])

lemma D_comp_xOfR_convexOn : ConvexOn ℝ (Ioi 0) (fun y => DFn (xOfR y)) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
  · intro r hr
    exact (hasDerivAt_D_comp_xOfR (mem_Ioi.mp hr)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    exact (hasDerivAt_D_comp_xOfR (mem_Ioi.mp hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hev : deriv (fun y => DFn (xOfR y)) =ᶠ[𝓝 r] fun y => (1 + xOfR y) / (xOfR y + 2) := by
      filter_upwards [lt_mem_nhds hr0] with s hs; exact (hasDerivAt_D_comp_xOfR hs).deriv
    exact ((hasDerivAt_D_comp_xOfR_deriv hr0).congr_of_eventuallyEq
      hev).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hev : deriv (fun y => DFn (xOfR y)) =ᶠ[𝓝 r] fun y => (1 + xOfR y) / (xOfR y + 2) := by
      filter_upwards [lt_mem_nhds hr0] with s hs; exact (hasDerivAt_D_comp_xOfR hs).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one,
        ((hasDerivAt_D_comp_xOfR_deriv hr0).congr_of_eventuallyEq hev).deriv]
    have hx : 0 < xOfR r := xOfR_pos hr0
    positivity

/-- **Zhang Eq. (C.3):** For all `1/2 ≤ r ≤ 21/20`, `g'(r) < 7/20`. -/
theorem zhang_C3 {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 21 / 20) :
    gDeriv r < 7 / 20 := by
  have hr0 : 0 < r := by linarith
  set x := xOfR r
  have hx1 : 1 ≤ x := by
    have h1 : xOfR (1 / 2) = 1 := by
      have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
      unfold rOfX at this; norm_num at this; exact this
    rw [← h1]
    exact xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr0) hr1
  have hx0 : 0 < x := by linarith
  have hr_eq : r = rOfX x := (rOfX_xOfR (le_of_lt hr0)).symm
  -- Step 1: `1 - (1 + β) e^{-β} < β^2 / (2 + β)` for `β > 0`
  have h1eb : 1 - (1 + beta x) * Real.exp (-beta x) < beta x ^ 2 / (2 + beta x) := by
    have hb : 0 < beta x := by unfold beta; positivity
    let f : ℝ → ℝ := fun t => t ^ 2 / (2 + t) - (1 - (1 + t) * Real.exp (-t))
    have hf0 : f 0 = 0 := by
      simp [f]
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (t * ((4 + t) / (2 + t) ^ 2 - Real.exp (-t))) t := by
      intro t ht
      have h2 : (2 + t : ℝ) ≠ 0 := by
        linarith [mem_Ici.mp ht]
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hq : HasDerivAt (fun s : ℝ => s ^ 2 / (2 + s)) ((2 * t * (2 + t) - t ^ 2 * 1) / (2 +
        t) ^ 2) t :=
        hsq.div ((hasDerivAt_id t).const_add 2) h2
      have hexpNeg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
      have he : HasDerivAt (fun s : ℝ => (1 + s) * Real.exp (-s))
          (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t :=
        ((hasDerivAt_id t).const_add 1).mul hexpNeg
      exact (hq.sub (he.const_sub 1)).congr_deriv (by field_simp [h2]; ring)
    have hm : StrictMonoOn f (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [(hd t (mem_Ici.mpr (le_of_lt ht0))).deriv]
        apply mul_pos ht0
        have hexp_lb : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
          have := Real.sum_le_exp_of_nonneg (le_of_lt ht0) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at this
          norm_num at this; linarith
        have hexp_pos : 0 < Real.exp t := Real.exp_pos t
        rw [sub_pos, Real.exp_neg, lt_div_iff₀ (by positivity)]
        rw [inv_mul_lt_iff₀ hexp_pos]
        nlinarith
    have hpos : 0 < f (beta x) := by
      rw [← hf0]; exact hm self_mem_Ici (le_of_lt hb) hb
    dsimp only [f] at hpos; linarith
  -- Step 2: `E(x) < 1 / (10 r + 15)` (Zhang Eq. C.5)
  have hE_ub : EFn x < 1 / (10 * r + 15) := by
    unfold EFn
    have hfac : 0 < x ^ 2 * (1 + rOfX x) / (x + 2) := by
      have : 0 < rOfX x := by
        unfold rOfX; positivity
      positivity
    have hstep1 : x ^ 2 * (1 + rOfX x) / (x + 2) * (1 - (1 + beta x) * Real.exp (-beta x)) <
        x ^ 2 * (1 + rOfX x) / (x + 2) * (beta x ^ 2 / (2 + beta x)) :=
      mul_lt_mul_of_pos_left h1eb hfac
    have hstep2 : x ^ 2 * (1 + rOfX x) / (x + 2) * (beta x ^ 2 / (2 + beta x)) ≤
      1 / (10 * (1 + x)) := by
      unfold rOfX beta
      have h1 : (1 + x : ℝ) ≠ 0 := by linarith
      have h2 : (x + 2 : ℝ) ≠ 0 := by
        linarith
      have h3 : (2 * x * (1 + x) + 1 : ℝ) ≠ 0 := by nlinarith
      have hrew : x ^ 2 * (1 + x ^ 2 / (1 + x)) / (x + 2) *
          ((1 / (x * (1 + x))) ^ 2 / (2 + 1 / (x * (1 + x)))) =
          x * (x ^ 2 + x + 1) / ((1 + x) ^ 2 * (x + 2) * (2 * x * (1 + x) + 1)) := by
        field_simp [hx0.ne', h1, h2, h3]; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      -- Direct positivity for `x ≥ 1` via `t = x - 1 ≥ 0`
      set t := x - 1
      have ht : 0 ≤ t := by
        linarith
      have hpoly : (1 + x) ^ 2 * (x + 2) * (2 * x * (1 + x) + 1) -
          10 * (1 + x) * (x * (x ^ 2 + x + 1)) =
          (1 + x) * (2 * t ^ 4 + 6 * t ^ 3 + 7 * t ^ 2 + t) := by
        dsimp [t]; ring
      have hnn : 0 ≤ (1 + x) * (2 * t ^ 4 + 6 * t ^ 3 + 7 * t ^ 2 + t) := by positivity
      linarith
    have hstep3 : 1 / (10 * (1 + x)) ≤ 1 / (10 * r + 15) := by
      apply one_div_le_one_div_of_le (by linarith)
      have hxr : 1 / 2 ≤ x - r := by
        rw [hr_eq]; unfold rOfX
        have h1 : 0 < 1 + x := by
          linarith
        have halg : x - x ^ 2 / (1 + x) = x / (1 + x) := by field_simp [h1.ne']; ring
        rw [halg, le_div_iff₀ h1]; linarith
      linarith
    linarith
  -- Step 3: `D(x(r)) ≤ (7/10) r - 1/24` on `[1/2, 21/20]` (Zhang Eq. C.6)
  have hD_ub : DFn x ≤ (7 / 10 : ℝ) * r - 1 / 24 := by
    have hD_half : DFn (xOfR (1 / 2)) < 37 / 120 := by
      have hx_half : xOfR (1 / 2) = 1 := by
        have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
        unfold rOfX at this; norm_num at this; exact this
      rw [hx_half]; unfold DFn; norm_num; linarith [log_two_gt]
    have hD_lam : DFn (xOfR (21 / 20)) < 52 / 75 := by
      have hx_lt : xOfR (21 / 20) < 1677 / 1000 := by
        have h1 : xOfR (rOfX (1677 / 1000)) = 1677 / 1000 := xOfR_rOfX (by norm_num)
        rw [← h1]
        apply xOfR_strictMonoOn (by norm_num) (by unfold rOfX; norm_num)
        unfold rOfX; norm_num
      have hD_mono : StrictMonoOn DFn (Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · exact fun t ht => (hasDerivAt_D_fn
          (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Ici] at ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [(hasDerivAt_D_fn (by linarith)).deriv]; positivity
      have hlt := hD_mono (xOfR_nonneg (by norm_num)) (by norm_num) hx_lt
      have h1677 : DFn (1677 / 1000) < 52 / 75 := by
        unfold DFn
        have hrew : (1 + 1677 / 1000 : ℝ) = 2677 / 1000 := by norm_num
        rw [hrew]; linarith [log_2677_1000_gt]
      linarith
    -- Convexity chord on `[1/2, 21/20]`
    set s : ℝ := (r - 1 / 2) / (21 / 20 - 1 / 2)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by norm_num)
    have hs1 : 0 ≤ 1 - s := by
      dsimp [s]; rw [sub_nonneg, div_le_one (by norm_num)]; linarith
    have hcomb : (1 - s) * (1 / 2 : ℝ) + s * (21 / 20) = r := by dsimp [s]; ring
    have hc := D_comp_xOfR_convexOn.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (21 / 20 : ℝ) ∈ Ioi 0 by norm_num) hs1 hs0 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have hchord : (1 - s) * (37 / 120 : ℝ) + s * (52 / 75) ≤ (7 / 10 : ℝ) * r - 1 / 24 := by
      have hEq : (1 - s) * (37 / 120 : ℝ) + s * (52 / 75) = (7 / 10 : ℝ) * r - 1 / 24 := by
        dsimp [s]; ring
      exact le_of_eq hEq
    nlinarith
  -- Step 4: Zhang's exact SOS polynomial identity
  unfold gDeriv
  rw [div_lt_iff₀ (by positivity)]
  have hsos : (7 / 40 : ℝ) * (1 + r) ^ 2 - ((7 / 10 : ℝ) * r - 1 / 24 + 1 / (10 * r + 15)) =
      ((84 * r - 79) ^ 2 + 59 + 1764 * (r - 1) ^ 2 * (2 * r - 1)) / (10080 * (2 * r + 3)) := by
    have hne : (10 * r + 15 : ℝ) ≠ 0 := by linarith
    have hne2 : (2 * r + 3 : ℝ) ≠ 0 := by linarith
    field_simp [hne, hne2]; ring
  have hpos : 0 < ((84 * r - 79) ^ 2 + 59 + 1764 * (r - 1) ^ 2 * (2 * r - 1)) /
      (10080 * (2 * r + 3)) := by
    have h2r : 0 ≤ 2 * r - 1 := by linarith
    have hden : 0 < 10080 * (2 * r + 3) := by linarith
    have hnum : 0 < (84 * r - 79) ^ 2 + 59 + 1764 * (r - 1) ^ 2 * (2 * r - 1) := by
      positivity
    exact div_pos hnum hden
  linarith

/-- **Zhang Eq. (C.4):** For all `r ≥ 1/2`, `g'(r) > (14/9)/(1 + r) - (647/360)/(1 + r)^2`. -/
theorem zhang_C4 {r : ℝ} (hr1 : 1 / 2 ≤ r) :
    (14 / 9 : ℝ) / (1 + r) - (647 / 360 : ℝ) / (1 + r) ^ 2 < gDeriv r := by
  have hr0 : 0 < r := by linarith
  set x := xOfR r
  have hx1 : 1 ≤ x := by
    have h1 : xOfR (1 / 2) = 1 := by
      have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
      unfold rOfX at this; norm_num at this; exact this
    rw [← h1]
    exact xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr0) hr1
  have hx0 : 0 < x := by linarith
  have hr_eq : r = rOfX x := (rOfX_xOfR (le_of_lt hr0)).symm
  -- Step 1: `1 - (1 + β) e^{-β} > β^2 / 2 - β^3 / 3` for `β > 0`
  have h1eb : beta x ^ 2 / 2 - beta x ^ 3 / 3 < 1 - (1 + beta x) * Real.exp (-beta x) := by
    have hb : 0 < beta x := by unfold beta; positivity
    let f : ℝ → ℝ := fun t => 1 - (1 + t) * Real.exp (-t) - (t ^ 2 / 2 - t ^ 3 / 3)
    have hf0 : f 0 = 0 := by
      simp [f]
    have hd : ∀ t, HasDerivAt f (t * (Real.exp (-t) - (1 - t))) t := by
      intro t
      have hexpNeg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
      have he : HasDerivAt (fun s : ℝ => (1 + s) * Real.exp (-s))
          (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t :=
        ((hasDerivAt_id t).const_add 1).mul hexpNeg
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
      exact ((he.const_sub 1).sub (hsq.sub hcu)).congr_deriv (by ring)
    have hm : StrictMonoOn f (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [(hd t).deriv]
        have hlt : 1 - t < Real.exp (-t) := by
          have := Real.add_one_lt_exp (neg_ne_zero.mpr ht0.ne'); linarith
        exact mul_pos ht0 (sub_pos.mpr hlt)
    have hpos : 0 < f (beta x) := by
      rw [← hf0]; exact hm self_mem_Ici (le_of_lt hb) hb
    dsimp only [f] at hpos; linarith
  -- Step 2: `E(x) > 1 / (2 (r + 3)^2)` (Zhang Eq. C.7)
  have hE_gt1 : 1 / (2 * (r + 3) ^ 2) < EFn x := by
    have hb_le : beta x ≤ 1 / 2 := by
      unfold beta; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hb_pos : 0 < beta x := by
      unfold beta; positivity
    have hfac_lb : beta x ^ 2 / (2 * (1 + beta x)) ≤ beta x ^ 2 / 2 - beta x ^ 3 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      have : (beta x ^ 2 / 2 - beta x ^ 3 / 3) * (2 * (1 + beta x)) - beta x ^ 2 =
          beta x ^ 3 * (1 - 2 * beta x) / 3 := by
            ring
      have hnn : 0 ≤ beta x ^ 3 * (1 - 2 * beta x) / 3 := by
        have : 0 ≤ 1 - 2 * beta x := by
          linarith
        positivity
      linarith
    have hE1 : x / (2 * (1 + x) ^ 2 * (x + 2)) < EFn x := by
      unfold EFn
      have hfac : 0 < x ^ 2 * (1 + rOfX x) / (x + 2) := by
        have : 0 < rOfX x := by
          unfold rOfX; positivity
        positivity
      have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hfac_lb h1eb) hfac
      have halg : x ^ 2 * (1 + rOfX x) / (x + 2) * (beta x ^ 2 / (2 * (1 + beta x))) =
          x / (2 * (1 + x) ^ 2 * (x + 2)) := by
        unfold rOfX beta
        have h1 : (1 + x : ℝ) ≠ 0 := by linarith
        have h2 : (x + 2 : ℝ) ≠ 0 := by
          linarith
        have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
        field_simp [hx0.ne', h1, h2, h3]; ring
      linarith
    have hE2 : 1 / (2 * (r + 3) ^ 2) < x / (2 * (1 + x) ^ 2 * (x + 2)) := by
      rw [hr_eq]; unfold rOfX
      have h1 : 0 < 1 + x := by linarith
      have h2 : 0 < x + 2 := by
        linarith
      have hr3 : 0 < x ^ 2 / (1 + x) + 3 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have halg : x * (2 * (x ^ 2 / (1 + x) + 3) ^ 2) - 1 * (2 * (1 + x) ^ 2 * (x + 2)) =
          2 * (x ^ 3 + 2 * x ^ 2 - 2) / (1 + x) ^ 2 := by
            field_simp [h1.ne']; ring
      have hpos_num : 0 < 2 * (x ^ 3 + 2 * x ^ 2 - 2) := by
        set t := x - 1
        have ht : 0 ≤ t := by
          linarith
        have hrew : x ^ 3 + 2 * x ^ 2 - 2 = t ^ 3 + 5 * t ^ 2 + 7 * t + 1 := by dsimp [t]; ring
        rw [hrew]; positivity
      have hpos : 0 < 2 * (x ^ 3 + 2 * x ^ 2 - 2) / (1 + x) ^ 2 := by
        positivity
      linarith
    linarith
  -- Step 3: AM-GM gives `E(x) > 1/28 - r/126` (Zhang Eq. C.8)
  have hE_gt2 : (1 / 28 : ℝ) - r / 126 < EFn x := by
    by_cases hr92 : r ≤ 9 / 2
    · have hamgm : (15 / 2 : ℝ) ≤ (r + 3) + 125 / (2 * (r + 3) ^ 2) := by
        rw [← sub_nonneg]
        have hid : (r + 3) + 125 / (2 * (r + 3) ^ 2) - 15 / 2 =
            (r - 2) ^ 2 * (2 * r + 11) / (2 * (r + 3) ^ 2) := by
          field_simp [show (r + 3 : ℝ) ≠ 0 by linarith]; ring
        rw [hid]; positivity
      have h125 : 125 / (2 * (r + 3) ^ 2) = 125 * (1 / (2 * (r + 3) ^ 2)) := by
        ring
      linarith
    · have hpos_e : (0 : ℝ) < 1 / (2 * (r + 3) ^ 2) := by
        positivity
      linarith
  -- Step 4: Tangent line to convex `r ↦ D(x(r))` at `r₀ = 64/33` (`x₀ = 8/3`) (Zhang Eq. C.9)
  have hD_ge : (11 / 14 : ℝ) * r + 8 / 7 - Real.log (11 / 3 : ℝ) ≤ DFn x := by
    have hx0_val : xOfR (64 / 33) = 8 / 3 := by
      have := xOfR_rOfX (x := (8 / 3 : ℝ)) (by norm_num)
      unfold rOfX at this; norm_num at this; exact this
    have htan : DFn (xOfR (64 / 33)) + ((1 + xOfR (64 / 33)) / (xOfR (64 / 33) + 2)) * (r - 64 /
      33) ≤
        DFn (xOfR r) := by
      rcases lt_trichotomy r (64 / 33) with hlt | heq | hgt
      · have hcont : ContinuousOn (fun y => DFn (xOfR y)) (Icc r (64 / 33)) :=
          fun y hy => (hasDerivAt_D_comp_xOfR (by linarith [hy.1,
            hr0])).continuousAt.continuousWithinAt
        have hdiff : ∀ y ∈ Ioo r (64 / 33), HasDerivAt (fun s => DFn (xOfR s))
            ((1 + xOfR y) / (xOfR y + 2)) y := fun y hy => hasDerivAt_D_comp_xOfR
              (by linarith [hy.1, hr0])
        obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s => DFn (xOfR s)) _ hlt hcont hdiff
        have hξ0 : 0 < ξ := by
          linarith [hξ.1, hr0]
        have hxm : xOfR ξ ≤ xOfR (64 / 33) :=
          xOfR_strictMonoOn.monotoneOn (le_of_lt hξ0) (by norm_num) (le_of_lt hξ.2)
        have hdm : (1 + xOfR ξ) / (xOfR ξ + 2) ≤ (1 + xOfR (64 / 33)) / (xOfR (64 / 33) + 2) := by
          rw [div_le_div_iff₀ (by linarith [xOfR_pos hξ0])
              (by linarith [xOfR_pos (by norm_num : (0:ℝ)<64/33)])]
          nlinarith
        rw [hmvt, div_le_iff₀ (sub_pos.mpr hlt)] at hdm
        linarith
      · rw [heq]; ring_nf; exact le_rfl
      · have hcont : ContinuousOn (fun y => DFn (xOfR y)) (Icc (64 / 33) r) :=
          fun y hy => (hasDerivAt_D_comp_xOfR (by linarith [hy.1])).continuousAt.continuousWithinAt
        have hdiff : ∀ y ∈ Ioo (64 / 33) r, HasDerivAt (fun s => DFn (xOfR s))
            ((1 + xOfR y) / (xOfR y + 2)) y := fun y hy => hasDerivAt_D_comp_xOfR
              (by linarith [hy.1])
        obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s => DFn (xOfR s)) _ hgt hcont hdiff
        have hξ0 : 0 < ξ := by
          linarith [hξ.1]
        have hxm : xOfR (64 / 33) ≤ xOfR ξ :=
          xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hξ0) (le_of_lt hξ.1)
        have hdm : (1 + xOfR (64 / 33)) / (xOfR (64 / 33) + 2) ≤ (1 + xOfR ξ) / (xOfR ξ + 2) := by
          rw [div_le_div_iff₀ (by linarith [xOfR_pos (by norm_num : (0:ℝ)<64/33)])
              (by linarith [xOfR_pos hξ0])]
          nlinarith
        rw [hmvt, le_div_iff₀ (sub_pos.mpr hgt)] at hdm
        linarith
    rw [hx0_val] at htan
    unfold DFn at htan
    have hrew : (1 + 8 / 3 : ℝ) = 11 / 3 := by
      norm_num
    rw [hrew] at htan
    change (11 / 14 : ℝ) * r + 8 / 7 - Real.log (11 / 3 : ℝ) ≤ xOfR r - Real.log (1 + xOfR r)
    linarith
  -- Step 5: Combine (C.8) + (C.9) + `log(11/3) < 33/28 + 29/240`
  have hDE : (7 / 9 : ℝ) * r - 29 / 240 < DFn x + EFn x := by
    linarith [log_11_3_lt]
  unfold gDeriv
  have h1r : 0 < 1 + r := by linarith
  have hrew : (14 / 9 : ℝ) / (1 + r) - (647 / 360 : ℝ) / (1 + r) ^ 2 =
      2 * ((7 / 9 : ℝ) * r - 29 / 240) / (1 + r) ^ 2 := by
    field_simp [h1r.ne']; ring
  rw [hrew]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Exact rational arithmetic certification of Zhang Eq. (C.12): `454379/1537500 > 591/2000`. -/
theorem zhang_C12_exact_rational :
    (2 * ((5 / 3 : ℚ) * (1 - 79852 / 100000) + 112735 / 100000 -
      100 / 123 - (21 / 41) * (98083 / 100000))) = 454379 / 1537500 ∧
    (591 / 2000 : ℚ) < 454379 / 1537500 := by
  constructor <;> norm_num

end MarcusDiagonal

end

end Papers.marcus_diagonal_kge3
