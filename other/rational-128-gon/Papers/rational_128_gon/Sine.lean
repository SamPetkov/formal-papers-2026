module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Rational 128-Gon Near Reinhardt's Perimeter Bound",
Hexagon 2612.02975v1 (16 December 2026), https://hexagonmath.org/2612.02975v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/rational-128-gon/tree/cefc7a6003db24ef96c36de44ccc2078009fed75
-/

public import Mathlib

/-!
# Rational upper bound on `256 sin (π / 256)`

Six applications of the cosine half-angle identity give a rational lower bound on `cos (π / 128)`,
and one final bisection bounds `256 sin (π / 256)` from above using exact rational squaring.
-/

namespace Papers.rational_128_gon

@[expose] public section

namespace SmallPolygon
open Real

/-- Numerator of an upper bound for 256 sin (π / 256) at scale 10^70. -/
def B : ℕ := 31415138011443010763285150594568223079353138154929280097898683511674652

private lemma halve {x y a b : ℝ} (h : a ≤ cos x) (hl : -π ≤ x) (hr : x ≤ π)
    (hy : y = x / 2) (hs : b ^ 2 ≤ (1 + a) / 2) : b ≤ cos y := by
  rw [hy, Real.cos_half hl hr]
  exact Real.le_sqrt_of_sq_le (hs.trans (by gcongr))

private lemma sine_bound {a b : ℝ} (h : a ≤ cos (π / 128)) (hb : 0 ≤ b)
    (hs : (1 - a) / 2 ≤ (b / 256) ^ 2) : 256 * sin (π / 256) ≤ b := by
  rw [show π / 256 = π / 128 / 2 by ring,
      Real.sin_half_eq_sqrt (by positivity) (by linarith only [Real.pi_pos])]
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 256)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, le_trans (by gcongr) hs⟩

/-- Rational upper bound on the universal perimeter benchmark for 128 vertices. -/
theorem upper_sine : 256 * Real.sin (Real.pi / 256) ≤ (B : ℝ) / 10^70 := by
  have h2 : (0 : ℝ) ≤ cos (π / 2) := Real.cos_pi_div_two.ge
  have h4 :
      (70710678118654752440084436210484903928483593768847403658833986899536623923105351 : ℝ)
        / 10^80 ≤ cos (π / 4) :=
    halve h2 (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
      (by ring) (by norm_num)
  have h8 :
      (92387953251128675612818318939678828682241662586364248611509773128053500750110235 : ℝ)
        / 10^80 ≤ cos (π / 8) :=
    halve h4 (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
      (by ring) (by norm_num)
  have h16 :
      (98078528040323044912618223613423903697393373089333609500291608854530651354960506 : ℝ)
        / 10^80 ≤ cos (π / 16) :=
    halve h8 (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
      (by ring) (by norm_num)
  have h32 :
      (99518472667219688624483695310947992157547486872985706183361296578489016689458653 : ℝ)
        / 10^80 ≤ cos (π / 32) :=
    halve h16 (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
      (by ring) (by norm_num)
  have h64 :
      (99879545620517239271477160475910069444320361470461179434281707368560990595215740 : ℝ)
        / 10^80 ≤ cos (π / 64) :=
    halve h32 (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
      (by ring) (by norm_num)
  have h128 :
      (99969881869620422011576564966617219685006108125772962464412378792638166875471477 : ℝ)
        / 10^80 ≤ cos (π / 128) :=
    halve h64 (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
      (by ring) (by norm_num)
  exact sine_bound h128 (by positivity) (by norm_num [B])

end SmallPolygon

end

end Papers.rational_128_gon
