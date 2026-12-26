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

public import Papers.marcus_ext_d_rank1.BernsteinRayCertsB

/-!
# Exact Rational Bernstein and Shifted-Ray Certificates (Part C)
-/

namespace Papers.marcus_ext_d_rank1

@[expose] public section

open scoped BigOperators
open Real Set

namespace ExtensionD


/-- Auxiliary def `surLemEoddD`. -/
def surLemEoddD : List ℤ := [0, 0, 0, 6]
lemma sur_lem_eodd_eq {y : ℝ} (hy : 2 ≤ y) :
    expOdd3Fn ((1 / y)) = evalPoly surLemEoddN y / evalPoly surLemEoddD y := by
  have s1_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s1 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s2_d : evalPoly [0, 0, 0, 6] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s2 : expOdd3Fn ((1 / y)) = evalPoly [-1, 3, -6, 6] y / evalPoly [0, 0, 0, 6] y := by
    refine (congrArg expOdd3Fn s1).trans ?_
    exact rat_comp_eq (P := [6, -6, 3, -1]) (Q := [6]) (deg := 3) (G := [1])
      (hF := fun z hz => expOdd3_rat_eq z hz) (hV := s1_d) (hD := s2_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s2

/-- Auxiliary def `sur2HiN`. -/
def sur2HiN : List ℤ := [-15000, -607500, -11478750, -136520625, -1169534061, -7800805408,
  -42063389463, -184377404756, -650347496535, -1824655516684, -4019916486817, -6760265212332,
  -8078156367669, -5361198747660, 1998445031793, 10477292929614, 14570303868459, 12456647737848,
  7682662460835, 4293581432013, 2662337646054, 1450393844364, 492605771778, 75331761750]
/-- Auxiliary def `sur2HiD`. -/
def sur2HiD : List ℤ := [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000,
  208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000,
  55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000,
  2465886240000, 414523980000, 31886460000]
private lemma sur_2_hi_eq_part1 {y : ℝ} (hy : 2 ≤ y) :
    (evalPoly [0, 0, 0, 0, 60000, 60000, 60000] y ≠ 0) ∧
      (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) = evalPoly [-1875, 625,
    -14375, 77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 60000, 60000,
      60000] y) ∧ (evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496,
    77944680, 103926240, 93533616, 51018336, 12754584] y ≠ 0) ∧ ((((expOdd3Fn ((1 / y)) * (Delta3
    y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) *
    (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) *
    (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) =
    evalPoly [-1, -18, -90, 71, -180, -26622, -190242, -610092, -1251315, -2228472, -2186028,
    408969, 3149496, 25771608, 18423288, 23383404] y / evalPoly [0, 0, 0, 24, 864, 14256, 142560,
    962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336,
    12754584] y) := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [0, 0, 0, 0, 180000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s4 : yeSmall4Fn ((1 / y)) = evalPoly [1875, -2500, 15000, -90000, -76086,
    180000] y / evalPoly [0, 0, 0, 0, 180000] y := by
    refine (congrArg yeSmall4Fn s3).trans ?_
    exact rat_comp_eq (P := [180000, -76086, -90000, 15000, -2500, 1875]) (Q := [0,
      180000]) (deg := 5) (G := [1])
      (hF := fun z hz => yeSmall4_rat_eq z hz) (hV := s3_d) (hD := s4_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [0, 0, 0, 0, 180000, 180000,
    180000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y))) = evalPoly [-1875, 625, -14375,
    77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 180000, 180000, 180000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 0, 0, 60000, 60000, 60000] y ≠ 0 := (evalPoly_pos_of_any
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) = evalPoly [-1875, 625,
    -14375, 77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 60000, 60000, 60000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [3]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496,
    77944680, 103926240, 93533616, 51018336, 12754584] y ≠ 0 := (evalPoly_pos_of_any
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) *
    (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) *
    (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) =
    evalPoly [-1, -18, -90, 71, -180, -26622, -190242, -610092, -1251315, -2228472, -2186028,
    408969, 3149496, 25771608, 18423288, 23383404] y / evalPoly [0, 0, 0, 24, 864, 14256, 142560,
    962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336,
    12754584] y := helper_2_hi_z3_eq hy
  exact ⟨s6_d, s6, s7_d, s7⟩

lemma sur_2_hi_eq {y : ℝ} (hy : 2 ≤ y) :
    ((((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 / y)) *
      (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
      (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
      (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 +
      rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y -
      2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) =
      evalPoly sur2HiN y / evalPoly sur2HiD y := by
  obtain ⟨s6_d, s6, s7_d, s7⟩ := sur_2_hi_eq_part1 hy
  have s8_d : evalPoly [0, 0, 1, 2, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s8 : ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2) = evalPoly [-1, -2, 0, 2] y / evalPoly [0, 0, 1, 2,
    1] y := by
    rw [eq_div_iff s8_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    have hy0 : (y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1, hy0]; ring
  have s9_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s9 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s10_d : evalPoly [0, 0, 2, 4, 2] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s10 : ((1 / 2 : ℝ) * ((y ^ 2 - (1 + rOfY y ^ 2)) / y ^ 2)) = evalPoly [-1, -2, 0,
    2] y / evalPoly [0, 0, 2, 4, 2] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s8).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s8_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (2 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [2, 2, 1] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s12_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s12 : (6931 / 10000 : ℝ) = evalPoly [6931] y / evalPoly [10000] y := by simp [evalPoly]
  have s13_d : evalPoly [2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s13 : ((y - 2) / 2) = evalPoly [-2, 1] y / evalPoly [2] y := by simp [evalPoly]; ring
  have s14_d : evalPoly [24, 36, 18, 3] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : logLb2 (((y - 2) / 2)) = evalPoly [-64, 0, 0, 8] y / evalPoly [24, 36, 18, 3] y := by
    refine (congrArg logLb2 s13).trans ?_
    exact rat_comp_eq (P := [0, 24, 24, 8]) (Q := [24, 36, 18, 3]) (deg := 3) (G := [1])
      (hF := fun z hz => logLb2_rat_eq z hz) (hV := s13_d) (hD := s14_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [240000, 360000, 180000, 30000] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s15 : ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))) = evalPoly [-473656, 249516, 124758,
    100793] y / evalPoly [240000, 360000, 180000, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s12 s14).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s12_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [240000, 600000, 780000, 570000, 210000,
    30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s16 : ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2)))) =
    evalPoly [-947312, -448280, 274892, 700618, 326344, 100793] y / evalPoly [240000, 600000,
    780000, 570000, 210000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s15).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s11_d) (hD2 := s15_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [0, 3] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s17 : (1 / (3 * y)) = evalPoly [1] y / evalPoly [0, 3] y := by simp [evalPoly]; ring
  have s18_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s19_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s19 : (10987 / 10000 : ℝ) = evalPoly [10987] y / evalPoly [10000] y := by simp [evalPoly]
  have s20_d : evalPoly [0, 30000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s20 : ((10987 / 10000 : ℝ) + (1 / (3 * y))) = evalPoly [10000, 32961] y / evalPoly [0,
    30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s19 s17).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s19_d) (hD2 := s17_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s21_d : evalPoly [30000, 30000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s21 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y)))) = evalPoly [0,
    10000, 32961] y / evalPoly [30000, 30000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s18 s20).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s18_d) (hD2 := s20_d) (hD := s21_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s22_d : evalPoly [0, 0, 0, 0, 60000, 2220000, 37860000, 394200000, 2797740000, 14309460000,
    54368820000, 155889360000, 339203700000, 558603540000, 688511340000, 621195480000, 393266340000,
    159432300000, 31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s22 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 /
    y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) = evalPoly [-1875, -69375, -1153125,
    -11478750, -77155789, -370220443, -1236410359, -2143054980, 4071563469, 43988420601,
    167653506267, 406059678666, 666475431345, 704304399699, 421517708379, -23479914312,
    -185316009246, -123774380370, 3234349926] y / evalPoly [0, 0, 0, 0, 60000, 2220000, 37860000,
    394200000, 2797740000, 14309460000, 54368820000, 155889360000, 339203700000, 558603540000,
    688511340000, 621195480000, 393266340000, 159432300000, 31886460000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s7).trans ?_
    exact rat_add_eq (G := [0, 0, 0, 24]) (hD1 := s6_d) (hD2 := s7_d) (hD := s22_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s23_d : evalPoly [0, 0, 0, 0, 60000, 2340000, 42360000, 472140000, 3624000000, 20299140000,
    85785480000, 278936460000, 705351240000, 1392900300000, 2144922120000, 2556821700000,
    2324168640000, 1567160460000, 744017400000, 223205220000,
    31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s23 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 /
    y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 +
    rOfY y ^ 2)) / y ^ 2))) = evalPoly [-1875, -73125, -1323750, -15024375, -122416414, -770910771,
    -3844857034, -14900706141, -42550626850, -79527267441, -51479839062, 221218461801, 899278444944,
    1783409561055, 2237376829122, 1739388752145, 635061820509, -156506433174, -270198120060,
    -85419220518, 3234349926] y / evalPoly [0, 0, 0, 0, 60000, 2340000, 42360000, 472140000,
    3624000000, 20299140000, 85785480000, 278936460000, 705351240000, 1392900300000, 2144922120000,
    2556821700000, 2324168640000, 1567160460000, 744017400000, 223205220000, 31886460000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s22 s10).trans ?_
    exact rat_add_eq (G := [0, 0, 2]) (hD1 := s22_d) (hD2 := s10_d) (hD := s23_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s24_d : evalPoly [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000,
    208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000,
    55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000,
    2465886240000, 414523980000, 31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s24 : (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 /
    y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 +
    rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y -
    2) / 2))))) = evalPoly [-15000, -607500, -11478750, -136520625, -1169534061, -7800645408,
    -42056542087, -184240613404, -648654380779, -1810123459194, -3928196010497, -6319793957358,
    -6435508429521, -548730449946, 13130785464633, 30803285823084, 43704614016351, 44885756854782,
    35232437614707, 21697185121623, 10521536340834, 3831771399426, 923638435002,
    110365415352] y / evalPoly [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000,
    208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000,
    55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000,
    2465886240000, 414523980000, 31886460000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s23 s16).trans ?_
    exact rat_add_eq (G := [30000, 30000, 30000]) (hD1 := s23_d) (hD2 := s16_d) (hD := s24_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s25_d : evalPoly [0, 0, 0, 0, 480000, 19440000, 367320000, 4299540000, 34914180000,
    208756320000, 952089660000, 3386336280000, 9525059460000, 21366821520000, 38385224460000,
    55256392080000, 63537642540000, 57913159680000, 41259898260000, 22440981960000, 8964819180000,
    2465886240000, 414523980000, 31886460000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s25 : ((((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + (((expOdd3Fn ((1 /
    y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))))) + ((1 / 2 : ℝ) * ((y ^ 2 - (1 +
    rOfY y ^ 2)) / y ^ 2))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y -
    2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) =
    evalPoly [-15000, -607500, -11478750, -136520625, -1169534061, -7800805408, -42063389463,
    -184377404756, -650347496535, -1824655516684, -4019916486817, -6760265212332, -8078156367669,
    -5361198747660, 1998445031793, 10477292929614, 14570303868459, 12456647737848, 7682662460835,
    4293581432013, 2662337646054, 1450393844364, 492605771778, 75331761750] y / evalPoly [0, 0, 0,
    0, 480000, 19440000, 367320000, 4299540000, 34914180000, 208756320000, 952089660000,
    3386336280000, 9525059460000, 21366821520000, 38385224460000, 55256392080000, 63537642540000,
    57913159680000, 41259898260000, 22440981960000, 8964819180000, 2465886240000, 414523980000,
    31886460000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s24 s21).trans ?_
    exact rat_sub_eq (G := [30000, 30000, 30000]) (hD1 := s24_d) (hD2 := s21_d) (hD := s25_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s25

/-- Auxiliary def `sur2FarN`. -/
def sur2FarN : List ℤ := [-22500, -247500, -718113, 1567031, 13750296, 31942242, 34507359,
  12811779, 2288574]
/-- Auxiliary def `sur2FarD`. -/
def sur2FarD : List ℤ := [0, 0, 30000, 390000, 2010000, 5220000, 7290000, 5670000, 2430000]
lemma sur_2_far_eq {y : ℝ} (hy : 16 ≤ y) :
    (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) *
      (Delta3 y))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y +
      1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) =
      evalPoly sur2FarN y / evalPoly sur2FarD y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s4 : yeSmall2Fn ((1 / y)) = evalPoly [2500, -5000, -4227, 10000] y / evalPoly [0, 0,
    10000] y := by
    refine (congrArg yeSmall2Fn s3).trans ?_
    exact rat_comp_eq (P := [10000, -4227, -5000, 2500]) (Q := [0, 10000]) (deg := 3) (G := [1])
      (hF := fun z hz => yeSmall2_rat_eq z hz) (hV := s3_d) (hD := s4_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [0, 0, 10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s5 : ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y))) = evalPoly [-2500, 2500, 6727, -773,
    -5773] y / evalPoly [0, 0, 10000, 10000, 10000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s6 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) = evalPoly [-7500, 7500,
    20181, -2319, -17319] y / evalPoly [0, 0, 10000, 10000, 10000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s7 : (1 - 1 / y) = evalPoly [-1, 1] y / evalPoly [0, 1] y := by
    have hy0 : (y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [hy0]; ring
  have s8_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108,
    81] y := by unfold Delta3; simp [evalPoly]; ring
  have s9_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((1 - 1 / y) * (Delta3 y)) = evalPoly [0, -3, -27, -51, 81] y / evalPoly [1, 12, 54,
    108, 81] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s8).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s7_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : (2 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [2, 2, 1] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s11_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s11 : (27724 / 10000 : ℝ) = evalPoly [27724] y / evalPoly [10000] y := by simp [evalPoly]
  have s12_d : evalPoly [2500, 2500, 2500] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ)) = evalPoly [13862, 13862,
    6931] y / evalPoly [2500, 2500, 2500] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s10 s11).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s10_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 3] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s13 : (1 / (3 * y)) = evalPoly [1] y / evalPoly [0, 3] y := by simp [evalPoly]; ring
  have s14_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s15_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s15 : (10987 / 10000 : ℝ) = evalPoly [10987] y / evalPoly [10000] y := by simp [evalPoly]
  have s16_d : evalPoly [0, 30000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s16 : ((10987 / 10000 : ℝ) + (1 / (3 * y))) = evalPoly [10000, 32961] y / evalPoly [0,
    30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s15 s13).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s15_d) (hD2 := s13_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [30000, 30000, 30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y)))) = evalPoly [0,
    10000, 32961] y / evalPoly [30000, 30000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s14 s16).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s14_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [0, 0, 10000, 130000, 670000, 1740000, 2430000, 1890000,
    810000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) *
    (Delta3 y))) = evalPoly [-7500, -82500, -294819, -195147, 947127, 1643994, 478983, -1758291,
    -592839] y / evalPoly [0, 0, 10000, 130000, 670000, 1740000, 2430000, 1890000, 810000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s9).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s6_d) (hD2 := s9_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [0, 0, 10000, 130000, 670000, 1740000, 2430000, 1890000,
    810000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) *
    (Delta3 y))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ))) = evalPoly [-7500, -82500,
    -239371, 525677, 4634419, 10959258, 12455751, 5727189, 1652805] y / evalPoly [0, 0, 10000,
    130000, 670000, 1740000, 2430000, 1890000, 810000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s18 s12).trans ?_
    exact rat_add_eq (G := [2500, 2500, 2500]) (hD1 := s18_d) (hD2 := s12_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [0, 0, 30000, 390000, 2010000, 5220000, 7290000, 5670000,
    2430000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s20 : (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((1 - 1 / y) *
    (Delta3 y))) + ((2 - y ^ 2 / (y ^ 2 + y + 1)) * (27724 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y +
    1)) * ((10987 / 10000 : ℝ) + (1 / (3 * y))))) = evalPoly [-22500, -247500, -718113, 1567031,
    13750296, 31942242, 34507359, 12811779, 2288574] y / evalPoly [0, 0, 30000, 390000, 2010000,
    5220000, 7290000, 5670000, 2430000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s19 s17).trans ?_
    exact rat_sub_eq (G := [10000, 10000, 10000]) (hD1 := s19_d) (hD2 := s17_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s20

/-- Auxiliary def `surLemYR4N`. -/
def surLemYR4N : List ℤ := [0, -12, 75, -212, 354, -348, 93, 304, -580, 564, -331, 100, 2, -12,
  3]
/-- Auxiliary def `surLemYR4D`. -/
def surLemYR4D : List ℤ := [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48, 12]
lemma sur_lem_yR4_eq {v : ℝ} (hv : 1 < v) :
    ((yOfV v) - padeR4 ((s0OfV v))) = evalPoly surLemYR4N v / evalPoly surLemYR4D v := by
  have s1_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s1 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s2 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s3_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48,
    12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s3 : padeR4 ((s0OfV v)) = evalPoly [-3, 40, -118, 212, -257, 152, 60, -304, 427, -384, 250,
    -100, 25] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48,
    12] v := by
    refine (congrArg padeR4 s2).trans ?_
    exact rat_comp_eq (P := [50, 58, 15, 1]) (Q := [24, 96, 72, 16, 1]) (deg := 4) (G := [2])
      (hF := fun z hz => padeR4_rat_eq z hz) (hV := s2_d) (hD := s3_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48,
    12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s4 : ((yOfV v) - padeR4 ((s0OfV v))) = evalPoly [0, -12, 75, -212, 354, -348, 93, 304, -580,
    564, -331, 100, 2, -12, 3] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48,
    120, -48, 12] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s4

/-- Auxiliary def `surLemYR5N`. -/
def surLemYR5N : List ℤ := [12, -48, -67, 899, -3085, 6437, -9235, 8979, -4645, -1851, 6847,
  -7903, 5617, -2505, 535, 73, -75, 15]
/-- Auxiliary def `surLemYR5D`. -/
def surLemYR5D : List ℤ := [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940,
  -900, -900, 900, -300, 60]
lemma sur_lem_yR5_eq {v : ℝ} (hv : 1 < v) :
    ((yOfV v) - padeR5 ((s0OfV v))) = evalPoly surLemYR5N v / evalPoly surLemYR5D v := by
  have s1_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s1 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s2 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s3_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900,
    -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s3 : padeR5 ((s0OfV v)) = evalPoly [-25, -27, 505, -1749, 3935, -6227, 7185, -5789, 2045,
    2151, -4957, 5353, -3907, 2055, -685, 137] v / evalPoly [52, 300, -1700, 3700, -5100, 2860,
    3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg padeR5 s2).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25,
      1]) (deg := 5) (G := [2])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s2_d) (hD := s3_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900,
    -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s4 : ((yOfV v) - padeR5 ((s0OfV v))) = evalPoly [12, -48, -67, 899, -3085, 6437, -9235, 8979,
    -4645, -1851, 6847, -7903, 5617, -2505, 535, 73, -75, 15] v / evalPoly [52, 300, -1700, 3700,
    -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s4

/-- Auxiliary def `sur3LoN`. -/
def sur3LoN : List ℤ := [558429, 40588474, -552925891, 3573113100, -15895594715, 55145369590,
  -157862710139, 385320306440, -818617422621, 1533831549646, -2554824073597, 3795033072860,
  -5016215173741, 5838708132066, -5824582972493, 4622515077728, -2124044888766, -1439420004636,
  5514524299266, -9366960236328, 12295866238578, -13836630993924, 13873758656562, -12628828648656,
  10544824443078, -8126639530308, 5802339477510, -3846067942824, 2368501656390, -1354395878748,
  717829025670, -351403915680, 158034587985, -64768938750, 23904980145, -7801781220, 2183340825,
  -491697810, 72696825, 2927880, -7495065, 3835350, -1485945, 477900, -118665, 20250, -2025]
/-- Auxiliary def `sur3LoD`. -/
def sur3LoD : List ℤ := [49027680, -430297920, 613228320, -1143797760, 1260982080, -3356760960,
  10583167680, -27007150080, 58166208480, -97851408960, 135725473440, -131387719680, 36765792000,
  219391895040, -682379278080, 1365074534400, -2201410232640, 3064493761920, -3779568953280,
  4190971760640, -4205792177280, 3834735655680, -3178051493760, 2390887895040, -1624772001600,
  988460737920, -528071486400, 237549404160, -79156742400, 7553779200, 16227129600, -18308505600,
  13412671200, -7986254400, 4122122400, -1870387200, 753364800, -265161600, 81259200, -20736000,
  4341600, -648000, 64800]
private lemma sur_3_lo_eq_part1 {v : ℝ} (hv : 1 < v) :
    (evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0,
    60] v ≠ 0) ∧ ((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) = evalPoly [313, 0, -811, 0,
      293,
    0, 705, 0, -485, 0, -113, 0, 71, 0, 27] v / evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0,
    4140, 0, 720, 0, 60] v) ∧ (evalPoly [582, -5108, 6026, -2576, 990, -25524, 112722, -257472,
      441486, -560292,
    464706, 108720, -1405530, 3525660, -6215670, 8884224, -10759950, 11225700, -10094850, 7736400,
    -4905990, 2398500, -700650, -129600, 344250, -270540, 141750, -54000, 14850, -2700,
    270] v ≠ 0) ∧ (((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v))))) =
      evalPoly [0,
    -540, 6615, -41130, 174285, -565380, 1488555, -3287610, 6209145, -10124460, 14262075, -17160930,
    17019225, -12420180, 3142575, 9397710, -22416795, 32720940, -37921995, 37303650, -31925385,
    23979060, -15803055, 9068850, -4456485, 1814940, -570375, 110250, 6435, -14940, 6165, -1350,
    135] v / evalPoly [582, -5108, 6026, -2576, 990, -25524, 112722, -257472, 441486, -560292,
    464706, 108720, -1405530, 3525660, -6215670, 8884224, -10759950, 11225700, -10094850, 7736400,
    -4905990, 2398500, -700650, -129600, 344250, -270540, 141750, -54000, 14850, -2700,
      270] v) := by
  have s1_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s1 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s2 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s3_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0,
    60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s3 : logUb2 ((2 * yOfV v)) = evalPoly [-1123, 0, -625, 0, 930, 0, 670, 0, 145, 0,
    3] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg logUb2 s2).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s2_d) (hD := s3_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0,
    60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s4 : ((2 * yOfV v) - logUb2 ((2 * yOfV v))) = evalPoly [313, 0, -185, 0, -390, 0, 110, 0,
    125, 0, 27] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : (rrOfV v) = evalPoly [1, 0, -2, 0, 1] v / evalPoly [13, 0, 2, 0,
    1] v := by unfold rrOfV; simp [evalPoly]; ring
  have s6_d : evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0,
    60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s6 : (((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) = evalPoly [313, 0, -811, 0, 293,
    0, 705, 0, -485, 0, -113, 0, 71, 0, 27] v / evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0,
    4140, 0, 720, 0, 60] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s7 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s8_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s8 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s9_d : evalPoly [97, 54, 21, -156, 540, -1140, 2340, -4140, 6390, -8520, 9990, -10260, 9180,
    -7020, 4500, -2340, 945, -270, 45] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s9 : expNegUb6Fn ((s0OfV v)) = evalPoly [45, -270, 945, -2520, 5400, -9720, 15120, -20520,
    24570, -26100, 24570, -20520, 15120, -9720, 5400, -2520, 945, -270, 45] v / evalPoly [97, 54,
    21, -156, 540, -1140, 2340, -4140, 6390, -8520, 9990, -10260, 9180, -7020, 4500, -2340, 945,
    -270, 45] v := by
    refine (congrArg expNegUb6Fn s8).trans ?_
    exact rat_comp_eq (P := [720]) (Q := [720, 720, 360, 120, 30, 6, 1]) (deg := 6) (G := [16])
      (hF := fun z hz => expNegUb6_rat_eq z hz) (hV := s8_d) (hD := s9_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s10 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s11_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s11 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s12_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48,
    12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s12 : padeR4 ((s0OfV v)) = evalPoly [-3, 40, -118, 212, -257, 152, 60, -304, 427, -384, 250,
    -100, 25] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48,
    12] v := by
    refine (congrArg padeR4 s11).trans ?_
    exact rat_comp_eq (P := [50, 58, 15, 1]) (Q := [24, 96, 72, 16, 1]) (deg := 4) (G := [2])
      (hF := fun z hz => padeR4_rat_eq z hz) (hV := s11_d) (hD := s12_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48, 120, -48,
    12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s13 : ((yOfV v) - padeR4 ((s0OfV v))) = evalPoly [0, -12, 75, -212, 354, -348, 93, 304, -580,
    564, -331, 100, 2, -12, 3] v / evalPoly [12, -112, 184, -112, -204, 672, -816, 672, -204, -48,
    120, -48, 12] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s12).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s10_d) (hD2 := s12_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [1164, -10216, 12052, -5152, 1980, -51048, 225444, -514944, 882972,
    -1120584, 929412, 217440, -2811060, 7051320, -12431340, 17768448, -21519900, 22451400,
    -20189700, 15472800, -9811980, 4797000, -1401300, -259200, 688500, -541080, 283500, -108000,
    29700, -5400, 540] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s14 : (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))) = evalPoly [0, -540, 6615,
    -41130, 174285, -565380, 1488555, -3287610, 6209145, -10124460, 14262075, -17160930, 17019225,
    -12420180, 3142575, 9397710, -22416795, 32720940, -37921995, 37303650, -31925385, 23979060,
    -15803055, 9068850, -4456485, 1814940, -570375, 110250, 6435, -14940, 6165, -1350,
    135] v / evalPoly [1164, -10216, 12052, -5152, 1980, -51048, 225444, -514944, 882972, -1120584,
    929412, 217440, -2811060, 7051320, -12431340, 17768448, -21519900, 22451400, -20189700,
    15472800, -9811980, 4797000, -1401300, -259200, 688500, -541080, 283500, -108000, 29700, -5400,
    540] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [582, -5108, 6026, -2576, 990, -25524, 112722, -257472, 441486, -560292,
    464706, 108720, -1405530, 3525660, -6215670, 8884224, -10759950, 11225700, -10094850, 7736400,
    -4905990, 2398500, -700650, -129600, 344250, -270540, 141750, -54000, 14850, -2700,
    270] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s15 : ((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v))))) = evalPoly [0,
    -540, 6615, -41130, 174285, -565380, 1488555, -3287610, 6209145, -10124460, 14262075, -17160930,
    17019225, -12420180, 3142575, 9397710, -22416795, 32720940, -37921995, 37303650, -31925385,
    23979060, -15803055, 9068850, -4456485, 1814940, -570375, 110250, 6435, -14940, 6165, -1350,
    135] v / evalPoly [582, -5108, 6026, -2576, 990, -25524, 112722, -257472, 441486, -560292,
    464706, 108720, -1405530, 3525660, -6215670, 8884224, -10759950, 11225700, -10094850, 7736400,
    -4905990, 2398500, -700650, -129600, 344250, -270540, 141750, -54000, 14850, -2700, 270] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s14).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s7_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact ⟨s6_d, s6, s15_d, s15⟩

lemma sur_3_lo_eq {v : ℝ} (hv : 1 < v) :
    (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb6Fn ((s0OfV v)) *
      ((yOfV v) - padeR4 ((s0OfV v)))))) - ((1 / 2 : ℝ) * (rOfY (yOfV v) ^ 2))) =
      evalPoly sur3LoN v / evalPoly sur3LoD v := by
  obtain ⟨s6_d, s6, s15_d, s15⟩ := sur_3_lo_eq_part1 hv
  have s16_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s16 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s17_d : evalPoly [144, 0, 96, 0, 16] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : (rOfY (yOfV v) ^ 2) = evalPoly [1, 0, -4, 0, 6, 0, -4, 0, 1] v / evalPoly [144, 0, 96,
    0, 16] v := by
    rw [eq_div_iff s17_d]; unfold rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h3]; ring
  have s18_d : evalPoly [288, 0, 192, 0, 32] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : ((1 / 2 : ℝ) * (rOfY (yOfV v) ^ 2)) = evalPoly [1, 0, -4, 0, 6, 0, -4, 0,
    1] v / evalPoly [288, 0, 192, 0, 32] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s16 s17).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s16_d) (hD2 := s17_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [6128460, -53787240, 76653540, -142974720, 157622760, -419595120,
    1322895960, -3375893760, 7270776060, -12231426120, 16965684180, -16423464960, 4595724000,
    27423986880, -85297409760, 170634316800, -275176279080, 383061720240, -472446119160,
    523871470080, -525724022160, 479341956960, -397256436720, 298860986880, -203096500200,
    123557592240, -66008935800, 29693675520, -9894592800, 944222400, 2028391200, -2288563200,
    1676583900, -998281800, 515265300, -233798400, 94170600, -33145200, 10157400, -2592000, 542700,
    -81000, 8100] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s19 : ((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) *
    (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))))) = evalPoly [91083, 4886798,
    -68948882, 447014250, -1987452595, 6892350140, -19728605788, 48157418260, -102320831247,
    191731589582, -319374147674, 474426072010, -627099538457, 729920865552, -728125033936,
    577781865136, -265348196322, -180197849892, 689615894652, -1171070519916, 1536969676626,
    -1729321032408, 1733800981464, -1578186846792, 1317849749586, -1015817867316, 725484540060,
    -481038079068, 296306059230, -169435917936, 89755752240, -43884277200, 19692308295, -8043835050,
    2955440790, -959292990, 267167025, -60492420, 9771300, -551340, -266355, 109350, -23490, 4050,
    -405] v / evalPoly [6128460, -53787240, 76653540, -142974720, 157622760, -419595120, 1322895960,
    -3375893760, 7270776060, -12231426120, 16965684180, -16423464960, 4595724000, 27423986880,
    -85297409760, 170634316800, -275176279080, 383061720240, -472446119160, 523871470080,
    -525724022160, 479341956960, -397256436720, 298860986880, -203096500200, 123557592240,
    -66008935800, 29693675520, -9894592800, 944222400, 2028391200, -2288563200, 1676583900,
    -998281800, 515265300, -233798400, 94170600, -33145200, 10157400, -2592000, 542700, -81000,
    8100] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s15).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s6_d) (hD2 := s15_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [49027680, -430297920, 613228320, -1143797760, 1260982080, -3356760960,
    10583167680, -27007150080, 58166208480, -97851408960, 135725473440, -131387719680, 36765792000,
    219391895040, -682379278080, 1365074534400, -2201410232640, 3064493761920, -3779568953280,
    4190971760640, -4205792177280, 3834735655680, -3178051493760, 2390887895040, -1624772001600,
    988460737920, -528071486400, 237549404160, -79156742400, 7553779200, 16227129600, -18308505600,
    13412671200, -7986254400, 4122122400, -1870387200, 753364800, -265161600, 81259200, -20736000,
    4341600, -648000, 64800] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s20 : (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) *
    (expNegUb6Fn ((s0OfV v)) * ((yOfV v) - padeR4 ((s0OfV v)))))) - ((1 / 2 : ℝ) *
    (rOfY (yOfV v) ^ 2))) = evalPoly [558429, 40588474, -552925891, 3573113100, -15895594715,
    55145369590, -157862710139, 385320306440, -818617422621, 1533831549646, -2554824073597,
    3795033072860, -5016215173741, 5838708132066, -5824582972493, 4622515077728, -2124044888766,
    -1439420004636, 5514524299266, -9366960236328, 12295866238578, -13836630993924, 13873758656562,
    -12628828648656, 10544824443078, -8126639530308, 5802339477510, -3846067942824, 2368501656390,
    -1354395878748, 717829025670, -351403915680, 158034587985, -64768938750, 23904980145,
    -7801781220, 2183340825, -491697810, 72696825, 2927880, -7495065, 3835350, -1485945, 477900,
    -118665, 20250, -2025] v / evalPoly [49027680, -430297920, 613228320, -1143797760, 1260982080,
    -3356760960, 10583167680, -27007150080, 58166208480, -97851408960, 135725473440, -131387719680,
    36765792000, 219391895040, -682379278080, 1365074534400, -2201410232640, 3064493761920,
    -3779568953280, 4190971760640, -4205792177280, 3834735655680, -3178051493760, 2390887895040,
    -1624772001600, 988460737920, -528071486400, 237549404160, -79156742400, 7553779200,
    16227129600, -18308505600, 13412671200, -7986254400, 4122122400, -1870387200, 753364800,
    -265161600, 81259200, -20736000, 4341600, -648000, 64800] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s19 s18).trans ?_
    exact rat_sub_eq (G := [36, 0, 24, 0, 4]) (hD1 := s19_d) (hD2 := s18_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s20

/-- Auxiliary def `sur3MidN`. -/
def sur3MidN : List ℤ := [-2199763636458245767, 26923598344721269331, -150529447328061571179,
  450566004483839129319, -118594827147229397597, -6968803696610103297151, 47432897840564335267247,
  -209500545578876119674603, 735333063966034462736706, -2196601480696810736244074,
  5777814399111225258326490, -13656564592052884373667042, 29399447763883039479915070,
  -58197368933423481134898134, 106681849365532253138028566, -182055102667603658441639470,
  290389864447279625942761945, -434229582606209175438994189, 609989610137891784376055573,
  -805988709145164607940840665, 1002051091988321387392608699, -1171377139072140457161956087,
  1284777689956779386884980871, -1316563511208776859972616931, 1250668884556202242148454968,
  -1085273655632393262148509336, 834453252927080339825500632, -526188287555285481320197304,
  197139209520382474033940488, 114448539552350513785257560, -375839160491319190697464408,
  565141120594533547892873400, -673766558873071173426384686, 705810617975818277073013574,
  -674991034855950122131238902, 600307407328582819000917614, -501668756553992323851291578,
  396459368824110521988805634, -297535773850652745140630050, 212665230898854947884832426,
  -145070795385670703110901908, 94597975622276614726643236, -59042831350496291965798276,
  35313818535502928289530836, -20264193451657261208337964, 11171297016428654439920924,
  -5926235332474832294463132, 3031467941831119815983244, -1499172011973756280290342,
  719003552150531816261278, -335595010266791625743566, 152981822282048574829222,
  -68313836601142830745010, 29938456689066954811226, -12880531430135428515386,
  5433834094261122554274, -2243172076290186115464, 904526091217230430248, -356128475169401796840,
  137151307067862767880, -51862628903902620600, 19339318269959920920, -7125765378868160280,
  2587458698606515320, -919037622537843435, 316488035465245575, -105162214767553215,
  33883593223672395, -10760868922006665, 3432965988132765, -1101235247418285, 344729711900385,
  -100224572331870, 25946358016950, -6014275662150, 1406614837950, -398559089250, 124040709450,
  -30003683850, 3133364850, 829298925, -444891825, 114104025, -26729325, 6477975, -1318275, 184275,
  -14175]
/-- Auxiliary def `sur3MidD`. -/
def sur3MidD : List ℤ := [2560352157799300800, 15445846250897025600, -61482307734421629120,
  239266485949626855360, -793769087401425446400, 2748608239889868203520, -9965673145553222376960,
  33373167418374072107520, -102068449766530001370240, 278981689754514930591360,
  -688242427855122628256640, 1538772859656974296391040, -3139153669532523299650560,
  5866609303249393371755520, -10066135462121540415959040, 15856213601251765428003840,
  -22847468332256057325952320, 29852533022416687994410560, -34681931690342894169673920,
  34204236323374687118193600, -24745021095486226052966400, 2883689441141467944069120,
  33535201135592694458603520, -84404923444549628125808640, 146764414386925038542922240,
  -214850337193690225444293120, 280932790378072809987571200, -336747153289848094115857920,
  375182794017510710363381760, -391732878279762246379683840, 385326386445925785621934080,
  -358324745867566850399232000, 315761425067060197532722560, -264089368631401113477690240,
  209827975688359988561884800, -158447130220940543368763520, 113710425609076903847009280,
  -77515833945291205252930560, 50142543516692212671605760, -30726597153107645121131520,
  17791046333653515231018240, -9695839905482344015683840, 4943955601841919240119040,
  -2335765853899266146584320, 1004831923832795038033920, -379689279602367364454400,
  114498498590150021345280, -16938544666526752266240, -10754166035299807624320,
  13614252371788726277760, -9959038114685121240960, 6039530981143198289280, -3313271250453218027520,
  1709339404386902845440, -845517840412541184000, 405620606987252889600, -189263867448025689600,
  85941220072274265600, -37828084938724569600, 16120480651837401600, -6640076471707238400,
  2656765792650240000, -1038341042479411200, 400748710002278400, -153370492928654400,
  58242550456238400, -21663836608075200, 7800182847172800, -2684195933529600, 888806665152000,
  -288479040192000, 95090345280000, -32054306256000, 10762987536000, -3383296560000, 956996208000,
  -242186112000, 60600960000, -17418240000, 5733504000, -1719144000, 394632000, -58968000, 4536000]
private lemma sur_3_mid_eq_part1 {v : ℝ} (hv : 1 < v) :
    (evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0,
    60] v ≠ 0) ∧ ((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) = evalPoly [313, 0, -811, 0,
      293,
    0, 705, 0, -485, 0, -113, 0, 71, 0, 27] v / evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0,
    4140, 0, 720, 0, 60] v) ∧ (evalPoly [4342, 26194, -124846, 281606, -799270, 3055582, -11880818,
      38838778,
    -106843624, 253199048, -525278200, 961734040, -1553510200, 2194003800, -2640836520, 2527115400,
    -1448739180, -874960740, 4421454300, -8754773580, 13069447020, -16409197980, 17989779780,
    -17484968340, 15139527480, -11654458200, 7905681000, -4635577800, 2254631400, -814451400,
    119158200, 114345000, -130873050, 83282850, -39189150, 14354550, -4072950, 859950, -122850,
    9450] v ≠ 0) ∧ (((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v))))) =
    evalPoly [3780, -45360, 235935, -545895, -965475, 14908635, -78486975, 291323655, -869514345,
    2201000445, -4860519300, 9525200580, -16745824620, 26590255020, -38272914540, 49967448300,
    -59000181660, 62497364580, -58338723870, 46061389710, -27294830010, 5460728490, 15209745390,
    -30966645150, 39617662770, -40978445130, 36588859020, -28913261580, 20422708740, -12922987140,
    7302086820, -3652784100, 1592075520, -587246940, 172566135, -33923295, 342405, 3046995,
    -1432935, 382095, -61425, 4725] v / evalPoly [4342, 26194, -124846, 281606, -799270, 3055582,
    -11880818, 38838778, -106843624, 253199048, -525278200, 961734040, -1553510200, 2194003800,
    -2640836520, 2527115400, -1448739180, -874960740, 4421454300, -8754773580, 13069447020,
    -16409197980, 17989779780, -17484968340, 15139527480, -11654458200, 7905681000, -4635577800,
    2254631400, -814451400, 119158200, 114345000, -130873050, 83282850, -39189150, 14354550,
    -4072950, 859950, -122850, 9450] v) := by
  have s1_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s1 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s2 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s3_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0,
    60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s3 : logUb2 ((2 * yOfV v)) = evalPoly [-1123, 0, -625, 0, 930, 0, 670, 0, 145, 0,
    3] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg logUb2 s2).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s2_d) (hD := s3_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0,
    60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s4 : ((2 * yOfV v) - logUb2 ((2 * yOfV v))) = evalPoly [313, 0, -185, 0, -390, 0, 110, 0,
    125, 0, 27] v / evalPoly [1620, 0, 3240, 0, 2160, 0, 600, 0, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s3).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s1_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : (rrOfV v) = evalPoly [1, 0, -2, 0, 1] v / evalPoly [13, 0, 2, 0,
    1] v := by unfold rrOfV; simp [evalPoly]; ring
  have s6_d : evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0, 4140, 0, 720, 0,
    60] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s6 : (((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) = evalPoly [313, 0, -811, 0, 293,
    0, 705, 0, -485, 0, -113, 0, 71, 0, 27] v / evalPoly [21060, 0, 45360, 0, 36180, 0, 15360, 0,
    4140, 0, 720, 0, 60] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s7 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s8_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s8 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s9_d : evalPoly [167, 44, 404, -1944, 6930, -19628, 48412, -103992, 197421, -334152, 508200,
    -697200, 864780, -970200, 983640, -898800, 736785, -538020, 346500, -194040, 92610, -36540,
    11340, -2520, 315] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s9 : expNegUb8Fn ((s0OfV v)) = evalPoly [315, -2520, 11340, -37800, 101430, -229320, 449820,
    -778680, 1204245, -1678320, 2119320, -2434320, 2548980, -2434320, 2119320, -1678320, 1204245,
    -778680, 449820, -229320, 101430, -37800, 11340, -2520, 315] v / evalPoly [167, 44, 404, -1944,
    6930, -19628, 48412, -103992, 197421, -334152, 508200, -697200, 864780, -970200, 983640,
    -898800, 736785, -538020, 346500, -194040, 92610, -36540, 11340, -2520, 315] v := by
    refine (congrArg expNegUb8Fn s8).trans ?_
    exact rat_comp_eq (P := [40320]) (Q := [40320, 40320, 20160, 6720, 1680, 336, 56, 8,
      1]) (deg := 8) (G := [128])
      (hF := fun z hz => expNegUb8_rat_eq z hz) (hV := s8_d) (hD := s9_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s10 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s11_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ioi (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s11 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s12_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900,
    -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s12 : padeR5 ((s0OfV v)) = evalPoly [-25, -27, 505, -1749, 3935, -6227, 7185, -5789, 2045,
    2151, -4957, 5353, -3907, 2055, -685, 137] v / evalPoly [52, 300, -1700, 3700, -5100, 2860,
    3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg padeR5 s11).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25,
      1]) (deg := 5) (G := [2])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s11_d) (hD := s12_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [52, 300, -1700, 3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900,
    -900, 900, -300, 60] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s13 : ((yOfV v) - padeR5 ((s0OfV v))) = evalPoly [12, -48, -67, 899, -3085, 6437, -9235,
    8979, -4645, -1851, 6847, -7903, 5617, -2505, 535, 73, -75, 15] v / evalPoly [52, 300, -1700,
    3700, -5100, 2860, 3100, -9900, 13500, -11100, 5940, -900, -900, 900, -300, 60] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s12).trans ?_
    exact rat_sub_eq (G := [4]) (hD1 := s10_d) (hD2 := s12_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [8684, 52388, -249692, 563212, -1598540, 6111164, -23761636, 77677556,
    -213687248, 506398096, -1050556400, 1923468080, -3107020400, 4388007600, -5281673040,
    5054230800, -2897478360, -1749921480, 8842908600, -17509547160, 26138894040, -32818395960,
    35979559560, -34969936680, 30279054960, -23308916400, 15811362000, -9271155600, 4509262800,
    -1628902800, 238316400, 228690000, -261746100, 166565700, -78378300, 28709100, -8145900,
    1719900, -245700, 18900] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s14 : (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))) = evalPoly [3780, -45360,
    235935, -545895, -965475, 14908635, -78486975, 291323655, -869514345, 2201000445, -4860519300,
    9525200580, -16745824620, 26590255020, -38272914540, 49967448300, -59000181660, 62497364580,
    -58338723870, 46061389710, -27294830010, 5460728490, 15209745390, -30966645150, 39617662770,
    -40978445130, 36588859020, -28913261580, 20422708740, -12922987140, 7302086820, -3652784100,
    1592075520, -587246940, 172566135, -33923295, 342405, 3046995, -1432935, 382095, -61425,
    4725] v / evalPoly [8684, 52388, -249692, 563212, -1598540, 6111164, -23761636, 77677556,
    -213687248, 506398096, -1050556400, 1923468080, -3107020400, 4388007600, -5281673040,
    5054230800, -2897478360, -1749921480, 8842908600, -17509547160, 26138894040, -32818395960,
    35979559560, -34969936680, 30279054960, -23308916400, 15811362000, -9271155600, 4509262800,
    -1628902800, 238316400, 228690000, -261746100, 166565700, -78378300, 28709100, -8145900,
    1719900, -245700, 18900] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [4342, 26194, -124846, 281606, -799270, 3055582, -11880818, 38838778,
    -106843624, 253199048, -525278200, 961734040, -1553510200, 2194003800, -2640836520, 2527115400,
    -1448739180, -874960740, 4421454300, -8754773580, 13069447020, -16409197980, 17989779780,
    -17484968340, 15139527480, -11654458200, 7905681000, -4635577800, 2254631400, -814451400,
    119158200, 114345000, -130873050, 83282850, -39189150, 14354550, -4072950, 859950, -122850,
    9450] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s15 : ((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v))))) =
    evalPoly [3780, -45360, 235935, -545895, -965475, 14908635, -78486975, 291323655, -869514345,
    2201000445, -4860519300, 9525200580, -16745824620, 26590255020, -38272914540, 49967448300,
    -59000181660, 62497364580, -58338723870, 46061389710, -27294830010, 5460728490, 15209745390,
    -30966645150, 39617662770, -40978445130, 36588859020, -28913261580, 20422708740, -12922987140,
    7302086820, -3652784100, 1592075520, -587246940, 172566135, -33923295, 342405, 3046995,
    -1432935, 382095, -61425, 4725] v / evalPoly [4342, 26194, -124846, 281606, -799270, 3055582,
    -11880818, 38838778, -106843624, 253199048, -525278200, 961734040, -1553510200, 2194003800,
    -2640836520, 2527115400, -1448739180, -874960740, 4421454300, -8754773580, 13069447020,
    -16409197980, 17989779780, -17484968340, 15139527480, -11654458200, 7905681000, -4635577800,
    2254631400, -814451400, 119158200, 114345000, -130873050, 83282850, -39189150, 14354550,
    -4072950, 859950, -122850, 9450] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s14).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s7_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact ⟨s6_d, s6, s15_d, s15⟩

private lemma sur_3_mid_eq_part2 {v : ℝ} (hv : 1 < v) :
    (evalPoly [30239546443200, 0, 98360369838720, 0, 147843556969920, 0, 132889398574080,
    0, 77860395559680, 0, 30562028643840, 0, 8094753120000, 0, 1542924641280, 0, 290933942400, 0,
    68271333120, 0, 12067351680, 0, 1101358080, 0, 182880000, 0, 49128960, 0, 1401600, 0, 15360, 0,
    139200, 0, -9600, 0, 960] v ≠ 0) ∧ (((1 / 2 : ℝ) * logUb2 ((rOfY (yOfV v) ^ 2))) =
      evalPoly [104635526403, 0,
    -146264732220, 0, -140600983750, 0, 149188461220, 0, 161896324295, 0, -45315927472, 0,
    -95482471880, 0, -20214013040, 0, 18625419830, 0, 11327644600, 0, 2030754588, 0, 82542520, 0,
    67844150, 0, 23985040, 0, -472520, 0, -26032, 0, 138695, 0, -16220, 0, 1850, 0, -60, 0,
    3] v / evalPoly [30239546443200, 0, 98360369838720, 0, 147843556969920, 0, 132889398574080, 0,
    77860395559680, 0, 30562028643840, 0, 8094753120000, 0, 1542924641280, 0, 290933942400, 0,
    68271333120, 0, 12067351680, 0, 1101358080, 0, 182880000, 0, 49128960, 0, 1401600, 0, 15360, 0,
    139200, 0, -9600, 0, 960] v) ∧ (evalPoly [45721260, 275822820, -1216151820, 3559391100,
      -11169273600, 39035952000,
    -145457574720, 483568354560, -1409928936600, 3604541894520, -8175712097640, 16596266567880,
    -30297517125600, 49800067853280, -73389346337760, 95794373546400, -107511999307260,
    95715482505900, -47129327809380, -47383302327180, 188002472830080, -362871504946560,
    548663677267200, -715321057084800, 833814298834800, -884195166423600, 860971412710800,
    -773823017682000, 643679691249600, -495969790564800, 353751605035200, -232995385224000,
    141033552880500, -77775943335300, 38444961422700, -16462277300700, 5583261398400, -984983328000,
    -512209656000, 723313584000, -537809895000, 315139923000, -158163705000, 69901461000,
    -27408780000, 9518796000, -2896236000, 759780000, -166414500, 29200500, -3685500,
    283500] v ≠ 0) ∧ (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) *
    (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))))) = evalPoly [-39123877, 481740161,
    -2591425030, 6810488822, 4673241151, -143418620779, 842515721784, -3390652604680,
    10939650773538, -30024748936234, 72287734851652, -155547912735988, 302854555340354,
    -538107654415130, 877681529046264, -1319320776032936, 1831848481719121, -2350756351663565,
    2784250404743382, -3031227048655286, 3007737601294165, -2673870271304393, 2051117169847536,
    -1222664407065872, 315070862424140, 533071447411140, -1204944292980360, 1630697268796200,
    -1796908365833940, 1739553371021700, -1525506271396560, 1230471241449840, -920606195256435,
    641995791198615, -418422423086010, 255173566243050, -145608624314055, 77659141042035,
    -38628187796520, 17859038463000, -7637975758350, 3002020374150, -1074624824700, 345975669900,
    -98357518350, 23986509750, -4760418600, 676582200, -33968025, -14964075, 5755050, -1219050,
    184275, -14175] v / evalPoly [45721260, 275822820, -1216151820, 3559391100, -11169273600,
    39035952000, -145457574720, 483568354560, -1409928936600, 3604541894520, -8175712097640,
    16596266567880, -30297517125600, 49800067853280, -73389346337760, 95794373546400,
    -107511999307260, 95715482505900, -47129327809380, -47383302327180, 188002472830080,
    -362871504946560, 548663677267200, -715321057084800, 833814298834800, -884195166423600,
    860971412710800, -773823017682000, 643679691249600, -495969790564800, 353751605035200,
    -232995385224000, 141033552880500, -77775943335300, 38444961422700, -16462277300700,
    5583261398400, -984983328000, -512209656000, 723313584000, -537809895000, 315139923000,
    -158163705000, 69901461000, -27408780000, 9518796000, -2896236000, 759780000, -166414500,
    29200500, -3685500, 283500] v) := by
  obtain ⟨s6_d, s6, s15_d, s15⟩ := sur_3_mid_eq_part1 hv
  have s16_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s16 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s17_d : evalPoly [144, 0, 96, 0, 16] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : (rOfY (yOfV v) ^ 2) = evalPoly [1, 0, -4, 0, 6, 0, -4, 0, 1] v / evalPoly [144, 0, 96,
    0, 16] v := by
    rw [eq_div_iff s17_d]; unfold rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h3]; ring
  have s18_d : evalPoly [15119773221600, 0, 49180184919360, 0, 73921778484960, 0, 66444699287040, 0,
    38930197779840, 0, 15281014321920, 0, 4047376560000, 0, 771462320640, 0, 145466971200, 0,
    34135666560, 0, 6033675840, 0, 550679040, 0, 91440000, 0, 24564480, 0, 700800, 0, 7680, 0,
    69600, 0, -4800, 0, 480] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s18 : logUb2 ((rOfY (yOfV v) ^ 2)) = evalPoly [104635526403, 0, -146264732220, 0,
    -140600983750, 0, 149188461220, 0, 161896324295, 0, -45315927472, 0, -95482471880, 0,
    -20214013040, 0, 18625419830, 0, 11327644600, 0, 2030754588, 0, 82542520, 0, 67844150, 0,
    23985040, 0, -472520, 0, -26032, 0, 138695, 0, -16220, 0, 1850, 0, -60, 0,
    3] v / evalPoly [15119773221600, 0, 49180184919360, 0, 73921778484960, 0, 66444699287040, 0,
    38930197779840, 0, 15281014321920, 0, 4047376560000, 0, 771462320640, 0, 145466971200, 0,
    34135666560, 0, 6033675840, 0, 550679040, 0, 91440000, 0, 24564480, 0, 700800, 0, 7680, 0,
    69600, 0, -4800, 0, 480] v := by
    refine (congrArg logUb2 s17).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s17_d) (hD := s18_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [30239546443200, 0, 98360369838720, 0, 147843556969920, 0, 132889398574080,
    0, 77860395559680, 0, 30562028643840, 0, 8094753120000, 0, 1542924641280, 0, 290933942400, 0,
    68271333120, 0, 12067351680, 0, 1101358080, 0, 182880000, 0, 49128960, 0, 1401600, 0, 15360, 0,
    139200, 0, -9600, 0, 960] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s19 : ((1 / 2 : ℝ) * logUb2 ((rOfY (yOfV v) ^ 2))) = evalPoly [104635526403, 0,
    -146264732220, 0, -140600983750, 0, 149188461220, 0, 161896324295, 0, -45315927472, 0,
    -95482471880, 0, -20214013040, 0, 18625419830, 0, 11327644600, 0, 2030754588, 0, 82542520, 0,
    67844150, 0, 23985040, 0, -472520, 0, -26032, 0, 138695, 0, -16220, 0, 1850, 0, -60, 0,
    3] v / evalPoly [30239546443200, 0, 98360369838720, 0, 147843556969920, 0, 132889398574080, 0,
    77860395559680, 0, 30562028643840, 0, 8094753120000, 0, 1542924641280, 0, 290933942400, 0,
    68271333120, 0, 12067351680, 0, 1101358080, 0, 182880000, 0, 49128960, 0, 1401600, 0, 15360, 0,
    139200, 0, -9600, 0, 960] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s16 s18).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s16_d) (hD2 := s18_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [45721260, 275822820, -1216151820, 3559391100, -11169273600, 39035952000,
    -145457574720, 483568354560, -1409928936600, 3604541894520, -8175712097640, 16596266567880,
    -30297517125600, 49800067853280, -73389346337760, 95794373546400, -107511999307260,
    95715482505900, -47129327809380, -47383302327180, 188002472830080, -362871504946560,
    548663677267200, -715321057084800, 833814298834800, -884195166423600, 860971412710800,
    -773823017682000, 643679691249600, -495969790564800, 353751605035200, -232995385224000,
    141033552880500, -77775943335300, 38444961422700, -16462277300700, 5583261398400, -984983328000,
    -512209656000, 723313584000, -537809895000, 315139923000, -158163705000, 69901461000,
    -27408780000, 9518796000, -2896236000, 759780000, -166414500, 29200500, -3685500,
    283500] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s20 : ((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) *
    (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))))) = evalPoly [-39123877, 481740161,
    -2591425030, 6810488822, 4673241151, -143418620779, 842515721784, -3390652604680,
    10939650773538, -30024748936234, 72287734851652, -155547912735988, 302854555340354,
    -538107654415130, 877681529046264, -1319320776032936, 1831848481719121, -2350756351663565,
    2784250404743382, -3031227048655286, 3007737601294165, -2673870271304393, 2051117169847536,
    -1222664407065872, 315070862424140, 533071447411140, -1204944292980360, 1630697268796200,
    -1796908365833940, 1739553371021700, -1525506271396560, 1230471241449840, -920606195256435,
    641995791198615, -418422423086010, 255173566243050, -145608624314055, 77659141042035,
    -38628187796520, 17859038463000, -7637975758350, 3002020374150, -1074624824700, 345975669900,
    -98357518350, 23986509750, -4760418600, 676582200, -33968025, -14964075, 5755050, -1219050,
    184275, -14175] v / evalPoly [45721260, 275822820, -1216151820, 3559391100, -11169273600,
    39035952000, -145457574720, 483568354560, -1409928936600, 3604541894520, -8175712097640,
    16596266567880, -30297517125600, 49800067853280, -73389346337760, 95794373546400,
    -107511999307260, 95715482505900, -47129327809380, -47383302327180, 188002472830080,
    -362871504946560, 548663677267200, -715321057084800, 833814298834800, -884195166423600,
    860971412710800, -773823017682000, 643679691249600, -495969790564800, 353751605035200,
    -232995385224000, 141033552880500, -77775943335300, 38444961422700, -16462277300700,
    5583261398400, -984983328000, -512209656000, 723313584000, -537809895000, 315139923000,
    -158163705000, 69901461000, -27408780000, 9518796000, -2896236000, 759780000, -166414500,
    29200500, -3685500, 283500] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s15).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s6_d) (hD2 := s15_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact ⟨s19_d, s19, s20_d, s20⟩

lemma sur_3_mid_eq {v : ℝ} (hv : 1 < v) :
    (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) * (expNegUb8Fn ((s0OfV v)) *
      ((yOfV v) - padeR5 ((s0OfV v)))))) - ((1 / 2 : ℝ) * logUb2 ((rOfY (yOfV v) ^ 2)))) =
      evalPoly sur3MidN v / evalPoly sur3MidD v := by
  obtain ⟨s19_d, s19, s20_d, s20⟩ := sur_3_mid_eq_part2 hv
  have s21_d : evalPoly [2560352157799300800, 15445846250897025600, -61482307734421629120,
    239266485949626855360, -793769087401425446400, 2748608239889868203520, -9965673145553222376960,
    33373167418374072107520, -102068449766530001370240, 278981689754514930591360,
    -688242427855122628256640, 1538772859656974296391040, -3139153669532523299650560,
    5866609303249393371755520, -10066135462121540415959040, 15856213601251765428003840,
    -22847468332256057325952320, 29852533022416687994410560, -34681931690342894169673920,
    34204236323374687118193600, -24745021095486226052966400, 2883689441141467944069120,
    33535201135592694458603520, -84404923444549628125808640, 146764414386925038542922240,
    -214850337193690225444293120, 280932790378072809987571200, -336747153289848094115857920,
    375182794017510710363381760, -391732878279762246379683840, 385326386445925785621934080,
    -358324745867566850399232000, 315761425067060197532722560, -264089368631401113477690240,
    209827975688359988561884800, -158447130220940543368763520, 113710425609076903847009280,
    -77515833945291205252930560, 50142543516692212671605760, -30726597153107645121131520,
    17791046333653515231018240, -9695839905482344015683840, 4943955601841919240119040,
    -2335765853899266146584320, 1004831923832795038033920, -379689279602367364454400,
    114498498590150021345280, -16938544666526752266240, -10754166035299807624320,
    13614252371788726277760, -9959038114685121240960, 6039530981143198289280,
    -3313271250453218027520, 1709339404386902845440, -845517840412541184000, 405620606987252889600,
    -189263867448025689600, 85941220072274265600, -37828084938724569600, 16120480651837401600,
    -6640076471707238400, 2656765792650240000, -1038341042479411200, 400748710002278400,
    -153370492928654400, 58242550456238400, -21663836608075200, 7800182847172800, -2684195933529600,
    888806665152000, -288479040192000, 95090345280000, -32054306256000, 10762987536000,
    -3383296560000, 956996208000, -242186112000, 60600960000, -17418240000, 5733504000, -1719144000,
    394632000, -58968000, 4536000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 1) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s21 : (((((2 * yOfV v) - logUb2 ((2 * yOfV v))) * (rrOfV v)) - ((2 : ℝ) *
    (expNegUb8Fn ((s0OfV v)) * ((yOfV v) - padeR5 ((s0OfV v)))))) - ((1 / 2 : ℝ) *
    logUb2 ((rOfY (yOfV v) ^ 2)))) = evalPoly [-2199763636458245767, 26923598344721269331,
    -150529447328061571179, 450566004483839129319, -118594827147229397597, -6968803696610103297151,
    47432897840564335267247, -209500545578876119674603, 735333063966034462736706,
    -2196601480696810736244074, 5777814399111225258326490, -13656564592052884373667042,
    29399447763883039479915070, -58197368933423481134898134, 106681849365532253138028566,
    -182055102667603658441639470, 290389864447279625942761945, -434229582606209175438994189,
    609989610137891784376055573, -805988709145164607940840665, 1002051091988321387392608699,
    -1171377139072140457161956087, 1284777689956779386884980871, -1316563511208776859972616931,
    1250668884556202242148454968, -1085273655632393262148509336, 834453252927080339825500632,
    -526188287555285481320197304, 197139209520382474033940488, 114448539552350513785257560,
    -375839160491319190697464408, 565141120594533547892873400, -673766558873071173426384686,
    705810617975818277073013574, -674991034855950122131238902, 600307407328582819000917614,
    -501668756553992323851291578, 396459368824110521988805634, -297535773850652745140630050,
    212665230898854947884832426, -145070795385670703110901908, 94597975622276614726643236,
    -59042831350496291965798276, 35313818535502928289530836, -20264193451657261208337964,
    11171297016428654439920924, -5926235332474832294463132, 3031467941831119815983244,
    -1499172011973756280290342, 719003552150531816261278, -335595010266791625743566,
    152981822282048574829222, -68313836601142830745010, 29938456689066954811226,
    -12880531430135428515386, 5433834094261122554274, -2243172076290186115464,
    904526091217230430248, -356128475169401796840, 137151307067862767880, -51862628903902620600,
    19339318269959920920, -7125765378868160280, 2587458698606515320, -919037622537843435,
    316488035465245575, -105162214767553215, 33883593223672395, -10760868922006665,
    3432965988132765, -1101235247418285, 344729711900385, -100224572331870, 25946358016950,
    -6014275662150, 1406614837950, -398559089250, 124040709450, -30003683850, 3133364850, 829298925,
    -444891825, 114104025, -26729325, 6477975, -1318275, 184275,
    -14175] v / evalPoly [2560352157799300800, 15445846250897025600, -61482307734421629120,
    239266485949626855360, -793769087401425446400, 2748608239889868203520, -9965673145553222376960,
    33373167418374072107520, -102068449766530001370240, 278981689754514930591360,
    -688242427855122628256640, 1538772859656974296391040, -3139153669532523299650560,
    5866609303249393371755520, -10066135462121540415959040, 15856213601251765428003840,
    -22847468332256057325952320, 29852533022416687994410560, -34681931690342894169673920,
    34204236323374687118193600, -24745021095486226052966400, 2883689441141467944069120,
    33535201135592694458603520, -84404923444549628125808640, 146764414386925038542922240,
    -214850337193690225444293120, 280932790378072809987571200, -336747153289848094115857920,
    375182794017510710363381760, -391732878279762246379683840, 385326386445925785621934080,
    -358324745867566850399232000, 315761425067060197532722560, -264089368631401113477690240,
    209827975688359988561884800, -158447130220940543368763520, 113710425609076903847009280,
    -77515833945291205252930560, 50142543516692212671605760, -30726597153107645121131520,
    17791046333653515231018240, -9695839905482344015683840, 4943955601841919240119040,
    -2335765853899266146584320, 1004831923832795038033920, -379689279602367364454400,
    114498498590150021345280, -16938544666526752266240, -10754166035299807624320,
    13614252371788726277760, -9959038114685121240960, 6039530981143198289280,
    -3313271250453218027520, 1709339404386902845440, -845517840412541184000, 405620606987252889600,
    -189263867448025689600, 85941220072274265600, -37828084938724569600, 16120480651837401600,
    -6640076471707238400, 2656765792650240000, -1038341042479411200, 400748710002278400,
    -153370492928654400, 58242550456238400, -21663836608075200, 7800182847172800, -2684195933529600,
    888806665152000, -288479040192000, 95090345280000, -32054306256000, 10762987536000,
    -3383296560000, 956996208000, -242186112000, 60600960000, -17418240000, 5733504000, -1719144000,
    394632000, -58968000, 4536000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s20 s19).trans ?_
    exact rat_sub_eq (G := [540, 0, 360, 0, 60]) (hD1 := s20_d) (hD2 := s19_d) (hD := s21_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s21

/-- Auxiliary def `surLemD2N`. -/
def surLemD2N : List ℤ := [-136, 0, -68, 0, 0, 0, 12]
/-- Auxiliary def `surLemD2D`. -/
def surLemD2D : List ℤ := [9, 0, 24, 0, 22, 0, 8, 0, 1]
lemma sur_lem_d2_eq {v : ℝ} (hv : 2 ≤ v) :
    (d2OfV v) = evalPoly surLemD2N v / evalPoly surLemD2D v := by
  have s1_d : evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (d2OfV v) = evalPoly [-136, 0, -68, 0, 0, 0, 12] v / evalPoly [9, 0, 24, 0, 22, 0, 8, 0,
    1] v := by
    rw [eq_div_iff s1_d]; unfold d2OfV rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h1 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h1, h3]; ring
  exact s1

/-- Auxiliary def `sur323N`. -/
def sur323N : List ℤ := [-315214153185964032000, 2048891995708766208000, -8722000810595939328000,
  28192392251642691072000, -75285681069596126976000, 173282903451769729137120,
  -353405366123237653380480, 649320380185976025108048, -1091437584259054057497792,
  1691397034510974237575568, -2441021076015367326095232, 3294953584456918622002248,
  -4188827320574752948978080, 5029792886093489266412070, -5732722566430413246361560,
  6215518277893423631036945, -6433764745857668905674620, 6369568597310873901832718,
  -6047867051040756534527372, 5515915366341124228984078, -4842812117251563728132332,
  4098621751314409142296988, -3349721460798051047342900, 2646929493232004050698795,
  -2025273495912747470003400, 1502137050379150680122820, -1081346246854721448053160,
  756262354478939922174020, -514389185298346865585000, 340557435061194937546930,
  -219659718696567295284640, 138128278630467874889145, -84742015877024780237460,
  50752014264689685434090, -29688846198121585985540, 16971427639631021318850,
  -9484554924340428597060, 5183639777950794342576, -2771450585880744969804, 1449865797112846440171,
  -742303582553008069104, 371976201404820166376, -182456974514570635760, 87604054011819018080,
  -41169601768125814160, 18936087075591030250, -8522362211704516600, 3752542588870833643,
  -1615806273340931812, 680230937894545538, -279774987152855252, 112387254338318578,
  -44045129081801140, 16834545425555820, -6264851775175500, 2269227049553625, -798105556421640,
  272447525589636, -89966457817704, 28716252059476, -8820013028584, 2602014158206, -733101909520,
  196390433355, -49645254540, 11709388230, -2548247580, 499844094, -86853276, 12545064, -1401396,
  102849]
end ExtensionD

end

end Papers.marcus_ext_d_rank1
