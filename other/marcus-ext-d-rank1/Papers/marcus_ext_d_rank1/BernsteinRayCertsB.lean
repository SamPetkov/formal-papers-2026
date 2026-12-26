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

public import Papers.marcus_ext_d_rank1.BernsteinRayCertsA

/-!
# Exact Rational Bernstein and Shifted-Ray Certificates (Part B)
-/

namespace Papers.marcus_ext_d_rank1

@[expose] public section

open scoped BigOperators
open Real Set

namespace ExtensionD


/-- Auxiliary def `sur1bMidD`. -/
def sur1bMidD : List ℤ := [480, 25920, 648480, 10255200, 117797040, 1067208480, 8039709600,
  52017505200, 293958531480, 1459732281840, 6367686285720, 24322627502520, 81023832395820,
  234529948966200, 588293794836600, 1277024416725660, 2399466785151960, 3911133301798680,
  5556125084521260, 6929953967987040, 7665244965406800, 7605926239888380, 6843166098953880,
  5624943039156720, 4240378464534240, 2937714495683040, 1874948875707840, 1104799660417920,
  600402649094400, 299616930201600, 136865803161600, 57149022873600, 21574386892800, 7185507840000,
  2084576256000, 523708416000, 99864576000, 9289728000]
lemma sur_1b_mid_eq {y : ℝ} (hy : 0 < y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) -
      ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) =
      evalPoly sur1bMidN y / evalPoly sur1bMidD y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [1, 8, 56, 336, 1680, 6720, 20160, 40320,
    40320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s4 : expNegUb8Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 40320] y / evalPoly [1, 8, 56,
    336, 1680, 6720, 20160, 40320, 40320] y := by
    refine (congrArg expNegUb8Fn s3).trans ?_
    exact rat_comp_eq (P := [40320]) (Q := [40320, 40320, 20160, 6720, 1680, 336, 56, 8,
      1]) (deg := 8) (G := [1])
      (hF := fun z hz => expNegUb8_rat_eq z hz) (hV := s3_d) (hD := s4_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : padeR5 ((1 / y)) = evalPoly [0, 1, 24, 177, 444, 274] y / evalPoly [1, 25, 200, 600,
    600, 120] y := by
    refine (congrArg padeR5 s3).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25,
      1]) (deg := 5) (G := [1])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s3_d) (hD := s5_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s6 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s7_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (y - padeR5 ((1 / y))) = evalPoly [0, 0, 1, 23, 156, 326, 120] y / evalPoly [1, 25, 200,
    600, 600, 120] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s6_d) (hD2 := s5_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 33, 456, 3936, 26680, 154440, 760320, 3104640, 10160640, 25401600,
    45158400, 50803200, 29030400, 4838400] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 40320, 927360, 6289920, 13144320, 4838400] y / evalPoly [1, 33, 456, 3936, 26680, 154440,
    760320, 3104640, 10160640, 25401600, 45158400, 50803200, 29030400, 4838400] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [1, 34, 490, 4425, 31072, 185056, 941440, 4019400, 14025600, 38666880,
    80720640, 121363200, 124992000, 84672000, 33868800,
    4838400] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s9 : ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 / y))))) =
    evalPoly [0, 0, 0, 1, 33, 456, 3936, 26680, 154440, 760320, 3064320, 9192960, 18144000,
    24796800, 26530560, 11047680] y / evalPoly [1, 34, 490, 4425, 31072, 185056, 941440, 4019400,
    14025600, 38666880, 80720640, 121363200, 124992000, 84672000, 33868800, 4838400] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 34, 490, 4425, 31072, 185056, 941440, 4019400, 14025600, 38666880,
    80720640, 121363200, 124992000, 84672000, 33868800,
    4838400] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s10 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 /
    y)))))) = evalPoly [0, 0, 0, 4, 132, 1824, 15744, 106720, 617760, 3041280, 12257280, 36771840,
    72576000, 99187200, 106122240, 44190720] y / evalPoly [1, 34, 490, 4425, 31072, 185056, 941440,
    4019400, 14025600, 38666880, 80720640, 121363200, 124992000, 84672000, 33868800,
    4838400] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s9).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s12_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s12 : (4 * y) = evalPoly [0, 4] y / evalPoly [1] y := by simp [evalPoly]; ring
  have s13_d : evalPoly [15, 150, 540, 840, 480] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : logUb2 ((4 * y)) = evalPoly [0, 60, 480, 1280, 1280, 192] y / evalPoly [15, 150, 540,
    840, 480] y := by
    refine (congrArg logUb2 s12).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [16])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s12_d) (hD := s13_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [15, 165, 705, 1530, 1860, 1320,
    480] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s14 : ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y))) = evalPoly [0, 0, 0, 60, 480, 1280,
    1280, 192] y / evalPoly [15, 165, 705, 1530, 1860, 1320, 480] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s11_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s15 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s16_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : (rOfY y ^ 2) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [1, 2, 1] y := by
    rw [eq_div_iff s16_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  have s17_d : evalPoly [240, 2400, 10800, 28800, 51000, 65280, 67200, 62400, 53340, 39240, 25140,
    15600, 8910, 4080, 1800, 840, 240, 60, 30] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : logUb2 ((rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440, 17280, 16320,
    13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [240, 2400, 10800, 28800,
    51000, 65280, 67200, 62400, 53340, 39240, 25140, 15600, 8910, 4080, 1800, 840, 240, 60,
    30] y := by
    refine (congrArg logUb2 s16).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s16_d) (hD := s17_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [480, 4800, 21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480,
    50280, 31200, 17820, 8160, 3600, 1680, 480, 120,
    60] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s18 : ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2))) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440,
    17280, 16320, 13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [480, 4800,
    21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480, 50280, 31200, 17820, 8160, 3600,
    1680, 480, 120, 60] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s17).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s17_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [15, 660, 12990, 159075, 1423470, 10254060, 62611080, 329661720, 1492033200,
    5733955680, 18412852800, 48519475200, 102880972800, 171920448000, 221395507200, 214123392000,
    150135552000, 71705088000, 20321280000, 2322432000] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 /
    y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) = evalPoly [0, 0, 0, 0, 120, 4840,
    85840, 943968, 7670784, 50986048, 287022208, 1326723840, 4696542720, 11959119360, 21592811520,
    30361605120, 40155494400, 47435673600, 34952601600, 9444556800, -928972800] y / evalPoly [15,
    660, 12990, 159075, 1423470, 10254060, 62611080, 329661720, 1492033200, 5733955680, 18412852800,
    48519475200, 102880972800, 171920448000, 221395507200, 214123392000, 150135552000, 71705088000,
    20321280000, 2322432000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s14).trans ?_
    exact rat_sub_eq (G := [1, 1, 1]) (hD1 := s10_d) (hD2 := s14_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s20_d : evalPoly [480, 25920, 648480, 10255200, 117797040, 1067208480, 8039709600,
    52017505200, 293958531480, 1459732281840, 6367686285720, 24322627502520, 81023832395820,
    234529948966200, 588293794836600, 1277024416725660, 2399466785151960, 3911133301798680,
    5556125084521260, 6929953967987040, 7665244965406800, 7605926239888380, 6843166098953880,
    5624943039156720, 4240378464534240, 2937714495683040, 1874948875707840, 1104799660417920,
    600402649094400, 299616930201600, 136865803161600, 57149022873600, 21574386892800,
    7185507840000, 2084576256000, 523708416000, 99864576000,
    9289728000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s20 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb8Fn ((1 / y)) * (y - padeR5 ((1 /
    y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) *
    logUb2 ((rOfY y ^ 2)))) = evalPoly [0, 0, 0, 0, 3600, 180800, 4169440, 60589136, 640980768,
    5379150016, 37687687456, 225032422400, 1139995163632, 4820881045856, 16771188876672,
    47687508578608, 111169939702064, 215144372834720, 352853189729680, 502198009092656,
    630485545198237, 698768971979948, 678063516390234, 577858695666201, 444576347060394,
    317683166481924, 207563547485720, 119485391642312, 62578075118352, 32239096198944,
    14936361113280, 5256469555200, 1846602362880, 841026977280, 143489525760, -36399283200,
    22459852800, 3619123200, -7780147200, -464486400] y / evalPoly [480, 25920, 648480, 10255200,
    117797040, 1067208480, 8039709600, 52017505200, 293958531480, 1459732281840, 6367686285720,
    24322627502520, 81023832395820, 234529948966200, 588293794836600, 1277024416725660,
    2399466785151960, 3911133301798680, 5556125084521260, 6929953967987040, 7665244965406800,
    7605926239888380, 6843166098953880, 5624943039156720, 4240378464534240, 2937714495683040,
    1874948875707840, 1104799660417920, 600402649094400, 299616930201600, 136865803161600,
    57149022873600, 21574386892800, 7185507840000, 2084576256000, 523708416000, 99864576000,
    9289728000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s19 s18).trans ?_
    exact rat_sub_eq (G := [15]) (hD1 := s19_d) (hD2 := s18_d) (hD := s20_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s20

/-- Auxiliary def `sur1bHiN`. -/
def sur1bHiN : List ℤ := [-30000, -35000, -237500, 898750, -156778, 2107430, -770134, -463881,
  -390213, 272163]
/-- Auxiliary def `sur1bHiD`. -/
def sur1bHiD : List ℤ := [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000, 90000]
lemma sur_1b_hi_eq {y : ℝ} (hy : 2 ≤ y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y +
      1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 /
      10000 : ℝ) + (1 / (4 * y))))) = evalPoly sur1bHiN y / evalPoly sur1bHiD y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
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
  have s6_d : evalPoly [0, 0, 0, 0, 45000, 45000, 45000] y ≠ 0 := (evalPoly_pos_of_any
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) = evalPoly [-1875, 625,
    -14375, 77500, 151086, -13914, -103914] y / evalPoly [0, 0, 0, 0, 45000, 45000, 45000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (3 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [3, 3, 2] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s8_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s8 : (6931 / 10000 : ℝ) = evalPoly [6931] y / evalPoly [10000] y := by simp [evalPoly]
  have s9_d : evalPoly [2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s9 : ((y - 2) / 2) = evalPoly [-2, 1] y / evalPoly [2] y := by simp [evalPoly]; ring
  have s10_d : evalPoly [24, 36, 18, 3] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : logLb2 (((y - 2) / 2)) = evalPoly [-64, 0, 0, 8] y / evalPoly [24, 36, 18, 3] y := by
    refine (congrArg logLb2 s9).trans ?_
    exact rat_comp_eq (P := [0, 24, 24, 8]) (Q := [24, 36, 18, 3]) (deg := 3) (G := [1])
      (hF := fun z hz => logLb2_rat_eq z hz) (hV := s9_d) (hD := s10_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [240000, 360000, 180000, 30000] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))) = evalPoly [-473656, 249516, 124758,
    100793] y / evalPoly [240000, 360000, 180000, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s8 s10).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s8_d) (hD2 := s10_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [240000, 600000, 780000, 570000, 210000,
    30000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s12 : ((3 - y ^ 2 / (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2)))) =
    evalPoly [-1420968, -672420, 175510, 1175685, 551895, 201586] y / evalPoly [240000, 600000,
    780000, 570000, 210000, 30000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s11).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s7_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 4] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s13 : (1 / (4 * y)) = evalPoly [1] y / evalPoly [0, 4] y := by simp [evalPoly]; ring
  have s14_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s15_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s15 : (13863 / 10000 : ℝ) = evalPoly [13863] y / evalPoly [10000] y := by simp [evalPoly]
  have s16_d : evalPoly [0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s16 : ((13863 / 10000 : ℝ) + (1 / (4 * y))) = evalPoly [2500, 13863] y / evalPoly [0,
    10000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s15 s13).trans ?_
    exact rat_add_eq (G := [4]) (hD1 := s15_d) (hD2 := s13_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y)))) = evalPoly [0,
    2500, 13863] y / evalPoly [10000, 10000, 10000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s14 s16).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s14_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000,
    90000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s18 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 /
    (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) = evalPoly [-30000, -35000,
    -237500, 898750, -156778, 2287430, 498002, 1168323, 380889, 396930] y / evalPoly [0, 0, 0, 0,
    720000, 1800000, 2340000, 1710000, 630000, 90000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s12).trans ?_
    exact rat_add_eq (G := [15000, 15000, 15000]) (hD1 := s6_d) (hD2 := s12_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [0, 0, 0, 0, 720000, 1800000, 2340000, 1710000, 630000,
    90000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall4Fn ((1 / y)))) + ((3 - y ^ 2 /
    (y ^ 2 + y + 1)) * ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))))) - ((y ^ 2 / (y ^ 2 + y +
    1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y))))) = evalPoly [-30000, -35000, -237500, 898750,
    -156778, 2107430, -770134, -463881, -390213, 272163] y / evalPoly [0, 0, 0, 0, 720000, 1800000,
    2340000, 1710000, 630000, 90000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s18 s17).trans ?_
    exact rat_sub_eq (G := [10000, 10000, 10000]) (hD1 := s18_d) (hD2 := s17_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s19

/-- Auxiliary def `sur1b8ooN`. -/
def sur1b8ooN : List ℤ := [-10000, 10000, 89290, 56790, 4633]
/-- Auxiliary def `sur1b8ooD`. -/
def sur1b8ooD : List ℤ := [0, 0, 10000, 10000, 10000]
lemma sur_1b_8oo_eq {y : ℝ} (hy : 8 ≤ y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((3 - y ^ 2 / (y ^ 2 + y +
      1)) * (20794 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 *
      y))))) = evalPoly sur1b8ooN y / evalPoly sur1b8ooD y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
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
  have s6_d : evalPoly [0, 0, 2500, 2500, 2500] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s6 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) = evalPoly [-2500, 2500,
    6727, -773, -5773] y / evalPoly [0, 0, 2500, 2500, 2500] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (3 - y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [3, 3, 2] y / evalPoly [1, 1, 1] y := by
    have hq : (y ^ 2 + y + 1 : ℝ) ≠ 0 := by nlinarith
    simp [evalPoly]; field_simp [hq]; ring
  have s8_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s8 : (20794 / 10000 : ℝ) = evalPoly [20794] y / evalPoly [10000] y := by simp [evalPoly]
  have s9_d : evalPoly [5000, 5000, 5000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((3 - y ^ 2 / (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ)) = evalPoly [31191, 31191,
    20794] y / evalPoly [5000, 5000, 5000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s7 s8).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s7_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [0, 4] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s10 : (1 / (4 * y)) = evalPoly [1] y / evalPoly [0, 4] y := by simp [evalPoly]; ring
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s12_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s12 : (13863 / 10000 : ℝ) = evalPoly [13863] y / evalPoly [10000] y := by simp [evalPoly]
  have s13_d : evalPoly [0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s13 : ((13863 / 10000 : ℝ) + (1 / (4 * y))) = evalPoly [2500, 13863] y / evalPoly [0,
    10000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s12 s10).trans ?_
    exact rat_add_eq (G := [4]) (hD1 := s12_d) (hD2 := s10_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) + (1 / (4 * y)))) = evalPoly [0,
    2500, 13863] y / evalPoly [10000, 10000, 10000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s13).trans ?_
    exact rat_mul_eq (G := [0, 1]) (hD1 := s11_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [0, 0, 5000, 5000, 5000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s15 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((3 - y ^ 2 /
    (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ))) = evalPoly [-5000, 5000, 44645, 29645,
    9248] y / evalPoly [0, 0, 5000, 5000, 5000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s6 s9).trans ?_
    exact rat_add_eq (G := [2500, 2500, 2500]) (hD1 := s6_d) (hD2 := s9_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [0, 0, 10000, 10000, 10000] y ≠ 0 := (evalPoly_pos_of_any
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - yeSmall2Fn ((1 / y)))) + ((3 - y ^ 2 /
    (y ^ 2 + y + 1)) * (20794 / 10000 : ℝ))) - ((y ^ 2 / (y ^ 2 + y + 1)) * ((13863 / 10000 : ℝ) +
    (1 / (4 * y))))) = evalPoly [-10000, 10000, 89290, 56790, 4633] y / evalPoly [0, 0, 10000,
    10000, 10000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s15 s14).trans ?_
    exact rat_sub_eq (G := [5000, 5000, 5000]) (hD1 := s15_d) (hD2 := s14_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s16

/-- Auxiliary def `surLemDelta3PosN`. -/
def surLemDelta3PosN : List ℤ := [0, 0, 3, 30, 81]
/-- Auxiliary def `surLemDelta3PosD`. -/
def surLemDelta3PosD : List ℤ := [1, 12, 54, 108, 81]
lemma sur_lem_Delta3_pos_eq {y : ℝ} (hy : 0 < y) :
    (Delta3 y) = evalPoly surLemDelta3PosN y / evalPoly surLemDelta3PosD y := by
  have s1_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108,
    81] y := by unfold Delta3; simp [evalPoly]; ring
  exact s1

/-- Auxiliary def `surLemDelta3Lt1N`. -/
def surLemDelta3Lt1N : List ℤ := [1, 12, 51, 78]
/-- Auxiliary def `surLemDelta3Lt1D`. -/
def surLemDelta3Lt1D : List ℤ := [1, 12, 54, 108, 81]
lemma sur_lem_Delta3_lt1_eq {y : ℝ} (hy : 0 ≤ y) :
    ((1 : ℝ) - (Delta3 y)) = evalPoly surLemDelta3Lt1N y / evalPoly surLemDelta3Lt1D y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (1 : ℝ) = evalPoly [1] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108,
    81] y := by unfold Delta3; simp [evalPoly]; ring
  have s3_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((1 : ℝ) - (Delta3 y)) = evalPoly [1, 12, 51, 78] y / evalPoly [1, 12, 54, 108,
    81] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s2).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s1_d) (hD2 := s2_d) (hD := s3_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s3

/-- Auxiliary def `sur2LoN`. -/
def sur2LoN : List ℤ := [0, 0, 0, 0, 320, 7160, 74720, 511332, 2485824, 8134641, 16325406,
  16636707, -352278, -23950728, -38916180, -48978540, -52928640, -37791360, -13880160, -1749600]
/-- Auxiliary def `sur2LoD`. -/
def sur2LoD : List ℤ := [80, 2040, 24500, 191490, 1121810, 5278230, 20472360, 65533770,
  171383310, 361259910, 605599380, 796896360, 811200960, 625843800, 353678400, 137635200, 32659200,
  3499200]
lemma sur_2_lo_eq {y : ℝ} (hy : 0 < y) :
    ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) -
      ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) =
      evalPoly sur2LoN y / evalPoly sur2LoD y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [1, 6, 30, 120, 360, 720, 720] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : expNegUb6Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 720] y / evalPoly [1, 6, 30, 120,
    360, 720, 720] y := by
    refine (congrArg expNegUb6Fn s3).trans ?_
    exact rat_comp_eq (P := [720]) (Q := [720, 720, 360, 120, 30, 6, 1]) (deg := 6) (G := [1])
      (hF := fun z hz => expNegUb6_rat_eq z hz) (hV := s3_d) (hD := s4_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : padeR3 ((1 / y)) = evalPoly [0, 1, 8, 11] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg padeR3 s3).trans ?_
    exact rat_comp_eq (P := [11, 8, 1]) (Q := [6, 18, 9, 1]) (deg := 3) (G := [1])
      (hF := fun z hz => padeR3_rat_eq z hz) (hV := s3_d) (hD := s5_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s6 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s7_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (y - padeR3 ((1 / y))) = evalPoly [0, 0, 1, 7, 6] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s6_d) (hD2 := s5_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280,
    4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s8 : (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0,
    720, 5040, 4320] y / evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600,
    4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s9 : ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y))))) =
    evalPoly [0, 0, 0, 1, 15, 102, 504, 2016, 5580, 8640, 11520, 7920] y / evalPoly [1, 16, 118,
    621, 2622, 8820, 22716, 42300, 53280, 43200, 21600, 4320] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600,
    4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s10 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 /
    y)))))) = evalPoly [0, 0, 0, 3, 45, 306, 1512, 6048, 16740, 25920, 34560,
    23760] y / evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600,
    4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s9).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s11 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s12_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s12 : (3 * y) = evalPoly [0, 3] y / evalPoly [1] y := by simp [evalPoly]; ring
  have s13_d : evalPoly [80, 600, 1620, 1890, 810] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : logUb2 ((3 * y)) = evalPoly [0, 240, 1440, 2880, 2160, 243] y / evalPoly [80, 600,
    1620, 1890, 810] y := by
    refine (congrArg logUb2 s12).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [3])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s12_d) (hD := s13_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s14_d : evalPoly [80, 680, 2300, 4110, 4320, 2700,
    810] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s14 : ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y))) = evalPoly [0, 0, 0, 240, 1440, 2880,
    2160, 243] y / evalPoly [80, 680, 2300, 4110, 4320, 2700, 810] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s11 s13).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s11_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s15 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s16_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : (rOfY y ^ 2) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [1, 2, 1] y := by
    rw [eq_div_iff s16_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  have s17_d : evalPoly [2, 4, 2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((1 / 2 : ℝ) * (rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [2, 4, 2] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s16).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [80, 1880, 20660, 148290, 804570, 3520800, 12626190, 36760590, 85235940,
    154027440, 212308560, 218251800, 162388800, 82814400, 25660800,
    3499200] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s18 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 /
    y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) = evalPoly [0, 0, 0, 0, 360, 7380,
    69930, 438237, 1941705, 5573394, 9550008, 10343592, 12028500, 18662400, 17884800, 5715360,
    -1049760] y / evalPoly [80, 1880, 20660, 148290, 804570, 3520800, 12626190, 36760590, 85235940,
    154027440, 212308560, 218251800, 162388800, 82814400, 25660800, 3499200] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s14).trans ?_
    exact rat_sub_eq (G := [1, 1, 1]) (hD1 := s10_d) (hD2 := s14_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [80, 2040, 24500, 191490, 1121810, 5278230, 20472360, 65533770, 171383310,
    361259910, 605599380, 796896360, 811200960, 625843800, 353678400, 137635200, 32659200,
    3499200] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s19 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 /
    y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) =
    evalPoly [0, 0, 0, 0, 320, 7160, 74720, 511332, 2485824, 8134641, 16325406, 16636707, -352278,
    -23950728, -38916180, -48978540, -52928640, -37791360, -13880160, -1749600] y / evalPoly [80,
    2040, 24500, 191490, 1121810, 5278230, 20472360, 65533770, 171383310, 361259910, 605599380,
    796896360, 811200960, 625843800, 353678400, 137635200, 32659200, 3499200] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s18 s17).trans ?_
    exact rat_sub_eq (G := [2]) (hD1 := s18_d) (hD2 := s17_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s19

/-- Auxiliary def `surLemEhalfN`. -/
def surLemEhalfN : List ℤ := [6, -6, 3, -1]
/-- Auxiliary def `surLemEhalfD`. -/
def surLemEhalfD : List ℤ := [6]
lemma sur_lem_ehalf_eq {u : ℝ} (hu : 0 ≤ u) :
    (1 - u + u ^ 2 / 2 - u ^ 3 / 6) = evalPoly surLemEhalfN u / evalPoly surLemEhalfD u := by
  have s1_d : evalPoly [6] u ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s1 : (1 - u + u ^ 2 / 2 - u ^ 3 / 6) = evalPoly [6, -6, 3,
    -1] u / evalPoly [6] u := by simp [evalPoly]; ring
  exact s1

/-- Auxiliary def `sur2MidN`. -/
def sur2MidN : List ℤ := [320, 14880, 313200, 4219960, 44483520, 424413480, 3979348640,
  37384651380, 344403618280, 3019592375680, 24770636614120, 188703350887170, 1325268650788040,
  8503565450426070, 49400484937725420, 257468053577289869, 1190478682329790674, 4799767013769026446,
  16319189232863336495, 43024358533770218305, 61635451331293654730, -158080122155819997655,
  -1648055045922191859025, -7353766603267539001576, -20935780352636555202167,
  -26851633733470906813207, 105118764458678385429144, 927010713498438548768268,
  4136981086737154217515155, 13787645171908898576622114, 37412392932034992654835158,
  85487319621961169198681472, 167355492351371487444924936, 283717771524050443793329392,
  419772659491697003576205264, 545554995081573517596857088, 626827486723052676796781568,
  641513629973136221697680640, 590271589548390245000649984, 493349495283171154820938752,
  377713338035472552204887040, 265815228305719184742475776, 171857120917452389982812160,
  102179637812465612739624960, 56163429966137950906122240, 28570745358328300681789440,
  13291093920906982211420160, 5593024232353547904614400, 2155272215936568931123200,
  758892660583310032896000, 224264693120260217241600, 52382540173674125721600,
  12191408772184276992000, 2048712583673806848000, -794966203041841152000, -401906601855811584000,
  -22749430293725184000]
/-- Auxiliary def `sur2MidD`. -/
def sur2MidD : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 377487360, 28122808320, 1003644518400,
  23134454415360, 391792620994560, 5256115645317120, 58742529148846080, 566483752381317120,
  4827437620175831040, 36890362873255034880, 254720200219573616640, 1593346198194428313600,
  9026167368224011714560, 46220928951607268474880, 213431483755056660480000,
  886487861810578707578880, 3304213384654919679344640, 11029532942194982942146560,
  32915560661782359293952000, 87704822324751930851328000, 208460273737075229231677440,
  441775611416756807056097280, 834838399084225842366382080, 1407903569587047123550863360,
  2122482610049450171575173120, 2868234270960227752142438400, 3488246843311490914436382720,
  3837466218609870773295513600, 3841353062023454245052743680, 3519639253264732171305615360,
  2966799674390303783143342080, 2309047155661046489119457280, 1663109393906975579121254400,
  1110189766051586041085952000, 687564320679002164160102400, 395145425792094616682496000,
  210455834531699368053964800, 103598183596730212417536000, 46979345872225828601856000,
  19540656207980667076608000, 7393625963100232482816000, 2510119805558055763968000,
  752617155549997301760000, 195333349073863311360000, 41530348858433863680000,
  6218177613618216960000, 454988605874503680000]
private lemma sur_2_mid_s10 {y : ℝ} (hy : 0 < y) :
    (evalPoly [1, 36, 576, 6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000,
    1262304000, 3480019200, 7264857600, 10922688000, 11249280000, 7620480000, 3048192000,
    435456000] y ≠ 0) ∧ (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y -
    padeR5 ((1 /
    y)))))) = evalPoly [0, 0, 0, 3, 105, 1620, 16710, 142920, 1081080, 7207200, 41698800, 205286400,
    827366400, 2482099200, 4898880000, 6695136000, 7163251200, 2982873600] y / evalPoly [1, 36, 576,
    6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000, 1262304000, 3480019200, 7264857600,
    10922688000, 11249280000, 7620480000, 3048192000, 435456000] y) := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (3 : ℝ) = evalPoly [3] y / evalPoly [1] y := by simp [evalPoly]
  have s2_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (y ^ 3 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s3_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s3 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s4_d : evalPoly [1, 10, 90, 720, 5040, 30240, 151200, 604800, 1814400, 3628800,
    3628800] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s4 : expNegUb10Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3628800] y / evalPoly [1, 10, 90, 720, 5040, 30240, 151200, 604800, 1814400, 3628800,
    3628800] y := by
    refine (congrArg expNegUb10Fn s3).trans ?_
    exact rat_comp_eq (P := [3628800]) (Q := [3628800, 3628800, 1814400, 604800, 151200, 30240,
      5040, 720, 90, 10, 1]) (deg := 10) (G := [1])
      (hF := fun z hz => expNegUb10_rat_eq z hz) (hV := s3_d) (hD := s4_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : padeR5 ((1 / y)) = evalPoly [0, 1, 24, 177, 444, 274] y / evalPoly [1, 25, 200, 600,
    600, 120] y := by
    refine (congrArg padeR5 s3).trans ?_
    exact rat_comp_eq (P := [274, 444, 177, 24, 1]) (Q := [120, 600, 600, 200, 25,
      1]) (deg := 5) (G := [1])
      (hF := fun z hz => padeR5_rat_eq z hz) (hV := s3_d) (hD := s5_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s6 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s7_d : evalPoly [1, 25, 200, 600, 600, 120] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (y - padeR5 ((1 / y))) = evalPoly [0, 0, 1, 23, 156, 326, 120] y / evalPoly [1, 25, 200,
    600, 600, 120] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s6 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s6_d) (hD2 := s5_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 35, 540, 5570, 47640, 360360, 2402400, 13899600, 68428800, 279417600,
    914457600, 2286144000, 4064256000, 4572288000, 2612736000,
    435456000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s8 : (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 3628800, 83462400, 566092800, 1182988800, 435456000] y / evalPoly [1, 35, 540, 5570,
    47640, 360360, 2402400, 13899600, 68428800, 279417600, 914457600, 2286144000, 4064256000,
    4572288000, 2612736000, 435456000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [1, 36, 576, 6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000,
    1262304000, 3480019200, 7264857600, 10922688000, 11249280000, 7620480000, 3048192000,
    435456000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s9 : ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y))))) =
    evalPoly [0, 0, 0, 1, 35, 540, 5570, 47640, 360360, 2402400, 13899600, 68428800, 275788800,
    827366400, 1632960000, 2231712000, 2387750400, 994291200] y / evalPoly [1, 36, 576, 6145, 53750,
    413570, 2810400, 16662360, 84730800, 361746000, 1262304000, 3480019200, 7264857600, 10922688000,
    11249280000, 7620480000, 3048192000, 435456000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s2_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1, 36, 576, 6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000,
    1262304000, 3480019200, 7264857600, 10922688000, 11249280000, 7620480000, 3048192000,
    435456000] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s10 : ((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 /
    y)))))) = evalPoly [0, 0, 0, 3, 105, 1620, 16710, 142920, 1081080, 7207200, 41698800, 205286400,
    827366400, 2482099200, 4898880000, 6695136000, 7163251200, 2982873600] y / evalPoly [1, 36, 576,
    6145, 53750, 413570, 2810400, 16662360, 84730800, 361746000, 1262304000, 3480019200, 7264857600,
    10922688000, 11249280000, 7620480000, 3048192000, 435456000] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s9).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s9_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact ⟨s10_d, s10⟩

private lemma sur_2_mid_s18 {y : ℝ} (hy : 0 < y) :
    (evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776,
    6688604160, 16052649984, 24078974976, 20639121408,
    7739670528] y ≠ 0) ∧ (((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 /
    y)) *
    (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y))))) = evalPoly [1, -4, -14, 300, 249, 12360,
    82584, -173088, 800784, 3856896, -38209536, 7575552, 135696384, -1481048064, 2776301568,
    573308928, 11609505792] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296,
    1783627776, 6688604160, 16052649984, 24078974976, 20639121408, 7739670528] y) := by
  have s11_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s11 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s12_d : evalPoly [0, 0, 0, 0, 0, 0, 2304] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s12 : expHalf2Fn ((1 / y)) = evalPoly [1, -12, 84, -384, 1152, -2304, 2304] y / evalPoly [0,
    0, 0, 0, 0, 0, 2304] y := by
    refine (congrArg expHalf2Fn s11).trans ?_
    exact rat_comp_eq (P := [2304, -2304, 1152, -384, 84, -12,
      1]) (Q := [2304]) (deg := 6) (G := [1])
      (hF := fun z hz => expHalf2_rat_eq z hz) (hV := s11_d) (hD := s12_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108,
    81] y := by unfold Delta3; simp [evalPoly]; ring
  have s14_d : evalPoly [0, 0, 0, 0, 768, 9216, 41472, 82944,
    62208] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s14 : (expHalf2Fn ((1 / y)) * (Delta3 y)) = evalPoly [1, -2, -9, 132, -420, -1152, 10368,
    -39168, 62208] y / evalPoly [0, 0, 0, 0, 768, 9216, 41472, 82944, 62208] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s12 s13).trans ?_
    exact rat_mul_eq (G := [0, 0, 3]) (hD1 := s12_d) (hD2 := s13_d) (hD := s14_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s15_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s15 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s16_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 589824, 14155776, 148635648, 891813888, 3344302080,
    8026324992, 12039487488, 10319560704, 3869835264] y ≠ 0 := (evalPoly_pos_of_any
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s16 : ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y))) =
    evalPoly [1, -4, -14, 300, -1287, -3000, 50328, -209952, -33264, 4161024, -18842112, 25436160,
    145483776, -955514880, 2824077312, -4873125888, 3869835264] y / evalPoly [0, 0, 0, 0, 0, 0, 0,
    0, 589824, 14155776, 148635648, 891813888, 3344302080, 8026324992, 12039487488, 10319560704,
    3869835264] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s14 s14).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s14_d) (hD2 := s14_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776,
    6688604160, 16052649984, 24078974976, 20639121408,
    7739670528] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s17 : ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) * (expHalf2Fn ((1 / y)) *
    (Delta3 y)))) = evalPoly [1, -4, -14, 300, -1287, -3000, 50328, -209952, -33264, 4161024,
    -18842112, 25436160, 145483776, -955514880, 2824077312, -4873125888,
    3869835264] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776,
    6688604160, 16052649984, 24078974976, 20639121408, 7739670528] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s16).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296, 1783627776,
    6688604160, 16052649984, 24078974976, 20639121408,
    7739670528] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s18 : ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) *
    (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y))))) = evalPoly [1, -4, -14, 300, 249, 12360,
    82584, -173088, 800784, 3856896, -38209536, 7575552, 135696384, -1481048064, 2776301568,
    573308928, 11609505792] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 28311552, 297271296,
    1783627776, 6688604160, 16052649984, 24078974976, 20639121408, 7739670528] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s14 s17).trans ?_
    exact rat_add_eq (G := [0, 0, 0, 0, 768, 9216, 41472, 82944,
      62208]) (hD1 := s14_d) (hD2 := s17_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact ⟨s18_d, s18⟩

lemma sur_2_mid_eq {y : ℝ} (hy : 0 < y) :
    (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 / y)))))) +
      ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) * (Delta3 y)) *
      (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y)))) -
      ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) = evalPoly sur2MidN y / evalPoly sur2MidD y := by
  obtain ⟨s10_d, s10⟩ := sur_2_mid_s10 hy
  obtain ⟨s18_d, s18⟩ := sur_2_mid_s18 hy
  have s19_d : evalPoly [1, 1, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s19 : (y ^ 2 / (y ^ 2 + y + 1)) = evalPoly [0, 0, 1] y / evalPoly [1, 1,
    1] y := by simp [evalPoly]; ring
  have s20_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s20 : (3 * y) = evalPoly [0, 3] y / evalPoly [1] y := by simp [evalPoly]; ring
  have s21_d : evalPoly [80, 600, 1620, 1890, 810] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s21 : logUb2 ((3 * y)) = evalPoly [0, 240, 1440, 2880, 2160, 243] y / evalPoly [80, 600,
    1620, 1890, 810] y := by
    refine (congrArg logUb2 s20).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [3])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s20_d) (hD := s21_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s22_d : evalPoly [80, 680, 2300, 4110, 4320, 2700,
    810] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s22 : ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((3 * y))) = evalPoly [0, 0, 0, 240, 1440, 2880,
    2160, 243] y / evalPoly [80, 680, 2300, 4110, 4320, 2700, 810] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s19 s21).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s19_d) (hD2 := s21_d) (hD := s22_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s23_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s23 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s24_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s24 : (rOfY y ^ 2) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [1, 2, 1] y := by
    rw [eq_div_iff s24_d]; unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  have s25_d : evalPoly [240, 2400, 10800, 28800, 51000, 65280, 67200, 62400, 53340, 39240, 25140,
    15600, 8910, 4080, 1800, 840, 240, 60, 30] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s25 : logUb2 ((rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440, 17280, 16320,
    13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [240, 2400, 10800, 28800,
    51000, 65280, 67200, 62400, 53340, 39240, 25140, 15600, 8910, 4080, 1800, 840, 240, 60,
    30] y := by
    refine (congrArg logUb2 s24).trans ?_
    exact rat_comp_eq (P := [0, 240, 480, 320, 80, 3]) (Q := [240, 600, 540, 210,
      30]) (deg := 5) (G := [1])
      (hF := fun z hz => logUb2_rat_eq z hz) (hV := s24_d) (hD := s25_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s26_d : evalPoly [480, 4800, 21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480,
    50280, 31200, 17820, 8160, 3600, 1680, 480, 120,
    60] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s26 : ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2))) = evalPoly [0, 0, 0, 0, 240, 1920, 6720, 13440,
    17280, 16320, 13920, 11520, 7760, 4160, 2400, 1280, 400, 160, 80, 0, 3] y / evalPoly [480, 4800,
    21600, 57600, 102000, 130560, 134400, 124800, 106680, 78480, 50280, 31200, 17820, 8160, 3600,
    1680, 480, 120, 60] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s23 s25).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s23_d) (hD2 := s25_d) (hD := s26_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s27_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 1179648, 70778880, 1995964416, 36041785344,
    479508037632, 5120557056000, 46417426513920, 369270269411328, 2617572225318912,
    16580710271287296, 93500225856995328, 466185446288916480, 2038390773114470400,
    7746701922167685120, 25345113540714823680, 70660275991168942080, 166017622596334387200,
    324742379193866649600, 521615316761129779200, 676999028208461414400, 696027158867135692800,
    552050761370959872000, 324733294425931776000, 132377343355256832000, 32579431037927424000,
    3370285969440768000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s27 : (((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 /
    y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) *
    (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) = evalPoly [1, 32, 418, 3637, 32155,
    306664, 2918088, 27205181, 234280710, 1840463802, 13376466144, 88299816696, 517102420176,
    2656013350320, 11776874086656, 43865450422272, 131164052371200, 284096450366208,
    330579701093376, 369351389666304, 10365636609423360, 119460800994969600, 823665046195814400,
    4135290017597521920, 16283959498401546240, 51790748939499110400, 133359935635036569600,
    274786573148592537600, 447264566729087385600, 566429290119718502400, 539249453641079193600,
    362912416305197875200, 152642748064097894400, 28141887844830412800] y / evalPoly [0, 0, 0, 0, 0,
    0, 0, 0, 1179648, 70778880, 1995964416, 36041785344, 479508037632, 5120557056000,
    46417426513920, 369270269411328, 2617572225318912, 16580710271287296, 93500225856995328,
    466185446288916480, 2038390773114470400, 7746701922167685120, 25345113540714823680,
    70660275991168942080, 166017622596334387200, 324742379193866649600, 521615316761129779200,
    676999028208461414400, 696027158867135692800, 552050761370959872000, 324733294425931776000,
    132377343355256832000, 32579431037927424000, 3370285969440768000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s10 s18).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s10_d) (hD2 := s18_d) (hD := s27_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s28_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 47185920, 3043491840, 92897280000, 1820214558720,
    26216308408320, 301134466252800, 2912730141818880, 24573231539159040, 184395517868113920,
    1240360736729333760, 7481132870318161920, 40307622529481441280, 192932468124596305920,
    815271017036013895680, 3021511431608687001600, 9755323750331154432000, 27248539997749424947200,
    65372732080706971238400, 133682136285159279820800, 231063539578190954496000,
    334377268148885520384000, 400574724429959921664000, 391680670526078976000000,
    306764458748100476928000, 187335941325544488960000, 85579986479024701440000,
    27274039207699415040000, 5308200401869209600000,
    454988605874503680000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s28 : ((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 /
    y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) *
    (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) *
    logUb2 ((3 * y)))) = evalPoly [40, 1460, 22750, 229495, 2058040, 19092880, 181095885,
    1700603285, 15097444380, 123528420630, 933270621255, 6468168138390, 40429395703350,
    224709240420720, 1095891732639720, 4595213351289168, 15951566218999248, 41615873631136512,
    50347005751180800, -232970995389461760, -1999698909573655296, -8336926326533262336,
    -20571592176552397824, -5994609265521100800, 232814173886211962880, 1413844140572599173120,
    5402694505206005268480, 15576118382794576527360, 35478208893517443072000,
    65020857076680700723200, 96725759523669776793600, 116531224317921853440000,
    111553612027691375001600, 81338622015065554944000, 41719256507656175616000,
    12813827255813799936000, 1448380395367170048000, -136496581762351104000] y / evalPoly [0, 0, 0,
    0, 0, 0, 0, 0, 47185920, 3043491840, 92897280000, 1820214558720, 26216308408320,
    301134466252800, 2912730141818880, 24573231539159040, 184395517868113920, 1240360736729333760,
    7481132870318161920, 40307622529481441280, 192932468124596305920, 815271017036013895680,
    3021511431608687001600, 9755323750331154432000, 27248539997749424947200,
    65372732080706971238400, 133682136285159279820800, 231063539578190954496000,
    334377268148885520384000, 400574724429959921664000, 391680670526078976000000,
    306764458748100476928000, 187335941325544488960000, 85579986479024701440000,
    27274039207699415040000, 5308200401869209600000, 454988605874503680000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s27 s22).trans ?_
    exact rat_sub_eq (G := [2, 8, 8, 6]) (hD1 := s27_d) (hD2 := s22_d) (hD := s28_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s29_d : evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 377487360, 28122808320, 1003644518400,
    23134454415360, 391792620994560, 5256115645317120, 58742529148846080, 566483752381317120,
    4827437620175831040, 36890362873255034880, 254720200219573616640, 1593346198194428313600,
    9026167368224011714560, 46220928951607268474880, 213431483755056660480000,
    886487861810578707578880, 3304213384654919679344640, 11029532942194982942146560,
    32915560661782359293952000, 87704822324751930851328000, 208460273737075229231677440,
    441775611416756807056097280, 834838399084225842366382080, 1407903569587047123550863360,
    2122482610049450171575173120, 2868234270960227752142438400, 3488246843311490914436382720,
    3837466218609870773295513600, 3841353062023454245052743680, 3519639253264732171305615360,
    2966799674390303783143342080, 2309047155661046489119457280, 1663109393906975579121254400,
    1110189766051586041085952000, 687564320679002164160102400, 395145425792094616682496000,
    210455834531699368053964800, 103598183596730212417536000, 46979345872225828601856000,
    19540656207980667076608000, 7393625963100232482816000, 2510119805558055763968000,
    752617155549997301760000, 195333349073863311360000, 41530348858433863680000,
    6218177613618216960000, 454988605874503680000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s29 : (((((3 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb10Fn ((1 / y)) * (y - padeR5 ((1 /
    y)))))) + ((expHalf2Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expHalf2Fn ((1 / y)) *
    (Delta3 y)) * (expHalf2Fn ((1 / y)) * (Delta3 y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) *
    logUb2 ((3 * y)))) - ((1 / 2 : ℝ) * logUb2 ((rOfY y ^ 2)))) = evalPoly [320, 14880, 313200,
    4219960, 44483520, 424413480, 3979348640, 37384651380, 344403618280, 3019592375680,
    24770636614120, 188703350887170, 1325268650788040, 8503565450426070, 49400484937725420,
    257468053577289869, 1190478682329790674, 4799767013769026446, 16319189232863336495,
    43024358533770218305, 61635451331293654730, -158080122155819997655, -1648055045922191859025,
    -7353766603267539001576, -20935780352636555202167, -26851633733470906813207,
    105118764458678385429144, 927010713498438548768268, 4136981086737154217515155,
    13787645171908898576622114, 37412392932034992654835158, 85487319621961169198681472,
    167355492351371487444924936, 283717771524050443793329392, 419772659491697003576205264,
    545554995081573517596857088, 626827486723052676796781568, 641513629973136221697680640,
    590271589548390245000649984, 493349495283171154820938752, 377713338035472552204887040,
    265815228305719184742475776, 171857120917452389982812160, 102179637812465612739624960,
    56163429966137950906122240, 28570745358328300681789440, 13291093920906982211420160,
    5593024232353547904614400, 2155272215936568931123200, 758892660583310032896000,
    224264693120260217241600, 52382540173674125721600, 12191408772184276992000,
    2048712583673806848000, -794966203041841152000, -401906601855811584000,
    -22749430293725184000] y / evalPoly [0, 0, 0, 0, 0, 0, 0, 0, 377487360, 28122808320,
    1003644518400, 23134454415360, 391792620994560, 5256115645317120, 58742529148846080,
    566483752381317120, 4827437620175831040, 36890362873255034880, 254720200219573616640,
    1593346198194428313600, 9026167368224011714560, 46220928951607268474880,
    213431483755056660480000, 886487861810578707578880, 3304213384654919679344640,
    11029532942194982942146560, 32915560661782359293952000, 87704822324751930851328000,
    208460273737075229231677440, 441775611416756807056097280, 834838399084225842366382080,
    1407903569587047123550863360, 2122482610049450171575173120, 2868234270960227752142438400,
    3488246843311490914436382720, 3837466218609870773295513600, 3841353062023454245052743680,
    3519639253264732171305615360, 2966799674390303783143342080, 2309047155661046489119457280,
    1663109393906975579121254400, 1110189766051586041085952000, 687564320679002164160102400,
    395145425792094616682496000, 210455834531699368053964800, 103598183596730212417536000,
    46979345872225828601856000, 19540656207980667076608000, 7393625963100232482816000,
    2510119805558055763968000, 752617155549997301760000, 195333349073863311360000,
    41530348858433863680000, 6218177613618216960000, 454988605874503680000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s28 s26).trans ?_
    exact rat_sub_eq (G := [60]) (hD1 := s28_d) (hD2 := s26_d) (hD := s29_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s29

/-- Auxiliary def `surLemEoddN`. -/
def surLemEoddN : List ℤ := [-1, 3, -6, 6]
end ExtensionD

end

end Papers.marcus_ext_d_rank1
