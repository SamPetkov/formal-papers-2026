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

public import Papers.marcus_ext_d_rank1.BernsteinRayCore

/-!
# Exact Rational Bernstein and Shifted-Ray Certificates (Part A)
-/

namespace Papers.marcus_ext_d_rank1

@[expose] public section

open scoped BigOperators
open Real Set

namespace ExtensionD


/-! ### Section 3: All `31/31` Exact Rational Bernstein & Shifted-Ray Certificates -/

/-- Numerator polynomial for the `2_hi_z3` Bernstein ray certificate. -/
def helper2HiZ3N : List ℤ := [-1, -18, -90, 71, -180, -26622, -190242, -610092, -1251315,
  -2228472, -2186028, 408969, 3149496, 25771608, 18423288, 23383404]
/-- Auxiliary def `helper2HiZ3D`. -/
def helper2HiZ3D : List ℤ := [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304,
  41570496, 77944680, 103926240, 93533616, 51018336, 12754584]
lemma helper_2_hi_z3_eq {y : ℝ} (hy : 2 ≤ y) :
    (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) *
      (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) *
      (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) =
      evalPoly helper2HiZ3N y / evalPoly helper2HiZ3D y := by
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
  have s3_d : evalPoly [1, 12, 54, 108, 81] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (Delta3 y) = evalPoly [0, 0, 3, 30, 81] y / evalPoly [1, 12, 54, 108,
    81] y := by unfold Delta3; simp [evalPoly]; ring
  have s4_d : evalPoly [0, 2, 24, 108, 216, 162] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s4 : (expOdd3Fn ((1 / y)) * (Delta3 y)) = evalPoly [-1, -7, -3, 27, -102,
    162] y / evalPoly [0, 2, 24, 108, 216, 162] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s2 s3).trans ?_
    exact rat_mul_eq (G := [0, 0, 3]) (hD1 := s2_d) (hD2 := s3_d) (hD := s4_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [2] y ≠ 0 := by simp [evalPoly]
  have s5 : (1 / 2 : ℝ) = evalPoly [1] y / evalPoly [2] y := by simp [evalPoly]
  have s6_d : evalPoly [0, 0, 4, 96, 1008, 6048, 22680, 54432, 81648, 69984,
    26244] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) = evalPoly [1,
    14, 55, -12, -165, 942, -927, -6480, 19152, -33048, 26244] y / evalPoly [0, 0, 4, 96, 1008,
    6048, 22680, 54432, 81648, 69984, 26244] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s4).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s4_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968,
    52488] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y)))) = evalPoly [1, 14, 55, -12, -165, 942, -927, -6480, 19152, -33048,
    26244] y / evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968, 52488] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s5 s6).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s5_d) (hD2 := s6_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968,
    52488] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : ((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) *
    (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) = evalPoly [1, 10, -21, -576, -2145, -2166,
    -2907, -10044, 18828, 3888, 78732] y / evalPoly [0, 0, 8, 192, 2016, 12096, 45360, 108864,
    163296, 139968, 52488] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s4 s7).trans ?_
    exact rat_add_eq (G := [0, 2, 24, 108, 216, 162]) (hD1 := s4_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [3] y ≠ 0 := by simp [evalPoly]
  have s9 : (1 / 3 : ℝ) = evalPoly [1] y / evalPoly [3] y := by simp [evalPoly]
  have s10_d : evalPoly [0, 0, 4, 96, 1008, 6048, 22680, 54432, 81648, 69984,
    26244] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s10 : ((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) =
    evalPoly [1, 14, 55, -12, -165, 942, -927, -6480, 19152, -33048, 26244] y / evalPoly [0, 0, 4,
    96, 1008, 6048, 22680, 54432, 81648, 69984, 26244] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s4).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s4_d) (hD2 := s4_d) (hD := s10_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s11_d : evalPoly [0, 0, 0, 8, 288, 4752, 47520, 320760, 1539648, 5388768, 13856832, 25981560,
    34642080, 31177872, 17006112, 4251528] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s11 : (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) *
    (expOdd3Fn ((1 / y)) * (Delta3 y))) = evalPoly [-1, -21, -156, -388, 360, 468, -8838, 15822,
    69309, -229419, 219834, 943326, -3974292, 7182108, -8030664, 4251528] y / evalPoly [0, 0, 0, 8,
    288, 4752, 47520, 320760, 1539648, 5388768, 13856832, 25981560, 34642080, 31177872, 17006112,
    4251528] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s10 s4).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s10_d) (hD2 := s4_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496,
    77944680, 103926240, 93533616, 51018336, 12754584] y ≠ 0 := (evalPoly_pos_of_any
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s12 : ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) * (Delta3 y)) * (expOdd3Fn ((1 / y)) *
    (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y)))) = evalPoly [-1, -21, -156, -388, 360, 468,
    -8838, 15822, 69309, -229419, 219834, 943326, -3974292, 7182108, -8030664,
    4251528] y / evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496,
    77944680, 103926240, 93533616, 51018336, 12754584] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s9 s11).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s9_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [0, 0, 0, 24, 864, 14256, 142560, 962280, 4618944, 16166304, 41570496,
    77944680, 103926240, 93533616, 51018336, 12754584] y ≠ 0 := (evalPoly_pos_of_any
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (((expOdd3Fn ((1 / y)) * (Delta3 y)) + ((1 / 2 : ℝ) * ((expOdd3Fn ((1 / y)) *
    (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) + ((1 / 3 : ℝ) * (((expOdd3Fn ((1 / y)) *
    (Delta3 y)) * (expOdd3Fn ((1 / y)) * (Delta3 y))) * (expOdd3Fn ((1 / y)) * (Delta3 y))))) =
    evalPoly [-1, -18, -90, 71, -180, -26622, -190242, -610092, -1251315, -2228472, -2186028,
    408969, 3149496, 25771608, 18423288, 23383404] y / evalPoly [0, 0, 0, 24, 864, 14256, 142560,
    962280, 4618944, 16166304, 41570496, 77944680, 103926240, 93533616, 51018336, 12754584] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s8 s12).trans ?_
    exact rat_add_eq (G := [0, 0, 8, 192, 2016, 12096, 45360, 108864, 163296, 139968,
      52488]) (hD1 := s8_d) (hD2 := s12_d) (hD := s13_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s13

/-- Auxiliary def `helperG2Core4N`. -/
def helperG2Core4N : List ℤ := [-8075291, 20991164, -52253988, 84900132, -114437952, 138495804,
  -140177732, 124787780, -101509134, 71584980, -45864972, 26938764, -13693752, 6337332, -2472588,
  782604, -173151]
/-- Auxiliary def `helperG2Core4D`. -/
def helperG2Core4D : List ℤ := [585000, -2340000, 5940000, -12060000, 19080000, -25380000,
  28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
  45000]
lemma helper_g2_core4_eq {v : ℝ} (hv : 2 ≤ v) :
    ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
      expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) =
      evalPoly helperG2Core4N v / evalPoly helperG2Core4D v := by
  have s1_d : evalPoly [2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s1 : (2 * yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [2] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s2_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (rrOfV v) = evalPoly [1, 0, -2, 0, 1] v / evalPoly [13, 0, 2, 0,
    1] v := by unfold rrOfV; simp [evalPoly]; ring
  have s3_d : evalPoly [26, 0, 4, 0, 2] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : ((2 * yOfV v) * (rrOfV v)) = evalPoly [-1, 0, 3, 0, -3, 0, 1] v / evalPoly [26, 0, 4, 0,
    2] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s1 s2).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s1_d) (hD2 := s2_d) (hD := s3_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s4 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s5_d : evalPoly [90000, -360000, 900000, -1800000, 2790000, -3600000, 3960000, -3600000,
    2790000, -1800000, 900000, -360000, 90000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s5 : e1Small4Fn ((s0OfV v)) = evalPoly [-1331957, 2327828, -4079570, 6399140, -7010667,
    7118280, -6246108, 4238280, -2690667, 1399140, -519570, 207828, -51957] v / evalPoly [90000,
    -360000, 900000, -1800000, 2790000, -3600000, 3960000, -3600000, 2790000, -1800000, 900000,
    -360000, 90000] v := by
    refine (congrArg e1Small4Fn s4).trans ?_
    exact rat_comp_eq (P := [-103914, 180000, -45000, 10000,
      -1875]) (Q := [180000]) (deg := 4) (G := [2])
      (hF := fun z hz => e1Small4_rat_eq z hz) (hV := s4_d) (hD := s5_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [4] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s6 : (yOfV v) = evalPoly [-1, 0, 1] v / evalPoly [4] v := by
    unfold yOfV; simp [evalPoly]; ring
  have s7_d : evalPoly [-1, 1, -1, 1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s7 : (s0OfV v) = evalPoly [4] v / evalPoly [-1, 1, -1,
    1] v := by unfold s0OfV; simp [evalPoly]; ring
  have s8_d : evalPoly [3, -12, 30, -60, 93, -120, 132, -120, 93, -60, 30, -12,
    3] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s8 : expEven4Fn ((s0OfV v)) = evalPoly [103, -128, 206, -308, 309, -312, 276, -192, 129, -72,
    30, -12, 3] v / evalPoly [3, -12, 30, -60, 93, -120, 132, -120, 93, -60, 30, -12, 3] v := by
    refine (congrArg expEven4Fn s7).trans ?_
    exact rat_comp_eq (P := [24, -24, 12, -4, 1]) (Q := [24]) (deg := 4) (G := [8])
      (hF := fun z hz => expEven4_rat_eq z hz) (hV := s7_d) (hD := s8_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [-12, 36, -84, 156, -216, 264, -264, 216, -156, 84, -36,
    12] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s9 : ((yOfV v) * expEven4Fn ((s0OfV v))) = evalPoly [103, -25, 78, -102, 1, -3, -36, 84, -63,
    57, -42, 18, -9, 3] v / evalPoly [-12, 36, -84, 156, -216, 264, -264, 216, -156, 84, -36,
    12] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s6 s8).trans ?_
    exact rat_mul_eq (G := [-1, 1]) (hD1 := s6_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s10_d : evalPoly [1] v ≠ 0 := by simp [evalPoly]
  have s10 : (2 : ℝ) = evalPoly [2] v / evalPoly [1] v := by simp [evalPoly]
  have s11_d : evalPoly [90000, -360000, 900000, -1800000, 2790000, -3600000, 3960000, -3600000,
    2790000, -1800000, 900000, -360000, 90000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s11 : (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v)))) = evalPoly [-559457,
    1367828, -3307070, 5049140, -6238167, 7088280, -6493608, 5138280, -3793167, 2299140, -1262070,
    657828, -254457, 90000, -22500] v / evalPoly [90000, -360000, 900000, -1800000, 2790000,
    -3600000, 3960000, -3600000, 2790000, -1800000, 900000, -360000, 90000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s5 s9).trans ?_
    exact rat_sub_eq (G := [-12, 36, -84, 156, -216, 264, -264, 216, -156, 84, -36,
      12]) (hD1 := s5_d) (hD2 := s9_d) (hD := s11_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s12_d : evalPoly [45000, -180000, 450000, -900000, 1395000, -1800000, 1980000, -1800000,
    1395000, -900000, 450000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s12 : ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) * expEven4Fn ((s0OfV v))))) =
    evalPoly [-559457, 1367828, -3307070, 5049140, -6238167, 7088280, -6493608, 5138280, -3793167,
    2299140, -1262070, 657828, -254457, 90000, -22500] v / evalPoly [45000, -180000, 450000,
    -900000, 1395000, -1800000, 1980000, -1800000, 1395000, -900000, 450000, -180000, 45000] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s10 s11).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s10_d) (hD2 := s11_d) (hD := s12_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s13_d : evalPoly [13, 0, 2, 0, 1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s13 : (2 - rrOfV v) = evalPoly [25, 0, 6, 0, 1] v / evalPoly [13, 0, 2, 0, 1] v := by
    unfold rrOfV; have hd : (v ^ 4 + 2 * v ^ 2 + 13 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [hd]; ring
  have s14_d : evalPoly [10000] v ≠ 0 := by simp [evalPoly]
  have s14 : (6932 / 10000 : ℝ) = evalPoly [6932] v / evalPoly [10000] v := by simp [evalPoly]
  have s15_d : evalPoly [32500, 0, 5000, 0, 2500] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s15 : ((2 - rrOfV v) * (6932 / 10000 : ℝ)) = evalPoly [43325, 0, 10398, 0,
    1733] v / evalPoly [32500, 0, 5000, 0, 2500] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s13 s14).trans ?_
    exact rat_mul_eq (G := [4]) (hD1 := s13_d) (hD2 := s14_d) (hD := s15_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s16_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000,
    -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
    45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s16 : (((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
    expEven4Fn ((s0OfV v)))))) = evalPoly [-7295441, 17871764, -44268324, 68554476, -88359768,
    103433748, -99750308, 85483340, -68131554, 47253660, -30891852, 18828324, -10075248, 4964796,
    -1973484, 657828, -141957] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000,
    -25380000, 28980000, -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000,
    540000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s3 s12).trans ?_
    exact rat_add_eq (G := [2]) (hD1 := s3_d) (hD2 := s12_d) (hD := s16_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s17_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000,
    -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
    45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s17 : ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
    expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly [-8075291,
    20991164, -52253988, 84900132, -114437952, 138495804, -140177732, 124787780, -101509134,
    71584980, -45864972, 26938764, -13693752, 6337332, -2472588, 782604,
    -173151] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000,
    -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
    45000] v := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s16 s15).trans ?_
    exact rat_sub_eq (G := [32500, 0, 5000, 0, 2500]) (hD1 := s16_d) (hD2 := s15_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s17

/-- Auxiliary def `helperG2Base4SharpN`. -/
def helperG2Base4SharpN : List ℤ := [-23790100069360687, 64546671461772748, -249811157229222106,
  509350827984004684, -1136409729567329114, 1901917195679644028, -3162491013759341194,
  4504096255165412380, -6153970938063706533, 7629624894423042600, -8991671401034152332,
  9872640596337117480, -10316982245734798948, 10175111944837737640, -9593722623596635772,
  8601620287488915560, -7406147203295120103, 6098830789270642500, -4839626143719155902,
  3692299485756843460, -2720663909171194758, 1936855297933099380, -1333614280328304702,
  890943451987478100, -576283890645163173, 362852545149233520, -221454674230081672,
  131845233790050160, -76210224159526648, 43008557831138800, -23621178638983016, 12658912430915696,
  -6623346460546325, 3374118861034388, -1684751687130550, 815777408435476, -389042552484806,
  178829257814180, -81470961060198, 35473135859460, -15436239806295, 6348320365032, -2638638531372,
  1021729271016, -405411121508, 147030300392, -55593303644, 18708227240, -6685491669, 2045907420,
  -694979442, 191502684, -58992282, 13083372, -3934098, 782604, -173151]
/-- Auxiliary def `helperG2Base4SharpD`. -/
def helperG2Base4SharpD : List ℤ := [1583468731845000, -6333874927380000, 22042011298230000,
  -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000,
  -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000,
  -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000,
  -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000,
  -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000,
  -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000,
  -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000,
  1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000,
  -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000,
  -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000,
  176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000]
lemma helper_g2_base4_sharp_eq {v : ℝ} (hv : 2 ≤ v) :
    (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
      expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) *
      logLb3 ((d2OfV v / (1 - d2OfV v))))) = evalPoly helperG2Base4SharpN v /
      evalPoly helperG2Base4SharpD v := by
  have s1_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000,
    -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
    45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s1 : ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
    expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly [-8075291,
    20991164, -52253988, 84900132, -114437952, 138495804, -140177732, 124787780, -101509134,
    71584980, -45864972, 26938764, -13693752, 6337332, -2472588, 782604,
    -173151] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000,
    -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
    45000] v := helper_g2_core4_eq hv
  have s2_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s2 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s3_d : evalPoly [145, 0, 92, 0, 22, 0, -4, 0,
    1] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s3 : (d2OfV v / (1 - d2OfV v)) = evalPoly [-136, 0, -68, 0, 0, 0, 12] v / evalPoly [145, 0,
    92, 0, 22, 0, -4, 0, 1] v := by
    rw [eq_div_iff s3_d]; unfold d2OfV rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h1 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    have h4 : 1 - (1 - 16 * (1 + (((v ^ 2 - 1) / 4) ^ 2 / ((v ^ 2 + 3) / 4)) ^ 2) / (v ^ 2 +
      1) ^ 2) = 16 * (1 + (((v ^ 2 - 1) / 4) ^ 2 / ((v ^ 2 + 3) / 4)) ^ 2) / (v ^ 2 + 1) ^ 2 := by
      ring
    rw [h4]; have h4ne : (16 * (1 + (((v ^ 2 - 1) / 4) ^ 2 / ((v ^ 2 + 3) / 4)) ^ 2) / (v ^ 2 +
      1) ^ 2 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h1, h3, h4ne]; ring
  have s4_d : evalPoly [40601762355, 0, 152915728350, 0, 288369069450, 0, 353556645750, 0,
    314477931075, 0, 215819319720, 0, 119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300,
    0, 2294224380, 0, 618449700, 0, 148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0,
    18750, 0, 2250, 0, 150, 0, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : logLb3 ((d2OfV v / (1 - d2OfV v))) = evalPoly [-99078478328, 0, -329782119740, 0,
    -533268539200, 0, -538313280540, 0, -375149193760, 0, -190147262144, 0, -72767103520, 0,
    -21186956960, 0, -4100433680, 0, 93849960, 0, 501679520, 0, 243776840, 0, 75946080, 0, 20377440,
    0, 4991520, 0, 1004736, 0, 141000, 0, 21300, 0, 1440, 0, 180] v / evalPoly [40601762355, 0,
    152915728350, 0, 288369069450, 0, 353556645750, 0, 314477931075, 0, 215819319720, 0,
    119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300, 0, 2294224380, 0, 618449700, 0,
    148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0, 18750, 0, 2250, 0, 150, 0,
    15] v := by
    refine (congrArg logLb3 s3).trans ?_
    exact rat_comp_eq (P := [0, 480, 960, 760, 280, 46]) (Q := [480, 1200, 1200, 600, 150,
      15]) (deg := 5) (G := [32])
      (hF := fun z hz => logLb3_rat_eq z hz) (hV := s3_d) (hD := s4_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [40601762355, 0, 152915728350, 0, 288369069450, 0, 353556645750, 0,
    314477931075, 0, 215819319720, 0, 119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300,
    0, 2294224380, 0, 618449700, 0, 148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0,
    18750, 0, 2250, 0, 150, 0, 15] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : ((1 / 2 : ℝ) * logLb3 ((d2OfV v / (1 - d2OfV v)))) = evalPoly [-49539239164, 0,
    -164891059870, 0, -266634269600, 0, -269156640270, 0, -187574596880, 0, -95073631072, 0,
    -36383551760, 0, -10593478480, 0, -2050216840, 0, 46924980, 0, 250839760, 0, 121888420, 0,
    37973040, 0, 10188720, 0, 2495760, 0, 502368, 0, 70500, 0, 10650, 0, 720, 0,
    90] v / evalPoly [40601762355, 0, 152915728350, 0, 288369069450, 0, 353556645750, 0,
    314477931075, 0, 215819319720, 0, 119452575000, 0, 55177835400, 0, 21849400950, 0, 7543113300,
    0, 2294224380, 0, 618449700, 0, 148798350, 0, 31866600, 0, 6082200, 0, 1022280, 0, 153975, 0,
    18750, 0, 2250, 0, 150, 0, 15] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [1583468731845000, -6333874927380000, 22042011298230000, -56498670556020000,
    123446463850710000, -236628002332260000, 400934272017510000, -621256258923300000,
    878094074389455000, -1151947829755800000, 1408015388089620000, -1611494612458200000,
    1740856305753180000, -1774571270866200000, 1720205184504420000, -1585323723375000000,
    1395393328651005000, -1175880441505500000, 949261465275570000, -738012803298300000,
    551308283652330000, -398321734416300000, 277540613324370000, -187452378110700000,
    122672150577855000, -77815052528400000, 48103062820920000, -28758160314000000,
    16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000, 1518185623815000,
    -768177299340000, 392328943290000, -187901848620000, 91980837450000, -41650731900000,
    19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000, -245657880000,
    101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000, 176670000,
    -45540000, 15030000, -3060000, 990000, -180000,
    45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s6 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
    expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) *
    logLb3 ((d2OfV v / (1 - d2OfV v))))) = evalPoly [-23790100069360687, 64546671461772748,
    -249811157229222106, 509350827984004684, -1136409729567329114, 1901917195679644028,
    -3162491013759341194, 4504096255165412380, -6153970938063706533, 7629624894423042600,
    -8991671401034152332, 9872640596337117480, -10316982245734798948, 10175111944837737640,
    -9593722623596635772, 8601620287488915560, -7406147203295120103, 6098830789270642500,
    -4839626143719155902, 3692299485756843460, -2720663909171194758, 1936855297933099380,
    -1333614280328304702, 890943451987478100, -576283890645163173, 362852545149233520,
    -221454674230081672, 131845233790050160, -76210224159526648, 43008557831138800,
    -23621178638983016, 12658912430915696, -6623346460546325, 3374118861034388, -1684751687130550,
    815777408435476, -389042552484806, 178829257814180, -81470961060198, 35473135859460,
    -15436239806295, 6348320365032, -2638638531372, 1021729271016, -405411121508, 147030300392,
    -55593303644, 18708227240, -6685491669, 2045907420, -694979442, 191502684, -58992282, 13083372,
    -3934098, 782604, -173151] v / evalPoly [1583468731845000, -6333874927380000, 22042011298230000,
    -56498670556020000, 123446463850710000, -236628002332260000, 400934272017510000,
    -621256258923300000, 878094074389455000, -1151947829755800000, 1408015388089620000,
    -1611494612458200000, 1740856305753180000, -1774571270866200000, 1720205184504420000,
    -1585323723375000000, 1395393328651005000, -1175880441505500000, 949261465275570000,
    -738012803298300000, 551308283652330000, -398321734416300000, 277540613324370000,
    -187452378110700000, 122672150577855000, -77815052528400000, 48103062820920000,
    -28758160314000000, 16870097078280000, -9528625184400000, 5323653932760000, -2845092623760000,
    1518185623815000, -768177299340000, 392328943290000, -187901848620000, 91980837450000,
    -41650731900000, 19559791530000, -8356275900000, 3765421125000, -1512463320000, 653757300000,
    -245657880000, 101719260000, -35495640000, 14066820000, -4512600000, 1698615000, -490500000,
    176670000, -45540000, 15030000, -3060000, 990000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s1 s5).trans ?_
    exact rat_add_eq (G := [15]) (hD1 := s1_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s6

/-- Auxiliary def `helperG2Base4PolyN`. -/
def helperG2Base4PolyN : List ℤ := [1692921429, -7687795716, 10909805544, -7973683596,
  -1661590530, 14807257236, -27408563952, 35656818108, -38128967465, 34893949784, -28488696144,
  21117327624, -14436874860, 9158968488, -5403500672, 3001283576, -1544436141, 742387308,
  -320740056, 126887364, -46774962, 14648580, -4280400, 782604, -173151]
/-- Auxiliary def `helperG2Base4PolyD`. -/
def helperG2Base4PolyD : List ℤ := [47385000, -189540000, 544320000, -1229580000, 2218590000,
  -3484620000, 4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000,
  3015540000, -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000,
  11790000, -3420000, 1080000, -180000, 45000]
lemma helper_g2_base4_poly_eq {v : ℝ} (hv : 2 ≤ v) :
    (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
      expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) *
      ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) =
      evalPoly helperG2Base4PolyN v / evalPoly helperG2Base4PolyD v := by
  have s1_d : evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000,
    -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
    45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by push_cast; linarith)).ne'
  have s1 : ((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
    expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) = evalPoly [-8075291,
    20991164, -52253988, 84900132, -114437952, 138495804, -140177732, 124787780, -101509134,
    71584980, -45864972, 26938764, -13693752, 6337332, -2472588, 782604,
    -173151] v / evalPoly [585000, -2340000, 5940000, -12060000, 19080000, -25380000, 28980000,
    -27900000, 23490000, -17100000, 10620000, -5940000, 2880000, -1260000, 540000, -180000,
    45000] v := helper_g2_core4_eq hv
  have s2_d : evalPoly [9, 0, 24, 0, 22, 0, 8, 0, 1] v ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s2 : (d2OfV v) = evalPoly [-136, 0, -68, 0, 0, 0, 12] v / evalPoly [9, 0, 24, 0, 22, 0, 8, 0,
    1] v := by
    rw [eq_div_iff s2_d]; unfold d2OfV rOfY yOfV
    have hrew : (1 : ℝ) + (v ^ 2 - 1) / 4 = (v ^ 2 + 3) / 4 := by ring
    rw [hrew]; have h1 : (v ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (v ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    simp [evalPoly]; field_simp [h1, h3]; ring
  have s3_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s3 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s4_d : evalPoly [2] v ≠ 0 := by simp [evalPoly]
  have s4 : (1 / 2 : ℝ) = evalPoly [1] v / evalPoly [2] v := by simp [evalPoly]
  have s5_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0,
    1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s5 : ((d2OfV v) * (d2OfV v)) = evalPoly [18496, 0, 18496, 0, 4624, 0, -3264, 0, -1632, 0, 0,
    0, 144] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s2 s2).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s2_d) (hD2 := s2_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0,
    1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s6 : ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v))) = evalPoly [9248, 0, 9248, 0, 2312, 0, -1632, 0,
    -816, 0, 0, 0, 72] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0,
    1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s4 s5).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s4_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0,
    1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s7 : ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))) = evalPoly [8024, 0, 5372, 0,
    -2312, 0, -4108, 0, -1208, 0, 196, 0, 168, 0, 12] v / evalPoly [81, 0, 432, 0, 972, 0, 1200, 0,
    886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s2 s6).trans ?_
    exact rat_add_eq (G := [9, 0, 24, 0, 22, 0, 8, 0, 1]) (hD1 := s2_d) (hD2 := s6_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [81, 0, 432, 0, 972, 0, 1200, 0, 886, 0, 400, 0, 108, 0, 16, 0,
    1] v ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s8 : ((1 / 2 : ℝ) * ((d2OfV v) + ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v))))) = evalPoly [4012,
    0, 2686, 0, -1156, 0, -2054, 0, -604, 0, 98, 0, 84, 0, 6] v / evalPoly [81, 0, 432, 0, 972, 0,
    1200, 0, 886, 0, 400, 0, 108, 0, 16, 0, 1] v := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s3 s7).trans ?_
    exact rat_mul_eq (G := [2]) (hD1 := s3_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000,
    4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000,
    -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000,
    -3420000, 1080000, -180000, 45000] v ≠ 0 := (evalPoly_pos_on_Ici (a := 2) (d := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by push_cast; linarith)).ne'
  have s9 : (((((2 * yOfV v) * (rrOfV v)) + ((2 : ℝ) * (e1Small4Fn ((s0OfV v)) - ((yOfV v) *
    expEven4Fn ((s0OfV v)))))) - ((2 - rrOfV v) * (6932 / 10000 : ℝ))) + ((1 / 2 : ℝ) * ((d2OfV v) +
    ((1 / 2 : ℝ) * ((d2OfV v) * (d2OfV v)))))) = evalPoly [1692921429, -7687795716, 10909805544,
    -7973683596, -1661590530, 14807257236, -27408563952, 35656818108, -38128967465, 34893949784,
    -28488696144, 21117327624, -14436874860, 9158968488, -5403500672, 3001283576, -1544436141,
    742387308, -320740056, 126887364, -46774962, 14648580, -4280400, 782604,
    -173151] v / evalPoly [47385000, -189540000, 544320000, -1229580000, 2218590000, -3484620000,
    4735800000, -5680260000, 6134715000, -5915880000, 5196960000, -4151160000, 3015540000,
    -2027160000, 1239120000, -704520000, 368415000, -175860000, 79200000, -30780000, 11790000,
    -3420000, 1080000, -180000, 45000] v := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s1 s8).trans ?_
    exact rat_add_eq (G := [1, 0, 4, 0, 6, 0, 4, 0, 1]) (hD1 := s1_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s9

/-- Auxiliary def `sur1a02N`. -/
def sur1a02N : List ℤ := [0, 0, 0, 0, 4, 60, 408, 2016, 7344, 16560, 24480, 36720, 27360]
/-- Auxiliary def `sur1a02D`. -/
def sur1a02D : List ℤ := [1, 20, 182, 1093, 5106, 19308, 57996, 133164, 222480, 256320, 194400,
  90720, 17280]
lemma sur_1a_02_eq {y : ℝ} (hy : 0 < y) :
    ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 /
      y))))) = evalPoly sur1a02N y / evalPoly sur1a02D y := by
  have s1_d : evalPoly [1, 5, 5, 4] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) = evalPoly [0, 0, 0, 0,
    4] y / evalPoly [1, 5, 5, 4] y := by simp [evalPoly]; ring
  have s2_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s2 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s3_d : evalPoly [1, 6, 30, 120, 360, 720, 720] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : expNegUb6Fn ((1 / y)) = evalPoly [0, 0, 0, 0, 0, 0, 720] y / evalPoly [1, 6, 30, 120,
    360, 720, 720] y := by
    refine (congrArg expNegUb6Fn s2).trans ?_
    exact rat_comp_eq (P := [720]) (Q := [720, 720, 360, 120, 30, 6, 1]) (deg := 6) (G := [1])
      (hF := fun z hz => expNegUb6_rat_eq z hz) (hV := s2_d) (hD := s3_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s4_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s4 : padeR3 ((1 / y)) = evalPoly [0, 1, 8, 11] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg padeR3 s2).trans ?_
    exact rat_comp_eq (P := [11, 8, 1]) (Q := [6, 18, 9, 1]) (deg := 3) (G := [1])
      (hF := fun z hz => padeR3_rat_eq z hz) (hV := s2_d) (hD := s4_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s5_d : evalPoly [1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s5 : y = evalPoly [0, 1] y / evalPoly [1] y := by simp [evalPoly]
  have s6_d : evalPoly [1, 9, 18, 6] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : (y - padeR3 ((1 / y))) = evalPoly [0, 0, 1, 7, 6] y / evalPoly [1, 9, 18, 6] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s5 s4).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s5_d) (hD2 := s4_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280,
    4320] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s7 : (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))) = evalPoly [0, 0, 0, 0, 0, 0, 0, 0,
    720, 5040, 4320] y / evalPoly [1, 15, 102, 504, 2016, 6300, 14400, 21600, 17280, 4320] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s3 s6).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s3_d) (hD2 := s6_d) (hD := s7_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s8_d : evalPoly [1, 20, 182, 1093, 5106, 19308, 57996, 133164, 222480, 256320, 194400, 90720,
    17280] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s8 : ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (expNegUb6Fn ((1 / y)) * (y -
    padeR3 ((1 / y))))) = evalPoly [0, 0, 0, 0, 4, 60, 408, 2016, 7344, 16560, 24480, 36720,
    27360] y / evalPoly [1, 20, 182, 1093, 5106, 19308, 57996, 133164, 222480, 256320, 194400,
    90720, 17280] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s1 s7).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s1_d) (hD2 := s7_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s8

/-- Auxiliary def `sur1a24N`. -/
def sur1a24N : List ℤ := [-30000, -135000, -193604, -515926, 5372, -257599, 426671, 190373,
  151948]
/-- Auxiliary def `sur1a24D`. -/
def sur1a24D : List ℤ := [0, 0, 120000, 780000, 1590000, 1845000, 1245000, 435000, 60000]
lemma sur_1a_24_eq {y : ℝ} (hy : 2 ≤ y) :
    ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - ((6931 / 10000 : ℝ) +
      logLb2 (((y - 2) / 2))))) = evalPoly sur1a24N y / evalPoly sur1a24D y := by
  have s1_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s1 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s2_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s2 : yeSmall2Fn ((1 / y)) = evalPoly [2500, -5000, -4227, 10000] y / evalPoly [0, 0,
    10000] y := by
    refine (congrArg yeSmall2Fn s1).trans ?_
    exact rat_comp_eq (P := [10000, -4227, -5000, 2500]) (Q := [0, 10000]) (deg := 3) (G := [1])
      (hF := fun z hz => yeSmall2_rat_eq z hz) (hV := s1_d) (hD := s2_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s3_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s3 : (6931 / 10000 : ℝ) = evalPoly [6931] y / evalPoly [10000] y := by simp [evalPoly]
  have s4_d : evalPoly [2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s4 : ((y - 2) / 2) = evalPoly [-2, 1] y / evalPoly [2] y := by simp [evalPoly]; ring
  have s5_d : evalPoly [24, 36, 18, 3] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s5 : logLb2 (((y - 2) / 2)) = evalPoly [-64, 0, 0, 8] y / evalPoly [24, 36, 18, 3] y := by
    refine (congrArg logLb2 s4).trans ?_
    exact rat_comp_eq (P := [0, 24, 24, 8]) (Q := [24, 36, 18, 3]) (deg := 3) (G := [1])
      (hF := fun z hz => logLb2_rat_eq z hz) (hV := s4_d) (hD := s5_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [240000, 360000, 180000, 30000] y ≠ 0 := (evalPoly_pos_of_head
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2))) = evalPoly [-473656, 249516, 124758,
    100793] y / evalPoly [240000, 360000, 180000, 30000] y := by
    refine (congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) s3 s5).trans ?_
    exact rat_add_eq (G := [1]) (hD1 := s3_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s7_d : evalPoly [1, 5, 5, 4] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s7 : (4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) = evalPoly [0, 0, 0, 0,
    4] y / evalPoly [1, 5, 5, 4] y := by simp [evalPoly]; ring
  have s8_d : evalPoly [0, 0, 120000, 180000, 90000,
    15000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s8 : (yeSmall2Fn ((1 / y)) - ((6931 / 10000 : ℝ) + logLb2 (((y - 2) / 2)))) =
    evalPoly [30000, -15000, 118604, -122094, 72078, 33263, 15000] y / evalPoly [0, 0, 120000,
    180000, 90000, 15000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s6).trans ?_
    exact rat_sub_eq (G := [20000]) (hD1 := s2_d) (hD2 := s6_d) (hD := s8_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s9_d : evalPoly [0, 0, 120000, 780000, 1590000, 1845000, 1245000, 435000,
    60000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s9 : ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - ((6931 /
    10000 : ℝ) + logLb2 (((y - 2) / 2))))) = evalPoly [-30000, -135000, -193604, -515926, 5372,
    -257599, 426671, 190373, 151948] y / evalPoly [0, 0, 120000, 780000, 1590000, 1845000, 1245000,
    435000, 60000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s7 s8).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s7_d) (hD2 := s8_d) (hD := s9_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s9

/-- Auxiliary def `sur1a4ooN`. -/
def sur1a4ooN : List ℤ := [-2500, -7500, 30589, 95445, 60445, 22356]
/-- Auxiliary def `sur1a4ooD`. -/
def sur1a4ooD : List ℤ := [0, 0, 10000, 50000, 50000, 40000]
lemma sur_1a_4oo_eq {y : ℝ} (hy : 4 ≤ y) :
    ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - (13862 / 10000 : ℝ))) =
      evalPoly sur1a4ooN y / evalPoly sur1a4ooD y := by
  have s1_d : evalPoly [0, 1] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel)
    (by linarith)).ne'
  have s1 : (1 / y) = evalPoly [1] y / evalPoly [0, 1] y := by simp [evalPoly]
  have s2_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s2 : yeSmall2Fn ((1 / y)) = evalPoly [2500, -5000, -4227, 10000] y / evalPoly [0, 0,
    10000] y := by
    refine (congrArg yeSmall2Fn s1).trans ?_
    exact rat_comp_eq (P := [10000, -4227, -5000, 2500]) (Q := [0, 10000]) (deg := 3) (G := [1])
      (hF := fun z hz => yeSmall2_rat_eq z hz) (hV := s1_d) (hD := s2_d)
        (hG := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by linarith)).ne')
      (hPdeg := by decide +kernel) (hQdeg := by decide +kernel)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s3_d : evalPoly [1, 5, 5, 4] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s3 : (4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) = evalPoly [0, 0, 0, 0,
    4] y / evalPoly [1, 5, 5, 4] y := by simp [evalPoly]; ring
  have s4_d : evalPoly [10000] y ≠ 0 := by simp [evalPoly]
  have s4 : (13862 / 10000 : ℝ) = evalPoly [13862] y / evalPoly [10000] y := by simp [evalPoly]
  have s5_d : evalPoly [0, 0, 10000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s5 : (yeSmall2Fn ((1 / y)) - (13862 / 10000 : ℝ)) = evalPoly [2500, -5000, -18089,
    10000] y / evalPoly [0, 0, 10000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s2 s4).trans ?_
    exact rat_sub_eq (G := [10000]) (hD1 := s2_d) (hD2 := s4_d) (hD := s5_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s6_d : evalPoly [0, 0, 10000, 50000, 50000,
    40000] y ≠ 0 := (evalPoly_pos_of_any (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s6 : ((4 * y ^ 4 / ((y ^ 2 + y + 1) * (1 + 4 * y))) - (yeSmall2Fn ((1 / y)) - (13862 /
    10000 : ℝ))) = evalPoly [-2500, -7500, 30589, 95445, 60445, 22356] y / evalPoly [0, 0, 10000,
    50000, 50000, 40000] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s3 s5).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s3_d) (hD2 := s5_d) (hD := s6_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s6

/-- Auxiliary def `surLemY2N`. -/
def surLemY2N : List ℤ := [-1, -2, 0, 2]
/-- Auxiliary def `surLemY2D`. -/
def surLemY2D : List ℤ := [1, 2, 1]
lemma sur_lem_y2_eq {y : ℝ} (hy : 2 ≤ y) :
    (y ^ 2 - (1 + rOfY y ^ 2)) = evalPoly surLemY2N y / evalPoly surLemY2D y := by
  have s1_d : evalPoly [1, 2, 1] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s1 : (y ^ 2 - (1 + rOfY y ^ 2)) = evalPoly [-1, -2, 0, 2] y / evalPoly [1, 2, 1] y := by
    unfold rOfY; have h1 : (1 + y : ℝ) ≠ 0 := by linarith
    simp [evalPoly]; field_simp [h1]; ring
  exact s1

/-- Auxiliary def `sur1bLoN`. -/
def sur1bLoN : List ℤ := [0, 0, 0, 0, 225, 5450, 61290, 445281, 2338232, 8873988, 23451348,
  42292116, 53959176, 55706256, 50123520, 24360480, -16528320, -31812480, -15655680, -2073600]
/-- Auxiliary def `sur1bLoD`. -/
def sur1bLoD : List ℤ := [30, 840, 11010, 92610, 575640, 2848950, 11607000, 39177600, 108693240,
  244517400, 439366320, 621021600, 679138560, 562507200, 341193600, 142560000, 36288000, 4147200]
lemma sur_1b_lo_eq {y : ℝ} (hy : 0 < y) :
    ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 / y)))))) -
      ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) =
      evalPoly sur1bLoN y / evalPoly sur1bLoD y := by
  have s1_d : evalPoly [1] y ≠ 0 := by simp [evalPoly]
  have s1 : (4 : ℝ) = evalPoly [4] y / evalPoly [1] y := by simp [evalPoly]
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
  have s10 : ((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 /
    y)))))) = evalPoly [0, 0, 0, 4, 60, 408, 2016, 8064, 22320, 34560, 46080,
    31680] y / evalPoly [1, 16, 118, 621, 2622, 8820, 22716, 42300, 53280, 43200, 21600,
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
  have s17_d : evalPoly [2, 4, 2] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by linarith)).ne'
  have s17 : ((1 / 2 : ℝ) * (rOfY y ^ 2)) = evalPoly [0, 0, 0, 0, 1] y / evalPoly [2, 4, 2] y := by
    refine (congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) s15 s16).trans ?_
    exact rat_mul_eq (G := [1]) (hD1 := s15_d) (hD2 := s16_d) (hD := s17_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s18_d : evalPoly [15, 390, 4710, 36495, 210120, 967740, 3657900, 11305260, 28078200,
    54797040, 82010880, 91692000, 74174400, 41212800, 13996800,
    2073600] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s18 : (((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 /
    y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) = evalPoly [0, 0, 0, 0, 120, 2680,
    27520, 183168, 880320, 2977056, 6720192, 10381248, 13536000, 17798400, 16934400, 6359040,
    -829440] y / evalPoly [15, 390, 4710, 36495, 210120, 967740, 3657900, 11305260, 28078200,
    54797040, 82010880, 91692000, 74174400, 41212800, 13996800, 2073600] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s10 s14).trans ?_
    exact rat_sub_eq (G := [1, 1, 1]) (hD1 := s10_d) (hD2 := s14_d) (hD := s18_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  have s19_d : evalPoly [30, 840, 11010, 92610, 575640, 2848950, 11607000, 39177600, 108693240,
    244517400, 439366320, 621021600, 679138560, 562507200, 341193600, 142560000, 36288000,
    4147200] y ≠ 0 := (evalPoly_pos_of_head (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by linarith)).ne'
  have s19 : ((((4 : ℝ) * ((y ^ 3 / (y ^ 2 + y + 1)) - (expNegUb6Fn ((1 / y)) * (y - padeR3 ((1 /
    y)))))) - ((y ^ 2 / (y ^ 2 + y + 1)) * logUb2 ((4 * y)))) - ((1 / 2 : ℝ) * (rOfY y ^ 2))) =
    evalPoly [0, 0, 0, 0, 225, 5450, 61290, 445281, 2338232, 8873988, 23451348, 42292116, 53959176,
    55706256, 50123520, 24360480, -16528320, -31812480, -15655680, -2073600] y / evalPoly [30, 840,
    11010, 92610, 575640, 2848950, 11607000, 39177600, 108693240, 244517400, 439366320, 621021600,
    679138560, 562507200, 341193600, 142560000, 36288000, 4147200] y := by
    refine (congrArg₂ (HSub.hSub : ℝ → ℝ → ℝ) s18 s17).trans ?_
    exact rat_sub_eq (G := [1]) (hD1 := s18_d) (hD2 := s17_d) (hD := s19_d)
      (hN := by decide +kernel) (hDen := by decide +kernel)
  exact s19

/-- Auxiliary def `sur1bMidN`. -/
def sur1bMidN : List ℤ := [0, 0, 0, 0, 3600, 180800, 4169440, 60589136, 640980768, 5379150016,
  37687687456, 225032422400, 1139995163632, 4820881045856, 16771188876672, 47687508578608,
  111169939702064, 215144372834720, 352853189729680, 502198009092656, 630485545198237,
  698768971979948, 678063516390234, 577858695666201, 444576347060394, 317683166481924,
  207563547485720, 119485391642312, 62578075118352, 32239096198944, 14936361113280, 5256469555200,
  1846602362880, 841026977280, 143489525760, -36399283200, 22459852800, 3619123200, -7780147200,
  -464486400]
end ExtensionD

end

end Papers.marcus_ext_d_rank1
