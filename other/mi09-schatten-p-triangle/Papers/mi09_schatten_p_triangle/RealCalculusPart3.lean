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

public import Papers.mi09_schatten_p_triangle.RealCalculusPart2

/-!
# MI-09 Upper Bounds: Real Calculus and Rational Exponential/Power Bounds (Part 3)
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open Matrix BigOperators Complex Finset
open scoped ComplexOrder

namespace MI09.Upper


section RealCalculusHelpers

lemma rpow_B72 : (2129 / 6250 : ℝ) ^ (19259 / 12500 : ℝ) < (19028241 / 100000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (2129 / 6250 : ℝ)) (q := (19259 /
    12500 : ℝ)) (la := (1076929067 / 1000000000 : ℝ)) (xa := (207405769 /
    125000000 : ℝ)) (vhi := (19028241 / 100000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [inv_div] using log_Binv_lo) (by norm_num) (by
    have h0 : (32000173739 / 32000000000 : ℝ) ≤ Real.exp (173739 / 32000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (173739 / 32000000000 : ℝ)]
    have h1 : (100006646669 / 100000000000 : ℝ) ≤ Real.exp (132929 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100006646669 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (173739 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (132929 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (12513044639 / 12500000000 : ℝ) ≤ Real.exp (1043027 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv1024.1 (c := (12513044639 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (132929 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (1043027 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (25075016123 / 25000000000 : ℝ) ≤ Real.exp (374519 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (25075016123 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (1043027 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
        (374519 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (25870982577 / 25000000000 : ℝ) ≤ Real.exp (4280769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (25870982577 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (374519 / 125000000 : ℝ) + (1 / 32 : ℝ) =
        (4280769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (58631327767 / 50000000000 : ℝ) ≤ Real.exp (19905769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv8.1 (c := (58631327767 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (4280769 / 125000000 : ℝ) + (1 / 8 : ℝ) =
        (19905769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (4833335859 / 2500000000 : ℝ) ≤ Real.exp (82405769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (4833335859 /
        2500000000 : ℝ)) (by norm_num)
      rw [show (19905769 / 125000000 : ℝ) + (1 / 2 : ℝ) =
        (82405769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (525534761033 / 100000000000 : ℝ) ≤ Real.exp (207405769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (525534761033 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (82405769 / 125000000 : ℝ) + (1 / 1 : ℝ) =
        (207405769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h7)

lemma rpow_U72 : (36276821 / 50000000 : ℝ) < (4121 / 6250 : ℝ) ^ (19259 / 25000 : ℝ) := by
  exact rpow_gt_of_inv_log_lt (base := (4121 / 6250 : ℝ)) (q := (19259 /
    25000 : ℝ)) (lb := (208242811 / 500000000 : ℝ)) (xb := (40105483 /
    125000000 : ℝ)) (vlo := (36276821 / 50000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [inv_div] using log_Uinv_hi) (by norm_num) (by
    have h0 : Real.exp (172331 / 4000000000 : ℝ) ≤
      (20000861683 / 20000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (132841 / 250000000 : ℝ) ≤ (12506643821 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv2048.2 (d := (12506643821 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (172331 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
        (132841 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1042983 / 125000000 : ℝ) ≤ (20167575431 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv128.2 (d := (20167575431 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (132841 / 250000000 : ℝ) + (1 / 128 : ℝ) =
        (1042983 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (8855483 / 125000000 : ℝ) ≤ (26835340371 / 25000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv16.2 (d := (26835340371 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (1042983 / 125000000 : ℝ) + (1 / 16 : ℝ) =
        (8855483 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (40105483 / 125000000 : ℝ) ≤ (5513161457 / 4000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv4.2 (d := (5513161457 /
        4000000000 : ℝ)) (by norm_num)
      rw [show (8855483 / 125000000 : ℝ) + (1 / 4 : ℝ) =
        (40105483 / 125000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h4 (by norm_num))

lemma rpow_c2_76 : (21972941 / 3125000 : ℝ) < (2 : ℝ) ^ (14069 / 5000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (2 : ℝ)) (q := (14069 / 5000 : ℝ)) (la := (69314717 /
    100000000 : ℝ)) (xa := (975188753 / 500000000 : ℝ)) (vlo := (21972941 /
    3125000 : ℝ)) (by norm_num) (by norm_num) log_2_lo (by norm_num) (by
    have h0 : (16000961971 / 16000000000 : ℝ) ≤ Real.exp (961971 / 16000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (961971 / 16000000000 : ℝ)]
    have h1 : (100018220829 / 100000000000 : ℝ) ≤ Real.exp (364387 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv8192.1 (c := (100018220829 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (961971 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
        (364387 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (5005797129 / 5000000000 : ℝ) ≤ Real.exp (289689 / 250000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv1024.1 (c := (5005797129 /
        5000000000 : ℝ)) (by norm_num)
      rw [show (364387 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (289689 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100507785299 / 100000000000 : ℝ) ≤ Real.exp (2532503 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (100507785299 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (289689 / 250000000 : ℝ) + (1 / 256 : ℝ) =
        (2532503 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (25324019407 / 25000000000 : ℝ) ≤ Real.exp (6438753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv128.1 (c := (25324019407 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (2532503 / 500000000 : ℝ) + (1 / 128 : ℝ) =
        (6438753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (107829113339 / 100000000000 : ℝ) ≤ Real.exp (37688753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv16.1 (c := (107829113339 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (6438753 / 500000000 : ℝ) + (1 / 16 : ℝ) =
        (37688753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (122186392963 / 100000000000 : ℝ) ≤ Real.exp (100188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv8.1 (c := (122186392963 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (37688753 / 500000000 : ℝ) + (1 / 8 : ℝ) =
        (100188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (78445217053 / 50000000000 : ℝ) ≤ Real.exp (225188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv4.1 (c := (78445217053 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (100188753 / 500000000 : ℝ) + (1 / 4 : ℝ) =
        (225188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (4041696809 / 1562500000 : ℝ) ≤ Real.exp (475188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_inv2.1 (c := (4041696809 /
        1562500000 : ℝ)) (by norm_num)
      rw [show (225188753 / 500000000 : ℝ) + (1 / 2 : ℝ) =
        (475188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : (703134142927 / 100000000000 : ℝ) ≤ Real.exp (975188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h8 exp_inv1.1 (c := (703134142927 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (475188753 / 500000000 : ℝ) + (1 / 1 : ℝ) =
        (975188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h9)

lemma rpow_17_76 : (17 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (685451223 / 100000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (17 / 10 : ℝ)) (q := (9069 / 2500 : ℝ)) (lb := (265314131 /
    500000000 : ℝ)) (xb := (481226771 / 250000000 : ℝ)) (vhi := (685451223 /
    100000000 : ℝ)) (by norm_num) (by norm_num) log_17_10_hi (by norm_num) (by
    have h0 : Real.exp (1323563 / 32000000000 : ℝ) ≤
      (100004136263 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (204793 / 2000000000 : ℝ) ≤ (50005120109 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (50005120109 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (1323563 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (204793 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1078959 / 1000000000 : ℝ) ≤ (100107954173 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv1024.2 (d := (100107954173 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (204793 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (1078959 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (758021 / 250000000 : ℝ) ≤ (100303668587 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (100303668587 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1078959 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
        (758021 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (4664271 / 250000000 : ℝ) ≤ (101883221531 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv64.2 (d := (101883221531 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (758021 / 250000000 : ℝ) + (1 / 64 : ℝ) =
        (4664271 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (12476771 / 250000000 : ℝ) ≤ (13139667769 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv32.2 (d := (13139667769 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (4664271 / 250000000 : ℝ) + (1 / 32 : ℝ) =
        (12476771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (43726771 / 250000000 : ℝ) ≤ (59556776829 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv8.2 (d := (59556776829 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (12476771 / 250000000 : ℝ) + (1 / 8 : ℝ) =
        (43726771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (106226771 / 250000000 : ℝ) ≤ (152944830389 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv4.2 (d := (152944830389 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (43726771 / 250000000 : ℝ) + (1 / 4 : ℝ) =
        (106226771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (231226771 / 250000000 : ℝ) ≤ (252163395171 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv2.2 (d := (252163395171 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (106226771 / 250000000 : ℝ) + (1 / 2 : ℝ) =
        (231226771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (481226771 / 250000000 : ℝ) ≤ (685451175247 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv1.2 (d := (685451175247 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (231226771 / 250000000 : ℝ) + (1 / 1 : ℝ) =
        (481226771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h9 (by norm_num))

lemma rpow_03_76 : (3 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (1268251 / 100000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (3 / 10 : ℝ)) (q := (9069 / 2500 : ℝ)) (la := (601986397 /
    500000000 : ℝ)) (xa := (4367531707 / 1000000000 : ℝ)) (vhi := (1268251 /
    100000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using
    log_10_3_lo) (by norm_num) (by
    have h0 : (32001248999 / 32000000000 : ℝ) ≤ Real.exp (1248999 / 32000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (1248999 / 32000000000 : ℝ)]
    have h1 : (100010007061 / 100000000000 : ℝ) ≤ Real.exp (800531 / 8000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010007061 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1248999 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (800531 / 8000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (100034426547 / 100000000000 : ℝ) ≤ Real.exp (344207 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv4096.1 (c := (100034426547 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (800531 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
        (344207 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100819006277 / 100000000000 : ℝ) ≤ Real.exp (8156707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv128.1 (c := (100819006277 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (344207 / 1000000000 : ℝ) + (1 / 128 : ℝ) =
        (8156707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (51203337303 / 50000000000 : ℝ) ≤ Real.exp (23781707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv64.1 (c := (51203337303 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (8156707 / 1000000000 : ℝ) + (1 / 64 : ℝ) =
        (23781707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (52828705703 / 50000000000 : ℝ) ≤ Real.exp (55031707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv32.1 (c := (52828705703 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (23781707 / 1000000000 : ℝ) + (1 / 32 : ℝ) =
        (55031707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (112471728979 / 100000000000 : ℝ) ≤ Real.exp (117531707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv16.1 (c := (112471728979 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (55031707 / 1000000000 : ℝ) + (1 / 16 : ℝ) =
        (117531707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (72208279319 / 50000000000 : ℝ) ≤ Real.exp (367531707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv4.1 (c := (72208279319 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (117531707 / 1000000000 : ℝ) + (1 / 4 : ℝ) =
        (367531707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (1576975382103 / 20000000000 : ℝ) ≤ Real.exp (4367531707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_pow4.1 (c := (1576975382103 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (367531707 / 1000000000 : ℝ) + (4 / 1 : ℝ) =
        (4367531707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h8)

lemma rpow_m1_76 : (554627 / 25000000 : ℝ) < (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) ∧
  (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) < (221851 / 10000000 : ℝ) := by
  constructor
  · exact rpow_gt_of_inv_log_lt (base := (7 / 20 : ℝ)) (q := (9069 / 2500 : ℝ)) (lb := (209964427 /
    200000000 : ℝ)) (xb := (3808334777 / 1000000000 : ℝ)) (vlo := (554627 /
    25000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using
    log_20_7_hi) (by norm_num) (by
      have h0 : Real.exp (1478489 / 32000000000 : ℝ) ≤
        (100004620439 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
        (by norm_num [quadExpHi])
      have h1 : Real.exp (1715807 / 16000000000 : ℝ) ≤ (100010724423 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100010724423 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (1478489 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
          (1715807 / 16000000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : Real.exp (917233 / 4000000000 : ℝ) ≤ (100022933509 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (100022933509 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (1715807 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
          (917233 / 4000000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : Real.exp (1435179 / 2000000000 : ℝ) ≤ (50035892379 / 50000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h2 exp_inv2048.2 (d := (50035892379 /
          50000000000 : ℝ)) (by norm_num)
        rw [show (917233 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
          (1435179 / 2000000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : Real.exp (211769 / 125000000 : ℝ) ≤ (25042389711 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h3 exp_inv1024.2 (d := (25042389711 /
          25000000000 : ℝ)) (by norm_num)
        rw [show (1435179 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
          (211769 / 125000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : Real.exp (3647277 / 1000000000 : ℝ) ≤ (100365393697 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h4 exp_inv512.2 (d := (100365393697 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (211769 / 125000000 : ℝ) + (1 / 512 : ℝ) =
          (3647277 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h6 : Real.exp (11459777 / 1000000000 : ℝ) ≤ (101152569237 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h5 exp_inv128.2 (d := (101152569237 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (3647277 / 1000000000 : ℝ) + (1 / 128 : ℝ) =
          (11459777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : Real.exp (27084777 / 1000000000 : ℝ) ≤ (102745490421 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h6 exp_inv64.2 (d := (102745490421 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (11459777 / 1000000000 : ℝ) + (1 / 64 : ℝ) =
          (27084777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h8 : Real.exp (58334777 / 1000000000 : ℝ) ≤ (53003491197 / 50000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h7 exp_inv32.2 (d := (53003491197 /
          50000000000 : ℝ)) (by norm_num)
        rw [show (27084777 / 1000000000 : ℝ) + (1 / 32 : ℝ) =
          (58334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h9 : Real.exp (308334777 / 1000000000 : ℝ) ≤ (68057829879 / 50000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h8 exp_inv4.2 (d := (68057829879 /
          50000000000 : ℝ)) (by norm_num)
        rw [show (58334777 / 1000000000 : ℝ) + (1 / 4 : ℝ) =
          (308334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h10 : Real.exp (808334777 / 1000000000 : ℝ) ≤ (28052097947 / 12500000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h9 exp_inv2.2 (d := (28052097947 /
          12500000000 : ℝ)) (by norm_num)
        rw [show (308334777 / 1000000000 : ℝ) + (1 / 2 : ℝ) =
          (808334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h11 : Real.exp (1808334777 / 1000000000 : ℝ) ≤ (152507016277 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h10 exp_inv1.2 (d := (152507016277 /
          25000000000 : ℝ)) (by norm_num)
        rw [show (808334777 / 1000000000 : ℝ) + (1 / 1 : ℝ) =
          (1808334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h12 : Real.exp (3808334777 / 1000000000 : ℝ) ≤ (4507531599617 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h11 exp_pow2.2 (d := (4507531599617 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (1808334777 / 1000000000 : ℝ) + (2 : ℝ) =
          (3808334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_le_of_lt h12 (by norm_num))
  · exact rpow_lt_of_inv_log_gt (base := (7 / 20 : ℝ)) (q := (9069 / 2500 : ℝ)) (la := (524911057 /
    500000000 : ℝ)) (xa := (38083347 / 10000000 : ℝ)) (vhi := (221851 /
    10000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using
    log_20_7_lo) (by norm_num) (by
      have h0 : (1280059041 / 1280000000 : ℝ) ≤ Real.exp (59041 / 1280000000 : ℝ) := by
        linarith [Real.add_one_le_exp (59041 / 1280000000 : ℝ)]
      have h1 : (100010716561 / 100000000000 : ℝ) ≤ Real.exp (68583 / 640000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010716561 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (59041 / 1280000000 : ℝ) + (1 / 16384 : ℝ) =
          (68583 / 640000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : (20004585129 / 20000000000 : ℝ) ≤ Real.exp (36677 / 160000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h1 exp_inv8192.1 (c := (20004585129 /
          20000000000 : ℝ)) (by norm_num)
        rw [show (68583 / 640000000 : ℝ) + (1 / 8192 : ℝ) =
          (36677 / 160000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : (100071776889 / 100000000000 : ℝ) ≤ Real.exp (57401 / 80000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h2 exp_inv2048.1 (c := (100071776889 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (36677 / 160000000 : ℝ) + (1 / 2048 : ℝ) =
          (57401 / 80000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : (100169550967 / 100000000000 : ℝ) ≤ Real.exp (67763 / 40000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h3 exp_inv1024.1 (c := (100169550967 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (57401 / 80000000 : ℝ) + (1 / 1024 : ℝ) =
          (67763 / 40000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : (100365385803 / 100000000000 : ℝ) ≤ Real.exp (4559 / 1250000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h4 exp_inv512.1 (c := (100365385803 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (67763 / 40000000 : ℝ) + (1 / 512 : ℝ) =
          (4559 / 1250000 : ℝ) by norm_num] at hs; exact hs
      have h6 : (101152561279 / 100000000000 : ℝ) ≤ Real.exp (114597 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h5 exp_inv128.1 (c := (101152561279 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (4559 / 1250000 : ℝ) + (1 / 128 : ℝ) =
          (114597 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : (20549096467 / 20000000000 : ℝ) ≤ Real.exp (270847 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h6 exp_inv64.1 (c := (20549096467 /
          20000000000 : ℝ)) (by norm_num)
        rw [show (114597 / 10000000 : ℝ) + (1 / 64 : ℝ) =
          (270847 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h8 : (53003487023 / 50000000000 : ℝ) ≤ Real.exp (583347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h7 exp_inv32.1 (c := (53003487023 /
          50000000000 : ℝ)) (by norm_num)
        rw [show (270847 / 10000000 : ℝ) + (1 / 32 : ℝ) =
          (583347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h9 : (136115648993 / 100000000000 : ℝ) ≤ Real.exp (3083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h8 exp_inv4.1 (c := (136115648993 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (583347 / 10000000 : ℝ) + (1 / 4 : ℝ) =
          (3083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h10 : (224416765679 / 100000000000 : ℝ) ≤ Real.exp (8083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h9 exp_inv2.1 (c := (224416765679 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (3083347 / 10000000 : ℝ) + (1 / 2 : ℝ) =
          (8083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h11 : (610028015657 / 100000000000 : ℝ) ≤ Real.exp (18083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h10 exp_inv1.1 (c := (610028015657 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (8083347 / 10000000 : ℝ) + (1 / 1 : ℝ) =
          (18083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h12 : (901506244477 / 20000000000 : ℝ) ≤ Real.exp (38083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h11 exp_pow2.1 (c := (901506244477 /
          20000000000 : ℝ)) (by norm_num)
        rw [show (18083347 / 10000000 : ℝ) + (2 : ℝ) =
          (38083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_lt_of_le (by norm_num) h12)

lemma rpow_ue_76 : (2413253 / 12500000 : ℝ) < (397165041 / 625000000 : ℝ) ^ (9069 / 2500 : ℝ) := by
  exact rpow_gt_of_inv_log_lt (base := (397165041 / 625000000 : ℝ)) (q := (9069 /
    2500 : ℝ)) (lb := (226699873 / 500000000 : ℝ)) (xb := (1644752919 /
    1000000000 : ℝ)) (vlo := (2413253 / 12500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [inv_div] using log_ueinv_hi) (by norm_num) (by
    have h0 : Real.exp (1234033 / 32000000000 : ℝ) ≤
      (20000771293 / 20000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (1593579 / 16000000000 : ℝ) ≤ (100009960403 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100009960403 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1234033 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (1593579 / 16000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (221669 / 1000000000 : ℝ) ≤ (25005542349 / 25000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (25005542349 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (1593579 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
        (221669 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (4127919 / 1000000000 : ℝ) ≤ (100413645099 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv256.2 (d := (100413645099 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (221669 / 1000000000 : ℝ) + (1 / 256 : ℝ) =
        (4127919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (19752919 / 1000000000 : ℝ) ≤ (101994929921 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv64.2 (d := (101994929921 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (4127919 / 1000000000 : ℝ) + (1 / 64 : ℝ) =
        (19752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (144752919 / 1000000000 : ℝ) ≤ (115575397069 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv8.2 (d := (115575397069 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (19752919 / 1000000000 : ℝ) + (1 / 8 : ℝ) =
        (144752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (644752919 / 1000000000 : ℝ) ≤ (190551615567 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (190551615567 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (144752919 / 1000000000 : ℝ) + (1 / 2 : ℝ) =
        (644752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (1644752919 / 1000000000 : ℝ) ≤ (103594598849 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (103594598849 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (644752919 / 1000000000 : ℝ) + (1 / 1 : ℝ) =
        (1644752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h7 (by norm_num))

lemma rpow_1ps_76 : (44929 / 25000 : ℝ) ^ (9069 / 2500 : ℝ) < (209642301 / 25000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (44929 / 25000 : ℝ)) (q := (9069 / 2500 : ℝ)) (lb := (146551913 /
    250000000 : ℝ)) (xb := (2126526879 / 1000000000 : ℝ)) (vhi := (209642301 /
    25000000 : ℝ)) (by norm_num) (by norm_num) log_1ps76_hi (by norm_num) (by
    have h0 : Real.exp (32003 / 32000000000 : ℝ) ≤
      (10000010001 / 10000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (248141 / 4000000000 : ℝ) ≤ (100006203719 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100006203719 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (32003 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (248141 / 4000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1100633 / 2000000000 : ℝ) ≤ (100055046797 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (100055046797 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (248141 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
        (1100633 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (1526879 / 1000000000 : ℝ) ≤ (10015280453 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (10015280453 /
        10000000000 : ℝ)) (by norm_num)
      rw [show (1100633 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (1526879 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (126526879 / 1000000000 : ℝ) ≤ (113487995531 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv8.2 (d := (113487995531 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1526879 / 1000000000 : ℝ) + (1 / 8 : ℝ) =
        (126526879 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (2126526879 / 1000000000 : ℝ) ≤ (104821145799 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_pow2.2 (d := (104821145799 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (126526879 / 1000000000 : ℝ) + (2 : ℝ) =
        (2126526879 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h5 (by norm_num))

lemma rpow_1ms_76 : (5071 / 25000 : ℝ) ^ (9069 / 2500 : ℝ) < (153321 / 50000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (5071 / 25000 : ℝ)) (q := (9069 /
    2500 : ℝ)) (la := (797668889 / 500000000 : ℝ)) (xa := (5787247323 /
    1000000000 : ℝ)) (vhi := (153321 / 50000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [inv_div] using log_1ms76inv_lo) (by norm_num) (by
    have h0 : (16000254043 / 16000000000 : ℝ) ≤ Real.exp (254043 / 16000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (254043 / 16000000000 : ℝ)]
    have h1 : (50006897869 / 50000000000 : ℝ) ≤ Real.exp (34487 / 250000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv8192.1 (c := (50006897869 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (254043 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
        (34487 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (25052331517 / 25000000000 : ℝ) ≤ Real.exp (2091073 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv512.1 (c := (25052331517 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (34487 / 250000000 : ℝ) + (1 / 512 : ℝ) =
        (2091073 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (2515038357 / 2500000000 : ℝ) ≤ Real.exp (5997323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (2515038357 /
        2500000000 : ℝ)) (by norm_num)
      rw [show (2091073 / 1000000000 : ℝ) + (1 / 256 : ℝ) =
        (5997323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (4151798791 / 4000000000 : ℝ) ≤ Real.exp (37247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (4151798791 /
        4000000000 : ℝ)) (by norm_num)
      rw [show (5997323 / 1000000000 : ℝ) + (1 / 32 : ℝ) =
        (37247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (16659422411 / 12500000000 : ℝ) ≤ Real.exp (287247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv4.1 (c := (16659422411 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (37247323 / 1000000000 : ℝ) + (1 / 4 : ℝ) =
        (287247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (54933488151 / 25000000000 : ℝ) ≤ Real.exp (787247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (54933488151 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (287247323 / 1000000000 : ℝ) + (1 / 2 : ℝ) =
        (787247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (29864940499 / 5000000000 : ℝ) ≤ Real.exp (1787247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (29864940499 /
        5000000000 : ℝ)) (by norm_num)
      rw [show (787247323 / 1000000000 : ℝ) + (1 / 1 : ℝ) =
        (1787247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (1630570496869 / 5000000000 : ℝ) ≤ Real.exp (5787247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_pow4.1 (c := (1630570496869 /
        5000000000 : ℝ)) (by norm_num)
      rw [show (1787247323 / 1000000000 : ℝ) + (4 / 1 : ℝ) =
        (5787247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h8)

lemma rpow_c2_77 : (2 : ℝ) ^ (56277 / 20000 : ℝ) < (87894823 / 12500000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (2 : ℝ)) (q := (56277 / 20000 : ℝ)) (lb := (693147191 /
    1000000000 : ℝ)) (xb := (30475191 / 15625000 : ℝ)) (vhi := (87894823 /
    12500000 : ℝ)) (by norm_num) (by norm_num) log_2_hi (by norm_num) (by
    have h0 : Real.exp (1081793 / 32000000000 : ℝ) ≤
      (100003380689 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (1517459 / 16000000000 : ℝ) ≤ (50004742299 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (50004742299 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (1081793 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (1517459 / 16000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (433823 / 2000000000 : ℝ) ≤ (100021693533 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (100021693533 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1517459 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
        (433823 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (596737 / 500000000 : ℝ) ≤ (50059709339 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (50059709339 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (433823 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (596737 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (1274931 / 250000000 : ℝ) ≤ (25127818751 / 25000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (25127818751 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (596737 / 500000000 : ℝ) + (1 / 256 : ℝ) =
        (1274931 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (403507 / 31250000 : ℝ) ≤ (20259918941 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv128.2 (d := (20259918941 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (1274931 / 250000000 : ℝ) + (1 / 128 : ℝ) =
        (403507 / 31250000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (294579 / 3906250 : ℝ) ≤ (53916428629 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv16.2 (d := (53916428629 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (403507 / 31250000 : ℝ) + (1 / 16 : ℝ) =
        (294579 / 3906250 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (3131441 / 15625000 : ℝ) ≤ (610953177 / 500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv8.2 (d := (610953177 /
        500000000 : ℝ)) (by norm_num)
      rw [show (294579 / 3906250 : ℝ) + (1 / 8 : ℝ) =
        (3131441 / 15625000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (7037691 / 15625000 : ℝ) ≤ (31379176311 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv4.2 (d := (31379176311 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (3131441 / 15625000 : ℝ) + (1 / 4 : ℝ) =
        (7037691 / 15625000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (14850191 / 15625000 : ℝ) ≤ (32334697159 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv2.2 (d := (32334697159 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (7037691 / 15625000 : ℝ) + (1 / 2 : ℝ) =
        (14850191 / 15625000 : ℝ) by norm_num] at hs; exact hs
    have h10 : Real.exp (30475191 / 15625000 : ℝ) ≤ (87894819761 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h9 exp_inv1.2 (d := (87894819761 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (14850191 / 15625000 : ℝ) + (1 / 1 : ℝ) =
        (30475191 / 15625000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h10 (by norm_num))

lemma rpow_c3_77 : (2 : ℝ) ^ (108831 / 20000 : ℝ) < (543225081 / 12500000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (2 : ℝ)) (q := (108831 / 20000 : ℝ)) (lb := (693147191 /
    1000000000 : ℝ)) (xb := (1885897549 / 500000000 : ℝ)) (vhi := (543225081 /
    12500000 : ℝ)) (by norm_num) (by norm_num) log_2_hi (by norm_num) (by
    have h0 : Real.exp (177511 / 32000000000 : ℝ) ≤
      (4000022189 / 4000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (532659 / 8000000000 : ℝ) ≤ (100006658461 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100006658461 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (177511 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (532659 / 8000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (310723 / 1000000000 : ℝ) ≤ (10003107713 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv4096.2 (d := (10003107713 /
        10000000000 : ℝ)) (by norm_num)
      rw [show (532659 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
        (310723 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (282981 / 125000000 : ℝ) ≤ (100226641247 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (100226641247 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (310723 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
        (282981 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (3085049 / 500000000 : ℝ) ≤ (10061891723 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (10061891723 /
        10000000000 : ℝ)) (by norm_num)
      rw [show (282981 / 125000000 : ℝ) + (1 / 256 : ℝ) =
        (3085049 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (10897549 / 500000000 : ℝ) ≤ (51101717309 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv64.2 (d := (51101717309 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (3085049 / 500000000 : ℝ) + (1 / 64 : ℝ) =
        (10897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (135897549 / 500000000 : ℝ) ≤ (6561590387 / 5000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv4.2 (d := (6561590387 /
        5000000000 : ℝ)) (by norm_num)
      rw [show (10897549 / 500000000 : ℝ) + (1 / 4 : ℝ) =
        (135897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (385897549 / 500000000 : ℝ) ≤ (216364672869 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv2.2 (d := (216364672869 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (135897549 / 500000000 : ℝ) + (1 / 2 : ℝ) =
        (385897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (885897549 / 500000000 : ℝ) ≤ (294070079441 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv1.2 (d := (294070079441 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (385897549 / 500000000 : ℝ) + (1 / 1 : ℝ) =
        (885897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (1885897549 / 500000000 : ℝ) ≤ (217290031623 / 5000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_pow2.2 (d := (217290031623 /
        5000000000 : ℝ)) (by norm_num)
      rw [show (885897549 / 500000000 : ℝ) + (2 : ℝ) =
        (1885897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h9 (by norm_num))

lemma rpow_up_77 : (254179249 / 400000000 : ℝ) ^ (36277 / 10000 : ℝ) <
  (4825849 / 25000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (254179249 / 400000000 : ℝ)) (q := (36277 /
    10000 : ℝ)) (la := (226712407 / 500000000 : ℝ)) (xa := (1644889197 /
    1000000000 : ℝ)) (vhi := (4825849 / 25000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [inv_div] using log_up77inv_lo) (by norm_num) (by
    have h0 : (32001688679 / 32000000000 : ℝ) ≤ Real.exp (1688679 / 32000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (1688679 / 32000000000 : ℝ)]
    have h1 : (20002276229 / 20000000000 : ℝ) ≤ Real.exp (910451 / 8000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (20002276229 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (1688679 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (910451 / 8000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (50017900483 / 50000000000 : ℝ) ≤ Real.exp (357947 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv4096.1 (c := (50017900483 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (910451 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
        (357947 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (5021366501 / 5000000000 : ℝ) ≤ Real.exp (4264197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (5021366501 /
        5000000000 : ℝ)) (by norm_num)
      rw [show (357947 / 1000000000 : ℝ) + (1 / 256 : ℝ) =
        (4264197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (51004415173 / 50000000000 : ℝ) ≤ Real.exp (19889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv64.1 (c := (51004415173 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (4264197 / 1000000000 : ℝ) + (1 / 64 : ℝ) =
        (19889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (57795574147 / 50000000000 : ℝ) ≤ Real.exp (144889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv8.1 (c := (57795574147 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (19889197 / 1000000000 : ℝ) + (1 / 8 : ℝ) =
        (144889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (9528879241 / 5000000000 : ℝ) ≤ Real.exp (644889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (9528879241 /
        5000000000 : ℝ)) (by norm_num)
      rw [show (144889197 / 1000000000 : ℝ) + (1 / 2 : ℝ) =
        (644889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (16188862041 / 3125000000 : ℝ) ≤ Real.exp (1644889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (16188862041 /
        3125000000 : ℝ)) (by norm_num)
      rw [show (644889197 / 1000000000 : ℝ) + (1 / 1 : ℝ) =
        (1644889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h7)

lemma rpow_1ps_77 : (838601241 / 100000000 : ℝ) < (35943 / 20000 : ℝ) ^ (36277 / 10000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (35943 / 20000 : ℝ)) (q := (36277 /
    10000 : ℝ)) (la := (293101033 / 500000000 : ℝ)) (xa := (1063282617 /
    500000000 : ℝ)) (vlo := (838601241 / 100000000 : ℝ)) (by norm_num)
    (by norm_num) log_1ps77_lo (by norm_num) (by
    have h0 : (32001259363 / 32000000000 : ℝ) ≤ Real.exp (1259363 / 32000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (1259363 / 32000000000 : ℝ)]
    have h1 : (100010039451 / 100000000000 : ℝ) ≤ Real.exp (401561 / 4000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010039451 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1259363 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (401561 / 4000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (50029442201 / 50000000000 : ℝ) ≤ Real.exp (1177343 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (50029442201 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (401561 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
        (1177343 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100156645883 / 100000000000 : ℝ) ≤ Real.exp (782617 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100156645883 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1177343 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (782617 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (22698469667 / 20000000000 : ℝ) ≤ Real.exp (63282617 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv8.1 (c := (22698469667 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (782617 / 500000000 : ℝ) + (1 / 8 : ℝ) =
        (63282617 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (419300663651 / 50000000000 : ℝ) ≤ Real.exp (1063282617 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_pow2.1 (c := (419300663651 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (63282617 / 500000000 : ℝ) + (2 : ℝ) =
        (1063282617 / 500000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h5)

lemma rpow_1ms_77 : (306647 / 100000000 : ℝ) < (4057 / 20000 : ℝ) ^ (36277 / 10000 : ℝ) := by
  exact rpow_gt_of_inv_log_lt (base := (4057 / 20000 : ℝ)) (q := (36277 /
    10000 : ℝ)) (lb := (3190577 / 2000000 : ℝ)) (xb := (1446807023 /
    250000000 : ℝ)) (vlo := (306647 / 100000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [inv_div] using log_1ms77inv_hi) (by norm_num) (by
    have h0 : Real.exp (1845819 / 32000000000 : ℝ) ≤
      (50002884217 / 50000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (118717 / 1000000000 : ℝ) ≤ (12501484061 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (12501484061 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (1845819 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
        (118717 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1035921 / 500000000 : ℝ) ≤ (100207399059 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv512.2 (d := (100207399059 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (118717 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
        (1035921 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (1494523 / 250000000 : ℝ) ≤ (100599599731 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv256.2 (d := (100599599731 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1035921 / 500000000 : ℝ) + (1 / 256 : ℝ) =
        (1494523 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (9307023 / 250000000 : ℝ) ≤ (51896486911 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (51896486911 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (1494523 / 250000000 : ℝ) + (1 / 32 : ℝ) =
        (9307023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (71807023 / 250000000 : ℝ) ≤ (133272816479 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv4.2 (d := (133272816479 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (9307023 / 250000000 : ℝ) + (1 / 4 : ℝ) =
        (71807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (196807023 / 250000000 : ℝ) ≤ (6866553981 / 3125000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (6866553981 /
        3125000000 : ℝ)) (by norm_num)
      rw [show (71807023 / 250000000 : ℝ) + (1 / 2 : ℝ) =
        (196807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (446807023 / 250000000 : ℝ) ≤ (74660915681 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (74660915681 /
        12500000000 : ℝ)) (by norm_num)
      rw [show (196807023 / 250000000 : ℝ) + (1 / 1 : ℝ) =
        (446807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (1446807023 / 250000000 : ℝ) ≤ (16305391537217 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_pow4.2 (d := (16305391537217 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (446807023 / 250000000 : ℝ) + (4 / 1 : ℝ) =
        (1446807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h8 (by norm_num))

end RealCalculusHelpers

end MI09.Upper

end

end Papers.mi09_schatten_p_triangle
