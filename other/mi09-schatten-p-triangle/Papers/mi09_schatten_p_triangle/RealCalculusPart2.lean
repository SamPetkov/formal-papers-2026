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

public import Papers.mi09_schatten_p_triangle.RealCalculusPart1

/-!
# MI-09 Upper Bounds: Real Calculus and Rational Exponential/Power Bounds (Part 2)
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open Matrix BigOperators Complex Finset
open scoped ComplexOrder

namespace MI09.Upper


section RealCalculusHelpers

lemma log_Binv_lo : Real.exp (1076929067 / 1000000000 : ℝ) < (6250 / 2129 : ℝ) := by
  have h0 : Real.exp (198161 / 8000000000 : ℝ) ≤ (100002477059 /
    100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (1075643 / 4000000000 : ℝ) ≤ (100026894707 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (100026894707 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (198161 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (1075643 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (94649 / 125000000 : ℝ) ≤ (100075747891 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (100075747891 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1075643 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
      (94649 / 125000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (2710317 / 1000000000 : ℝ) ≤ (5013569967 / 5000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (5013569967 /
      5000000000 : ℝ)) (by norm_num)
    rw [show (94649 / 125000000 : ℝ) + (1 / 512 : ℝ) =
      (2710317 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (6616567 / 1000000000 : ℝ) ≤ (50331925251 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (50331925251 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (2710317 / 1000000000 : ℝ) + (1 / 256 : ℝ) =
      (6616567 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (14429067 / 1000000000 : ℝ) ≤ (25363341717 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv128.2 (d := (25363341717 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (6616567 / 1000000000 : ℝ) + (1 / 128 : ℝ) =
      (14429067 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (76929067 / 1000000000 : ℝ) ≤ (107996546873 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv16.2 (d := (107996546873 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (14429067 / 1000000000 : ℝ) + (1 / 16 : ℝ) =
      (76929067 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (1076929067 / 1000000000 : ℝ) ≤ (73391262763 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (73391262763 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (76929067 / 1000000000 : ℝ) + (1 / 1 : ℝ) =
      (1076929067 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

lemma log_Binv_hi : (6250 / 2129 : ℝ) < Real.exp (16827017 / 15625000 : ℝ) := by
  have h0 : (8000198329 / 8000000000 : ℝ) ≤ Real.exp (198329 / 8000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (198329 / 8000000000 : ℝ)]
  have h1 : (2500672419 / 2500000000 : ℝ) ≤ Real.exp (1075727 / 4000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (2500672419 /
      2500000000 : ℝ)) (by norm_num)
    rw [show (198329 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (1075727 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (12509468743 / 12500000000 : ℝ) ≤ Real.exp (757213 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (12509468743 /
      12500000000 : ℝ)) (by norm_num)
    rw [show (1075727 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
      (757213 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (25067850349 / 25000000000 : ℝ) ≤ Real.exp (1355169 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (25067850349 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (757213 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
      (1355169 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (25165963141 / 25000000000 : ℝ) ≤ Real.exp (1654147 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv256.1 (c := (25165963141 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (1355169 / 500000000 : ℝ) + (1 / 256 : ℝ) =
      (1654147 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (6340835559 / 6250000000 : ℝ) ≤ Real.exp (450909 / 31250000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv128.1 (c := (6340835559 /
      6250000000 : ℝ)) (by norm_num)
    rw [show (1654147 / 250000000 : ℝ) + (1 / 128 : ℝ) =
      (450909 / 31250000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (53998274537 / 50000000000 : ℝ) ≤ Real.exp (1202017 / 15625000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv16.1 (c := (53998274537 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (450909 / 31250000 : ℝ) + (1 / 16 : ℝ) =
      (1202017 / 15625000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (36695632081 / 12500000000 : ℝ) ≤ Real.exp (16827017 / 15625000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (36695632081 /
      12500000000 : ℝ)) (by norm_num)
    rw [show (1202017 / 15625000 : ℝ) + (1 / 1 : ℝ) =
      (16827017 / 15625000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h7

lemma log_Uinv_lo : Real.exp (416485601 / 1000000000 : ℝ) < (6250 / 4121 : ℝ) := by
  have h0 : Real.exp (1367357 / 32000000000 : ℝ) ≤
    (12500534141 / 12500000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (1660241 / 16000000000 : ℝ) ≤ (100010377091 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100010377091 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1367357 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
      (1660241 / 16000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1806683 / 8000000000 : ℝ) ≤ (20004517227 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (20004517227 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (1660241 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
      (1806683 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (58747 / 125000000 : ℝ) ≤ (100047008693 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv4096.2 (d := (100047008693 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1806683 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (58747 / 125000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (2423101 / 1000000000 : ℝ) ≤ (25060650989 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv512.2 (d := (25060650989 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (58747 / 125000000 : ℝ) + (1 / 512 : ℝ) =
      (2423101 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (10235601 / 1000000000 : ℝ) ≤ (25257204111 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv128.2 (d := (25257204111 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (2423101 / 1000000000 : ℝ) + (1 / 128 : ℝ) =
      (10235601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (41485601 / 1000000000 : ℝ) ≤ (13029476917 / 12500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv32.2 (d := (13029476917 /
      12500000000 : ℝ)) (by norm_num)
    rw [show (10235601 / 1000000000 : ℝ) + (1 / 32 : ℝ) =
      (41485601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (166485601 / 1000000000 : ℝ) ≤ (11811465291 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv8.2 (d := (11811465291 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (41485601 / 1000000000 : ℝ) + (1 / 8 : ℝ) =
      (166485601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h8 : Real.exp (416485601 / 1000000000 : ℝ) ≤ (3791555411 / 2500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h7 exp_inv4.2 (d := (3791555411 /
      2500000000 : ℝ)) (by norm_num)
    rw [show (166485601 / 1000000000 : ℝ) + (1 / 4 : ℝ) =
      (416485601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h8 (by norm_num)

lemma log_Uinv_hi : (6250 / 4121 : ℝ) < Real.exp (208242811 / 500000000 : ℝ) := by
  have h0 : (32001368029 / 32000000000 : ℝ) ≤ Real.exp (1368029 / 32000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (1368029 / 32000000000 : ℝ)]
  have h1 : (100010379053 / 100000000000 : ℝ) ≤ Real.exp (1660577 / 16000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010379053 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1368029 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
      (1660577 / 16000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (1562852939 / 1562500000 : ℝ) ≤ Real.exp (1806851 / 8000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv8192.1 (c := (1562852939 /
      1562500000 : ℝ)) (by norm_num)
    rw [show (1660577 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
      (1806851 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (50023505327 / 50000000000 : ℝ) ≤ Real.exp (469997 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv4096.1 (c := (50023505327 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (1806851 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (469997 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (626516287 / 625000000 : ℝ) ≤ Real.exp (1211561 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv512.1 (c := (626516287 /
      625000000 : ℝ)) (by norm_num)
    rw [show (469997 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
      (1211561 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (101028818421 / 100000000000 : ℝ) ≤ Real.exp (5117811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv128.1 (c := (101028818421 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1211561 / 500000000 : ℝ) + (1 / 128 : ℝ) =
      (5117811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (10423581737 / 10000000000 : ℝ) ≤ Real.exp (20742811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv32.1 (c := (10423581737 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (5117811 / 500000000 : ℝ) + (1 / 32 : ℝ) =
      (20742811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (23622931039 / 20000000000 : ℝ) ≤ Real.exp (83242811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv8.1 (c := (23622931039 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (20742811 / 500000000 : ℝ) + (1 / 8 : ℝ) =
      (83242811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h8 : (151662219323 / 100000000000 : ℝ) ≤ Real.exp (208242811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h7 exp_inv4.1 (c := (151662219323 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (83242811 / 500000000 : ℝ) + (1 / 4 : ℝ) =
      (208242811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h8

lemma log_17_10_hi : (17 / 10 : ℝ) < Real.exp (265314131 / 500000000 : ℝ) := by
  have h0 : (32001588759 / 32000000000 : ℝ) ≤ Real.exp (1588759 / 32000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (1588759 / 32000000000 : ℝ)]
  have h1 : (25002767219 / 25000000000 : ℝ) ≤ Real.exp (885471 / 8000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (25002767219 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (1588759 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
      (885471 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (100035488621 / 100000000000 : ℝ) ≤ Real.exp (709649 / 2000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv4096.1 (c := (100035488621 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (885471 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (709649 / 2000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (100133227243 / 100000000000 : ℝ) ≤ Real.exp (1331387 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100133227243 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (709649 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
      (1331387 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (20065798213 / 20000000000 : ℝ) ≤ Real.exp (102641 / 31250000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv512.1 (c := (20065798213 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (1331387 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
      (102641 / 31250000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (100721667633 / 100000000000 : ℝ) ≤ Real.exp (3595381 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv256.1 (c := (100721667633 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (102641 / 31250000 : ℝ) + (1 / 256 : ℝ) =
      (3595381 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (50755818731 / 50000000000 : ℝ) ≤ Real.exp (7501631 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv128.1 (c := (50755818731 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (3595381 / 500000000 : ℝ) + (1 / 128 : ℝ) =
      (7501631 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (20622042629 / 20000000000 : ℝ) ≤ Real.exp (15314131 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv64.1 (c := (20622042629 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (7501631 / 500000000 : ℝ) + (1 / 64 : ℝ) =
      (15314131 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h8 : (17000000157 / 10000000000 : ℝ) ≤ Real.exp (265314131 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h7 exp_inv2.1 (c := (17000000157 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (15314131 / 500000000 : ℝ) + (1 / 2 : ℝ) =
      (265314131 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h8

lemma log_10_3_lo : Real.exp (601986397 / 500000000 : ℝ) < (10 / 3 : ℝ) := by
  have h0 : Real.exp (1738783 / 32000000000 : ℝ) ≤
    (100005433919 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (922977 / 8000000000 : ℝ) ≤ (100011537953 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100011537953 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (1738783 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
      (922977 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1438051 / 4000000000 : ℝ) ≤ (50017978907 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv4096.2 (d := (50017978907 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (922977 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (1438051 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (423897 / 500000000 : ℝ) ≤ (1563825241 / 1562500000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv2048.2 (d := (1563825241 /
      1562500000 : ℝ)) (by norm_num)
    rw [show (1438051 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
      (423897 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (8236397 / 500000000 : ℝ) ≤ (101660921933 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv64.2 (d := (101660921933 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (423897 / 500000000 : ℝ) + (1 / 64 : ℝ) =
      (8236397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (39486397 / 500000000 : ℝ) ≤ (10821748809 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv16.2 (d := (10821748809 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (8236397 / 500000000 : ℝ) + (1 / 16 : ℝ) =
      (39486397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (101986397 / 500000000 : ℝ) ≤ (958019369 / 781250000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv8.2 (d := (958019369 /
      781250000 : ℝ)) (by norm_num)
    rw [show (39486397 / 500000000 : ℝ) + (1 / 8 : ℝ) =
      (101986397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (601986397 / 500000000 : ℝ) ≤ (66666666071 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (66666666071 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (101986397 / 500000000 : ℝ) + (1 / 1 : ℝ) =
      (601986397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

lemma log_20_7_lo : Real.exp (524911057 / 500000000 : ℝ) < (20 / 7 : ℝ) := by
  have h0 : Real.exp (34853 / 2000000000 : ℝ) ≤ (100001742673 /
    100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (993989 / 1000000000 : ℝ) ≤ (4003977933 / 4000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv1024.2 (d := (4003977933 /
      4000000000 : ℝ)) (by norm_num)
    rw [show (34853 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
      (993989 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1473557 / 500000000 : ℝ) ≤ (10029514611 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv512.2 (d := (10029514611 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (993989 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
      (1473557 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (9286057 / 500000000 : ℝ) ≤ (20374912969 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv64.2 (d := (20374912969 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (1473557 / 500000000 : ℝ) + (1 / 64 : ℝ) =
      (9286057 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (24911057 / 500000000 : ℝ) ≤ (105108410673 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (105108410673 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (9286057 / 500000000 : ℝ) + (1 / 32 : ℝ) =
      (24911057 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (524911057 / 500000000 : ℝ) ≤ (285714282897 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv1.2 (d := (285714282897 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (24911057 / 500000000 : ℝ) + (1 / 1 : ℝ) =
      (524911057 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

lemma log_20_7_hi : (20 / 7 : ℝ) < Real.exp (209964427 / 200000000 : ℝ) := by
  have h0 : (400006979 / 400000000 : ℝ) ≤ Real.exp (6979 / 400000000 : ℝ) := by
    linarith [Real.add_one_le_exp (6979 / 400000000 : ℝ)]
  have h1 : (100099450403 / 100000000000 : ℝ) ≤ Real.exp (99401 / 100000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv1024.1 (c := (100099450403 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (6979 / 400000000 : ℝ) + (1 / 1024 : ℝ) =
      (99401 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (10029514819 / 10000000000 : ℝ) ≤ Real.exp (589427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv512.1 (c := (10029514819 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (99401 / 100000000 : ℝ) + (1 / 512 : ℝ) =
      (589427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (20374913391 / 20000000000 : ℝ) ≤ Real.exp (3714427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv64.1 (c := (20374913391 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (589427 / 200000000 : ℝ) + (1 / 64 : ℝ) =
      (3714427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (21021682569 / 20000000000 : ℝ) ≤ Real.exp (9964427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (21021682569 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (3714427 / 200000000 : ℝ) + (1 / 32 : ℝ) =
      (9964427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (11428571537 / 4000000000 : ℝ) ≤ Real.exp (209964427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv1.1 (c := (11428571537 /
      4000000000 : ℝ)) (by norm_num)
    rw [show (9964427 / 200000000 : ℝ) + (1 / 1 : ℝ) =
      (209964427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

lemma log_ueinv_hi : (625000000 / 397165041 : ℝ) < Real.exp (226699873 / 500000000 : ℝ) := by
  have h0 : (8000244843 / 8000000000 : ℝ) ≤ Real.exp (244843 / 8000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (244843 / 8000000000 : ℝ)]
  have h1 : (100027478327 / 100000000000 : ℝ) ≤ Real.exp (137373 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (100027478327 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (244843 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (137373 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (20320536381 / 20000000000 : ℝ) ≤ Real.exp (7949873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv64.1 (c := (20320536381 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (137373 / 500000000 : ℝ) + (1 / 64 : ℝ) =
      (7949873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (108155491893 / 100000000000 : ℝ) ≤ Real.exp (39199873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv16.1 (c := (108155491893 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (7949873 / 500000000 : ℝ) + (1 / 16 : ℝ) =
      (39199873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (30639057079 / 25000000000 : ℝ) ≤ Real.exp (101699873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv8.1 (c := (30639057079 /
      25000000000 : ℝ)) (by norm_num)
    rw [show (39199873 / 500000000 : ℝ) + (1 / 8 : ℝ) =
      (101699873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (157365312099 / 100000000000 : ℝ) ≤ Real.exp (226699873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv4.1 (c := (157365312099 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (101699873 / 500000000 : ℝ) + (1 / 4 : ℝ) =
      (226699873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

lemma log_1ps76_hi : (44929 / 25000 : ℝ) < Real.exp (146551913 / 250000000 : ℝ) := by
  have h0 : (8000208091 / 8000000000 : ℝ) ≤ Real.exp (208091 / 8000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (208091 / 8000000000 : ℝ)]
  have h1 : (20005403763 / 20000000000 : ℝ) ≤ Real.exp (33769 / 125000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (20005403763 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (208091 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (33769 / 125000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (50405770223 / 50000000000 : ℝ) ≤ Real.exp (2020663 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv128.1 (c := (50405770223 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (33769 / 125000000 : ℝ) + (1 / 128 : ℝ) =
      (2020663 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (20479818241 / 20000000000 : ℝ) ≤ Real.exp (5926913 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv64.1 (c := (20479818241 /
      20000000000 : ℝ)) (by norm_num)
    rw [show (2020663 / 250000000 : ℝ) + (1 / 64 : ℝ) =
      (5926913 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (5450163259 / 5000000000 : ℝ) ≤ Real.exp (21551913 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv16.1 (c := (5450163259 /
      5000000000 : ℝ)) (by norm_num)
    rw [show (5926913 / 250000000 : ℝ) + (1 / 16 : ℝ) =
      (21551913 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (89858000903 / 50000000000 : ℝ) ≤ Real.exp (146551913 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv2.1 (c := (89858000903 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (21551913 / 250000000 : ℝ) + (1 / 2 : ℝ) =
      (146551913 / 250000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

lemma log_1ms76inv_lo : Real.exp (797668889 / 500000000 : ℝ) < (25000 / 5071 : ℝ) := by
  have h0 : Real.exp (13823 / 16000000000 : ℝ) ≤ (50000043197 /
    50000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (491737 / 4000000000 : ℝ) ≤ (100012294181 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv8192.2 (d := (100012294181 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (13823 / 16000000000 : ℝ) + (1 / 8192 : ℝ) =
      (491737 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1222431 / 2000000000 : ℝ) ≤ (50030570117 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (50030570117 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (491737 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
      (1222431 / 2000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (793889 / 500000000 : ℝ) ≤ (1251986299 / 1250000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (1251986299 /
      1250000000 : ℝ)) (by norm_num)
    rw [show (1222431 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
      (793889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (16418889 / 500000000 : ℝ) ≤ (12917286103 / 12500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (12917286103 /
      12500000000 : ℝ)) (by norm_num)
    rw [show (793889 / 500000000 : ℝ) + (1 / 32 : ℝ) =
      (16418889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (47668889 / 500000000 : ℝ) ≤ (110003035851 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv16.2 (d := (110003035851 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (16418889 / 500000000 : ℝ) + (1 / 16 : ℝ) =
      (47668889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (297668889 / 500000000 : ℝ) ≤ (22670543137 / 12500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (22670543137 /
      12500000000 : ℝ)) (by norm_num)
    rw [show (47668889 / 500000000 : ℝ) + (1 / 2 : ℝ) =
      (297668889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (797668889 / 500000000 : ℝ) ≤ (246499701929 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (246499701929 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (297668889 / 500000000 : ℝ) + (1 / 1 : ℝ) =
      (797668889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

lemma log_up77inv_lo : Real.exp (226712407 / 500000000 : ℝ) < (400000000 / 254179249 : ℝ) := by
  have h0 : Real.exp (445387 / 8000000000 : ℝ) ≤ (10000556757 /
    10000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (149907 / 500000000 : ℝ) ≤ (100029985973 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (100029985973 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (445387 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (149907 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (7962407 / 500000000 : ℝ) ≤ (101605229043 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv64.2 (d := (101605229043 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (149907 / 500000000 : ℝ) + (1 / 64 : ℝ) =
      (7962407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (39212407 / 500000000 : ℝ) ≤ (108158203317 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv16.2 (d := (108158203317 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (7962407 / 500000000 : ℝ) + (1 / 16 : ℝ) =
      (39212407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (101712407 / 500000000 : ℝ) ≤ (122559300783 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv8.2 (d := (122559300783 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (39212407 / 500000000 : ℝ) + (1 / 8 : ℝ) =
      (101712407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (226712407 / 500000000 : ℝ) ≤ (157369257277 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv4.2 (d := (157369257277 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (101712407 / 500000000 : ℝ) + (1 / 4 : ℝ) =
      (226712407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

lemma log_1ps77_lo : Real.exp (293101033 / 500000000 : ℝ) < (35943 / 20000 : ℝ) := by
  have h0 : Real.exp (163403 / 8000000000 : ℝ) ≤ (100002042569 /
    100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
    (by norm_num [quadExpHi])
  have h1 : Real.exp (132283 / 500000000 : ℝ) ≤ (100026460111 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (100026460111 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (163403 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
      (132283 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (4038533 / 500000000 : ℝ) ≤ (50405488681 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv128.2 (d := (50405488681 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (132283 / 500000000 : ℝ) + (1 / 128 : ℝ) =
      (4038533 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (11851033 / 500000000 : ℝ) ≤ (102398519257 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv64.2 (d := (102398519257 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (4038533 / 500000000 : ℝ) + (1 / 64 : ℝ) =
      (11851033 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (43101033 / 500000000 : ℝ) ≤ (54501328177 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv16.2 (d := (54501328177 /
      50000000000 : ℝ)) (by norm_num)
    rw [show (11851033 / 500000000 : ℝ) + (1 / 16 : ℝ) =
      (43101033 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (293101033 / 500000000 : ℝ) ≤ (8985749907 / 5000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv2.2 (d := (8985749907 /
      5000000000 : ℝ)) (by norm_num)
    rw [show (43101033 / 500000000 : ℝ) + (1 / 2 : ℝ) =
      (293101033 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

lemma log_1ms77inv_hi : (20000 / 4057 : ℝ) < Real.exp (3190577 / 2000000 : ℝ) := by
  have h0 : (256003231 / 256000000 : ℝ) ≤ Real.exp (3231 / 256000000 : ℝ) := by
    linarith [Real.add_one_le_exp (3231 / 256000000 : ℝ)]
  have h1 : (390653773 / 390625000 : ℝ) ≤ Real.exp (2357 / 32000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (390653773 /
      390625000 : ℝ)) (by norm_num)
    rw [show (3231 / 256000000 : ℝ) + (1 / 16384 : ℝ) =
      (2357 / 32000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (100056209533 / 100000000000 : ℝ) ≤ Real.exp (8991 / 16000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (100056209533 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (2357 / 32000000 : ℝ) + (1 / 2048 : ℝ) =
      (8991 / 16000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (100153968401 / 100000000000 : ℝ) ≤ Real.exp (3077 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100153968401 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (8991 / 16000000 : ℝ) + (1 / 1024 : ℝ) =
      (3077 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (10333319663 / 10000000000 : ℝ) ≤ Real.exp (65577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (10333319663 /
      10000000000 : ℝ)) (by norm_num)
    rw [show (3077 / 2000000 : ℝ) + (1 / 32 : ℝ) =
      (65577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (109997615229 / 100000000000 : ℝ) ≤ Real.exp (190577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv16.1 (c := (109997615229 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (65577 / 2000000 : ℝ) + (1 / 16 : ℝ) =
      (190577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (181355407881 / 100000000000 : ℝ) ≤ Real.exp (1190577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (181355407881 /
      100000000000 : ℝ)) (by norm_num)
    rw [show (190577 / 2000000 : ℝ) + (1 / 2 : ℝ) =
      (1190577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (24648755467 / 5000000000 : ℝ) ≤ Real.exp (3190577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (24648755467 /
      5000000000 : ℝ)) (by norm_num)
    rw [show (1190577 / 2000000 : ℝ) + (1 / 1 : ℝ) =
      (3190577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h7

lemma rpow_P73 : (145470829 / 100000000 : ℝ) < (2 : ℝ) ^ (54073 / 100000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (2 : ℝ)) (q := (54073 / 100000 : ℝ)) (la := (69314717 /
    100000000 : ℝ)) (xa := (374805469 / 1000000000 : ℝ)) (vlo := (145470829 /
    100000000 : ℝ)) (by norm_num) (by norm_num) log_2_lo (by norm_num) (by
    have h0 : (8000396877 / 8000000000 : ℝ) ≤ Real.exp (396877 / 8000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (396877 / 8000000000 : ℝ)]
    have h1 : (6251836201 / 6250000000 : ℝ) ≤ Real.exp (1175001 / 4000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (6251836201 /
        6250000000 : ℝ)) (by norm_num)
      rw [show (396877 / 8000000000 : ℝ) + (1 / 4096 : ℝ) =
        (1175001 / 4000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (25019558403 / 25000000000 : ℝ) ≤ Real.exp (1564063 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (25019558403 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (1175001 / 4000000000 : ℝ) + (1 / 2048 : ℝ) =
        (1564063 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (50088006999 / 50000000000 : ℝ) ≤ Real.exp (879297 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (50088006999 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (1564063 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (879297 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (10037186147 / 10000000000 : ℝ) ≤ Real.exp (3711719 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv512.1 (c := (10037186147 /
        10000000000 : ℝ)) (by norm_num)
      rw [show (879297 / 500000000 : ℝ) + (1 / 512 : ℝ) =
        (3711719 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (25191176457 / 25000000000 : ℝ) ≤ Real.exp (7617969 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv256.1 (c := (25191176457 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (3711719 / 1000000000 : ℝ) + (1 / 256 : ℝ) =
        (7617969 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (10155501321 / 10000000000 : ℝ) ≤ Real.exp (15430469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv128.1 (c := (10155501321 /
        10000000000 : ℝ)) (by norm_num)
      rw [show (7617969 / 1000000000 : ℝ) + (1 / 128 : ℝ) =
        (15430469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (51577135981 / 50000000000 : ℝ) ≤ Real.exp (31055469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv64.1 (c := (51577135981 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (15430469 / 1000000000 : ℝ) + (1 / 64 : ℝ) =
        (31055469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (106428740049 / 100000000000 : ℝ) ≤ Real.exp (62305469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_inv32.1 (c := (106428740049 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (31055469 / 1000000000 : ℝ) + (1 / 32 : ℝ) =
        (62305469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : (56646402023 / 50000000000 : ℝ) ≤ Real.exp (124805469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h8 exp_inv16.1 (c := (56646402023 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (62305469 / 1000000000 : ℝ) + (1 / 16 : ℝ) =
        (124805469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h10 : (145470839893 / 100000000000 : ℝ) ≤ Real.exp (374805469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h9 exp_inv4.1 (c := (145470839893 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (124805469 / 1000000000 : ℝ) + (1 / 4 : ℝ) =
        (374805469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h10)

lemma rpow_A73 : (10910359 / 5000000 : ℝ) < (10371 / 6250 : ℝ) ^ (154073 / 100000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (10371 / 6250 : ℝ)) (q := (154073 /
    100000 : ℝ)) (la := (20257279 / 40000000 : ℝ)) (xa := (97534367 /
    125000000 : ℝ)) (vlo := (10910359 / 5000000 : ℝ)) (by norm_num)
    (by norm_num) log_A_lo (by norm_num) (by
    have h0 : (2000002997 / 2000000000 : ℝ) ≤ Real.exp (2997 / 2000000000 : ℝ) := by
      linarith [Real.add_one_le_exp (2997 / 2000000000 : ℝ)]
    have h1 : (20019570789 / 20000000000 : ℝ) ≤ Real.exp (978061 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv1024.1 (c := (20019570789 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (2997 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
        (978061 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (100293548611 / 100000000000 : ℝ) ≤ Real.exp (1465593 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv512.1 (c := (100293548611 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (978061 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
        (1465593 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100686086461 / 100000000000 : ℝ) ≤ Real.exp (1709359 / 250000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (100686086461 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1465593 / 500000000 : ℝ) + (1 / 256 : ℝ) =
        (1709359 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (101475777223 / 100000000000 : ℝ) ≤ Real.exp (915621 / 62500000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv128.1 (c := (101475777223 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1709359 / 250000000 : ℝ) + (1 / 128 : ℝ) =
        (915621 / 62500000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (10307378819 / 10000000000 : ℝ) ≤ Real.exp (3784367 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv64.1 (c := (10307378819 /
        10000000000 : ℝ)) (by norm_num)
      rw [show (915621 / 62500000 : ℝ) + (1 / 64 : ℝ) =
        (3784367 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (132349363803 / 100000000000 : ℝ) ≤ Real.exp (35034367 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv4.1 (c := (132349363803 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (3784367 / 125000000 : ℝ) + (1 / 4 : ℝ) =
        (35034367 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (109103605589 / 50000000000 : ℝ) ≤ Real.exp (97534367 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv2.1 (c := (109103605589 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (35034367 / 125000000 : ℝ) + (1 / 2 : ℝ) =
        (97534367 / 125000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h7)

lemma rpow_B73 : (1902803 / 10000000 : ℝ) < (2129 / 6250 : ℝ) ^ (154073 / 100000 : ℝ) ∧
  (2129 / 6250 : ℝ) ^ (154073 / 100000 : ℝ) < (3805607 / 20000000 : ℝ) := by
  constructor
  · exact rpow_gt_of_inv_log_lt (base := (2129 / 6250 : ℝ)) (q := (154073 /
      100000 : ℝ)) (lb := (16827017 / 15625000 : ℝ)) (xb := (829628477 /
      500000000 : ℝ)) (vlo := (1902803 / 10000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [inv_div] using log_Binv_hi) (by norm_num) (by
      have h0 : Real.exp (519403 / 32000000000 : ℝ) ≤
        (20000324631 / 20000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
        (by norm_num [quadExpHi])
      have h1 : Real.exp (154533 / 2000000000 : ℝ) ≤ (25001931739 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (25001931739 /
          25000000000 : ℝ)) (by norm_num)
        rw [show (519403 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
          (154533 / 2000000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : Real.exp (1053829 / 1000000000 : ℝ) ≤ (20021087691 / 20000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h1 exp_inv1024.2 (d := (20021087691 /
          20000000000 : ℝ)) (by norm_num)
        rw [show (154533 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
          (1053829 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : Real.exp (1503477 / 500000000 : ℝ) ≤ (2006022959 / 2000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (2006022959 /
          2000000000 : ℝ)) (by norm_num)
        rw [show (1053829 / 1000000000 : ℝ) + (1 / 512 : ℝ) =
          (1503477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : Real.exp (17128477 / 500000000 : ℝ) ≤ (25871262041 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (25871262041 /
          25000000000 : ℝ)) (by norm_num)
        rw [show (1503477 / 500000000 : ℝ) + (1 / 32 : ℝ) =
          (17128477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : Real.exp (79628477 / 500000000 : ℝ) ≤ (117263922251 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h4 exp_inv8.2 (d := (117263922251 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (17128477 / 500000000 : ℝ) + (1 / 8 : ℝ) =
          (79628477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h6 : Real.exp (329628477 / 500000000 : ℝ) ≤ (193335522951 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (193335522951 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (79628477 / 500000000 : ℝ) + (1 / 2 : ℝ) =
          (329628477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : Real.exp (829628477 / 500000000 : ℝ) ≤ (525540439103 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (525540439103 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (329628477 / 500000000 : ℝ) + (1 / 1 : ℝ) =
          (829628477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_le_of_lt h7 (by norm_num))
  · exact rpow_lt_of_inv_log_gt (base := (2129 / 6250 : ℝ)) (q := (154073 /
      100000 : ℝ)) (la := (1076929067 / 1000000000 : ℝ)) (xa := (1659256921 /
      1000000000 : ℝ)) (vhi := (3805607 / 20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [inv_div] using log_Binv_lo) (by norm_num) (by
      have h0 : (32000518347 / 32000000000 : ℝ) ≤ Real.exp (518347 / 32000000000 : ℝ) := by
        linarith [Real.add_one_le_exp (518347 / 32000000000 : ℝ)]
      have h1 : (20001544727 / 20000000000 : ℝ) ≤ Real.exp (154467 / 2000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (20001544727 /
          20000000000 : ℝ)) (by norm_num)
        rw [show (518347 / 32000000000 : ℝ) + (1 / 16384 : ℝ) =
          (154467 / 2000000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : (10010543513 / 10000000000 : ℝ) ≤ Real.exp (263449 / 250000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h1 exp_inv1024.1 (c := (10010543513 /
          10000000000 : ℝ)) (by norm_num)
        rw [show (154467 / 2000000000 : ℝ) + (1 / 1024 : ℝ) =
          (263449 / 250000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : (50150572309 / 50000000000 : ℝ) ≤ Real.exp (3006921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (50150572309 /
          50000000000 : ℝ)) (by norm_num)
        rw [show (263449 / 250000000 : ℝ) + (1 / 512 : ℝ) =
          (3006921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : (103485044721 / 100000000000 : ℝ) ≤ Real.exp (34256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (103485044721 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (3006921 / 1000000000 : ℝ) + (1 / 32 : ℝ) =
          (34256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : (117263918329 / 100000000000 : ℝ) ≤ Real.exp (159256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h4 exp_inv8.1 (c := (117263918329 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (34256921 / 1000000000 : ℝ) + (1 / 8 : ℝ) =
          (159256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h6 : (193335516357 / 100000000000 : ℝ) ≤ Real.exp (659256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (193335516357 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (159256921 / 1000000000 : ℝ) + (1 / 2 : ℝ) =
          (659256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : (525540420487 / 100000000000 : ℝ) ≤ Real.exp (1659256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (525540420487 /
          100000000000 : ℝ)) (by norm_num)
        rw [show (659256921 / 1000000000 : ℝ) + (1 / 1 : ℝ) =
          (1659256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_lt_of_le (by norm_num) h7)

lemma rpow_U73 : (4121 / 6250 : ℝ) ^ (154073 / 200000 : ℝ) < (14510701 / 20000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (4121 / 6250 : ℝ)) (q := (154073 /
    200000 : ℝ)) (la := (416485601 / 1000000000 : ℝ)) (xa := (32084593 /
    100000000 : ℝ)) (vhi := (14510701 / 20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [inv_div] using log_Uinv_lo) (by norm_num) (by
    have h0 : (800036119 / 800000000 : ℝ) ≤ Real.exp (36119 / 800000000 : ℝ) := by
      linarith [Real.add_one_le_exp (36119 / 800000000 : ℝ)]
    have h1 : (100053357127 / 100000000000 : ℝ) ≤ Real.exp (53343 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv2048.1 (c := (100053357127 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (36119 / 800000000 : ℝ) + (1 / 2048 : ℝ) =
        (53343 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (25209521333 / 25000000000 : ℝ) ≤ Real.exp (834593 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv128.1 (c := (25209521333 /
        25000000000 : ℝ)) (by norm_num)
      rw [show (53343 / 100000000 : ℝ) + (1 / 128 : ℝ) =
        (834593 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (53670791539 / 50000000000 : ℝ) ≤ Real.exp (7084593 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv16.1 (c := (53670791539 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (834593 / 100000000 : ℝ) + (1 / 16 : ℝ) =
        (7084593 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (8614332557 / 6250000000 : ℝ) ≤ Real.exp (32084593 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv4.1 (c := (8614332557 /
        6250000000 : ℝ)) (by norm_num)
      rw [show (7084593 / 100000000 : ℝ) + (1 / 4 : ℝ) =
        (32084593 / 100000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h4)

lemma rpow_P72 : (2 : ℝ) ^ (6759 / 12500 : ℝ) < (72734921 / 50000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (2 : ℝ)) (q := (6759 / 12500 : ℝ)) (lb := (693147191 /
    1000000000 : ℝ)) (xb := (7495971 / 20000000 : ℝ)) (vhi := (72734921 /
    50000000 : ℝ)) (by norm_num) (by norm_num) log_2_hi (by norm_num) (by
    have h0 : Real.exp (13661 / 320000000 : ℝ) ≤ (250010673 /
      250000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (45893 / 160000000 : ℝ) ≤ (50014343643 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (50014343643 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (13661 / 320000000 : ℝ) + (1 / 4096 : ℝ) =
        (45893 / 160000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (62009 / 80000000 : ℝ) ≤ (20015508269 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (20015508269 /
        20000000000 : ℝ)) (by norm_num)
      rw [show (45893 / 160000000 : ℝ) + (1 / 2048 : ℝ) =
        (62009 / 80000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (70067 / 40000000 : ℝ) ≤ (3130478783 / 3125000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (3130478783 /
        3125000000 : ℝ)) (by norm_num)
      rw [show (62009 / 80000000 : ℝ) + (1 / 1024 : ℝ) =
        (70067 / 40000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (4631 / 1250000 : ℝ) ≤ (50185583587 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv512.2 (d := (50185583587 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (70067 / 40000000 : ℝ) + (1 / 512 : ℝ) =
        (4631 / 1250000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (152221 / 20000000 : ℝ) ≤ (6297750551 / 6250000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv256.2 (d := (6297750551 /
        6250000000 : ℝ)) (by norm_num)
      rw [show (4631 / 1250000 : ℝ) + (1 / 256 : ℝ) =
        (152221 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (308471 / 20000000 : ℝ) ≤ (101554310733 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv128.2 (d := (101554310733 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (152221 / 20000000 : ℝ) + (1 / 128 : ℝ) =
        (308471 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (620971 / 20000000 : ℝ) ≤ (4126142337 / 4000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv64.2 (d := (4126142337 /
        4000000000 : ℝ)) (by norm_num)
      rw [show (308471 / 20000000 : ℝ) + (1 / 64 : ℝ) =
        (620971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (1245971 / 20000000 : ℝ) ≤ (106428003867 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv32.2 (d := (106428003867 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (620971 / 20000000 : ℝ) + (1 / 32 : ℝ) =
        (1245971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (2495971 / 20000000 : ℝ) ≤ (56646010197 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv16.2 (d := (56646010197 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (1245971 / 20000000 : ℝ) + (1 / 16 : ℝ) =
        (2495971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h10 : Real.exp (7495971 / 20000000 : ℝ) ≤ (145469833713 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h9 exp_inv4.2 (d := (145469833713 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (2495971 / 20000000 : ℝ) + (1 / 4 : ℝ) =
        (7495971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h10 (by norm_num))

lemma rpow_A72 : (10371 / 6250 : ℝ) ^ (19259 / 12500 : ℝ) < (43641227 / 20000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (10371 / 6250 : ℝ)) (q := (19259 /
    12500 : ℝ)) (lb := (126607999 / 250000000 : ℝ)) (xb := (156053981 /
    200000000 : ℝ)) (vhi := (43641227 / 20000000 : ℝ)) (by norm_num)
    (by norm_num) log_A_hi (by norm_num) (by
    have h0 : Real.exp (368017 / 6400000000 : ℝ) ≤
      (50002875257 / 50000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num))
      (by norm_num [quadExpHi])
    have h1 : Real.exp (379321 / 3200000000 : ℝ) ≤ (100011854567 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100011854567 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (368017 / 6400000000 : ℝ) + (1 / 16384 : ℝ) =
        (379321 / 3200000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (384973 / 1600000000 : ℝ) ≤ (100024063791 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (100024063791 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (379321 / 3200000000 : ℝ) + (1 / 8192 : ℝ) =
        (384973 / 1600000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (387799 / 800000000 : ℝ) ≤ (10004848671 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv4096.2 (d := (10004848671 /
        10000000000 : ℝ)) (by norm_num)
      rw [show (384973 / 1600000000 : ℝ) + (1 / 4096 : ℝ) =
        (387799 / 800000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (97303 / 100000000 : ℝ) ≤ (100097350439 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv2048.2 (d := (100097350439 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (387799 / 800000000 : ℝ) + (1 / 2048 : ℝ) =
        (97303 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (585231 / 200000000 : ℝ) ≤ (50146522061 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv512.2 (d := (50146522061 /
        50000000000 : ℝ)) (by norm_num)
      rw [show (97303 / 100000000 : ℝ) + (1 / 512 : ℝ) =
        (585231 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (1366481 / 200000000 : ℝ) ≤ (100685579999 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv256.2 (d := (100685579999 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (585231 / 200000000 : ℝ) + (1 / 256 : ℝ) =
        (1366481 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (2928981 / 200000000 : ℝ) ≤ (101475266791 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv128.2 (d := (101475266791 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (1366481 / 200000000 : ℝ) + (1 / 128 : ℝ) =
        (2928981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (6053981 / 200000000 : ℝ) ≤ (103073269723 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv64.2 (d := (103073269723 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (2928981 / 200000000 : ℝ) + (1 / 64 : ℝ) =
        (6053981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (56053981 / 200000000 : ℝ) ≤ (132348698123 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv4.2 (d := (132348698123 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (6053981 / 200000000 : ℝ) + (1 / 4 : ℝ) =
        (56053981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h10 : Real.exp (156053981 / 200000000 : ℝ) ≤ (218206113801 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h9 exp_inv2.2 (d := (218206113801 /
        100000000000 : ℝ)) (by norm_num)
      rw [show (56053981 / 200000000 : ℝ) + (1 / 2 : ℝ) =
        (156053981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h10 (by norm_num))

end RealCalculusHelpers

end MI09.Upper

end

end Papers.mi09_schatten_p_triangle
