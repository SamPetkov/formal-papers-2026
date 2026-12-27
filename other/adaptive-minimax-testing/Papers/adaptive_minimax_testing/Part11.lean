module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Papers.adaptive_minimax_testing.Part10

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 11)

Part 11 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section IsotropicNoncompact

/-- **Lemma L7.2 (3) — Exact `q = 1` Lattice Doubling:**
For all `d ≥ 1` and `m ≥ mMinIso d`, `isoSeq (2^(m+1) - 1) > (1 + rlog 2 / (2 d)) * isoSeq (2^m -
1)`. -/
lemma isoSeq_doubling {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : mMinIso d ≤ m) :
    (1 + rlog 2 / (2 * (d : ℝ))) * isoSeq d hd (2 ^ m - 1) < isoSeq d hd (2 ^ (m + 1) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let R0 : ℝ := 4 * (d : ℝ) * Real.sqrt (d : ℝ) / rlog 2
  have hR0_pos : 0 < R0 := div_pos (by positivity) rlog_two_pos
  have hR0_gt1 : 1 < R0 := by
    dsimp only [R0]; rw [one_lt_div rlog_two_pos]
    have hsd : 1 ≤ Real.sqrt (d : ℝ) := by rw [Real.one_le_sqrt]; exact hd1
    nlinarith [rlog_two_lt_one]
  let R1 : ℝ := Real.sqrt (isoSeq d hd (2 ^ m - 1) - 1)
  let R2 : ℝ := Real.sqrt (isoSeq d hd (2 ^ (m + 1) - 1) - 1)
  have h1m : 1 ≤ isoSeq d hd (2 ^ m - 1) := by
    rw [← isoSeq_zero d hd]; exact isoSeq_mono d hd (Nat.zero_le _)
  have h2m1 : 1 ≤ isoSeq d hd (2 ^ (m + 1) - 1) := by
    rw [← isoSeq_zero d hd]; exact isoSeq_mono d hd (Nat.zero_le _)
  have hR1_sq : R1 ^ 2 = isoSeq d hd (2 ^ m - 1) - 1 := Real.sq_sqrt (by linarith)
  have hR2_sq : R2 ^ 2 = isoSeq d hd (2 ^ (m + 1) - 1) - 1 := Real.sq_sqrt (by linarith)
  -- Show `R0 < R1` using `2^m > (2 R0 + 1)^d ≥ N(R0)`
  have h2m_gt : (2 * R0 + 1) ^ d < (2 : ℝ) ^ m := by
    have hbase : 0 < 2 * R0 + 1 := by linarith
    have hm_gt : (d : ℝ) * rlog2 (2 * R0 + 1) < (m : ℝ) := by
      have hceil := Nat.le_ceil ((d : ℝ) * rlog2 (2 * R0 + 1))
      have hm' : ((Nat.ceil ((d : ℝ) * rlog2 (2 * R0 + 1)) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hm
      push_cast at hm'; linarith
    calc (2 * R0 + 1) ^ d
        = rpow (2 * R0 + 1) (d : ℝ) := (rpow_natCast hbase d).symm
      _ = rpow 2 ((d : ℝ) * rlog2 (2 * R0 + 1)) := by
          rw [rpow_of_pos hbase, rpow_of_pos (by norm_num), rlog2]
          congr 1; field_simp [rlog_two_pos.ne']
      _ < rpow 2 (m : ℝ) := by
          rw [rpow_of_pos (by norm_num), rpow_of_pos (by norm_num), rexp_lt_rexp]
          exact mul_lt_mul_of_pos_right hm_gt rlog_two_pos
      _ = (2 : ℝ) ^ m := rpow_natCast (by norm_num) m
  have hR0_lt_R1 : R0 < R1 := by
    by_contra hle; push Not at hle
    have hsub :
      latBall d R1 ⊆ Fintype.piFinset (fun _ : Fin d =>
      Finset.Icc (-(Nat.floor R0 : ℤ)) (Nat.floor R0 : ℤ)) := by
      intro k hk
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hsq := (mem_latBall_iff (Real.sqrt_nonneg _)).mp hk
      have hnat : (k i).natAbs ^ 2 ≤ latNormSq k := Finset.single_le_sum
        (f := fun j : Fin d => (k j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h1 : ((k i).natAbs : ℝ) ≤ R0 := by
        have : ((k i).natAbs : ℝ) ^ 2 ≤ R1 ^ 2 := (by
          exact_mod_cast hnat : ((k i).natAbs : ℝ) ^ 2 ≤ _).trans hsq
        nlinarith [Nat.cast_nonneg (α := ℝ) (k i).natAbs,
          Real.sqrt_nonneg (isoSeq d hd (2 ^ m - 1) - 1)]
      exact int_Icc_of_natAbs_le (Nat.le_floor h1)
    have hcard : ((latBall d R1).card : ℝ) ≤ (2 * R0 + 1) ^ d := by
      have hc1 : (latBall d R1).card ≤ (2 * Nat.floor R0 + 1) ^ d := by
        calc (latBall d R1).card
            ≤ (Fintype.piFinset (fun _ : Fin d =>
              Finset.Icc (-(Nat.floor R0 : ℤ)) (Nat.floor R0 : ℤ))).card :=
              Finset.card_le_card hsub
          _ = (2 * Nat.floor R0 + 1) ^ d := by
              rw [Fintype.card_piFinset]
              have h1 : (Finset.Icc (-(Nat.floor R0 : ℤ)) (Nat.floor R0 : ℤ)).card =
                2 * Nat.floor R0 + 1 := by
                rw [Int.card_Icc]; omega
              simp [h1]
      calc ((latBall d R1).card : ℝ)
          ≤ ((2 * Nat.floor R0 + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc1
        _ ≤ (2 * R0 + 1) ^ d := by
            apply pow_le_pow_left₀ (by positivity)
            push_cast; linarith [Nat.floor_le hR0_pos.le]
    have hidx : (2 : ℝ) ^ m ≤ ((latBall d R1).card : ℝ) := by
      have h1 := index_succ_le_latBall_card hd (2 ^ m - 1)
      have h2 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
      rw [h2] at h1; exact_mod_cast h1
    linarith
  have hsd_lt : Real.sqrt (d : ℝ) / 2 < rlog 2 / (8 * (d : ℝ)) * R1 := by
    have heq : Real.sqrt (d : ℝ) / 2 = rlog 2 / (8 * (d : ℝ)) * R0 := by
      dsimp only [R0]; field_simp [rlog_two_pos.ne', hd_pos.ne']; ring
    rw [heq]
    exact mul_lt_mul_of_pos_left hR0_lt_R1 (div_pos rlog_two_pos (by positivity))
  have hR1_gt_sd : Real.sqrt (d : ℝ) / 2 < R1 := by
    have : rlog 2 / (8 * (d : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [rlog_two_lt_one]
    nlinarith [hR0_pos]
  -- Apply elementary discrete-cube ratio `latBall_ratio_le`
  have hratio :=
    latBall_ratio_le hd hR1_gt_sd (Real.sqrt_nonneg (isoSeq d hd (2 ^ (m + 1) - 1) - 1))
  have hNopen : ((latBallOpen d R1).card : ℝ) < (2 : ℝ) ^ m := by
    have h1 := latBallOpen_card_le_index hd (2 ^ m - 1) (lt_trans hR0_pos hR0_lt_R1)
    have h2 : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.one_le_pow _ _ (by norm_num)) zero_lt_one
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hNclosed : 2 * (2 : ℝ) ^ m ≤ ((latBall d R2).card : ℝ) := by
    have h1 := index_succ_le_latBall_card hd (2 ^ (m + 1) - 1)
    have h2 : 2 ^ (m + 1) - 1 + 1 = 2 * 2 ^ m := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), pow_succ, mul_comm]
    rw [h2] at h1; exact_mod_cast h1
  have hR2sd_pos : 0 < R2 + Real.sqrt (d : ℝ) / 2 :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  have hpow_lt : 2 * (R1 - Real.sqrt (d : ℝ) / 2) ^ d < (R2 + Real.sqrt (d : ℝ) / 2) ^ d := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1 : (2 : ℝ) ^ m * (2 * (R1 - Real.sqrt (d : ℝ) / 2) ^ d) ≤
        ((latBall d R2).card : ℝ) * (R1 - Real.sqrt (d : ℝ) / 2) ^ d := by
      have := mul_le_mul_of_nonneg_right hNclosed (pow_nonneg (sub_nonneg.mpr hR1_gt_sd.le) d)
      linarith
    have h2 : ((latBallOpen d R1).card : ℝ) * (R2 + Real.sqrt (d : ℝ) / 2) ^ d <
        (2 : ℝ) ^ m * (R2 + Real.sqrt (d : ℝ) / 2) ^ d :=
      mul_lt_mul_of_pos_right hNopen (pow_pos hR2sd_pos d)
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (h1.trans hratio) h2) h2m_pos.le
  -- Take `d`-th root: `2^{1/d} (R1 - √d/2) < R2 + √d/2`
  have hroot : rpow 2 (1 / (d : ℝ)) * (R1 - Real.sqrt (d : ℝ) / 2) < R2 + Real.sqrt (d : ℝ) / 2 :=
    by
    have hLHS_pos : 0 < 2 * (R1 - Real.sqrt (d : ℝ) / 2) ^ d :=
      mul_pos (by norm_num) (pow_pos (sub_pos.mpr hR1_gt_sd) d)
    have hlt := rpow_lt_rpow hLHS_pos hpow_lt (by positivity : 0 < 1 / (d : ℝ))
    rw [mul_rpow (by norm_num) (pow_pos (sub_pos.mpr hR1_gt_sd) d),
      ← rpow_natCast (sub_pos.mpr hR1_gt_sd) d, ← rpow_natCast hR2sd_pos d,
      rpow_mul (sub_pos.mpr hR1_gt_sd), rpow_mul hR2sd_pos,
      mul_one_div_cancel hd_pos.ne', rpow_one (sub_pos.mpr hR1_gt_sd),
      rpow_one hR2sd_pos] at hlt
    exact hlt
  have h2d_ge : 1 + rlog 2 / (d : ℝ) ≤ rpow 2 (1 / (d : ℝ)) := by
    rw [rpow_of_pos (by norm_num), one_div_mul_eq_div]
    have := add_one_le_rexp (rlog 2 / (d : ℝ)); linarith
  have hR2_gt : (1 + rlog 2 / (2 * (d : ℝ))) * R1 < R2 := by
    have hR1_pos : 0 < R1 := lt_trans hR0_pos hR0_lt_R1
    have h1 : (1 + rlog 2 / (d : ℝ)) * (R1 - rlog 2 / (8 * (d : ℝ)) * R1) -
      rlog 2 / (8 * (d : ℝ)) * R1 < R2 := by
      have ha : (1 + rlog 2 / (d : ℝ)) * (R1 - rlog 2 / (8 * (d : ℝ)) * R1) <
          rpow 2 (1 / (d : ℝ)) * (R1 - Real.sqrt (d : ℝ) / 2) := by
        have hsub_lt : R1 - rlog 2 / (8 * (d : ℝ)) * R1 < R1 - Real.sqrt (d : ℝ) / 2 := by linarith
        have hsub_nn : 0 ≤ R1 - rlog 2 / (8 * (d : ℝ)) * R1 := by
          have : rlog 2 / (8 * (d : ℝ)) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [rlog_two_lt_one]
          nlinarith
        calc (1 + rlog 2 / (d : ℝ)) * (R1 - rlog 2 / (8 * (d : ℝ)) * R1)
            ≤ rpow 2 (1 / (d : ℝ)) * (R1 - rlog 2 / (8 * (d : ℝ)) * R1) :=
              mul_le_mul_of_nonneg_right h2d_ge hsub_nn
          _ < rpow 2 (1 / (d : ℝ)) * (R1 - Real.sqrt (d : ℝ) / 2) :=
              mul_lt_mul_of_pos_left hsub_lt (rpow_pos (by norm_num) _)
      linarith
    have h2 : (1 + rlog 2 / (2 * (d : ℝ))) * R1 ≤
        (1 + rlog 2 / (d : ℝ)) * (R1 - rlog 2 / (8 * (d : ℝ)) * R1) -
          rlog 2 / (8 * (d : ℝ)) * R1 := by
      have hdiff :
        ((1 + rlog 2 / (d : ℝ)) * (R1 - rlog 2 / (8 * (d : ℝ)) * R1) -
        rlog 2 / (8 * (d : ℝ)) * R1) -
          (1 + rlog 2 / (2 * (d : ℝ))) * R1 =
          rlog 2 * (2 * (d : ℝ) - rlog 2) / (8 * (d : ℝ) ^ 2) * R1 := by
        field_simp [hd_pos.ne']; ring
      have hpos_d : 0 < rlog 2 * (2 * (d : ℝ) - rlog 2) / (8 * (d : ℝ) ^ 2) * R1 :=
        mul_pos (div_pos (mul_pos rlog_two_pos (by linarith [rlog_two_lt_one])) (by
          positivity)) hR1_pos
      linarith
    linarith
  have hsq : ((1 + rlog 2 / (2 * (d : ℝ))) * R1) ^ 2 < R2 ^ 2 :=
    pow_lt_pow_left₀ hR2_gt (mul_nonneg (add_nonneg zero_le_one (div_nonneg rlog_two_pos.le (by
      positivity))) (Real.sqrt_nonneg _)) (by norm_num)
  have hsq2 : (1 + rlog 2 / (d : ℝ)) * R1 ^ 2 < R2 ^ 2 := by
    have hq : 1 + rlog 2 / (d : ℝ) ≤ (1 + rlog 2 / (2 * (d : ℝ))) ^ 2 := by
      have hid : (1 + rlog 2 / (2 * (d : ℝ))) ^ 2 - (1 + rlog 2 / (d : ℝ)) =
          (rlog 2 / (2 * (d : ℝ))) ^ 2 := by ring
      linarith [sq_nonneg (rlog 2 / (2 * (d : ℝ)))]
    have hle : (1 + rlog 2 / (d : ℝ)) * R1 ^ 2 ≤ ((1 + rlog 2 / (2 * (d : ℝ))) * R1) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hq (sq_nonneg R1)
    linarith
  have ha1_gt2 : 2 < isoSeq d hd (2 ^ m - 1) := by
    have h1 : (1 : ℝ) ^ 2 < R1 ^ 2 := pow_lt_pow_left₀ (lt_trans hR0_gt1 hR0_lt_R1) zero_le_one (by
      norm_num)
    rw [one_pow] at h1
    linarith
  rw [hR1_sq, hR2_sq] at hsq2
  have hrew : (1 + rlog 2 / (2 * (d : ℝ))) * isoSeq d hd (2 ^ m - 1) <
      (1 + rlog 2 / (d : ℝ)) * (isoSeq d hd (2 ^ m - 1) - 1) + 1 := by
    have : ((1 + rlog 2 / (d : ℝ)) * (isoSeq d hd (2 ^ m - 1) - 1) + 1) -
        (1 + rlog 2 / (2 * (d : ℝ))) * isoSeq d hd (2 ^ m - 1) =
        rlog 2 / (2 * (d : ℝ)) * (isoSeq d hd (2 ^ m - 1) - 2) := by ring
    have hpos_t : 0 < rlog 2 / (2 * (d : ℝ)) * (isoSeq d hd (2 ^ m - 1) - 2) :=
      mul_pos (div_pos rlog_two_pos (by positivity)) (by linarith)
    linarith
  linarith

/-! ### Lemma L7.3: Single Infinite-Horizon Telescoping Test + 3-Case Bootstrap + Both-End `O(1)`
Collapse -/

/-- Telescoping threshold `t_m = log((m + 1)(m + 2) / α)`. -/
noncomputable def teleThresh (α : ℝ) (m : ℕ) : ℝ :=
  rlog ((((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) / α)

/-- Single parameter-free deterministic rejection region `A^{tele}` across all dyadic scales `m ∈
ℕ`. -/
def teleRegion (n α : ℝ) : Set (ℕ → ℝ) :=
  ⋃ m : ℕ, {y | (2 / n) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) + teleThresh α m) <
    quadStat n (Finset.range (2 ^ m)) y}

/-- Auxiliary definition `cTele`. -/
noncomputable def cTele (α β : ℝ) : ℝ :=
  4 + 4 * Real.sqrt (rlog (1 / α) + 2) + 4 / Real.sqrt (β * rlog 2) + 32 / (β * Real.sqrt (rlog 2))

lemma measurableSet_teleRegion (n α : ℝ) : MeasurableSet (teleRegion n α) :=
  MeasurableSet.iUnion fun m =>
    (measurable_quadStat n (Finset.range (2 ^ m))) (measurableSet_Ioi_real _)

lemma teleThresh_ge_log2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    rlog 2 < teleThresh α m := by
  unfold teleThresh
  apply rlog_lt_rlog (by norm_num)
  rw [lt_div_iff₀ hα0]
  have h1 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  linarith

lemma teleThresh_le_dom {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    teleThresh α m ≤ (rlog (1 / α) + 2) * ((2 ^ m : ℕ) : ℝ) := by
  unfold teleThresh
  have hm12 : 0 < ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by positivity
  rw [div_eq_mul_inv, rlog_mul hm12 (inv_pos.mpr hα0), ← one_div]
  have hlog_le : rlog (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) + 1 := by
    rw [rlog_mul (by positivity) (by positivity)]
    have h1 := rlog_le_sub_one (by positivity : 0 < ((m + 1 : ℕ) : ℝ))
    have h2 := rlog_le_sub_one (by positivity : 0 < ((m + 2 : ℕ) : ℝ))
    push_cast at h1 h2 ⊢; linarith
  have hpow : 2 * (m : ℝ) + 1 ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
    have hnat : 2 * m + 1 ≤ 2 * 2 ^ m := by
      have : m < 2 ^ m := Nat.lt_two_pow_self; omega
    exact_mod_cast hnat
  have h1le : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  nlinarith

lemma teleRegion_typeI {n α : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1) :
    seqMeasure n 0 (teleRegion n α) ≤ ENNReal.ofReal α := by
  have h1 : seqMeasure n 0 (teleRegion n α) ≤ ∑' m : ℕ, ENNReal.ofReal (rexp (-teleThresh α m)) :=
    by
    calc seqMeasure n 0 (teleRegion n α)
        ≤ ∑' m : ℕ,
          seqMeasure n 0 {y | (2 / n) *
          (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) + teleThresh α m) <
            quadStat n (Finset.range (2 ^ m)) y} := (seqMeasure n 0).iUnion_le _
      _ ≤ ∑' m : ℕ,
        seqMeasure n 0 {y | (2 / n) *
        (Real.sqrt (((Finset.range (2 ^ m)).card : ℝ) * teleThresh α m) + teleThresh α m) ≤
            quadStat n (Finset.range (2 ^ m)) y} :=
          tsum_le_tsum fun m => (seqMeasure n 0).mono fun y hy => by
            dsimp only [Set.mem_ofPred_eq] at hy ⊢; rw [Finset.card_range]; exact hy.le
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (rexp (-teleThresh α m)) :=
          tsum_le_tsum fun m => laurent_massart_block_tail hn
            (Finset.card_pos.mp (by rw [Finset.card_range]; positivity))
            (lt_trans rlog_two_pos (teleThresh_ge_log2 hα0 hα1 m)).le
  have hterm : ∀ m : ℕ, ENNReal.ofReal (rexp (-teleThresh α m)) =
      ENNReal.ofReal α * ENNReal.ofReal (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := fun m => by
    unfold teleThresh
    rw [rexp_neg, rexp_rlog (div_pos (by positivity) hα0), inv_div,
      ← ENNReal.ofReal_mul hα0.le]
    congr 1; ring
  simp_rw [hterm] at h1
  rw [ENNReal.tsum_mul_left, telescoping_tsum_ennreal, mul_one] at h1
  exact h1

lemma teleRegion_typeII_at {n L α β s ρ : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 <
  β) (hs : 0 < s)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (hamono : Monotone a) (m : ℕ)
    (hρ2 : L ^ 2 * rpow (a (2 ^ m)) (-s) +
      cTele α β * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) ≤ ρ ^ 2)
    {θ : ℕ → ℝ} (hθ : θ ∈ H1Centered (fun j => rpow (a j) s) L ρ) :
    seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β := by
  have ha1 : ∀ j, 1 ≤ a j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  let B : Finset ℕ := Finset.range (2 ^ m)
  have hB_card : B.card = 2 ^ m := Finset.card_range _
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  let τ : ℝ := (2 / n) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) + teleThresh α m)
  have hsub : (teleRegion n α)ᶜ ⊆ {y | quadStat n B y ≤ τ} := by
    intro y hy
    simp only [Set.mem_compl_iff, teleRegion, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
      not_lt] at hy
    exact hy m
  refine ((seqMeasure n θ).mono hsub).trans ?_
  have houter : ∀ j ∉ B, rpow (a (2 ^ m)) s ≤ rpow (a j) s := fun j hj => by
    simp only [B, Finset.mem_range, not_lt] at hj
    exact rpow_le_rpow (ha_pos _) (hamono hj) hs.le
  have hμ := sum_sq_block_ge_of_mem_H1 (fun j => rpow_nonneg (ha_pos j) s)
    (rpow_pos (ha_pos _) s) houter hθ
  rw [div_eq_mul_inv, ← rpow_neg (ha_pos _)] at hμ
  have hμ_ge : cTele α β * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) ≤ ∑ j ∈ B,
    (θ j) ^ 2 := by
    linarith
  have htm_gt : rlog 2 < teleThresh α m := teleThresh_ge_log2 hα0 hα1 m
  have htm_pos : 0 < teleThresh α m := lt_trans rlog_two_pos htm_gt
  have h2m_ge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
  have hdom : teleThresh α m ≤
    Real.sqrt (rlog (1 / α) + 2) * Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) := by
    have hle := teleThresh_le_dom hα0 hα1 m
    have hsq : (teleThresh α m) ^ 2 ≤ (rlog (1 / α) + 2) * (((2 ^ m : ℕ) : ℝ) * teleThresh α m) :=
      by
      nlinarith
    have hrl : 0 ≤ rlog (1 / α) + 2 := by
      have : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1); linarith
    calc teleThresh α m = Real.sqrt ((teleThresh α m) ^ 2) := (Real.sqrt_sq htm_pos.le).symm
      _ ≤ Real.sqrt ((rlog (1 / α) + 2) * (((2 ^ m : ℕ) : ℝ) * teleThresh α m)) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (rlog (1 / α) + 2) * Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) :=
          Real.sqrt_mul hrl _
  have h1 : 2 * τ ≤
    (4 + 4 * Real.sqrt (rlog (1 / α) + 2)) *
    (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) := by
    dsimp only [τ]
    have := mul_le_mul_of_nonneg_left (show Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) +
      teleThresh α m ≤
      (1 + Real.sqrt (rlog (1 / α) + 2)) *
        Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) by linarith)
      (by positivity : 0 ≤ 4 / n)
    linarith [show 2 *
      ((2 / n) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) + teleThresh α m)) =
        (4 / n) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) + teleThresh α m) by ring,
      show (4 / n) *
        ((1 + Real.sqrt (rlog (1 / α) + 2)) * Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m)) =
        (4 + 4 * Real.sqrt (rlog (1 / α) + 2)) *
          (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) by ring]
  have h2 : 32 / (β * n) ≤
    (32 / (β * Real.sqrt (rlog 2))) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) := by
    have hsq_ge : Real.sqrt (rlog 2) ≤ Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hdiv : 1 ≤ Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / Real.sqrt (rlog 2) := by
      rw [one_le_div (Real.sqrt_pos.mpr rlog_two_pos)]; exact hsq_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 32 / (β * n))
    linarith [show 32 / (β * n) *
      (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / Real.sqrt (rlog 2)) =
      (32 / (β * Real.sqrt (rlog 2))) *
        (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) by ring]
  have h3 : 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) ≤
      (4 / Real.sqrt (β * rlog 2)) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) := by
    rw [hB_card, Real.sqrt_mul hβ0.le, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hsq_ge : Real.sqrt (rlog 2) ≤ Real.sqrt (teleThresh α m) := Real.sqrt_le_sqrt htm_gt.le
    have hdiv : 1 ≤ Real.sqrt (teleThresh α m) / Real.sqrt (rlog 2) := by
      rw [one_le_div (Real.sqrt_pos.mpr rlog_two_pos)]; exact hsq_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv (by
      positivity : 0 ≤ 4 * Real.sqrt ((2 ^ m : ℕ) : ℝ) / (Real.sqrt β * n))
    linarith [show 4 * Real.sqrt ((2 ^ m : ℕ) : ℝ) / (Real.sqrt β * n) *
      (Real.sqrt (teleThresh α m) / Real.sqrt (rlog 2)) =
      (4 / (Real.sqrt β * Real.sqrt (rlog 2))) *
        (Real.sqrt ((2 ^ m : ℕ) : ℝ) * Real.sqrt (teleThresh α m) / n) by ring]
  have hsum : 2 * τ + 32 / (β * n) + 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) ≤ ∑ j ∈ B,
    (θ j) ^ 2 := by
    have : cTele α β * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) =
        (4 + 4 * Real.sqrt (rlog (1 / α) + 2)) *
          (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) +
        (4 / Real.sqrt (β * rlog 2)) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) +
        (32 / (β * Real.sqrt (rlog 2))) * (Real.sqrt (((2 ^ m : ℕ) : ℝ) * teleThresh α m) / n) := by
      unfold cTele; ring
    linarith
  exact noncentral_chi2_typeII hn θ hB_ne hβ0 (by positivity)
    (by linarith [show 0 ≤ 32 / (β * n) by positivity,
          show 0 ≤ 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) by positivity])
    (by linarith [show 0 ≤ 2 * τ by positivity,
          show 0 ≤ 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) by positivity])
    (by linarith [show 0 ≤ 2 * τ by positivity, show 0 ≤ 32 / (β * n) by positivity])

/-- Helper: when `n L² < √(2δ)` and `c > 1`, `H1Centered w L (c * minimaxRadius)` is empty. -/
lemma tele_empty_small {α β n L s c : ℝ} {a : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1)
    (hn : 0 < n) (hL : 0 < L) (hs : 0 < s)
    (ha0 : a 0 = 1) (hamono : Monotone a) (hatop : Tendsto a atTop atTop)
    (hlt : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β)) (hc : 1 < c)
    (θ : ℕ →
      ℝ) (hθ :
      θ ∈ H1Centered (fun j =>
      rpow (a j) s) L (c * minimaxRadius n L α β (fun j => rpow (a j) s))) :
    seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β := by
  exfalso
  have hmr := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs ha0 hamono hatop).1 hlt
  rw [hmr] at hθ
  have hw1 : ∀ j, 1 ≤ rpow (a j) s := fun j => by
    calc (1 : ℝ) = rpow 1 s := (one_rpow s).symm
      _ ≤ rpow (a j) s := rpow_le_rpow zero_lt_one (ha0 ▸ hamono (Nat.zero_le j)) hs.le
  have hle := hθ.2.trans (l2Sq_le_of_mem_ellipsoid hw1 hθ.1)
  have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp hle
  rw [mul_pow] at hsq
  nlinarith [sq_pos_of_pos hL, sq_nonneg (c - 1)]

/-- Helper: logarithmic upper bound on `teleThresh α m`. -/
lemma teleThresh_le_log {α : ℝ} (hα0 : 0 < α) (m : ℕ) :
    teleThresh α m ≤ rlog (1 / α) + 2 * rlog ((m : ℝ) + 2) := by
  unfold teleThresh
  rw [div_eq_mul_inv, rlog_mul (by positivity) (inv_pos.mpr hα0), ← one_div]
  have hle : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 := rlog_le_rlog (by positivity : 0 < ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) hle
  rw [rlog_pow (by positivity) 2] at h1
  push_cast at h1 ⊢; linarith

/-- **Lemma L7.3 (Part 1): General-sequence uniform `(1 + log(1 + log_+(n L²)))^{1/4}` bound.** -/
lemma telescoping_test_unif {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    ∃ C_unif : ℝ, 1 < C_unif ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        ∀ (a : ℕ → ℝ), a 0 = 1 → Monotone a → Tendsto a atTop atTop →
          ∀ s : ℝ, 0 < s → ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
              (C_unif * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
                minimaxRadius n L α β (fun j => rpow (a j) s)),
            seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β := by
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hc1_pos : 0 < Real.sqrt (2 * leCamDelta α β) := Real.sqrt_pos.mpr (by linarith)
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hct_pos : 0 < cTele α β := by unfold cTele; positivity
  let K_m0 : ℝ := 5 + 2 / rlog 2 + max 0 (rlog2 (1 / (2 * leCamDelta α β)))
  have hKm0_pos : 1 ≤ K_m0 := by
    dsimp only [K_m0];
    linarith [div_pos (by
    norm_num : (0 : ℝ) < 2) rlog_two_pos, le_max_left 0 (rlog2 (1 / (2 * leCamDelta α β)))]
  let C_t : ℝ := rlog (1 / α) + 2 * rlog K_m0 + 2
  have hCt_pos : 1 ≤ C_t := by
    have : 0 ≤ rlog K_m0 := rlog_nonneg hKm0_pos
    dsimp only [C_t]; linarith
  let C_unif : ℝ := max 2 (Real.sqrt (Real.sqrt 2 + cTele α β * Real.sqrt (C_t / leCamDelta α β)))
  refine ⟨C_unif, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro n L hn hL a ha0 hamono hatop s hs θ hθ
  have ha1 : ∀ j, 1 ≤ a j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  let W : ℝ := 1 + rlog (1 + max 0 (rlog (n * L ^ 2)))
  have hW1 : 1 ≤ W := by
    dsimp only [W];
      linarith [rlog_nonneg (show 1 ≤
      1 + max 0 (rlog (n * L ^ 2)) by linarith [le_max_left 0 (rlog (n * L ^ 2))])]
  have hWpow1 : 1 ≤ rpow W (1 / 4) := by
    calc (1 : ℝ) = rpow 1 (1 / 4) := (one_rpow _).symm
      _ ≤ rpow W (1 / 4) := rpow_le_rpow zero_lt_one hW1 (by norm_num)
  by_cases hsmall : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β)
  · exact tele_empty_small hα0 hα1 hβ0 hβ1 hαβ hn hL hs ha0 hamono hatop hsmall
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by
        have h2 : (2 : ℝ) ≤ C_unif := le_max_left _ _
        exact h2.trans (le_mul_of_one_le_right (by linarith) hWpow1)))
      θ hθ
  · push Not at hsmall
    obtain ⟨D0, hD0_1, hD0_le, hD0_next, hD0_lb⟩ :=
      nonAdapt_oracle_exists hn hL hα0 hβ0 hαβ hs ha0 hamono hatop hsmall
    let m0 : ℕ := Nat.ceil (rlog2 (D0 : ℝ))
    have hD0_pos : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast hD0_1
    have hD0_ge1R : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0_1
    have hD0_le_2m : D0 ≤ 2 ^ m0 := by
      have h1 : (D0 : ℝ) ≤ rpow 2 (m0 : ℝ) := by
        rw [← rpow_two_rlog2 hD0_pos]
        exact rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      rw [rpow_natCast (by norm_num) m0] at h1
      exact_mod_cast h1
    have h2m_lt : ((2 ^ m0 : ℕ) : ℝ) ≤ 2 * (D0 : ℝ) := by
      have hm0_le : (m0 : ℝ) ≤ rlog2 (D0 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (rlog_nonneg hD0_ge1R) rlog_two_pos.le)).le
      calc ((2 ^ m0 : ℕ) : ℝ) = (2 : ℝ) ^ m0 := by push_cast; rfl
        _ = rpow 2 (m0 : ℝ) := (rpow_natCast (by norm_num : (0 : ℝ) < 2) m0).symm
        _ ≤ rpow 2 (rlog2 (D0 : ℝ) + 1) := rpow_le_rpow_of_exponent_le (by norm_num) hm0_le
        _ = rpow 2 (rlog2 (D0 : ℝ)) * rpow 2 1 := rpow_add (by norm_num) _ _
        _ = 2 * (D0 : ℝ) := by rw [rpow_two_rlog2 hD0_pos, rpow_one (by norm_num)]; ring
    have hD0_ub : (D0 : ℝ) ≤ (n * L ^ 2) ^ 2 / (2 * leCamDelta α β) := by
      have h1 : rpow (a (D0 - 1)) (-s) ≤ 1 := by
        rw [rpow_neg (ha_pos _)]
        have : 1 ≤ rpow (a (D0 - 1)) s := by
          calc (1 : ℝ) = rpow 1 s := (one_rpow s).symm
            _ ≤ rpow (a (D0 - 1)) s := rpow_le_rpow zero_lt_one (ha1 _) hs.le
        exact inv_le_one_of_one_le₀ this
      have h2 : Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) ≤ n * L ^ 2 := by
        have hle1 := (div_le_iff₀ hn).mp hD0_le
        have hle2 : L ^ 2 * rpow (a (D0 - 1)) (-s) * n ≤ n * L ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
          have := mul_le_mul_of_nonneg_right this hn.le
          linarith [show L ^ 2 * 1 * n = n * L ^ 2 by ring]
        exact hle1.trans hle2
      have h3 := pow_le_pow_left₀ (mul_nonneg hc1_pos.le (Real.sqrt_nonneg _)) h2 2
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (Nat.cast_nonneg D0)] at h3
      rw [le_div_iff₀ (by linarith)]; linarith
    have hm0_le_K : (m0 : ℝ) + 2 ≤ K_m0 * (1 + max 0 (rlog (n * L ^ 2))) := by
      have hlogD : rlog2 (D0 : ℝ) ≤ 2 * rlog2 (n * L ^ 2) + rlog2 (1 / (2 * leCamDelta α β)) := by
        calc rlog2 (D0 : ℝ) ≤ rlog2 ((n * L ^ 2) ^ 2 * (1 / (2 * leCamDelta α β))) := by
              rw [mul_one_div]; exact rlog2_mono hD0_pos hD0_ub
          _ = rlog2 ((n * L ^ 2) ^ 2) + rlog2 (1 / (2 * leCamDelta α β)) :=
              rlog2_mul (sq_pos_of_pos (mul_pos hn (sq_pos_of_pos hL))) (div_pos zero_lt_one (by
                linarith))
          _ = 2 * rlog2 (n * L ^ 2) + rlog2 (1 / (2 * leCamDelta α β)) := by
              unfold rlog2; rw [rlog_pow (mul_pos hn (sq_pos_of_pos hL)) 2]; push_cast; ring
      have hm0_lt : (m0 : ℝ) < rlog2 (D0 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (rlog_nonneg hD0_ge1R) rlog_two_pos.le)
      have h2l : 2 * rlog2 (n * L ^ 2) ≤ (2 / rlog 2) * max 0 (rlog (n * L ^ 2)) := by
        unfold rlog2
        have := div_le_div_of_nonneg_right (le_max_right 0 (rlog (n * L ^ 2))) rlog_two_pos.le
        linarith [show 2 * (max 0 (rlog (n * L ^ 2)) / rlog 2) =
          (2 / rlog 2) * max 0 (rlog (n * L ^ 2)) by ring]
      have hmax_nn : 0 ≤ max 0 (rlog (n * L ^ 2)) := le_max_left _ _
      have hr_nn : 0 ≤ max 0 (rlog2 (1 / (2 * leCamDelta α β))) := le_max_left _ _
      have hsum_le : 3 + (2 / rlog 2) * max 0 (rlog (n * L ^ 2)) +
        max 0 (rlog2 (1 / (2 * leCamDelta α β))) ≤
          K_m0 * (1 + max 0 (rlog (n * L ^ 2))) := by
        dsimp only [K_m0]
        have hprod1 : 0 ≤
          (5 + max 0 (rlog2 (1 / (2 * leCamDelta α β)))) * max 0 (rlog (n * L ^ 2)) :=
          mul_nonneg (by linarith) hmax_nn
        have h2r : 0 ≤ 2 / rlog 2 := div_nonneg (by norm_num) rlog_two_pos.le
        linarith [show (5 + 2 / rlog 2 + max 0 (rlog2 (1 / (2 * leCamDelta α β)))) *
          (1 + max 0 (rlog (n * L ^ 2))) =
            5 + 2 / rlog 2 + max 0 (rlog2 (1 / (2 * leCamDelta α β))) +
            (2 / rlog 2) * max 0 (rlog (n * L ^ 2)) +
            (5 + max 0 (rlog2 (1 / (2 * leCamDelta α β)))) * max 0 (rlog (n * L ^ 2)) by ring]
      have hr_le := le_max_right 0 (rlog2 (1 / (2 * leCamDelta α β)))
      linarith
    have htm0_le : teleThresh α m0 ≤ C_t * W := by
      have h1 := teleThresh_le_log hα0 m0
      have h2 := rlog_le_rlog (by positivity : 0 < (m0 : ℝ) + 2) hm0_le_K
      rw [rlog_mul (by linarith) (by linarith [le_max_left 0 (rlog (n * L ^ 2))])] at h2
      have hlog_nn : 0 ≤ rlog (1 + max 0 (rlog (n * L ^ 2))) :=
        rlog_nonneg (by linarith [le_max_left 0 (rlog (n * L ^ 2))])
      have hKm0_nn : 0 ≤ rlog K_m0 := rlog_nonneg hKm0_pos
      have hW_expand : C_t * W = C_t + C_t * rlog (1 + max 0 (rlog (n * L ^ 2))) := by
        dsimp only [W]; ring
      have hCt_ge2 : 2 ≤ C_t := by dsimp only [C_t]; linarith
      have hmul2 : 2 * rlog (1 + max 0 (rlog (n * L ^ 2))) ≤
        C_t * rlog (1 + max 0 (rlog (n * L ^ 2))) :=
        mul_le_mul_of_nonneg_right hCt_ge2 hlog_nn
      dsimp only [C_t] at hW_expand ⊢; linarith
    refine teleRegion_typeII_at hn hα0 hα1 hβ0 hs ha0 hamono m0 ?_ hθ
    have ha_le : rpow (a (2 ^ m0)) (-s) ≤ rpow (a D0) (-s) := by
      rw [rpow_neg (ha_pos _), rpow_neg (ha_pos _)]
      exact inv_anti₀ (rpow_pos (ha_pos _) _) (rpow_le_rpow (ha_pos _) (hamono hD0_le_2m) hs.le)
    have htail : L ^ 2 * rpow (a (2 ^ m0)) (-s) ≤
      Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by
      have hD0_sq : Real.sqrt ((D0 + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (D0 : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        apply Real.sqrt_le_sqrt; exact_mod_cast (show D0 + 1 ≤ 2 * D0 by omega)
      calc L ^ 2 * rpow (a (2 ^ m0)) (-s)
          ≤ L ^ 2 * rpow (a D0) (-s) := mul_le_mul_of_nonneg_left ha_le (sq_nonneg L)
        _ ≤ Real.sqrt (2 * leCamDelta α β) * Real.sqrt ((D0 + 1 : ℕ) : ℝ) / n := hD0_next.le
        _ ≤ Real.sqrt (2 * leCamDelta α β) * (Real.sqrt 2 * Real.sqrt (D0 : ℝ)) / n := by gcongr
        _ = Real.sqrt 2 * (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n) := by ring
        _ ≤ Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 :=
            mul_le_mul_of_nonneg_left hD0_lb (Real.sqrt_nonneg _)
    have hnoise : cTele α β * (Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * teleThresh α m0) / n) ≤
        cTele α β * Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W *
          (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by
      have hCt_nn : 0 ≤ C_t := by linarith
      have hW_nn : 0 ≤ W := by linarith
      have hCtδ_nn : 0 ≤ C_t / leCamDelta α β := div_nonneg hCt_nn hδ.le
      have hprod : ((2 ^ m0 : ℕ) : ℝ) * teleThresh α m0 ≤ (2 * (D0 : ℝ)) * (C_t * W) :=
        mul_le_mul h2m_lt htm0_le (lt_trans rlog_two_pos (teleThresh_ge_log2 hα0 hα1 m0)).le (by
          positivity)
      have hsq : Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * teleThresh α m0) ≤
          Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W *
            (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) := by
        have heq : (2 * (D0 : ℝ)) * (C_t * W) =
            (C_t / leCamDelta α β) * W * ((2 * leCamDelta α β) * (D0 : ℝ)) := by
          field_simp [hδ.ne']
        rw [heq] at hprod
        calc Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * teleThresh α m0)
            ≤ Real.sqrt ((C_t / leCamDelta α β) * W * ((2 * leCamDelta α β) * (D0 : ℝ))) :=
              Real.sqrt_le_sqrt hprod
          _ = Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W *
                (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) := by
              rw [Real.sqrt_mul (mul_nonneg hCtδ_nn hW_nn), Real.sqrt_mul hCtδ_nn,
                Real.sqrt_mul (by linarith)]
      calc cTele α β * (Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * teleThresh α m0) / n)
          ≤ cTele α β * (Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W *
              (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) / n) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hn.le) hct_pos.le
        _ = cTele α β * Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W *
              (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n) := by ring
        _ ≤ cTele α β * Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W *
              (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 :=
            mul_le_mul_of_nonneg_left hD0_lb
              (mul_nonneg (mul_nonneg hct_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hWsq : (rpow W (1 / 4)) ^ 2 = Real.sqrt W := by
      rw [← rpow_two (rpow_pos (by linarith) _), rpow_mul (by linarith),
        show (1 / 4 : ℝ) * 2 = 1 / 2 by ring, rpow_half_eq_sqrt (by linarith)]
    have hCsq : Real.sqrt 2 + cTele α β * Real.sqrt (C_t / leCamDelta α β) ≤ C_unif ^ 2 := by
      have hnn : 0 ≤ Real.sqrt 2 + cTele α β * Real.sqrt (C_t / leCamDelta α β) :=
        add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hct_pos.le (Real.sqrt_nonneg _))
      have h1 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 2 (Real.sqrt (Real.sqrt 2 +
        cTele α β * Real.sqrt (C_t / leCamDelta α β)))) 2
      rwa [Real.sq_sqrt hnn] at h1
    have h1W : 1 ≤ Real.sqrt W := by rw [Real.one_le_sqrt]; exact hW1
    have hsum_le : Real.sqrt 2 + cTele α β * Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W ≤
        C_unif ^ 2 * Real.sqrt W := by
      have h1 : Real.sqrt 2 ≤ Real.sqrt 2 * Real.sqrt W := by
        simpa using mul_le_mul_of_nonneg_left h1W (Real.sqrt_nonneg 2)
      have h2 : (Real.sqrt 2 + cTele α β * Real.sqrt (C_t / leCamDelta α β)) * Real.sqrt W ≤
        C_unif ^ 2 * Real.sqrt W :=
        mul_le_mul_of_nonneg_right hCsq (Real.sqrt_nonneg W)
      linarith
    rw [mul_pow, mul_pow, hWsq]
    calc L ^ 2 * rpow (a (2 ^ m0)) (-s) +
      cTele α β * (Real.sqrt (((2 ^ m0 : ℕ) : ℝ) * teleThresh α m0) / n)
        ≤ Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 +
          cTele α β * Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W *
            (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := add_le_add htail hnoise
      _ = (Real.sqrt 2 + cTele α β * Real.sqrt (C_t / leCamDelta α β) * Real.sqrt W) *
            (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by ring
      _ ≤ C_unif ^ 2 * Real.sqrt W * (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)

/-- **Lemma L7.3 (Part 2): Exact large-`s` `O_{α,β}(1)` collapse when `2 ≤ a 1`.** -/
lemma telescoping_test_large_s {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    ∃ C_large : ℝ, 1 < C_large ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        ∀ (a : ℕ → ℝ), a 0 = 1 → Monotone a → Tendsto a atTop atTop →
          2 ≤ a 1 → ∀ s : ℝ, 0 < s →
            (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) ∨
              rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s) →
            ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
              (C_large * minimaxRadius n L α β (fun j => rpow (a j) s)),
            seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β := by
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hc1_pos : 0 < Real.sqrt (2 * leCamDelta α β) := Real.sqrt_pos.mpr (by linarith)
  have hct_pos : 0 < cTele α β := by unfold cTele; positivity
  let C_large : ℝ :=
    max 2 (Real.sqrt (Real.sqrt 2 + cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β)))
  refine ⟨C_large, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro n L hn hL a ha0 hamono hatop ha2 s hs hcase θ hθ
  have ha1 : ∀ j, 1 ≤ a j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  rcases hcase with hsmall | hs_large
  · exact tele_empty_small hα0 hα1 hβ0 hβ1 hαβ hn hL hs ha0 hamono hatop hsmall
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) θ hθ
  · by_cases hsmall : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β)
    · exact tele_empty_small hα0 hα1 hβ0 hβ1 hαβ hn hL hs ha0 hamono hatop hsmall
        (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) θ hθ
    · push Not at hsmall
      obtain ⟨D0, hD0_1, hD0_le, hD0_next, hD0_lb⟩ :=
        nonAdapt_oracle_exists hn hL hα0 hβ0 hαβ hs ha0 hamono hatop hsmall
      have hD0_eq1 : D0 = 1 := by
        by_contra hne
        have hD0_ge2 : 2 ≤ D0 := by omega
        have ha_ge2 : 2 ≤ a (D0 - 1) := ha2.trans (hamono (by omega))
        have h2s : n * L ^ 2 / Real.sqrt (2 * leCamDelta α β) ≤ rpow 2 s := by
          rw [← rpow_two_rlog2 (div_pos (mul_pos hn (sq_pos_of_pos hL)) hc1_pos)]
          exact rpow_le_rpow_of_exponent_le (by norm_num) hs_large
        have ha_pow : n * L ^ 2 / Real.sqrt (2 * leCamDelta α β) ≤ rpow (a (D0 - 1)) s :=
          h2s.trans (rpow_le_rpow (by norm_num) ha_ge2 hs.le)
        have hL_le : L ^ 2 * rpow (a (D0 - 1)) (-s) ≤ Real.sqrt (2 * leCamDelta α β) / n := by
          rw [rpow_neg (ha_pos (D0 - 1)), le_div_iff₀ hn]
          have h1 := (div_le_iff₀ hc1_pos).mp ha_pow
          have hp := rpow_pos (ha_pos (D0 - 1)) s
          have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hp.le)
          have hcancel : rpow (a (D0 - 1)) s * Real.sqrt (2 * leCamDelta α β) *
            (rpow (a (D0 - 1)) s)⁻¹ =
              Real.sqrt (2 * leCamDelta α β) := by field_simp [hp.ne']
          rw [hcancel] at h2
          linarith [show L ^ 2 * (rpow (a (D0 - 1)) s)⁻¹ * n =
            n * L ^ 2 * (rpow (a (D0 - 1)) s)⁻¹ by ring]
        have hsqD : 1 < Real.sqrt (D0 : ℝ) := by
          rw [Real.lt_sqrt zero_le_one]; norm_num; exact_mod_cast (by omega : 1 < D0)
        have hlt_D : Real.sqrt (2 * leCamDelta α β) / n <
          Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n := by
          apply div_lt_div_of_pos_right _ hn; exact lt_mul_of_one_lt_right hc1_pos hsqD
        linarith
      subst hD0_eq1
      refine teleRegion_typeII_at hn hα0 hα1 hβ0 hs ha0 hamono 0 ?_ hθ
      simp only [pow_zero, Nat.cast_one, one_mul]
      have htail : L ^ 2 * rpow (a 1) (-s) ≤
        Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by
        simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hD0_lb
        have h1 : L ^ 2 * rpow (a 1) (-s) ≤ Real.sqrt (2 * leCamDelta α β) * Real.sqrt 2 / n := by
          simpa [Nat.cast_add, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using hD0_next.le
        calc L ^ 2 * rpow (a 1) (-s)
            ≤ Real.sqrt 2 * (Real.sqrt (2 * leCamDelta α β) / n) := by
              linarith [show Real.sqrt 2 * (Real.sqrt (2 * leCamDelta α β) / n) =
                Real.sqrt (2 * leCamDelta α β) * Real.sqrt 2 / n by ring]
          _ ≤ Real.sqrt 2 * (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 :=
              mul_le_mul_of_nonneg_left hD0_lb (Real.sqrt_nonneg _)
      have hnoise : cTele α β * (Real.sqrt (teleThresh α 0) / n) ≤
          cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β) *
            (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by
        simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hD0_lb
        have hsq : Real.sqrt (teleThresh α 0) ≤
            Real.sqrt (teleThresh α 0 / leCamDelta α β) * Real.sqrt (2 * leCamDelta α β) := by
          rw [← Real.sqrt_mul
            (div_nonneg (lt_trans rlog_two_pos (teleThresh_ge_log2 hα0 hα1 0)).le hδ.le)]
          apply Real.sqrt_le_sqrt
          have : teleThresh α 0 / leCamDelta α β * (2 * leCamDelta α β) = 2 * teleThresh α 0 := by
            field_simp [hδ.ne']
          rw [this]; linarith [lt_trans rlog_two_pos (teleThresh_ge_log2 hα0 hα1 0)]
        calc cTele α β * (Real.sqrt (teleThresh α 0) / n)
            ≤ cTele α β *
              (Real.sqrt (teleThresh α 0 / leCamDelta α β) * Real.sqrt (2 * leCamDelta α β) / n) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hn.le) hct_pos.le
          _ = cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β) *
            (Real.sqrt (2 * leCamDelta α β) / n) := by ring
          _ ≤ cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β) *
                (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 :=
              mul_le_mul_of_nonneg_left hD0_lb (mul_nonneg hct_pos.le (Real.sqrt_nonneg _))
      have hClsq : Real.sqrt 2 + cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β) ≤
        C_large ^ 2 := by
        have hnn : 0 ≤ Real.sqrt 2 + cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β) :=
          add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hct_pos.le (Real.sqrt_nonneg _))
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (le_max_right 2 (Real.sqrt (Real.sqrt 2 +
            cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β)))) 2
        rwa [Real.sq_sqrt hnn] at h1
      rw [mul_pow]
      calc L ^ 2 * rpow (a 1) (-s) + cTele α β * (Real.sqrt (teleThresh α 0) / n)
          ≤ (Real.sqrt 2 + cTele α β * Real.sqrt (teleThresh α 0 / leCamDelta α β)) *
              (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by linarith
        _ ≤ C_large ^ 2 * (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 :=
            mul_le_mul_of_nonneg_right hClsq (sq_nonneg _)

/-- **Lemma L7.3 (Parts 1–2 wrapper).** -/
lemma telescoping_test_general {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    ∃ C_unif C_large : ℝ, 1 < C_unif ∧ 1 < C_large ∧
      ∀ (n L : ℝ), 0 < n → 0 < L →
        ∀ (a : ℕ → ℝ), a 0 = 1 → Monotone a → Tendsto a atTop atTop →
          (seqMeasure n 0 (teleRegion n α) ≤ ENNReal.ofReal α) ∧
          (∀ s : ℝ, 0 < s → ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
              (C_unif * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
                minimaxRadius n L α β (fun j => rpow (a j) s)),
            seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β) ∧
          (2 ≤ a 1 → ∀ s : ℝ, 0 < s →
            (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) ∨
              rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s) →
            ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
              (C_large * minimaxRadius n L α β (fun j => rpow (a j) s)),
            seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β) := by
  obtain ⟨C_unif, hCu, hu⟩ := telescoping_test_unif hα0 hα1 hβ0 hβ1 hαβ
  obtain ⟨C_large, hCl, hl⟩ := telescoping_test_large_s hα0 hα1 hβ0 hβ1 hαβ
  exact ⟨C_unif, C_large, hCu, hCl, fun n L hn hL a ha0 hamono hatop =>
    ⟨teleRegion_typeI hn hα0 hα1, hu n L hn hL a ha0 hamono hatop, hl n L hn hL a ha0 hamono hatop⟩⟩

/-- Helper for L7.3(3) Step A: zero-`s`-blow-up bound on `teleThresh α m0`. -/
lemma zd_bootstrap_stepA {α β n L s : ℝ} {d D0 : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α + β < 1) (hd : 1 ≤ d)
    (hn : 0 < n) (hL : 0 < L) (hs : 0 < s) (hD0_1 : 1 ≤ D0)
    (hD0_le : Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n ≤
      L ^ 2 * rpow (isoSeq d hd (D0 - 1)) (-s)) :
    let B_m : ℝ :=
      5 + (d : ℝ) * rlog2 3 + 2 / rlog 2 + 2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β)))
    let C1_d : ℝ := rlog (1 / α) + 2 * rlog B_m + 2
    teleThresh α (Nat.ceil (rlog2 (D0 : ℝ))) ≤
      C1_d * (1 + rlog (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)))) := by
  intro B_m C1_d
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hc1_pos : 0 < Real.sqrt (2 * leCamDelta α β) := Real.sqrt_pos.mpr (by linarith)
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD0_pos : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast hD0_1
  have hD0_ge1R : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast hD0_1
  have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j =>
    lt_of_lt_of_le zero_lt_one (by rw [← isoSeq_zero d hd]; exact isoSeq_mono d hd (Nat.zero_le j))
  have hBm_ge1 : 1 ≤ B_m := by
    have : 0 ≤ rlog2 3 := div_nonneg (rlog_nonneg (by norm_num)) rlog_two_pos.le
    dsimp only [B_m]
    linarith [mul_nonneg hd_pos.le this, div_pos (by norm_num : (0 : ℝ) < 2) rlog_two_pos,
      le_max_left 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β)))]
  let m0 : ℕ := Nat.ceil (rlog2 (D0 : ℝ))
  have hD0_pow : (D0 : ℝ) ≤
    (3 : ℝ) ^ d *
    rpow (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) (2 * (d : ℝ) / (4 * s + (d : ℝ))) := by
    have ha_low := (isoSeq_sandwich hd hD0_1).1
    have h19_pos : 0 < (1 / 9 : ℝ) * rpow (D0 : ℝ) (2 / (d : ℝ)) :=
      mul_pos (by norm_num) (rpow_pos hD0_pos _)
    have hpow_a : rpow ((1 / 9 : ℝ) * rpow (D0 : ℝ) (2 / (d : ℝ))) s ≤
      rpow (isoSeq d hd (D0 - 1)) s :=
      rpow_le_rpow h19_pos ha_low hs.le
    have horacle : rpow (isoSeq d hd (D0 - 1)) s * Real.sqrt (D0 : ℝ) ≤
      n * L ^ 2 / Real.sqrt (2 * leCamDelta α β) := by
      have h1 := (div_le_iff₀ hn).mp hD0_le
      have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg (ha_pos (D0 - 1)) s)
      have hcancel : rpow (isoSeq d hd (D0 - 1)) s * rpow (isoSeq d hd (D0 - 1)) (-s) = 1 := by
        rw [← rpow_add (ha_pos _), add_neg_cancel, rpow_zero (ha_pos _)]
      have hR : rpow (isoSeq d hd (D0 - 1)) s * (L ^ 2 * rpow (isoSeq d hd (D0 - 1)) (-s) * n) =
        n * L ^ 2 := by
        calc rpow (isoSeq d hd (D0 - 1)) s * (L ^ 2 * rpow (isoSeq d hd (D0 - 1)) (-s) * n)
            = n * L ^ 2 * (rpow (isoSeq d hd (D0 - 1)) s * rpow (isoSeq d hd (D0 - 1)) (-s)) := by
              ring
          _ = n * L ^ 2 := by rw [hcancel, mul_one]
      rw [hR] at h2
      rw [le_div_iff₀ hc1_pos]
      linarith [show rpow (isoSeq d hd (D0 - 1)) s *
        (Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ)) =
        rpow (isoSeq d hd (D0 - 1)) s * Real.sqrt (D0 : ℝ) * Real.sqrt (2 * leCamDelta α β) by ring]
    have hcomb : rpow (1 / 9 : ℝ) s * rpow (D0 : ℝ) ((4 * s + (d : ℝ)) / (2 * (d : ℝ))) ≤
        n * L ^ 2 / Real.sqrt (2 * leCamDelta α β) := by
      rw [mul_rpow (by norm_num) (rpow_pos hD0_pos _), rpow_mul hD0_pos] at hpow_a
      have hsqrt : Real.sqrt (D0 : ℝ) = rpow (D0 : ℝ) (1 / 2) := (rpow_half_eq_sqrt hD0_pos).symm
      have hprod : rpow (1 / 9 : ℝ) s * rpow (D0 : ℝ) ((4 * s + (d : ℝ)) / (2 * (d : ℝ))) =
          (rpow (1 / 9 : ℝ) s * rpow (D0 : ℝ) (2 / (d : ℝ) * s)) * Real.sqrt (D0 : ℝ) := by
        rw [hsqrt, mul_assoc, ← rpow_add hD0_pos]; congr 2; field_simp [hd_pos.ne']; ring
      rw [hprod]
      exact (mul_le_mul_of_nonneg_right hpow_a (Real.sqrt_nonneg _)).trans horacle
    have h9 : rpow (D0 : ℝ) ((4 * s + (d : ℝ)) / (2 * (d : ℝ))) ≤
        rpow 9 s * (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) := by
      have hinv : rpow 9 s * rpow (1 / 9 : ℝ) s = 1 := by
        rw [← mul_rpow (by norm_num) (by norm_num), mul_one_div_cancel (by norm_num), one_rpow]
      have hmul := mul_le_mul_of_nonneg_left hcomb (rpow_nonneg (by norm_num : (0 : ℝ) < 9) s)
      rwa [← mul_assoc, hinv, one_mul] at hmul
    have hexp_pos : 0 < 2 * (d : ℝ) / (4 * s + (d : ℝ)) := by positivity
    have hfinal := rpow_le_rpow (rpow_pos hD0_pos _) h9 hexp_pos.le
    rw [rpow_mul hD0_pos,
      mul_rpow (rpow_pos (by norm_num) s) (div_pos (mul_pos hn (sq_pos_of_pos hL)) hc1_pos),
      rpow_mul (by norm_num : (0 : ℝ) < 9)] at hfinal
    have hcancel : (4 * s + (d : ℝ)) / (2 * (d : ℝ)) * (2 * (d : ℝ) / (4 * s + (d : ℝ))) = 1 := by
      field_simp [hd_pos.ne', (by linarith : 4 * s + (d : ℝ) ≠ 0)]
    rw [hcancel, rpow_one hD0_pos] at hfinal
    have h9_le : rpow 9 (s * (2 * (d : ℝ) / (4 * s + (d : ℝ)))) ≤ (3 : ℝ) ^ d := by
      have hexp_le : s * (2 * (d : ℝ) / (4 * s + (d : ℝ))) ≤ (d : ℝ) / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      calc rpow 9 (s * (2 * (d : ℝ) / (4 * s + (d : ℝ))))
          ≤ rpow 9 ((d : ℝ) / 2) := rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = rpow (rpow 3 2) ((d : ℝ) / 2) := by rw [rpow_two (by norm_num)]; norm_num
        _ = rpow 3 (d : ℝ) := by rw [rpow_mul (by norm_num)]; congr 1; ring
        _ = (3 : ℝ) ^ d := rpow_natCast (by norm_num) d
    exact hfinal.trans
      (mul_le_mul_of_nonneg_right h9_le
      (rpow_nonneg (div_pos (mul_pos hn (sq_pos_of_pos hL)) hc1_pos) _))
  have hm0_le : (m0 : ℝ) + 2 ≤
    B_m * (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) := by
    have hlogD : rlog2 (D0 : ℝ) ≤ (d : ℝ) * rlog2 3 +
        (2 * (d : ℝ) / (4 * s + (d : ℝ))) * rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) := by
      calc rlog2 (D0 : ℝ)
          ≤ rlog2 ((3 : ℝ) ^ d *
            rpow (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) (2 * (d : ℝ) / (4 * s + (d : ℝ)))) :=
            rlog2_mono hD0_pos hD0_pow
        _ = rlog2 ((3 : ℝ) ^ d) +
          rlog2 (rpow (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) (2 *
          (d : ℝ) / (4 * s + (d : ℝ)))) :=
            rlog2_mul (by positivity) (rpow_pos (div_pos (mul_pos hn (sq_pos_of_pos hL)) hc1_pos) _)
        _ = (d : ℝ) * rlog2 3 +
          (2 * (d : ℝ) / (4 * s + (d : ℝ))) * rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) :=
          by
            rw [rlog2_rpow (div_pos (mul_pos hn (sq_pos_of_pos hL)) hc1_pos)]; unfold rlog2;
              rw [rlog_pow (by norm_num) d]; ring
    have hfrac_le2 : 2 * (d : ℝ) / (4 * s + (d : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_split : rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤
        max 0 (rlog (n * L ^ 2)) / rlog 2 + max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β))) := by
      rw [div_eq_mul_inv, rlog2_mul (mul_pos hn (sq_pos_of_pos hL)) (inv_pos.mpr hc1_pos),
        ← one_div]
      exact add_le_add (div_le_div_of_nonneg_right (le_max_right _ _) rlog_two_pos.le)
        (le_max_right _ _)
    have hmul_le : (2 * (d : ℝ) / (4 * s + (d : ℝ))) *
      rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤
        (2 / rlog 2) * ((d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) +
        2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β))) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_split (by
        positivity : 0 ≤ 2 * (d : ℝ) / (4 * s + (d : ℝ)))
      have h2 : (2 * (d : ℝ) / (4 * s + (d : ℝ))) *
        max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β))) ≤
          2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β))) :=
        mul_le_mul_of_nonneg_right hfrac_le2 (le_max_left _ _)
      linarith [show (2 * (d : ℝ) / (4 * s + (d : ℝ))) * (max 0 (rlog (n * L ^ 2)) / rlog 2) =
        (2 / rlog 2) * ((d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) by ring]
    have hm0_lt : (m0 : ℝ) < rlog2 (D0 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (rlog_nonneg hD0_ge1R) rlog_two_pos.le)
    have hXnn : 0 ≤ (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)) :=
      div_nonneg (mul_nonneg hd_pos.le (le_max_left _ _)) (by linarith)
    have hlog3 : 0 ≤ (d : ℝ) * rlog2 3 :=
      mul_nonneg hd_pos.le (div_nonneg (rlog_nonneg (by norm_num)) rlog_two_pos.le)
    have hmax_r : 0 ≤ max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β))) := le_max_left _ _
    have h2r : 0 ≤ 2 / rlog 2 := div_nonneg (by norm_num) rlog_two_pos.le
    have hprod_nn : 0 ≤
      (5 + (d : ℝ) * rlog2 3 + 2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β)))) *
        ((d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) := mul_nonneg (by linarith) hXnn
    dsimp only [B_m]
    linarith [show (5 + (d : ℝ) * rlog2 3 + 2 / rlog 2 +
      2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β)))) *
        (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) =
        5 + (d : ℝ) * rlog2 3 + 2 / rlog 2 +
          2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β))) +
        (2 / rlog 2) * ((d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) +
        (5 + (d : ℝ) * rlog2 3 + 2 * max 0 (rlog2 (1 / Real.sqrt (2 * leCamDelta α β)))) *
          ((d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) by ring]
  have h1 := teleThresh_le_log hα0 m0
  have hXnn : 0 ≤ (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)) :=
    div_nonneg (mul_nonneg hd_pos.le (le_max_left _ _)) (by linarith)
  have h2 := rlog_le_rlog (by positivity : 0 < (m0 : ℝ) + 2) hm0_le
  rw [rlog_mul (by linarith) (by linarith)] at h2
  have hlog_nn : 0 ≤ rlog (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) :=
    rlog_nonneg (by linarith)
  have hC1_ge2 : 2 ≤ C1_d := by dsimp only [C1_d]; linarith [rlog_nonneg hBm_ge1]
  have hmul2 : 2 * rlog (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) ≤
      C1_d * rlog (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) :=
    mul_le_mul_of_nonneg_right hC1_ge2 hlog_nn
  have hexp : C1_d * (1 + rlog (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)))) =
      C1_d + C1_d * rlog (1 + (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ))) := by ring
  dsimp only [C1_d] at hexp ⊢; linarith

/-- Helper for L7.3 Case 3: spectral ratio `(isoSeq D0 / isoSeq D1)^s ≤ e^2 * t^{2s / (4s + d)}`. -/
lemma zd_bootstrap_case3_spec_ratio {d : ℕ} (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (ht1 : 1 < t)
    {D0 D1 : ℕ} (hD0_1 : 1 ≤ D0) (hD1_ge5 : 5 ≤ D1) (hD1_le_D0 : D1 ≤ D0)
    (hD1_ge_Cd : ((5 * (d : ℝ)) ^ d) * (max 1 s) ^ d ≤ (D1 : ℝ))
    (hD1_ge_t : (D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ))) ≤ (D1 : ℝ)) :
    rpow (isoSeq d hd D0 / isoSeq d hd D1) s ≤ rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  have hD0_pos : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast (by omega : 0 < D0)
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast (by omega : 0 < D1)
  have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j =>
    lt_of_lt_of_le zero_lt_one (isoSeq_zero d hd ▸ isoSeq_mono d hd (Nat.zero_le j))
  let R0 := Real.sqrt (isoSeq d hd D0 - 1)
  let R1 := Real.sqrt (isoSeq d hd D1 - 1)
  have h1D0 : 1 ≤ isoSeq d hd D0 := by
    rw [← isoSeq_zero d hd]; exact isoSeq_mono d hd (Nat.zero_le D0)
  have h1D1 : 1 ≤ isoSeq d hd D1 := by
    rw [← isoSeq_zero d hd]; exact isoSeq_mono d hd (Nat.zero_le D1)
  have hR0_sq : R0 ^ 2 = isoSeq d hd D0 - 1 := Real.sq_sqrt (by linarith)
  have hR1_sq : R1 ^ 2 = isoSeq d hd D1 - 1 := Real.sq_sqrt (by linarith)
  have hR1_le_R0 : R1 ≤ R0 := Real.sqrt_le_sqrt (by linarith [isoSeq_mono d hd hD1_le_D0])
  have h3R1 : (5 * (d : ℝ) * max 1 s) ≤ 3 * R1 := by
    have hsand := (isoSeq_sandwich hd (show 1 ≤ D1 + 1 by omega)).2.2 (by omega)
    simp only [Nat.add_sub_cancel] at hsand
    have h1 : (5 * (d : ℝ) * max 1 s) ^ d ≤ (3 * R1) ^ d := by
      calc (5 * (d : ℝ) * max 1 s) ^ d = ((5 * (d : ℝ)) ^ d) * (max 1 s) ^ d := mul_pow _ _ d
        _ ≤ (D1 : ℝ) := hD1_ge_Cd
        _ ≤ ((D1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ D1
        _ ≤ (3 * R1) ^ d := hsand
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by omega : d ≠ 0)
    linarith
  have hsd_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hd_pos.le hd1
    calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt this
      _ = (d : ℝ) := Real.sqrt_sq hd_pos.le
  have hR1_pos : 0 < R1 := by
    have : 0 < 5 * (d : ℝ) * max 1 s :=
      mul_pos (mul_pos (by norm_num) hd_pos) (lt_of_lt_of_le zero_lt_one (le_max_left 1 s))
    linarith
  let ε1 : ℝ := (Real.sqrt (d : ℝ) / 2) / R1
  have hε1_pos : 0 < ε1 := div_pos (div_pos (Real.sqrt_pos.mpr hd_pos) (by norm_num)) hR1_pos
  have hε1_le : ε1 ≤ 1 / (3 * max 1 s) := by
    dsimp only [ε1]
    have hmax_pos : 0 < max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left 1 s)
    rw [div_le_div_iff₀ hR1_pos (mul_pos (by norm_num) hmax_pos), one_mul]
    have h1 : (Real.sqrt (d : ℝ) / 2) * (3 * max 1 s) ≤ (3 / 2 : ℝ) * ((d : ℝ) * max 1 s) := by
      have := mul_le_mul_of_nonneg_right hsd_le_d (mul_nonneg (by
        norm_num : (0 : ℝ) ≤ 3 / 2) hmax_pos.le)
      linarith [show (Real.sqrt (d : ℝ) / 2) * (3 * max 1 s) =
        Real.sqrt (d : ℝ) * ((3 / 2 : ℝ) * max 1 s) by ring,
        show (3 / 2 : ℝ) * ((d : ℝ) * max 1 s) = (d : ℝ) * ((3 / 2 : ℝ) * max 1 s) by ring]
    have h2 : (3 / 2 : ℝ) * ((d : ℝ) * max 1 s) ≤ (5 / 3 : ℝ) * ((d : ℝ) * max 1 s) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hd_pos.le hmax_pos.le)
    linarith
  have hε1_le13 : ε1 ≤ 1 / 3 :=
    hε1_le.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by
    linarith [le_max_left 1 s]))
  have hR1_gt_sd : Real.sqrt (d : ℝ) / 2 < R1 := by
    have := (div_le_iff₀ hR1_pos).mp hε1_le13; linarith
  have hR0_gt_sd : Real.sqrt (d : ℝ) / 2 < R0 := lt_of_lt_of_le hR1_gt_sd hR1_le_R0
  have hrat := latBall_ratio_le hd hR0_gt_sd (Real.sqrt_nonneg (isoSeq d hd D1 - 1))
  have hN1 : (D1 : ℝ) ≤ ((latBall d R1).card : ℝ) := by
    have hidx := index_succ_le_latBall_card hd D1
    change D1 + 1 ≤ (latBall d R1).card at hidx
    have : D1 ≤ (latBall d R1).card := by omega
    exact_mod_cast this
  have hN0 : ((latBallOpen d R0).card : ℝ) ≤ (D0 : ℝ) := by
    have := latBallOpen_card_le_index hd D0 (lt_of_lt_of_le hR1_pos hR1_le_R0)
    exact_mod_cast this
  have hR1sd_pos : 0 < R1 + Real.sqrt (d : ℝ) / 2 :=
    add_pos hR1_pos (div_pos (Real.sqrt_pos.mpr hd_pos) (by norm_num))
  have hpow_le : (D1 : ℝ) * (R0 - Real.sqrt (d : ℝ) / 2) ^ d ≤
      (D0 : ℝ) * (R1 + Real.sqrt (d : ℝ) / 2) ^ d := by
    calc (D1 : ℝ) * (R0 - Real.sqrt (d : ℝ) / 2) ^ d
        ≤ ((latBall d R1).card : ℝ) * (R0 - Real.sqrt (d : ℝ) / 2) ^ d :=
          mul_le_mul_of_nonneg_right hN1 (pow_nonneg (sub_nonneg.mpr hR0_gt_sd.le) d)
      _ ≤ ((latBallOpen d R0).card : ℝ) * (R1 + Real.sqrt (d : ℝ) / 2) ^ d := hrat
      _ ≤ (D0 : ℝ) * (R1 + Real.sqrt (d : ℝ) / 2) ^ d :=
          mul_le_mul_of_nonneg_right hN0 (pow_nonneg hR1sd_pos.le d)
  have hdiv_pow : ((R0 - Real.sqrt (d : ℝ) / 2) / (R1 + Real.sqrt (d : ℝ) / 2)) ^ d ≤
    (D0 : ℝ) / (D1 : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hR1sd_pos d) hD1_pos]
    linarith
  have hroot_le : (R0 - Real.sqrt (d : ℝ) / 2) / (R1 + Real.sqrt (d : ℝ) / 2) ≤
      rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ)) := by
    have hq_pos : 0 < (R0 - Real.sqrt (d : ℝ) / 2) / (R1 + Real.sqrt (d : ℝ) / 2) :=
      div_pos (sub_pos.mpr hR0_gt_sd) hR1sd_pos
    calc (R0 - Real.sqrt (d : ℝ) / 2) / (R1 + Real.sqrt (d : ℝ) / 2)
        = rpow (((R0 - Real.sqrt (d : ℝ) / 2) / (R1 + Real.sqrt (d : ℝ) / 2)) ^ d) (1 / (d : ℝ)) :=
          by
          rw [← rpow_natCast hq_pos d, rpow_mul hq_pos, mul_one_div_cancel hd_pos.ne',
            rpow_one hq_pos]
      _ ≤ rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ)) :=
          rpow_le_rpow (pow_pos hq_pos d) hdiv_pow (div_nonneg zero_le_one hd_pos.le)
  have hR01 : R0 / R1 ≤ rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ)) * (1 + 3 * ε1) := by
    have hsd_eq : Real.sqrt (d : ℝ) / 2 = ε1 * R1 := by dsimp only [ε1]; field_simp [hR1_pos.ne']
    have hlo : (1 - ε1) * R0 ≤ R0 - Real.sqrt (d : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hR1_le_R0 hε1_pos.le
      linarith
    have hhi : R1 + Real.sqrt (d : ℝ) / 2 = (1 + ε1) * R1 := by linarith
    have hfrac : ((1 - ε1) / (1 + ε1)) * (R0 / R1) ≤
        (R0 - Real.sqrt (d : ℝ) / 2) / (R1 + Real.sqrt (d : ℝ) / 2) := by
      rw [hhi]
      have heq : (1 - ε1) / (1 + ε1) * (R0 / R1) = ((1 - ε1) * R0) / ((1 + ε1) * R1) := by
        field_simp [(by linarith : 1 + ε1 ≠ 0), hR1_pos.ne']
      rw [heq]; exact div_le_div_of_nonneg_right hlo (mul_nonneg (by linarith) hR1_pos.le)
    have hstep := hfrac.trans hroot_le
    have hinv : (1 + ε1) / (1 - ε1) ≤ 1 + 3 * ε1 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : 3 * ε1 ^ 2 ≤ ε1 := by
        have := mul_le_mul_of_nonneg_left hε1_le13 (mul_nonneg (by
          norm_num : (0 : ℝ) ≤ 3) hε1_pos.le)
        linarith [show 3 * ε1 * ε1 = 3 * ε1 ^ 2 by ring, show 3 * ε1 * (1 / 3) = ε1 by ring]
      linarith [show (1 + 3 * ε1) * (1 - ε1) = 1 + 2 * ε1 - 3 * ε1 ^ 2 by ring]
    have hmul :=
      mul_le_mul_of_nonneg_left hstep (div_nonneg (by linarith : 0 ≤ 1 + ε1) (by
      linarith : 0 ≤ 1 - ε1))
    have hcancel : (1 + ε1) / (1 - ε1) * ((1 - ε1) / (1 + ε1) * (R0 / R1)) = R0 / R1 := by
      field_simp [(by linarith : 1 - ε1 ≠ 0), (by linarith : 1 + ε1 ≠ 0)]
    rw [hcancel] at hmul
    calc R0 / R1 ≤ (1 + ε1) / (1 - ε1) * rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ)) := hmul
      _ ≤ (1 + 3 * ε1) * rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv (rpow_nonneg (div_pos hD0_pos hD1_pos) _)
      _ = rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ)) * (1 + 3 * ε1) := mul_comm _ _
  have ha_le_R : isoSeq d hd D0 / isoSeq d hd D1 ≤ (R0 / R1) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (ha_pos D1) (sq_pos_of_pos hR1_pos)]
    have hR0_eq : isoSeq d hd D0 = 1 + R0 ^ 2 := by linarith
    have hR1_eq : isoSeq d hd D1 = 1 + R1 ^ 2 := by linarith
    rw [hR0_eq, hR1_eq]
    have : R1 ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR1_le_R0 2
    linarith [show (1 + R0 ^ 2) * R1 ^ 2 - R0 ^ 2 * (1 + R1 ^ 2) = R1 ^ 2 - R0 ^ 2 by ring]
  have hD01_le : (D0 : ℝ) / (D1 : ℝ) ≤ rpow t ((d : ℝ) / (4 * s + (d : ℝ))) := by
    rw [div_le_iff₀ hD1_pos]
    have := mul_le_mul_of_nonneg_right hD1_ge_t (rpow_nonneg ht_pos ((d : ℝ) / (4 * s + (d : ℝ))))
    rw [mul_assoc, ← rpow_add ht_pos, neg_div, neg_add_cancel, rpow_zero ht_pos, mul_one] at this
    linarith
  have hpow_bound : rpow (R0 / R1) (2 * s) ≤ rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) := by
    have h1 := rpow_le_rpow (div_pos (lt_of_lt_of_le hR1_pos hR1_le_R0) hR1_pos) hR01 (by
      linarith : 0 ≤ 2 * s)
    rw [mul_rpow (rpow_pos (div_pos hD0_pos hD1_pos) _) (by
      linarith), rpow_mul (div_pos hD0_pos hD1_pos)] at h1
    have hterm1 : rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ) * (2 * s)) ≤
      rpow t (2 * s / (4 * s + (d : ℝ))) := by
      calc rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ) * (2 * s))
          ≤ rpow (rpow t ((d : ℝ) / (4 * s + (d : ℝ)))) (1 / (d : ℝ) * (2 * s)) :=
            rpow_le_rpow (div_pos hD0_pos hD1_pos) hD01_le
              (mul_nonneg (div_nonneg zero_le_one hd_pos.le) (by linarith))
        _ = rpow t (2 * s / (4 * s + (d : ℝ))) := by
            rw [rpow_mul ht_pos]; congr 1; field_simp [hd_pos.ne']
    have hterm2 : rpow (1 + 3 * ε1) (2 * s) ≤ rexp 2 := by
      calc rpow (1 + 3 * ε1) (2 * s)
          ≤ rpow (rexp (3 * ε1)) (2 * s) :=
            rpow_le_rpow (by linarith) (by linarith [add_one_le_rexp (3 * ε1)]) (by linarith)
        _ = rexp (6 * s * ε1) := by rw [rpow_of_pos (rexp_pos _), rlog_rexp]; congr 1; ring
        _ ≤ rexp 2 := by
            apply rexp_mono
            have hmax_pos : 0 < max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left 1 s)
            have h6 : ε1 * (3 * max 1 s) ≤ 1 :=
              (le_div_iff₀ (mul_pos (by norm_num) hmax_pos)).mp hε1_le
            have hs_le : 6 * s * ε1 ≤ 2 * (ε1 * (3 * max 1 s)) := by
              have := mul_le_mul_of_nonneg_right (le_max_right 1 s) (mul_nonneg (by
                norm_num : (0 : ℝ) ≤ 6) hε1_pos.le)
              linarith [show 6 * s * ε1 = s * (6 * ε1) by ring,
                show 2 * (ε1 * (3 * max 1 s)) = max 1 s * (6 * ε1) by ring]
            linarith
    calc rpow (R0 / R1) (2 * s)
        ≤ rpow ((D0 : ℝ) / (D1 : ℝ)) (1 / (d : ℝ) * (2 * s)) * rpow (1 + 3 * ε1) (2 * s) := h1
      _ ≤ rpow t (2 * s / (4 * s + (d : ℝ))) * rexp 2 :=
          mul_le_mul hterm1 hterm2 (rpow_nonneg (by linarith) _) (rpow_nonneg ht_pos _)
      _ = rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) := mul_comm _ _
  calc rpow (isoSeq d hd D0 / isoSeq d hd D1) s
      ≤ rpow ((R0 / R1) ^ 2) s := rpow_le_rpow (div_pos (ha_pos D0) (ha_pos D1)) ha_le_R hs.le
    _ = rpow (R0 / R1) (2 * s) := by
        rw [← rpow_two (div_pos (lt_of_lt_of_le hR1_pos hR1_le_R0) hR1_pos),
          rpow_mul (div_pos (lt_of_lt_of_le hR1_pos hR1_le_R0) hR1_pos)]
    _ ≤ rexp 2 * rpow t (2 * s / (4 * s + (d : ℝ))) := hpow_bound

/-- Helper for L7.3 Case 2: self-bounding bootstrap `t ≤ Tboot`. -/
lemma zd_bootstrap_case2_tboot {α : ℝ} (hα0 : 0 < α) {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    {D0 : ℕ} (hD0_1 : 1 ≤ D0)
    (hte : rexp 1 < teleThresh α (Nat.ceil (rlog2 (D0 : ℝ))))
    (hsd_lt : s < (d : ℝ) * rlog (teleThresh α (Nat.ceil (rlog2 (D0 : ℝ)))))
    (hcase2 : (Nat.ceil ((D0 : ℝ) * rpow (max 1 (teleThresh α (Nat.ceil (rlog2 (D0 : ℝ)))))
      (-(d : ℝ) / (4 * s + (d : ℝ)))) : ℝ) < ((5 * (d : ℝ)) ^ d) * (max 1 s) ^ d) :
    teleThresh α (Nat.ceil (rlog2 (D0 : ℝ))) ≤
      2 * rlog (1 / α) +
        4 * rlog (3 + rlog2 (((5 * (d : ℝ)) ^ d) * (d : ℝ) ^ d) + 2 * (d : ℝ) + 2) + 8 * rlog 2 :=
        by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD0_pos : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast (by omega : 0 < D0)
  let Cd' : ℝ := (5 * (d : ℝ)) ^ d
  have hCd'_ge5 : 5 ≤ Cd' := by
    have h1 : (5 : ℝ) ≤ 5 * (d : ℝ) := by linarith
    exact h1.trans (le_self_pow₀ (by linarith) (by omega : d ≠ 0))
  let Ud : ℝ := 3 + rlog2 (Cd' * (d : ℝ) ^ d)
  have hUd_pos : 3 ≤ Ud := by
    have hge1 : 1 ≤ Cd' * (d : ℝ) ^ d := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ d := one_le_pow₀ hd1
      exact le_trans (by linarith : (1 : ℝ) ≤ Cd') (le_mul_of_one_le_right (by linarith) this)
    have hnn : 0 ≤ rlog2 (Cd' * (d : ℝ) ^ d) := div_nonneg (rlog_nonneg hge1) rlog_two_pos.le
    dsimp only [Ud]; linarith
  let m0 : ℕ := Nat.ceil (rlog2 (D0 : ℝ))
  let t : ℝ := teleThresh α m0
  have ht1 : 1 < t := lt_trans (lt_trans (by norm_num : (1 : ℝ) < 2) two_lt_rexp_one) hte
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  have hmaxt : max 1 t = t := max_eq_right ht1.le
  let D1 : ℕ := Nat.ceil ((D0 : ℝ) * rpow (max 1 t) (-(d : ℝ) / (4 * s + (d : ℝ))))
  have hs_le_dt : max 1 s ≤ (d : ℝ) * t := by
    have hlt_t : rlog t ≤ t := by linarith [rlog_le_sub_one ht_pos]
    have h1dt : 1 ≤ (d : ℝ) * t := le_trans hd1 (le_mul_of_one_le_right hd_pos.le ht1.le)
    exact max_le h1dt (hsd_lt.le.trans (mul_le_mul_of_nonneg_left hlt_t hd_pos.le))
  have hD0_le_boot : (D0 : ℝ) ≤ Cd' * (d : ℝ) ^ d * t ^ (d + 1) := by
    have hD1_ge : (D0 : ℝ) * rpow t (-(d : ℝ) / (4 * s + (d : ℝ))) ≤ (D1 : ℝ) := by
      dsimp only [D1]; rw [hmaxt]; exact Nat.le_ceil _
    have h1 : (D0 : ℝ) ≤ (D1 : ℝ) * rpow t ((d : ℝ) / (4 * s + (d : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hD1_ge (rpow_nonneg ht_pos ((d : ℝ) / (4 * s + (d : ℝ))))
      rw [mul_assoc, ← rpow_add ht_pos, neg_div, neg_add_cancel, rpow_zero ht_pos, mul_one] at this
      exact this
    have hpow_le : rpow t ((d : ℝ) / (4 * s + (d : ℝ))) ≤ t := by
      have hexp : (d : ℝ) / (4 * s + (d : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact (rpow_le_rpow_of_exponent_le ht1.le hexp).trans_eq (rpow_one ht_pos)
    have hD1_le : (D1 : ℝ) ≤ Cd' * ((d : ℝ) * t) ^ d :=
      hcase2.le.trans
        (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 s)) hs_le_dt d) (by linarith))
    calc (D0 : ℝ) ≤ (D1 : ℝ) * t :=
      h1.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg D1))
      _ ≤ (Cd' * ((d : ℝ) * t) ^ d) * t := mul_le_mul_of_nonneg_right hD1_le ht_pos.le
      _ = Cd' * (d : ℝ) ^ d * t ^ (d + 1) := by rw [mul_pow, pow_succ]; ring
  have hm0_le : (m0 : ℝ) + 2 ≤ (Ud + 2 * (d : ℝ) + 2) * t := by
    have hlogD : rlog2 (D0 : ℝ) ≤ rlog2 (Cd' * (d : ℝ) ^ d) + ((d + 1 : ℕ) : ℝ) * rlog2 t := by
      calc rlog2 (D0 : ℝ)
          ≤ rlog2 (Cd' * (d : ℝ) ^ d * t ^ (d + 1)) := rlog2_mono hD0_pos hD0_le_boot
        _ = rlog2 (Cd' * (d : ℝ) ^ d) + rlog2 (t ^ (d + 1)) :=
            rlog2_mul (mul_pos (by linarith) (pow_pos hd_pos d)) (pow_pos ht_pos _)
        _ = rlog2 (Cd' * (d : ℝ) ^ d) + ((d + 1 : ℕ) : ℝ) * rlog2 t := by
            unfold rlog2; rw [rlog_pow ht_pos (d + 1)]; ring
    have hl2_le : rlog2 t ≤ 2 * t := by
      unfold rlog2
      have h2 : (1 / 2 : ℝ) ≤ rlog 2 := by
        have := rlog_one_add_ge_half (x := 1) zero_le_one le_rfl
        norm_num at this; exact this
      rw [div_le_iff₀ rlog_two_pos]
      have hlt_t : rlog t ≤ t := by linarith [rlog_le_sub_one ht_pos]
      have ht_le : t ≤ (2 * t) * rlog 2 := by
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht_pos.le)
        linarith
      linarith
    have hm0_lt : (m0 : ℝ) < rlog2 (D0 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (rlog_nonneg (show (1 : ℝ) ≤
        (D0 : ℝ) by exact_mod_cast hD0_1)) rlog_two_pos.le)
    push_cast at hlogD
    have hUd_t : Ud ≤ Ud * t := le_mul_of_one_le_right (by linarith) ht1.le
    have hd1_mul : ((d : ℝ) + 1) * rlog2 t ≤ ((d : ℝ) + 1) * (2 * t) :=
      mul_le_mul_of_nonneg_left hl2_le (by linarith)
    dsimp only [Ud] at hUd_t ⊢
    linarith [show (3 + rlog2 (Cd' * (d : ℝ) ^ d) + 2 * (d : ℝ) + 2) * t =
      (3 + rlog2 (Cd' * (d : ℝ) ^ d)) * t + ((d : ℝ) + 1) * (2 * t) by ring]
  have h1 := teleThresh_le_log hα0 m0
  have h2 := rlog_le_rlog (by positivity : 0 < (m0 : ℝ) + 2) hm0_le
  rw [rlog_mul (by linarith) ht_pos] at h2
  have h2logt : 2 * rlog t ≤ t / 2 + 4 * rlog 2 := by
    have := rlog_le_sub_one (div_pos ht_pos (by norm_num : (0 : ℝ) < 4))
    rw [rlog_div ht_pos (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, rlog_pow (by
      norm_num) 2] at this
    push_cast at this; linarith
  dsimp only [t, Ud] at h1 h2 h2logt ⊢; linarith


end IsotropicNoncompact
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
