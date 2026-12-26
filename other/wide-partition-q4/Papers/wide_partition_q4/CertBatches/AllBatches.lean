module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4
Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four
Distinct Part Sizes",
Hexagon 2612.01997v1 (2026), https://hexagonmath.org/2612.01997v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03
-/

public import Papers.wide_partition_q4.CertCore
public import Papers.wide_partition_q4.CertBatches.Rect32Table
public import Papers.wide_partition_q4.CertBatches.ConstAndOffDiagBatch
public import Papers.wide_partition_q4.CertBatches.Rect32Batch0
public import Papers.wide_partition_q4.CertBatches.Rect32Batch1
public import Papers.wide_partition_q4.CertBatches.Rect32Batch2
public import Papers.wide_partition_q4.CertBatches.Rect32Batch3
public import Papers.wide_partition_q4.CertBatches.Rect32Batch4
public import Papers.wide_partition_q4.CertBatches.Rect32Batch5
public import Papers.wide_partition_q4.CertBatches.Rect32Batch6
public import Papers.wide_partition_q4.CertBatches.Rect32Batch7
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch00
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch01
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch02
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch03
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch04
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch05
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch06
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch07
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch08
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch09
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch10
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch11
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch12
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch13
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch14
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch15
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch16
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch17
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch18
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch19
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch20
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch21
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch22
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch23
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch24
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch25
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch26
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch27
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch28
public import Papers.wide_partition_q4.CertBatches.HoffmanBatch29

/-!
# Certificate Batch `AllBatches`

Pure-kernel `rfl`-verified `q = 4` Hoffman/rectangle certificate batch for Hexagon `2612.01997v1`.
-/

namespace Papers.wide_partition_q4

@[expose] public section

namespace WidePartitionQ4.Cert

theorem all_rect32_ok (idx : Nat) (f : Form) (hf : rect32Form idx = some f) :
    ∃ (isSq2 : Bool) (xi yi zi : Nat) (cs : List (List (List SubCert))),
      rect32Meta idx = some (isSq2, xi, yi, zi) ∧ checkRectBranch f isSq2 xi yi zi cs = true := by
  match idx with
  | 0 => cases hf; exact ⟨true, 2, 1, 3, rect32Cert0, rfl, rect32_ok_0⟩
  | 1 => cases hf; exact ⟨true, 3, 1, 2, rect32Cert1, rfl, rect32_ok_1⟩
  | 2 => cases hf; exact ⟨true, 1, 2, 3, rect32Cert2, rfl, rect32_ok_2⟩
  | 3 => cases hf; exact ⟨true, 1, 2, 3, rect32Cert3, rfl, rect32_ok_3⟩
  | 4 => cases hf; exact ⟨true, 3, 2, 1, rect32Cert4, rfl, rect32_ok_4⟩
  | 5 => cases hf; exact ⟨true, 3, 2, 1, rect32Cert5, rfl, rect32_ok_5⟩
  | 6 => cases hf; exact ⟨true, 1, 3, 2, rect32Cert6, rfl, rect32_ok_6⟩
  | 7 => cases hf; exact ⟨true, 1, 3, 2, rect32Cert7, rfl, rect32_ok_7⟩
  | 8 => cases hf; exact ⟨true, 1, 3, 2, rect32Cert8, rfl, rect32_ok_8⟩
  | 9 => cases hf; exact ⟨true, 2, 3, 1, rect32Cert9, rfl, rect32_ok_9⟩
  | 10 => cases hf; exact ⟨true, 2, 3, 1, rect32Cert10, rfl, rect32_ok_10⟩
  | 11 => cases hf; exact ⟨true, 2, 3, 1, rect32Cert11, rfl, rect32_ok_11⟩
  | 12 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert12, rfl, rect32_ok_12⟩
  | 13 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert13, rfl, rect32_ok_13⟩
  | 14 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert14, rfl, rect32_ok_14⟩
  | 15 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert15, rfl, rect32_ok_15⟩
  | 16 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert16, rfl, rect32_ok_16⟩
  | 17 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert17, rfl, rect32_ok_17⟩
  | 18 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert18, rfl, rect32_ok_18⟩
  | 19 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert19, rfl, rect32_ok_19⟩
  | 20 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert20, rfl, rect32_ok_20⟩
  | 21 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert21, rfl, rect32_ok_21⟩
  | 22 => cases hf; exact ⟨false, 1, 2, 3, rect32Cert22, rfl, rect32_ok_22⟩
  | 23 => cases hf; exact ⟨false, 1, 2, 3, rect32Cert23, rfl, rect32_ok_23⟩
  | 24 => cases hf; exact ⟨false, 1, 2, 3, rect32Cert24, rfl, rect32_ok_24⟩
  | 25 => cases hf; exact ⟨false, 3, 2, 1, rect32Cert25, rfl, rect32_ok_25⟩
  | 26 => cases hf; exact ⟨false, 3, 2, 1, rect32Cert26, rfl, rect32_ok_26⟩
  | 27 => cases hf; exact ⟨false, 3, 2, 1, rect32Cert27, rfl, rect32_ok_27⟩
  | 28 => cases hf; exact ⟨false, 1, 3, 2, rect32Cert28, rfl, rect32_ok_28⟩
  | 29 => cases hf; exact ⟨false, 1, 3, 2, rect32Cert29, rfl, rect32_ok_29⟩
  | 30 => cases hf; exact ⟨false, 2, 3, 1, rect32Cert30, rfl, rect32_ok_30⟩
  | 31 => cases hf; exact ⟨false, 2, 3, 1, rect32Cert31, rfl, rect32_ok_31⟩
  | n + 32 => simp [rect32Form] at hf

theorem all_famLeaf_ok (fam i j : Nat) (hi : i < famDim1 fam) (hj : j < famDim2 fam) :
    ∃ cs : List BranchCert, checkBranchZip rect32Form (famLeaf fam i j) cs = true := by
  match fam with
  | 0 =>
    have hd1 : famDim1 0 = 1 := rfl
    have hd2 : famDim2 0 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcertF0I0J0, hok_0_0_0⟩
  | 1 =>
    have hd1 : famDim1 1 = 1 := rfl
    have hd2 : famDim2 1 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcertF1I0J0, hok_1_0_0⟩
  | 2 =>
    have hd1 : famDim1 2 = 1 := rfl
    have hd2 : famDim2 2 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcertF2I0J0, hok_2_0_0⟩
  | 3 =>
    have hd1 : famDim1 3 = 1 := rfl
    have hd2 : famDim2 3 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcertF3I0J0, hok_3_0_0⟩
  | 4 =>
    have hd1 : famDim1 4 = 1 := rfl
    have hd2 : famDim2 4 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcertF4I0J0, hok_4_0_0⟩
  | 5 =>
    have hd1 : famDim1 5 = 1 := rfl
    have hd2 : famDim2 5 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcertF5I0J0, hok_5_0_0⟩
  | 6 =>
    have hd1 : famDim1 6 = 7 := rfl
    have hd2 : famDim2 6 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF6I0J0, hok_6_0_0⟩
    | 1 => exact ⟨hcertF6I1J0, hok_6_1_0⟩
    | 2 => exact ⟨hcertF6I2J0, hok_6_2_0⟩
    | 3 => exact ⟨hcertF6I3J0, hok_6_3_0⟩
    | 4 => exact ⟨hcertF6I4J0, hok_6_4_0⟩
    | 5 => exact ⟨hcertF6I5J0, hok_6_5_0⟩
    | 6 => exact ⟨hcertF6I6J0, hok_6_6_0⟩
    | _ + 7 => omega
  | 7 =>
    have hd1 : famDim1 7 = 5 := rfl
    have hd2 : famDim2 7 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF7I0J0, hok_7_0_0⟩
    | 1 => exact ⟨hcertF7I1J0, hok_7_1_0⟩
    | 2 => exact ⟨hcertF7I2J0, hok_7_2_0⟩
    | 3 => exact ⟨hcertF7I3J0, hok_7_3_0⟩
    | 4 => exact ⟨hcertF7I4J0, hok_7_4_0⟩
    | _ + 5 => omega
  | 8 =>
    have hd1 : famDim1 8 = 2 := rfl
    have hd2 : famDim2 8 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF8I0J0, hok_8_0_0⟩
    | 1 => exact ⟨hcertF8I1J0, hok_8_1_0⟩
    | _ + 2 => omega
  | 9 =>
    have hd1 : famDim1 9 = 9 := rfl
    have hd2 : famDim2 9 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF9I0J0, hok_9_0_0⟩
    | 1 => exact ⟨hcertF9I1J0, hok_9_1_0⟩
    | 2 => exact ⟨hcertF9I2J0, hok_9_2_0⟩
    | 3 => exact ⟨hcertF9I3J0, hok_9_3_0⟩
    | 4 => exact ⟨hcertF9I4J0, hok_9_4_0⟩
    | 5 => exact ⟨hcertF9I5J0, hok_9_5_0⟩
    | 6 => exact ⟨hcertF9I6J0, hok_9_6_0⟩
    | 7 => exact ⟨hcertF9I7J0, hok_9_7_0⟩
    | 8 => exact ⟨hcertF9I8J0, hok_9_8_0⟩
    | _ + 9 => omega
  | 10 =>
    have hd1 : famDim1 10 = 2 := rfl
    have hd2 : famDim2 10 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF10I0J0, hok_10_0_0⟩
    | 1 => exact ⟨hcertF10I1J0, hok_10_1_0⟩
    | _ + 2 => omega
  | 11 =>
    have hd1 : famDim1 11 = 9 := rfl
    have hd2 : famDim2 11 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF11I0J0, hok_11_0_0⟩
    | 1 => exact ⟨hcertF11I1J0, hok_11_1_0⟩
    | 2 => exact ⟨hcertF11I2J0, hok_11_2_0⟩
    | 3 => exact ⟨hcertF11I3J0, hok_11_3_0⟩
    | 4 => exact ⟨hcertF11I4J0, hok_11_4_0⟩
    | 5 => exact ⟨hcertF11I5J0, hok_11_5_0⟩
    | 6 => exact ⟨hcertF11I6J0, hok_11_6_0⟩
    | 7 => exact ⟨hcertF11I7J0, hok_11_7_0⟩
    | 8 => exact ⟨hcertF11I8J0, hok_11_8_0⟩
    | _ + 9 => omega
  | 12 =>
    have hd1 : famDim1 12 = 7 := rfl
    have hd2 : famDim2 12 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF12I0J0, hok_12_0_0⟩
    | 1 => exact ⟨hcertF12I1J0, hok_12_1_0⟩
    | 2 => exact ⟨hcertF12I2J0, hok_12_2_0⟩
    | 3 => exact ⟨hcertF12I3J0, hok_12_3_0⟩
    | 4 => exact ⟨hcertF12I4J0, hok_12_4_0⟩
    | 5 => exact ⟨hcertF12I5J0, hok_12_5_0⟩
    | 6 => exact ⟨hcertF12I6J0, hok_12_6_0⟩
    | _ + 7 => omega
  | 13 =>
    have hd1 : famDim1 13 = 7 := rfl
    have hd2 : famDim2 13 = 6 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF13I0J0, hok_13_0_0⟩
    | 0, 1 => exact ⟨hcertF13I0J1, hok_13_0_1⟩
    | 0, 2 => exact ⟨hcertF13I0J2, hok_13_0_2⟩
    | 0, 3 => exact ⟨hcertF13I0J3, hok_13_0_3⟩
    | 0, 4 => exact ⟨hcertF13I0J4, hok_13_0_4⟩
    | 0, 5 => exact ⟨hcertF13I0J5, hok_13_0_5⟩
    | 1, 0 => exact ⟨hcertF13I1J0, hok_13_1_0⟩
    | 1, 1 => exact ⟨hcertF13I1J1, hok_13_1_1⟩
    | 1, 2 => exact ⟨hcertF13I1J2, hok_13_1_2⟩
    | 1, 3 => exact ⟨hcertF13I1J3, hok_13_1_3⟩
    | 1, 4 => exact ⟨hcertF13I1J4, hok_13_1_4⟩
    | 1, 5 => exact ⟨hcertF13I1J5, hok_13_1_5⟩
    | 2, 0 => exact ⟨hcertF13I2J0, hok_13_2_0⟩
    | 2, 1 => exact ⟨hcertF13I2J1, hok_13_2_1⟩
    | 2, 2 => exact ⟨hcertF13I2J2, hok_13_2_2⟩
    | 2, 3 => exact ⟨hcertF13I2J3, hok_13_2_3⟩
    | 2, 4 => exact ⟨hcertF13I2J4, hok_13_2_4⟩
    | 2, 5 => exact ⟨hcertF13I2J5, hok_13_2_5⟩
    | 3, 0 => exact ⟨hcertF13I3J0, hok_13_3_0⟩
    | 3, 1 => exact ⟨hcertF13I3J1, hok_13_3_1⟩
    | 3, 2 => exact ⟨hcertF13I3J2, hok_13_3_2⟩
    | 3, 3 => exact ⟨hcertF13I3J3, hok_13_3_3⟩
    | 3, 4 => exact ⟨hcertF13I3J4, hok_13_3_4⟩
    | 3, 5 => exact ⟨hcertF13I3J5, hok_13_3_5⟩
    | 4, 0 => exact ⟨hcertF13I4J0, hok_13_4_0⟩
    | 4, 1 => exact ⟨hcertF13I4J1, hok_13_4_1⟩
    | 4, 2 => exact ⟨hcertF13I4J2, hok_13_4_2⟩
    | 4, 3 => exact ⟨hcertF13I4J3, hok_13_4_3⟩
    | 4, 4 => exact ⟨hcertF13I4J4, hok_13_4_4⟩
    | 4, 5 => exact ⟨hcertF13I4J5, hok_13_4_5⟩
    | 5, 0 => exact ⟨hcertF13I5J0, hok_13_5_0⟩
    | 5, 1 => exact ⟨hcertF13I5J1, hok_13_5_1⟩
    | 5, 2 => exact ⟨hcertF13I5J2, hok_13_5_2⟩
    | 5, 3 => exact ⟨hcertF13I5J3, hok_13_5_3⟩
    | 5, 4 => exact ⟨hcertF13I5J4, hok_13_5_4⟩
    | 5, 5 => exact ⟨hcertF13I5J5, hok_13_5_5⟩
    | 6, 0 => exact ⟨hcertF13I6J0, hok_13_6_0⟩
    | 6, 1 => exact ⟨hcertF13I6J1, hok_13_6_1⟩
    | 6, 2 => exact ⟨hcertF13I6J2, hok_13_6_2⟩
    | 6, 3 => exact ⟨hcertF13I6J3, hok_13_6_3⟩
    | 6, 4 => exact ⟨hcertF13I6J4, hok_13_6_4⟩
    | 6, 5 => exact ⟨hcertF13I6J5, hok_13_6_5⟩
    | _ + 7, _ => omega
    | _, _ + 6 => omega
  | 14 =>
    have hd1 : famDim1 14 = 7 := rfl
    have hd2 : famDim2 14 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF14I0J0, hok_14_0_0⟩
    | 0, 1 => exact ⟨hcertF14I0J1, hok_14_0_1⟩
    | 1, 0 => exact ⟨hcertF14I1J0, hok_14_1_0⟩
    | 1, 1 => exact ⟨hcertF14I1J1, hok_14_1_1⟩
    | 2, 0 => exact ⟨hcertF14I2J0, hok_14_2_0⟩
    | 2, 1 => exact ⟨hcertF14I2J1, hok_14_2_1⟩
    | 3, 0 => exact ⟨hcertF14I3J0, hok_14_3_0⟩
    | 3, 1 => exact ⟨hcertF14I3J1, hok_14_3_1⟩
    | 4, 0 => exact ⟨hcertF14I4J0, hok_14_4_0⟩
    | 4, 1 => exact ⟨hcertF14I4J1, hok_14_4_1⟩
    | 5, 0 => exact ⟨hcertF14I5J0, hok_14_5_0⟩
    | 5, 1 => exact ⟨hcertF14I5J1, hok_14_5_1⟩
    | 6, 0 => exact ⟨hcertF14I6J0, hok_14_6_0⟩
    | 6, 1 => exact ⟨hcertF14I6J1, hok_14_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 15 =>
    have hd1 : famDim1 15 = 7 := rfl
    have hd2 : famDim2 15 = 5 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF15I0J0, hok_15_0_0⟩
    | 0, 1 => exact ⟨hcertF15I0J1, hok_15_0_1⟩
    | 0, 2 => exact ⟨hcertF15I0J2, hok_15_0_2⟩
    | 0, 3 => exact ⟨hcertF15I0J3, hok_15_0_3⟩
    | 0, 4 => exact ⟨hcertF15I0J4, hok_15_0_4⟩
    | 1, 0 => exact ⟨hcertF15I1J0, hok_15_1_0⟩
    | 1, 1 => exact ⟨hcertF15I1J1, hok_15_1_1⟩
    | 1, 2 => exact ⟨hcertF15I1J2, hok_15_1_2⟩
    | 1, 3 => exact ⟨hcertF15I1J3, hok_15_1_3⟩
    | 1, 4 => exact ⟨hcertF15I1J4, hok_15_1_4⟩
    | 2, 0 => exact ⟨hcertF15I2J0, hok_15_2_0⟩
    | 2, 1 => exact ⟨hcertF15I2J1, hok_15_2_1⟩
    | 2, 2 => exact ⟨hcertF15I2J2, hok_15_2_2⟩
    | 2, 3 => exact ⟨hcertF15I2J3, hok_15_2_3⟩
    | 2, 4 => exact ⟨hcertF15I2J4, hok_15_2_4⟩
    | 3, 0 => exact ⟨hcertF15I3J0, hok_15_3_0⟩
    | 3, 1 => exact ⟨hcertF15I3J1, hok_15_3_1⟩
    | 3, 2 => exact ⟨hcertF15I3J2, hok_15_3_2⟩
    | 3, 3 => exact ⟨hcertF15I3J3, hok_15_3_3⟩
    | 3, 4 => exact ⟨hcertF15I3J4, hok_15_3_4⟩
    | 4, 0 => exact ⟨hcertF15I4J0, hok_15_4_0⟩
    | 4, 1 => exact ⟨hcertF15I4J1, hok_15_4_1⟩
    | 4, 2 => exact ⟨hcertF15I4J2, hok_15_4_2⟩
    | 4, 3 => exact ⟨hcertF15I4J3, hok_15_4_3⟩
    | 4, 4 => exact ⟨hcertF15I4J4, hok_15_4_4⟩
    | 5, 0 => exact ⟨hcertF15I5J0, hok_15_5_0⟩
    | 5, 1 => exact ⟨hcertF15I5J1, hok_15_5_1⟩
    | 5, 2 => exact ⟨hcertF15I5J2, hok_15_5_2⟩
    | 5, 3 => exact ⟨hcertF15I5J3, hok_15_5_3⟩
    | 5, 4 => exact ⟨hcertF15I5J4, hok_15_5_4⟩
    | 6, 0 => exact ⟨hcertF15I6J0, hok_15_6_0⟩
    | 6, 1 => exact ⟨hcertF15I6J1, hok_15_6_1⟩
    | 6, 2 => exact ⟨hcertF15I6J2, hok_15_6_2⟩
    | 6, 3 => exact ⟨hcertF15I6J3, hok_15_6_3⟩
    | 6, 4 => exact ⟨hcertF15I6J4, hok_15_6_4⟩
    | _ + 7, _ => omega
    | _, _ + 5 => omega
  | 16 =>
    have hd1 : famDim1 16 = 7 := rfl
    have hd2 : famDim2 16 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF16I0J0, hok_16_0_0⟩
    | 0, 1 => exact ⟨hcertF16I0J1, hok_16_0_1⟩
    | 1, 0 => exact ⟨hcertF16I1J0, hok_16_1_0⟩
    | 1, 1 => exact ⟨hcertF16I1J1, hok_16_1_1⟩
    | 2, 0 => exact ⟨hcertF16I2J0, hok_16_2_0⟩
    | 2, 1 => exact ⟨hcertF16I2J1, hok_16_2_1⟩
    | 3, 0 => exact ⟨hcertF16I3J0, hok_16_3_0⟩
    | 3, 1 => exact ⟨hcertF16I3J1, hok_16_3_1⟩
    | 4, 0 => exact ⟨hcertF16I4J0, hok_16_4_0⟩
    | 4, 1 => exact ⟨hcertF16I4J1, hok_16_4_1⟩
    | 5, 0 => exact ⟨hcertF16I5J0, hok_16_5_0⟩
    | 5, 1 => exact ⟨hcertF16I5J1, hok_16_5_1⟩
    | 6, 0 => exact ⟨hcertF16I6J0, hok_16_6_0⟩
    | 6, 1 => exact ⟨hcertF16I6J1, hok_16_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 17 =>
    have hd1 : famDim1 17 = 7 := rfl
    have hd2 : famDim2 17 = 5 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF17I0J0, hok_17_0_0⟩
    | 0, 1 => exact ⟨hcertF17I0J1, hok_17_0_1⟩
    | 0, 2 => exact ⟨hcertF17I0J2, hok_17_0_2⟩
    | 0, 3 => exact ⟨hcertF17I0J3, hok_17_0_3⟩
    | 0, 4 => exact ⟨hcertF17I0J4, hok_17_0_4⟩
    | 1, 0 => exact ⟨hcertF17I1J0, hok_17_1_0⟩
    | 1, 1 => exact ⟨hcertF17I1J1, hok_17_1_1⟩
    | 1, 2 => exact ⟨hcertF17I1J2, hok_17_1_2⟩
    | 1, 3 => exact ⟨hcertF17I1J3, hok_17_1_3⟩
    | 1, 4 => exact ⟨hcertF17I1J4, hok_17_1_4⟩
    | 2, 0 => exact ⟨hcertF17I2J0, hok_17_2_0⟩
    | 2, 1 => exact ⟨hcertF17I2J1, hok_17_2_1⟩
    | 2, 2 => exact ⟨hcertF17I2J2, hok_17_2_2⟩
    | 2, 3 => exact ⟨hcertF17I2J3, hok_17_2_3⟩
    | 2, 4 => exact ⟨hcertF17I2J4, hok_17_2_4⟩
    | 3, 0 => exact ⟨hcertF17I3J0, hok_17_3_0⟩
    | 3, 1 => exact ⟨hcertF17I3J1, hok_17_3_1⟩
    | 3, 2 => exact ⟨hcertF17I3J2, hok_17_3_2⟩
    | 3, 3 => exact ⟨hcertF17I3J3, hok_17_3_3⟩
    | 3, 4 => exact ⟨hcertF17I3J4, hok_17_3_4⟩
    | 4, 0 => exact ⟨hcertF17I4J0, hok_17_4_0⟩
    | 4, 1 => exact ⟨hcertF17I4J1, hok_17_4_1⟩
    | 4, 2 => exact ⟨hcertF17I4J2, hok_17_4_2⟩
    | 4, 3 => exact ⟨hcertF17I4J3, hok_17_4_3⟩
    | 4, 4 => exact ⟨hcertF17I4J4, hok_17_4_4⟩
    | 5, 0 => exact ⟨hcertF17I5J0, hok_17_5_0⟩
    | 5, 1 => exact ⟨hcertF17I5J1, hok_17_5_1⟩
    | 5, 2 => exact ⟨hcertF17I5J2, hok_17_5_2⟩
    | 5, 3 => exact ⟨hcertF17I5J3, hok_17_5_3⟩
    | 5, 4 => exact ⟨hcertF17I5J4, hok_17_5_4⟩
    | 6, 0 => exact ⟨hcertF17I6J0, hok_17_6_0⟩
    | 6, 1 => exact ⟨hcertF17I6J1, hok_17_6_1⟩
    | 6, 2 => exact ⟨hcertF17I6J2, hok_17_6_2⟩
    | 6, 3 => exact ⟨hcertF17I6J3, hok_17_6_3⟩
    | 6, 4 => exact ⟨hcertF17I6J4, hok_17_6_4⟩
    | _ + 7, _ => omega
    | _, _ + 5 => omega
  | 18 =>
    have hd1 : famDim1 18 = 7 := rfl
    have hd2 : famDim2 18 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF18I0J0, hok_18_0_0⟩
    | 0, 1 => exact ⟨hcertF18I0J1, hok_18_0_1⟩
    | 1, 0 => exact ⟨hcertF18I1J0, hok_18_1_0⟩
    | 1, 1 => exact ⟨hcertF18I1J1, hok_18_1_1⟩
    | 2, 0 => exact ⟨hcertF18I2J0, hok_18_2_0⟩
    | 2, 1 => exact ⟨hcertF18I2J1, hok_18_2_1⟩
    | 3, 0 => exact ⟨hcertF18I3J0, hok_18_3_0⟩
    | 3, 1 => exact ⟨hcertF18I3J1, hok_18_3_1⟩
    | 4, 0 => exact ⟨hcertF18I4J0, hok_18_4_0⟩
    | 4, 1 => exact ⟨hcertF18I4J1, hok_18_4_1⟩
    | 5, 0 => exact ⟨hcertF18I5J0, hok_18_5_0⟩
    | 5, 1 => exact ⟨hcertF18I5J1, hok_18_5_1⟩
    | 6, 0 => exact ⟨hcertF18I6J0, hok_18_6_0⟩
    | 6, 1 => exact ⟨hcertF18I6J1, hok_18_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 19 =>
    have hd1 : famDim1 19 = 7 := rfl
    have hd2 : famDim2 19 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF19I0J0, hok_19_0_0⟩
    | 1 => exact ⟨hcertF19I1J0, hok_19_1_0⟩
    | 2 => exact ⟨hcertF19I2J0, hok_19_2_0⟩
    | 3 => exact ⟨hcertF19I3J0, hok_19_3_0⟩
    | 4 => exact ⟨hcertF19I4J0, hok_19_4_0⟩
    | 5 => exact ⟨hcertF19I5J0, hok_19_5_0⟩
    | 6 => exact ⟨hcertF19I6J0, hok_19_6_0⟩
    | _ + 7 => omega
  | 20 =>
    have hd1 : famDim1 20 = 7 := rfl
    have hd2 : famDim2 20 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF20I0J0, hok_20_0_0⟩
    | 0, 1 => exact ⟨hcertF20I0J1, hok_20_0_1⟩
    | 1, 0 => exact ⟨hcertF20I1J0, hok_20_1_0⟩
    | 1, 1 => exact ⟨hcertF20I1J1, hok_20_1_1⟩
    | 2, 0 => exact ⟨hcertF20I2J0, hok_20_2_0⟩
    | 2, 1 => exact ⟨hcertF20I2J1, hok_20_2_1⟩
    | 3, 0 => exact ⟨hcertF20I3J0, hok_20_3_0⟩
    | 3, 1 => exact ⟨hcertF20I3J1, hok_20_3_1⟩
    | 4, 0 => exact ⟨hcertF20I4J0, hok_20_4_0⟩
    | 4, 1 => exact ⟨hcertF20I4J1, hok_20_4_1⟩
    | 5, 0 => exact ⟨hcertF20I5J0, hok_20_5_0⟩
    | 5, 1 => exact ⟨hcertF20I5J1, hok_20_5_1⟩
    | 6, 0 => exact ⟨hcertF20I6J0, hok_20_6_0⟩
    | 6, 1 => exact ⟨hcertF20I6J1, hok_20_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 21 =>
    have hd1 : famDim1 21 = 7 := rfl
    have hd2 : famDim2 21 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcertF21I0J0, hok_21_0_0⟩
    | 1 => exact ⟨hcertF21I1J0, hok_21_1_0⟩
    | 2 => exact ⟨hcertF21I2J0, hok_21_2_0⟩
    | 3 => exact ⟨hcertF21I3J0, hok_21_3_0⟩
    | 4 => exact ⟨hcertF21I4J0, hok_21_4_0⟩
    | 5 => exact ⟨hcertF21I5J0, hok_21_5_0⟩
    | 6 => exact ⟨hcertF21I6J0, hok_21_6_0⟩
    | _ + 7 => omega
  | 22 =>
    have hd1 : famDim1 22 = 7 := rfl
    have hd2 : famDim2 22 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF22I0J0, hok_22_0_0⟩
    | 0, 1 => exact ⟨hcertF22I0J1, hok_22_0_1⟩
    | 1, 0 => exact ⟨hcertF22I1J0, hok_22_1_0⟩
    | 1, 1 => exact ⟨hcertF22I1J1, hok_22_1_1⟩
    | 2, 0 => exact ⟨hcertF22I2J0, hok_22_2_0⟩
    | 2, 1 => exact ⟨hcertF22I2J1, hok_22_2_1⟩
    | 3, 0 => exact ⟨hcertF22I3J0, hok_22_3_0⟩
    | 3, 1 => exact ⟨hcertF22I3J1, hok_22_3_1⟩
    | 4, 0 => exact ⟨hcertF22I4J0, hok_22_4_0⟩
    | 4, 1 => exact ⟨hcertF22I4J1, hok_22_4_1⟩
    | 5, 0 => exact ⟨hcertF22I5J0, hok_22_5_0⟩
    | 5, 1 => exact ⟨hcertF22I5J1, hok_22_5_1⟩
    | 6, 0 => exact ⟨hcertF22I6J0, hok_22_6_0⟩
    | 6, 1 => exact ⟨hcertF22I6J1, hok_22_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 23 =>
    have hd1 : famDim1 23 = 7 := rfl
    have hd2 : famDim2 23 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcertF23I0J0, hok_23_0_0⟩
    | 0, 1 => exact ⟨hcertF23I0J1, hok_23_0_1⟩
    | 1, 0 => exact ⟨hcertF23I1J0, hok_23_1_0⟩
    | 1, 1 => exact ⟨hcertF23I1J1, hok_23_1_1⟩
    | 2, 0 => exact ⟨hcertF23I2J0, hok_23_2_0⟩
    | 2, 1 => exact ⟨hcertF23I2J1, hok_23_2_1⟩
    | 3, 0 => exact ⟨hcertF23I3J0, hok_23_3_0⟩
    | 3, 1 => exact ⟨hcertF23I3J1, hok_23_3_1⟩
    | 4, 0 => exact ⟨hcertF23I4J0, hok_23_4_0⟩
    | 4, 1 => exact ⟨hcertF23I4J1, hok_23_4_1⟩
    | 5, 0 => exact ⟨hcertF23I5J0, hok_23_5_0⟩
    | 5, 1 => exact ⟨hcertF23I5J1, hok_23_5_1⟩
    | 6, 0 => exact ⟨hcertF23I6J0, hok_23_6_0⟩
    | 6, 1 => exact ⟨hcertF23I6J1, hok_23_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | _ + 24 => simp [famDim1] at hi

end WidePartitionQ4.Cert

end

end Papers.wide_partition_q4
