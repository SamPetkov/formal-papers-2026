module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4 Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four Distinct Part Sizes",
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
  | 0 => cases hf; exact ⟨true, 2, 1, 3, rect32Cert_0, rfl, rect32_ok_0⟩
  | 1 => cases hf; exact ⟨true, 3, 1, 2, rect32Cert_1, rfl, rect32_ok_1⟩
  | 2 => cases hf; exact ⟨true, 1, 2, 3, rect32Cert_2, rfl, rect32_ok_2⟩
  | 3 => cases hf; exact ⟨true, 1, 2, 3, rect32Cert_3, rfl, rect32_ok_3⟩
  | 4 => cases hf; exact ⟨true, 3, 2, 1, rect32Cert_4, rfl, rect32_ok_4⟩
  | 5 => cases hf; exact ⟨true, 3, 2, 1, rect32Cert_5, rfl, rect32_ok_5⟩
  | 6 => cases hf; exact ⟨true, 1, 3, 2, rect32Cert_6, rfl, rect32_ok_6⟩
  | 7 => cases hf; exact ⟨true, 1, 3, 2, rect32Cert_7, rfl, rect32_ok_7⟩
  | 8 => cases hf; exact ⟨true, 1, 3, 2, rect32Cert_8, rfl, rect32_ok_8⟩
  | 9 => cases hf; exact ⟨true, 2, 3, 1, rect32Cert_9, rfl, rect32_ok_9⟩
  | 10 => cases hf; exact ⟨true, 2, 3, 1, rect32Cert_10, rfl, rect32_ok_10⟩
  | 11 => cases hf; exact ⟨true, 2, 3, 1, rect32Cert_11, rfl, rect32_ok_11⟩
  | 12 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert_12, rfl, rect32_ok_12⟩
  | 13 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert_13, rfl, rect32_ok_13⟩
  | 14 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert_14, rfl, rect32_ok_14⟩
  | 15 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert_15, rfl, rect32_ok_15⟩
  | 16 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert_16, rfl, rect32_ok_16⟩
  | 17 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert_17, rfl, rect32_ok_17⟩
  | 18 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert_18, rfl, rect32_ok_18⟩
  | 19 => cases hf; exact ⟨false, 2, 1, 3, rect32Cert_19, rfl, rect32_ok_19⟩
  | 20 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert_20, rfl, rect32_ok_20⟩
  | 21 => cases hf; exact ⟨false, 3, 1, 2, rect32Cert_21, rfl, rect32_ok_21⟩
  | 22 => cases hf; exact ⟨false, 1, 2, 3, rect32Cert_22, rfl, rect32_ok_22⟩
  | 23 => cases hf; exact ⟨false, 1, 2, 3, rect32Cert_23, rfl, rect32_ok_23⟩
  | 24 => cases hf; exact ⟨false, 1, 2, 3, rect32Cert_24, rfl, rect32_ok_24⟩
  | 25 => cases hf; exact ⟨false, 3, 2, 1, rect32Cert_25, rfl, rect32_ok_25⟩
  | 26 => cases hf; exact ⟨false, 3, 2, 1, rect32Cert_26, rfl, rect32_ok_26⟩
  | 27 => cases hf; exact ⟨false, 3, 2, 1, rect32Cert_27, rfl, rect32_ok_27⟩
  | 28 => cases hf; exact ⟨false, 1, 3, 2, rect32Cert_28, rfl, rect32_ok_28⟩
  | 29 => cases hf; exact ⟨false, 1, 3, 2, rect32Cert_29, rfl, rect32_ok_29⟩
  | 30 => cases hf; exact ⟨false, 2, 3, 1, rect32Cert_30, rfl, rect32_ok_30⟩
  | 31 => cases hf; exact ⟨false, 2, 3, 1, rect32Cert_31, rfl, rect32_ok_31⟩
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
    subst hi0; subst hj0; exact ⟨hcert_0_0_0, hok_0_0_0⟩
  | 1 =>
    have hd1 : famDim1 1 = 1 := rfl
    have hd2 : famDim2 1 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcert_1_0_0, hok_1_0_0⟩
  | 2 =>
    have hd1 : famDim1 2 = 1 := rfl
    have hd2 : famDim2 2 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcert_2_0_0, hok_2_0_0⟩
  | 3 =>
    have hd1 : famDim1 3 = 1 := rfl
    have hd2 : famDim2 3 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcert_3_0_0, hok_3_0_0⟩
  | 4 =>
    have hd1 : famDim1 4 = 1 := rfl
    have hd2 : famDim2 4 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcert_4_0_0, hok_4_0_0⟩
  | 5 =>
    have hd1 : famDim1 5 = 1 := rfl
    have hd2 : famDim2 5 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact ⟨hcert_5_0_0, hok_5_0_0⟩
  | 6 =>
    have hd1 : famDim1 6 = 7 := rfl
    have hd2 : famDim2 6 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_6_0_0, hok_6_0_0⟩
    | 1 => exact ⟨hcert_6_1_0, hok_6_1_0⟩
    | 2 => exact ⟨hcert_6_2_0, hok_6_2_0⟩
    | 3 => exact ⟨hcert_6_3_0, hok_6_3_0⟩
    | 4 => exact ⟨hcert_6_4_0, hok_6_4_0⟩
    | 5 => exact ⟨hcert_6_5_0, hok_6_5_0⟩
    | 6 => exact ⟨hcert_6_6_0, hok_6_6_0⟩
    | _ + 7 => omega
  | 7 =>
    have hd1 : famDim1 7 = 5 := rfl
    have hd2 : famDim2 7 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_7_0_0, hok_7_0_0⟩
    | 1 => exact ⟨hcert_7_1_0, hok_7_1_0⟩
    | 2 => exact ⟨hcert_7_2_0, hok_7_2_0⟩
    | 3 => exact ⟨hcert_7_3_0, hok_7_3_0⟩
    | 4 => exact ⟨hcert_7_4_0, hok_7_4_0⟩
    | _ + 5 => omega
  | 8 =>
    have hd1 : famDim1 8 = 2 := rfl
    have hd2 : famDim2 8 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_8_0_0, hok_8_0_0⟩
    | 1 => exact ⟨hcert_8_1_0, hok_8_1_0⟩
    | _ + 2 => omega
  | 9 =>
    have hd1 : famDim1 9 = 9 := rfl
    have hd2 : famDim2 9 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_9_0_0, hok_9_0_0⟩
    | 1 => exact ⟨hcert_9_1_0, hok_9_1_0⟩
    | 2 => exact ⟨hcert_9_2_0, hok_9_2_0⟩
    | 3 => exact ⟨hcert_9_3_0, hok_9_3_0⟩
    | 4 => exact ⟨hcert_9_4_0, hok_9_4_0⟩
    | 5 => exact ⟨hcert_9_5_0, hok_9_5_0⟩
    | 6 => exact ⟨hcert_9_6_0, hok_9_6_0⟩
    | 7 => exact ⟨hcert_9_7_0, hok_9_7_0⟩
    | 8 => exact ⟨hcert_9_8_0, hok_9_8_0⟩
    | _ + 9 => omega
  | 10 =>
    have hd1 : famDim1 10 = 2 := rfl
    have hd2 : famDim2 10 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_10_0_0, hok_10_0_0⟩
    | 1 => exact ⟨hcert_10_1_0, hok_10_1_0⟩
    | _ + 2 => omega
  | 11 =>
    have hd1 : famDim1 11 = 9 := rfl
    have hd2 : famDim2 11 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_11_0_0, hok_11_0_0⟩
    | 1 => exact ⟨hcert_11_1_0, hok_11_1_0⟩
    | 2 => exact ⟨hcert_11_2_0, hok_11_2_0⟩
    | 3 => exact ⟨hcert_11_3_0, hok_11_3_0⟩
    | 4 => exact ⟨hcert_11_4_0, hok_11_4_0⟩
    | 5 => exact ⟨hcert_11_5_0, hok_11_5_0⟩
    | 6 => exact ⟨hcert_11_6_0, hok_11_6_0⟩
    | 7 => exact ⟨hcert_11_7_0, hok_11_7_0⟩
    | 8 => exact ⟨hcert_11_8_0, hok_11_8_0⟩
    | _ + 9 => omega
  | 12 =>
    have hd1 : famDim1 12 = 7 := rfl
    have hd2 : famDim2 12 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_12_0_0, hok_12_0_0⟩
    | 1 => exact ⟨hcert_12_1_0, hok_12_1_0⟩
    | 2 => exact ⟨hcert_12_2_0, hok_12_2_0⟩
    | 3 => exact ⟨hcert_12_3_0, hok_12_3_0⟩
    | 4 => exact ⟨hcert_12_4_0, hok_12_4_0⟩
    | 5 => exact ⟨hcert_12_5_0, hok_12_5_0⟩
    | 6 => exact ⟨hcert_12_6_0, hok_12_6_0⟩
    | _ + 7 => omega
  | 13 =>
    have hd1 : famDim1 13 = 7 := rfl
    have hd2 : famDim2 13 = 6 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_13_0_0, hok_13_0_0⟩
    | 0, 1 => exact ⟨hcert_13_0_1, hok_13_0_1⟩
    | 0, 2 => exact ⟨hcert_13_0_2, hok_13_0_2⟩
    | 0, 3 => exact ⟨hcert_13_0_3, hok_13_0_3⟩
    | 0, 4 => exact ⟨hcert_13_0_4, hok_13_0_4⟩
    | 0, 5 => exact ⟨hcert_13_0_5, hok_13_0_5⟩
    | 1, 0 => exact ⟨hcert_13_1_0, hok_13_1_0⟩
    | 1, 1 => exact ⟨hcert_13_1_1, hok_13_1_1⟩
    | 1, 2 => exact ⟨hcert_13_1_2, hok_13_1_2⟩
    | 1, 3 => exact ⟨hcert_13_1_3, hok_13_1_3⟩
    | 1, 4 => exact ⟨hcert_13_1_4, hok_13_1_4⟩
    | 1, 5 => exact ⟨hcert_13_1_5, hok_13_1_5⟩
    | 2, 0 => exact ⟨hcert_13_2_0, hok_13_2_0⟩
    | 2, 1 => exact ⟨hcert_13_2_1, hok_13_2_1⟩
    | 2, 2 => exact ⟨hcert_13_2_2, hok_13_2_2⟩
    | 2, 3 => exact ⟨hcert_13_2_3, hok_13_2_3⟩
    | 2, 4 => exact ⟨hcert_13_2_4, hok_13_2_4⟩
    | 2, 5 => exact ⟨hcert_13_2_5, hok_13_2_5⟩
    | 3, 0 => exact ⟨hcert_13_3_0, hok_13_3_0⟩
    | 3, 1 => exact ⟨hcert_13_3_1, hok_13_3_1⟩
    | 3, 2 => exact ⟨hcert_13_3_2, hok_13_3_2⟩
    | 3, 3 => exact ⟨hcert_13_3_3, hok_13_3_3⟩
    | 3, 4 => exact ⟨hcert_13_3_4, hok_13_3_4⟩
    | 3, 5 => exact ⟨hcert_13_3_5, hok_13_3_5⟩
    | 4, 0 => exact ⟨hcert_13_4_0, hok_13_4_0⟩
    | 4, 1 => exact ⟨hcert_13_4_1, hok_13_4_1⟩
    | 4, 2 => exact ⟨hcert_13_4_2, hok_13_4_2⟩
    | 4, 3 => exact ⟨hcert_13_4_3, hok_13_4_3⟩
    | 4, 4 => exact ⟨hcert_13_4_4, hok_13_4_4⟩
    | 4, 5 => exact ⟨hcert_13_4_5, hok_13_4_5⟩
    | 5, 0 => exact ⟨hcert_13_5_0, hok_13_5_0⟩
    | 5, 1 => exact ⟨hcert_13_5_1, hok_13_5_1⟩
    | 5, 2 => exact ⟨hcert_13_5_2, hok_13_5_2⟩
    | 5, 3 => exact ⟨hcert_13_5_3, hok_13_5_3⟩
    | 5, 4 => exact ⟨hcert_13_5_4, hok_13_5_4⟩
    | 5, 5 => exact ⟨hcert_13_5_5, hok_13_5_5⟩
    | 6, 0 => exact ⟨hcert_13_6_0, hok_13_6_0⟩
    | 6, 1 => exact ⟨hcert_13_6_1, hok_13_6_1⟩
    | 6, 2 => exact ⟨hcert_13_6_2, hok_13_6_2⟩
    | 6, 3 => exact ⟨hcert_13_6_3, hok_13_6_3⟩
    | 6, 4 => exact ⟨hcert_13_6_4, hok_13_6_4⟩
    | 6, 5 => exact ⟨hcert_13_6_5, hok_13_6_5⟩
    | _ + 7, _ => omega
    | _, _ + 6 => omega
  | 14 =>
    have hd1 : famDim1 14 = 7 := rfl
    have hd2 : famDim2 14 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_14_0_0, hok_14_0_0⟩
    | 0, 1 => exact ⟨hcert_14_0_1, hok_14_0_1⟩
    | 1, 0 => exact ⟨hcert_14_1_0, hok_14_1_0⟩
    | 1, 1 => exact ⟨hcert_14_1_1, hok_14_1_1⟩
    | 2, 0 => exact ⟨hcert_14_2_0, hok_14_2_0⟩
    | 2, 1 => exact ⟨hcert_14_2_1, hok_14_2_1⟩
    | 3, 0 => exact ⟨hcert_14_3_0, hok_14_3_0⟩
    | 3, 1 => exact ⟨hcert_14_3_1, hok_14_3_1⟩
    | 4, 0 => exact ⟨hcert_14_4_0, hok_14_4_0⟩
    | 4, 1 => exact ⟨hcert_14_4_1, hok_14_4_1⟩
    | 5, 0 => exact ⟨hcert_14_5_0, hok_14_5_0⟩
    | 5, 1 => exact ⟨hcert_14_5_1, hok_14_5_1⟩
    | 6, 0 => exact ⟨hcert_14_6_0, hok_14_6_0⟩
    | 6, 1 => exact ⟨hcert_14_6_1, hok_14_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 15 =>
    have hd1 : famDim1 15 = 7 := rfl
    have hd2 : famDim2 15 = 5 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_15_0_0, hok_15_0_0⟩
    | 0, 1 => exact ⟨hcert_15_0_1, hok_15_0_1⟩
    | 0, 2 => exact ⟨hcert_15_0_2, hok_15_0_2⟩
    | 0, 3 => exact ⟨hcert_15_0_3, hok_15_0_3⟩
    | 0, 4 => exact ⟨hcert_15_0_4, hok_15_0_4⟩
    | 1, 0 => exact ⟨hcert_15_1_0, hok_15_1_0⟩
    | 1, 1 => exact ⟨hcert_15_1_1, hok_15_1_1⟩
    | 1, 2 => exact ⟨hcert_15_1_2, hok_15_1_2⟩
    | 1, 3 => exact ⟨hcert_15_1_3, hok_15_1_3⟩
    | 1, 4 => exact ⟨hcert_15_1_4, hok_15_1_4⟩
    | 2, 0 => exact ⟨hcert_15_2_0, hok_15_2_0⟩
    | 2, 1 => exact ⟨hcert_15_2_1, hok_15_2_1⟩
    | 2, 2 => exact ⟨hcert_15_2_2, hok_15_2_2⟩
    | 2, 3 => exact ⟨hcert_15_2_3, hok_15_2_3⟩
    | 2, 4 => exact ⟨hcert_15_2_4, hok_15_2_4⟩
    | 3, 0 => exact ⟨hcert_15_3_0, hok_15_3_0⟩
    | 3, 1 => exact ⟨hcert_15_3_1, hok_15_3_1⟩
    | 3, 2 => exact ⟨hcert_15_3_2, hok_15_3_2⟩
    | 3, 3 => exact ⟨hcert_15_3_3, hok_15_3_3⟩
    | 3, 4 => exact ⟨hcert_15_3_4, hok_15_3_4⟩
    | 4, 0 => exact ⟨hcert_15_4_0, hok_15_4_0⟩
    | 4, 1 => exact ⟨hcert_15_4_1, hok_15_4_1⟩
    | 4, 2 => exact ⟨hcert_15_4_2, hok_15_4_2⟩
    | 4, 3 => exact ⟨hcert_15_4_3, hok_15_4_3⟩
    | 4, 4 => exact ⟨hcert_15_4_4, hok_15_4_4⟩
    | 5, 0 => exact ⟨hcert_15_5_0, hok_15_5_0⟩
    | 5, 1 => exact ⟨hcert_15_5_1, hok_15_5_1⟩
    | 5, 2 => exact ⟨hcert_15_5_2, hok_15_5_2⟩
    | 5, 3 => exact ⟨hcert_15_5_3, hok_15_5_3⟩
    | 5, 4 => exact ⟨hcert_15_5_4, hok_15_5_4⟩
    | 6, 0 => exact ⟨hcert_15_6_0, hok_15_6_0⟩
    | 6, 1 => exact ⟨hcert_15_6_1, hok_15_6_1⟩
    | 6, 2 => exact ⟨hcert_15_6_2, hok_15_6_2⟩
    | 6, 3 => exact ⟨hcert_15_6_3, hok_15_6_3⟩
    | 6, 4 => exact ⟨hcert_15_6_4, hok_15_6_4⟩
    | _ + 7, _ => omega
    | _, _ + 5 => omega
  | 16 =>
    have hd1 : famDim1 16 = 7 := rfl
    have hd2 : famDim2 16 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_16_0_0, hok_16_0_0⟩
    | 0, 1 => exact ⟨hcert_16_0_1, hok_16_0_1⟩
    | 1, 0 => exact ⟨hcert_16_1_0, hok_16_1_0⟩
    | 1, 1 => exact ⟨hcert_16_1_1, hok_16_1_1⟩
    | 2, 0 => exact ⟨hcert_16_2_0, hok_16_2_0⟩
    | 2, 1 => exact ⟨hcert_16_2_1, hok_16_2_1⟩
    | 3, 0 => exact ⟨hcert_16_3_0, hok_16_3_0⟩
    | 3, 1 => exact ⟨hcert_16_3_1, hok_16_3_1⟩
    | 4, 0 => exact ⟨hcert_16_4_0, hok_16_4_0⟩
    | 4, 1 => exact ⟨hcert_16_4_1, hok_16_4_1⟩
    | 5, 0 => exact ⟨hcert_16_5_0, hok_16_5_0⟩
    | 5, 1 => exact ⟨hcert_16_5_1, hok_16_5_1⟩
    | 6, 0 => exact ⟨hcert_16_6_0, hok_16_6_0⟩
    | 6, 1 => exact ⟨hcert_16_6_1, hok_16_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 17 =>
    have hd1 : famDim1 17 = 7 := rfl
    have hd2 : famDim2 17 = 5 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_17_0_0, hok_17_0_0⟩
    | 0, 1 => exact ⟨hcert_17_0_1, hok_17_0_1⟩
    | 0, 2 => exact ⟨hcert_17_0_2, hok_17_0_2⟩
    | 0, 3 => exact ⟨hcert_17_0_3, hok_17_0_3⟩
    | 0, 4 => exact ⟨hcert_17_0_4, hok_17_0_4⟩
    | 1, 0 => exact ⟨hcert_17_1_0, hok_17_1_0⟩
    | 1, 1 => exact ⟨hcert_17_1_1, hok_17_1_1⟩
    | 1, 2 => exact ⟨hcert_17_1_2, hok_17_1_2⟩
    | 1, 3 => exact ⟨hcert_17_1_3, hok_17_1_3⟩
    | 1, 4 => exact ⟨hcert_17_1_4, hok_17_1_4⟩
    | 2, 0 => exact ⟨hcert_17_2_0, hok_17_2_0⟩
    | 2, 1 => exact ⟨hcert_17_2_1, hok_17_2_1⟩
    | 2, 2 => exact ⟨hcert_17_2_2, hok_17_2_2⟩
    | 2, 3 => exact ⟨hcert_17_2_3, hok_17_2_3⟩
    | 2, 4 => exact ⟨hcert_17_2_4, hok_17_2_4⟩
    | 3, 0 => exact ⟨hcert_17_3_0, hok_17_3_0⟩
    | 3, 1 => exact ⟨hcert_17_3_1, hok_17_3_1⟩
    | 3, 2 => exact ⟨hcert_17_3_2, hok_17_3_2⟩
    | 3, 3 => exact ⟨hcert_17_3_3, hok_17_3_3⟩
    | 3, 4 => exact ⟨hcert_17_3_4, hok_17_3_4⟩
    | 4, 0 => exact ⟨hcert_17_4_0, hok_17_4_0⟩
    | 4, 1 => exact ⟨hcert_17_4_1, hok_17_4_1⟩
    | 4, 2 => exact ⟨hcert_17_4_2, hok_17_4_2⟩
    | 4, 3 => exact ⟨hcert_17_4_3, hok_17_4_3⟩
    | 4, 4 => exact ⟨hcert_17_4_4, hok_17_4_4⟩
    | 5, 0 => exact ⟨hcert_17_5_0, hok_17_5_0⟩
    | 5, 1 => exact ⟨hcert_17_5_1, hok_17_5_1⟩
    | 5, 2 => exact ⟨hcert_17_5_2, hok_17_5_2⟩
    | 5, 3 => exact ⟨hcert_17_5_3, hok_17_5_3⟩
    | 5, 4 => exact ⟨hcert_17_5_4, hok_17_5_4⟩
    | 6, 0 => exact ⟨hcert_17_6_0, hok_17_6_0⟩
    | 6, 1 => exact ⟨hcert_17_6_1, hok_17_6_1⟩
    | 6, 2 => exact ⟨hcert_17_6_2, hok_17_6_2⟩
    | 6, 3 => exact ⟨hcert_17_6_3, hok_17_6_3⟩
    | 6, 4 => exact ⟨hcert_17_6_4, hok_17_6_4⟩
    | _ + 7, _ => omega
    | _, _ + 5 => omega
  | 18 =>
    have hd1 : famDim1 18 = 7 := rfl
    have hd2 : famDim2 18 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_18_0_0, hok_18_0_0⟩
    | 0, 1 => exact ⟨hcert_18_0_1, hok_18_0_1⟩
    | 1, 0 => exact ⟨hcert_18_1_0, hok_18_1_0⟩
    | 1, 1 => exact ⟨hcert_18_1_1, hok_18_1_1⟩
    | 2, 0 => exact ⟨hcert_18_2_0, hok_18_2_0⟩
    | 2, 1 => exact ⟨hcert_18_2_1, hok_18_2_1⟩
    | 3, 0 => exact ⟨hcert_18_3_0, hok_18_3_0⟩
    | 3, 1 => exact ⟨hcert_18_3_1, hok_18_3_1⟩
    | 4, 0 => exact ⟨hcert_18_4_0, hok_18_4_0⟩
    | 4, 1 => exact ⟨hcert_18_4_1, hok_18_4_1⟩
    | 5, 0 => exact ⟨hcert_18_5_0, hok_18_5_0⟩
    | 5, 1 => exact ⟨hcert_18_5_1, hok_18_5_1⟩
    | 6, 0 => exact ⟨hcert_18_6_0, hok_18_6_0⟩
    | 6, 1 => exact ⟨hcert_18_6_1, hok_18_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 19 =>
    have hd1 : famDim1 19 = 7 := rfl
    have hd2 : famDim2 19 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_19_0_0, hok_19_0_0⟩
    | 1 => exact ⟨hcert_19_1_0, hok_19_1_0⟩
    | 2 => exact ⟨hcert_19_2_0, hok_19_2_0⟩
    | 3 => exact ⟨hcert_19_3_0, hok_19_3_0⟩
    | 4 => exact ⟨hcert_19_4_0, hok_19_4_0⟩
    | 5 => exact ⟨hcert_19_5_0, hok_19_5_0⟩
    | 6 => exact ⟨hcert_19_6_0, hok_19_6_0⟩
    | _ + 7 => omega
  | 20 =>
    have hd1 : famDim1 20 = 7 := rfl
    have hd2 : famDim2 20 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_20_0_0, hok_20_0_0⟩
    | 0, 1 => exact ⟨hcert_20_0_1, hok_20_0_1⟩
    | 1, 0 => exact ⟨hcert_20_1_0, hok_20_1_0⟩
    | 1, 1 => exact ⟨hcert_20_1_1, hok_20_1_1⟩
    | 2, 0 => exact ⟨hcert_20_2_0, hok_20_2_0⟩
    | 2, 1 => exact ⟨hcert_20_2_1, hok_20_2_1⟩
    | 3, 0 => exact ⟨hcert_20_3_0, hok_20_3_0⟩
    | 3, 1 => exact ⟨hcert_20_3_1, hok_20_3_1⟩
    | 4, 0 => exact ⟨hcert_20_4_0, hok_20_4_0⟩
    | 4, 1 => exact ⟨hcert_20_4_1, hok_20_4_1⟩
    | 5, 0 => exact ⟨hcert_20_5_0, hok_20_5_0⟩
    | 5, 1 => exact ⟨hcert_20_5_1, hok_20_5_1⟩
    | 6, 0 => exact ⟨hcert_20_6_0, hok_20_6_0⟩
    | 6, 1 => exact ⟨hcert_20_6_1, hok_20_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 21 =>
    have hd1 : famDim1 21 = 7 := rfl
    have hd2 : famDim2 21 = 1 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match i with
    | 0 => exact ⟨hcert_21_0_0, hok_21_0_0⟩
    | 1 => exact ⟨hcert_21_1_0, hok_21_1_0⟩
    | 2 => exact ⟨hcert_21_2_0, hok_21_2_0⟩
    | 3 => exact ⟨hcert_21_3_0, hok_21_3_0⟩
    | 4 => exact ⟨hcert_21_4_0, hok_21_4_0⟩
    | 5 => exact ⟨hcert_21_5_0, hok_21_5_0⟩
    | 6 => exact ⟨hcert_21_6_0, hok_21_6_0⟩
    | _ + 7 => omega
  | 22 =>
    have hd1 : famDim1 22 = 7 := rfl
    have hd2 : famDim2 22 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_22_0_0, hok_22_0_0⟩
    | 0, 1 => exact ⟨hcert_22_0_1, hok_22_0_1⟩
    | 1, 0 => exact ⟨hcert_22_1_0, hok_22_1_0⟩
    | 1, 1 => exact ⟨hcert_22_1_1, hok_22_1_1⟩
    | 2, 0 => exact ⟨hcert_22_2_0, hok_22_2_0⟩
    | 2, 1 => exact ⟨hcert_22_2_1, hok_22_2_1⟩
    | 3, 0 => exact ⟨hcert_22_3_0, hok_22_3_0⟩
    | 3, 1 => exact ⟨hcert_22_3_1, hok_22_3_1⟩
    | 4, 0 => exact ⟨hcert_22_4_0, hok_22_4_0⟩
    | 4, 1 => exact ⟨hcert_22_4_1, hok_22_4_1⟩
    | 5, 0 => exact ⟨hcert_22_5_0, hok_22_5_0⟩
    | 5, 1 => exact ⟨hcert_22_5_1, hok_22_5_1⟩
    | 6, 0 => exact ⟨hcert_22_6_0, hok_22_6_0⟩
    | 6, 1 => exact ⟨hcert_22_6_1, hok_22_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | 23 =>
    have hd1 : famDim1 23 = 7 := rfl
    have hd2 : famDim2 23 = 2 := rfl
    rw [hd1] at hi; rw [hd2] at hj
    match i, j with
    | 0, 0 => exact ⟨hcert_23_0_0, hok_23_0_0⟩
    | 0, 1 => exact ⟨hcert_23_0_1, hok_23_0_1⟩
    | 1, 0 => exact ⟨hcert_23_1_0, hok_23_1_0⟩
    | 1, 1 => exact ⟨hcert_23_1_1, hok_23_1_1⟩
    | 2, 0 => exact ⟨hcert_23_2_0, hok_23_2_0⟩
    | 2, 1 => exact ⟨hcert_23_2_1, hok_23_2_1⟩
    | 3, 0 => exact ⟨hcert_23_3_0, hok_23_3_0⟩
    | 3, 1 => exact ⟨hcert_23_3_1, hok_23_3_1⟩
    | 4, 0 => exact ⟨hcert_23_4_0, hok_23_4_0⟩
    | 4, 1 => exact ⟨hcert_23_4_1, hok_23_4_1⟩
    | 5, 0 => exact ⟨hcert_23_5_0, hok_23_5_0⟩
    | 5, 1 => exact ⟨hcert_23_5_1, hok_23_5_1⟩
    | 6, 0 => exact ⟨hcert_23_6_0, hok_23_6_0⟩
    | 6, 1 => exact ⟨hcert_23_6_1, hok_23_6_1⟩
    | _ + 7, _ => omega
    | _, _ + 2 => omega
  | _ + 24 => simp [famDim1] at hi

end WidePartitionQ4.Cert

end Papers.wide_partition_q4
