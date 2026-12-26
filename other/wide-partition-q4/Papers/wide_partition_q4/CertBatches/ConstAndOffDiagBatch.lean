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

/-!
# Certificate Batch `ConstAndOffDiagBatch`

Pure-kernel `rfl`-verified `q = 4` Hoffman/rectangle certificate batch for Hexagon `2612.01997v1`.
-/

namespace Papers.wide_partition_q4

@[expose] public section

namespace WidePartitionQ4.Cert
open M4

/-- Scaled-by-6 Theorem-5 certificates for the first 56 constant Gale cuts. -/
def constCutCerts0 : List BranchCert := [
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m0,m0,m0,m1,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m0,m0,m3,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m0,m1,m0,m5,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m1,m0,m7,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m0,m0,m1,m9,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m0,m1,m11,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m0,m1,m1,m13,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m1,m1,m15,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,6,0,0,m0,m2,m2,m2,m14,m2,m14,m2,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m2,m2,m2,m2,m15,m2,m14,m2,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m0,m0,m3,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m3,m3,m3,m14,m3,m14,m2,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m3,m3,m3,m3,m15,m3,m14,m2,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,6,6,0,m0,m4,m4,m4,m14,m4,m14,m4,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m4,m4,m4,m4,m15,m4,m14,m4,m12,m4,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m0,m1,m0,m5,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m5,m5,m5,m14,m5,m14,m4,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m5,m5,m5,m5,m15,m5,m14,m4,m12,m4,m0,m0⟩],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,6,6,0,m0,m6,m6,m6,m14,m6,m14,m6,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m6,m6,m6,m6,m15,m6,m14,m6,m12,m4,m0,m0⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m1,m0,m7,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m7,m7,m7,m14,m7,m14,m6,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m7,m7,m7,m7,m15,m7,m14,m6,m12,m4,m0,m0⟩]
]
theorem constCuts_ok_0 : checkBranchZip rect32Form (constCuts.take 56) constCutCerts0 = true := by rfl

/-- Scaled-by-6 Theorem-5 certificates for the remaining 56 constant Gale cuts. -/
def constCutCerts1 : List BranchCert := [
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,6,6,6,m0,m8,m8,m8,m14,m8,m14,m8,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m8,m8,m8,m8,m15,m8,m14,m8,m12,m8,m8,m8⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m0,m0,m1,m9,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,6,m0,m9,m9,m9,m14,m9,m14,m8,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m9,m9,m9,m9,m15,m9,m14,m8,m12,m8,m8,m8⟩],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,6,6,6,m0,m10,m10,m10,m14,m10,m14,m10,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m10,m10,m10,m10,m15,m10,m14,m10,m12,m8,m8,m8⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m0,m1,m11,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,6,m0,m11,m11,m11,m14,m11,m14,m10,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m11,m11,m11,m11,m15,m11,m14,m10,m12,m8,m8,m8⟩],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,6,6,6,m0,m12,m12,m12,m14,m12,m14,m12,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m12,m12,m12,m12,m15,m12,m14,m12,m12,m12,m8,m8⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m0,m1,m1,m13,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,6,m0,m13,m13,m13,m14,m13,m14,m12,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m13,m13,m13,m13,m15,m13,m14,m12,m12,m12,m8,m8⟩],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,6,0,0,m0,m2,m2,m2,m14,m2,m14,m2,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m3,m3,m3,m14,m3,m14,m2,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m4,m4,m4,m14,m4,m14,m4,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m5,m5,m5,m14,m5,m14,m4,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m6,m6,m6,m14,m6,m14,m6,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m7,m7,m7,m14,m7,m14,m6,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,6,m0,m8,m8,m8,m14,m8,m14,m8,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m9,m9,m9,m14,m9,m14,m8,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m10,m10,m10,m14,m10,m14,m10,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m11,m11,m11,m14,m11,m14,m10,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m12,m12,m12,m14,m12,m14,m12,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m13,m13,m13,m14,m13,m14,m12,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m14,m14,m14,m14,m14,m14,m14,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m14,m14,m14,m14,m15,m14,m14,m14,m12,m12,m8,m8⟩],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m1,m1,m1,m1,m15,m1,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m2,m2,m2,m2,m15,m2,m14,m2,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m3,m3,m3,m3,m15,m3,m14,m2,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m4,m4,m4,m4,m15,m4,m14,m4,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m5,m5,m5,m5,m15,m5,m14,m4,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m6,m6,m6,m6,m15,m6,m14,m6,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m7,m7,m7,m7,m15,m7,m14,m6,m12,m4,m0,m0⟩],
  .t5 [⟨6,6,6,6,6,m8,m8,m8,m8,m15,m8,m14,m8,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m9,m9,m9,m9,m15,m9,m14,m8,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m10,m10,m10,m10,m15,m10,m14,m10,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m11,m11,m11,m11,m15,m11,m14,m10,m12,m8,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m12,m12,m12,m12,m15,m12,m14,m12,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m13,m13,m13,m13,m15,m13,m14,m12,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m14,m14,m14,m14,m15,m14,m14,m14,m12,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m15,m15,m15,m15,m15,m15,m14,m14,m12,m12,m8,m8⟩]
]
theorem constCuts_ok_1 : checkBranchZip rect32Form (constCuts.drop 56) constCutCerts1 = true := by rfl

/-- Scaled-by-6 Theorem-5 certificates for the 48 off-diagonal Gale differences. -/
def offDiagCerts : List BranchCert := [
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m7,m0,m0,m0,m1,m7,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,6,m0,m0,m0,m14,m8,m14,m8,m14,m8,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m0,m0,m15,m8,m15,m8,m14,m8,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m0,m0,m15,m8,m15,m8,m14,m8,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m15,m0,m0,m15,m9,m15,m8,m14,m8,m12,m8,m8⟩],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m11,m0,m0,m0,m1,m11,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m0,m14,m0,m4,m14,m4,m14,m4,m12,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m0,m15,m0,m4,m15,m4,m14,m4,m12,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m0,m15,m0,m4,m15,m4,m14,m4,m12,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m15,m0,m15,m0,m5,m15,m4,m14,m4,m12,m0,m0⟩],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m7,m0,m0,m0,m1,m7,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,6,m0,m0,m0,m14,m8,m14,m8,m14,m8,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m0,m0,m15,m8,m15,m8,m14,m8,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m0,m0,m0,m15,m8,m15,m8,m14,m8,m12,m8,m8⟩],
  .t5 [⟨6,6,6,6,6,m15,m0,m0,m15,m9,m15,m8,m14,m8,m12,m8,m8⟩],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m13,m0,m0,m0,m1,m13,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m14,m0,m0,m2,m14,m2,m14,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m15,m0,m0,m2,m15,m2,m14,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m15,m0,m0,m2,m15,m2,m14,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m15,m15,m0,m0,m3,m15,m2,m14,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m0,m14,m0,m4,m14,m4,m14,m4,m12,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m0,m15,m0,m4,m15,m4,m14,m4,m12,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m0,m0,m15,m0,m4,m15,m4,m14,m4,m12,m0,m0⟩],
  .t5 [⟨6,6,6,6,0,m15,m0,m15,m0,m5,m15,m4,m14,m4,m12,m0,m0⟩],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m11,m0,m0,m0,m1,m11,m0,m0,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m14,m0,m0,m2,m14,m2,m14,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m15,m0,m0,m2,m15,m2,m14,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m0,m15,m0,m0,m2,m15,m2,m14,m0,m0,m0,m0⟩],
  .t5 [⟨6,6,6,0,0,m15,m15,m0,m0,m3,m15,m2,m14,m0,m0,m0,m0⟩],
  .t5 [],
  .t5 [],
  .t5 [],
  .t5 [⟨6,6,0,0,0,m13,m0,m0,m0,m1,m13,m0,m0,m0,m0,m0,m0⟩]
]
theorem offDiagDiffs_ok : checkBranchZip rect32Form offDiagDiffs offDiagCerts = true := by rfl

end WidePartitionQ4.Cert

end

end Papers.wide_partition_q4
