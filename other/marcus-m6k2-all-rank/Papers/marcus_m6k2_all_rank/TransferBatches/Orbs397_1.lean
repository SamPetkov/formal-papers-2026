module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at
Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T
Certificates",
Hexagon 2612.01617v1 (2026), https://hexagonmath.org/2612.01617v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c
-/

public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397Core


/-!
# Orbs397_1
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_1` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3971S0`. -/
def Orbs3971S0 : OrbTree :=
  .node 46 (0, 2, 12, 20, 12, 20)
  (.node 45 (0, 2, 12, 18, 20, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s0_ok : Orbs3971S0.allOk = true := by decide
private theorem Orbs397_1_s0_sz : Orbs3971S0.size = 2 := by decide

/-- Auxiliary def `Orbs3971S1`. -/
def Orbs3971S1 : OrbTree :=
  .node 49 (0, 2, 18, 5, 12, 13)
  (.node 48 (0, 2, 12, 20, 14, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s1_ok : Orbs3971S1.allOk = true := by decide
private theorem Orbs397_1_s1_sz : Orbs3971S1.size = 2 := by decide

private theorem Orbs397_1_n2_vok : checkOrbRep (0, 2, 12, 20, 13, 19) = true := by decide
/-- Auxiliary def `Orbs3971N2`. -/
def Orbs3971N2 : OrbTree := .node 47 (0, 2, 12, 20, 13, 19) Orbs3971S0 Orbs3971S1
theorem Orbs397_1_n2_ok : Orbs3971N2.allOk = true := by simp [Orbs3971N2, OrbTree.allOk,
  Orbs397_1_n2_vok, Orbs397_1_s0_ok, Orbs397_1_s1_ok]
theorem Orbs397_1_n2_sz : Orbs3971N2.size = 5 := by simp [Orbs3971N2, OrbTree.size, Orbs397_1_s0_sz,
  Orbs397_1_s1_sz]

/-- Auxiliary def `Orbs3971S3`. -/
def Orbs3971S3 : OrbTree :=
  .node 52 (0, 2, 18, 13, 14, 19)
  (.node 51 (0, 2, 18, 12, 20, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s3_ok : Orbs3971S3.allOk = true := by decide
private theorem Orbs397_1_s3_sz : Orbs3971S3.size = 2 := by decide

/-- Auxiliary def `Orbs3971S4`. -/
def Orbs3971S4 : OrbTree :=
  .node 55 (0, 2, 18, 14, 18, 14)
  (.node 54 (0, 2, 18, 14, 14, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s4_ok : Orbs3971S4.allOk = true := by decide
private theorem Orbs397_1_s4_sz : Orbs3971S4.size = 2 := by decide

private theorem Orbs397_1_n5_vok : checkOrbRep (0, 2, 18, 13, 19, 14) = true := by decide
/-- Auxiliary def `Orbs3971N5`. -/
def Orbs3971N5 : OrbTree := .node 53 (0, 2, 18, 13, 19, 14) Orbs3971S3 Orbs3971S4
theorem Orbs397_1_n5_ok : Orbs3971N5.allOk = true := by simp [Orbs3971N5, OrbTree.allOk,
  Orbs397_1_n5_vok, Orbs397_1_s3_ok, Orbs397_1_s4_ok]
theorem Orbs397_1_n5_sz : Orbs3971N5.size = 5 := by simp [Orbs3971N5, OrbTree.size, Orbs397_1_s3_sz,
  Orbs397_1_s4_sz]

private theorem Orbs397_1_n6_vok : checkOrbRep (0, 2, 18, 12, 14, 20) = true := by decide
/-- Auxiliary def `Orbs3971N6`. -/
def Orbs3971N6 : OrbTree := .node 50 (0, 2, 18, 12, 14, 20) Orbs3971N2 Orbs3971N5
theorem Orbs397_1_n6_ok : Orbs3971N6.allOk = true := by simp [Orbs3971N6, OrbTree.allOk,
  Orbs397_1_n6_vok, Orbs397_1_n2_ok, Orbs397_1_n5_ok]
theorem Orbs397_1_n6_sz : Orbs3971N6.size = 11 := by simp [Orbs3971N6, OrbTree.size,
  Orbs397_1_n2_sz, Orbs397_1_n5_sz]

/-- Auxiliary def `Orbs3971S7`. -/
def Orbs3971S7 : OrbTree :=
  .node 58 (0, 11, 11, 18, 19, 20)
  (.node 57 (0, 2, 18, 14, 20, 12) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s7_ok : Orbs3971S7.allOk = true := by decide
private theorem Orbs397_1_s7_sz : Orbs3971S7.size = 2 := by decide

/-- Auxiliary def `Orbs3971S8`. -/
def Orbs3971S8 : OrbTree :=
  .node 61 (0, 11, 12, 16, 19, 20)
  (.node 60 (0, 11, 11, 20, 19, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s8_ok : Orbs3971S8.allOk = true := by decide
private theorem Orbs397_1_s8_sz : Orbs3971S8.size = 2 := by decide

private theorem Orbs397_1_n9_vok : checkOrbRep (0, 11, 11, 18, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3971N9`. -/
def Orbs3971N9 : OrbTree := .node 59 (0, 11, 11, 18, 20, 19) Orbs3971S7 Orbs3971S8
theorem Orbs397_1_n9_ok : Orbs3971N9.allOk = true := by simp [Orbs3971N9, OrbTree.allOk,
  Orbs397_1_n9_vok, Orbs397_1_s7_ok, Orbs397_1_s8_ok]
theorem Orbs397_1_n9_sz : Orbs3971N9.size = 5 := by simp [Orbs3971N9, OrbTree.size, Orbs397_1_s7_sz,
  Orbs397_1_s8_sz]

/-- Auxiliary def `Orbs3971S10`. -/
def Orbs3971S10 : OrbTree :=
  .node 64 (0, 11, 12, 18, 20, 17)
  (.node 63 (0, 11, 12, 18, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s10_ok : Orbs3971S10.allOk = true := by decide
private theorem Orbs397_1_s10_sz : Orbs3971S10.size = 2 := by decide

/-- Auxiliary def `Orbs3971S11`. -/
def Orbs3971S11 : OrbTree :=
  .node 66 (0, 11, 12, 20, 17, 18) .leaf .leaf
private theorem Orbs397_1_s11_ok : Orbs3971S11.allOk = true := by decide
private theorem Orbs397_1_s11_sz : Orbs3971S11.size = 1 := by decide

private theorem Orbs397_1_n12_vok : checkOrbRep (0, 11, 12, 20, 15, 20) = true := by decide
/-- Auxiliary def `Orbs3971N12`. -/
def Orbs3971N12 : OrbTree := .node 65 (0, 11, 12, 20, 15, 20) Orbs3971S10 Orbs3971S11
theorem Orbs397_1_n12_ok : Orbs3971N12.allOk = true := by simp [Orbs3971N12, OrbTree.allOk,
  Orbs397_1_n12_vok, Orbs397_1_s10_ok, Orbs397_1_s11_ok]
theorem Orbs397_1_n12_sz : Orbs3971N12.size = 4 := by simp [Orbs3971N12, OrbTree.size,
  Orbs397_1_s10_sz, Orbs397_1_s11_sz]

private theorem Orbs397_1_n13_vok : checkOrbRep (0, 11, 12, 16, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3971N13`. -/
def Orbs3971N13 : OrbTree := .node 62 (0, 11, 12, 16, 20, 19) Orbs3971N9 Orbs3971N12
theorem Orbs397_1_n13_ok : Orbs3971N13.allOk = true := by simp [Orbs3971N13, OrbTree.allOk,
  Orbs397_1_n13_vok, Orbs397_1_n9_ok, Orbs397_1_n12_ok]
theorem Orbs397_1_n13_sz : Orbs3971N13.size = 10 := by simp [Orbs3971N13, OrbTree.size,
  Orbs397_1_n9_sz, Orbs397_1_n12_sz]

private theorem Orbs397_1_n14_vok : checkOrbRep (0, 2, 18, 14, 19, 13) = true := by decide
/-- Auxiliary def `Orbs3971N14`. -/
def Orbs3971N14 : OrbTree := .node 56 (0, 2, 18, 14, 19, 13) Orbs3971N6 Orbs3971N13
theorem Orbs397_1_n14_ok : Orbs3971N14.allOk = true := by simp [Orbs3971N14, OrbTree.allOk,
  Orbs397_1_n14_vok, Orbs397_1_n6_ok, Orbs397_1_n13_ok]
theorem Orbs397_1_n14_sz : Orbs3971N14.size = 22 := by simp [Orbs3971N14, OrbTree.size,
  Orbs397_1_n6_sz, Orbs397_1_n13_sz]

/-- Auxiliary def `Orbs3971S15`. -/
def Orbs3971S15 : OrbTree :=
  .node 69 (0, 11, 15, 20, 12, 20)
  (.node 68 (0, 11, 15, 18, 20, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s15_ok : Orbs3971S15.allOk = true := by decide
private theorem Orbs397_1_s15_sz : Orbs3971S15.size = 2 := by decide

/-- Auxiliary def `Orbs3971S16`. -/
def Orbs3971S16 : OrbTree :=
  .node 72 (0, 11, 18, 13, 19, 17)
  (.node 71 (0, 11, 18, 13, 17, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s16_ok : Orbs3971S16.allOk = true := by decide
private theorem Orbs397_1_s16_sz : Orbs3971S16.size = 2 := by decide

private theorem Orbs397_1_n17_vok : checkOrbRep (0, 11, 15, 20, 14, 18) = true := by decide
/-- Auxiliary def `Orbs3971N17`. -/
def Orbs3971N17 : OrbTree := .node 70 (0, 11, 15, 20, 14, 18) Orbs3971S15 Orbs3971S16
theorem Orbs397_1_n17_ok : Orbs3971N17.allOk = true := by simp [Orbs3971N17, OrbTree.allOk,
  Orbs397_1_n17_vok, Orbs397_1_s15_ok, Orbs397_1_s16_ok]
theorem Orbs397_1_n17_sz : Orbs3971N17.size = 5 := by simp [Orbs3971N17, OrbTree.size,
  Orbs397_1_s15_sz, Orbs397_1_s16_sz]

/-- Auxiliary def `Orbs3971S18`. -/
def Orbs3971S18 : OrbTree :=
  .node 75 (0, 11, 18, 14, 18, 17)
  (.node 74 (0, 11, 18, 14, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s18_ok : Orbs3971S18.allOk = true := by decide
private theorem Orbs397_1_s18_sz : Orbs3971S18.size = 2 := by decide

/-- Auxiliary def `Orbs3971S19`. -/
def Orbs3971S19 : OrbTree :=
  .node 77 (0, 11, 18, 17, 19, 13) .leaf .leaf
private theorem Orbs397_1_s19_ok : Orbs3971S19.allOk = true := by decide
private theorem Orbs397_1_s19_sz : Orbs3971S19.size = 1 := by decide

private theorem Orbs397_1_n20_vok : checkOrbRep (0, 11, 18, 14, 19, 16) = true := by decide
/-- Auxiliary def `Orbs3971N20`. -/
def Orbs3971N20 : OrbTree := .node 76 (0, 11, 18, 14, 19, 16) Orbs3971S18 Orbs3971S19
theorem Orbs397_1_n20_ok : Orbs3971N20.allOk = true := by simp [Orbs3971N20, OrbTree.allOk,
  Orbs397_1_n20_vok, Orbs397_1_s18_ok, Orbs397_1_s19_ok]
theorem Orbs397_1_n20_sz : Orbs3971N20.size = 4 := by simp [Orbs3971N20, OrbTree.size,
  Orbs397_1_s18_sz, Orbs397_1_s19_sz]

private theorem Orbs397_1_n21_vok : checkOrbRep (0, 11, 18, 14, 15, 20) = true := by decide
/-- Auxiliary def `Orbs3971N21`. -/
def Orbs3971N21 : OrbTree := .node 73 (0, 11, 18, 14, 15, 20) Orbs3971N17 Orbs3971N20
theorem Orbs397_1_n21_ok : Orbs3971N21.allOk = true := by simp [Orbs3971N21, OrbTree.allOk,
  Orbs397_1_n21_vok, Orbs397_1_n17_ok, Orbs397_1_n20_ok]
theorem Orbs397_1_n21_sz : Orbs3971N21.size = 10 := by simp [Orbs3971N21, OrbTree.size,
  Orbs397_1_n17_sz, Orbs397_1_n20_sz]

/-- Auxiliary def `Orbs3971S22`. -/
def Orbs3971S22 : OrbTree :=
  .node 80 (0, 15, 12, 20, 14, 16)
  (.node 79 (0, 11, 18, 20, 19, 11) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s22_ok : Orbs3971S22.allOk = true := by decide
private theorem Orbs397_1_s22_sz : Orbs3971S22.size = 2 := by decide

/-- Auxiliary def `Orbs3971S23`. -/
def Orbs3971S23 : OrbTree :=
  .node 83 (0, 15, 13, 17, 19, 13)
  (.node 82 (0, 15, 13, 14, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s23_ok : Orbs3971S23.allOk = true := by decide
private theorem Orbs397_1_s23_sz : Orbs3971S23.size = 2 := by decide

private theorem Orbs397_1_n24_vok : checkOrbRep (0, 15, 13, 14, 17, 18) = true := by decide
/-- Auxiliary def `Orbs3971N24`. -/
def Orbs3971N24 : OrbTree := .node 81 (0, 15, 13, 14, 17, 18) Orbs3971S22 Orbs3971S23
theorem Orbs397_1_n24_ok : Orbs3971N24.allOk = true := by simp [Orbs3971N24, OrbTree.allOk,
  Orbs397_1_n24_vok, Orbs397_1_s22_ok, Orbs397_1_s23_ok]
theorem Orbs397_1_n24_sz : Orbs3971N24.size = 5 := by simp [Orbs3971N24, OrbTree.size,
  Orbs397_1_s22_sz, Orbs397_1_s23_sz]

/-- Auxiliary def `Orbs3971S25`. -/
def Orbs3971S25 : OrbTree :=
  .node 86 (1, 0, 3, 2, 20, 20)
  (.node 85 (1, 0, 3, 2, 5, 4) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s25_ok : Orbs3971S25.allOk = true := by decide
private theorem Orbs397_1_s25_sz : Orbs3971S25.size = 2 := by decide

/-- Auxiliary def `Orbs3971S26`. -/
def Orbs3971S26 : OrbTree :=
  .node 88 (1, 0, 3, 4, 17, 17) .leaf .leaf
private theorem Orbs397_1_s26_ok : Orbs3971S26.allOk = true := by decide
private theorem Orbs397_1_s26_sz : Orbs3971S26.size = 1 := by decide

private theorem Orbs397_1_n27_vok : checkOrbRep (1, 0, 3, 4, 5, 2) = true := by decide
/-- Auxiliary def `Orbs3971N27`. -/
def Orbs3971N27 : OrbTree := .node 87 (1, 0, 3, 4, 5, 2) Orbs3971S25 Orbs3971S26
theorem Orbs397_1_n27_ok : Orbs3971N27.allOk = true := by simp [Orbs3971N27, OrbTree.allOk,
  Orbs397_1_n27_vok, Orbs397_1_s25_ok, Orbs397_1_s26_ok]
theorem Orbs397_1_n27_sz : Orbs3971N27.size = 4 := by simp [Orbs3971N27, OrbTree.size,
  Orbs397_1_s25_sz, Orbs397_1_s26_sz]

private theorem Orbs397_1_n28_vok : checkOrbRep (0, 15, 18, 20, 14, 11) = true := by decide
/-- Auxiliary def `Orbs3971N28`. -/
def Orbs3971N28 : OrbTree := .node 84 (0, 15, 18, 20, 14, 11) Orbs3971N24 Orbs3971N27
theorem Orbs397_1_n28_ok : Orbs3971N28.allOk = true := by simp [Orbs3971N28, OrbTree.allOk,
  Orbs397_1_n28_vok, Orbs397_1_n24_ok, Orbs397_1_n27_ok]
theorem Orbs397_1_n28_sz : Orbs3971N28.size = 10 := by simp [Orbs3971N28, OrbTree.size,
  Orbs397_1_n24_sz, Orbs397_1_n27_sz]

private theorem Orbs397_1_n29_vok : checkOrbRep (0, 11, 18, 17, 20, 12) = true := by decide
/-- Auxiliary def `Orbs3971N29`. -/
def Orbs3971N29 : OrbTree := .node 78 (0, 11, 18, 17, 20, 12) Orbs3971N21 Orbs3971N28
theorem Orbs397_1_n29_ok : Orbs3971N29.allOk = true := by simp [Orbs3971N29, OrbTree.allOk,
  Orbs397_1_n29_vok, Orbs397_1_n21_ok, Orbs397_1_n28_ok]
theorem Orbs397_1_n29_sz : Orbs3971N29.size = 21 := by simp [Orbs3971N29, OrbTree.size,
  Orbs397_1_n21_sz, Orbs397_1_n28_sz]

private theorem Orbs397_1_n30_vok : checkOrbRep (0, 11, 15, 13, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3971N30`. -/
def Orbs3971N30 : OrbTree := .node 67 (0, 11, 15, 13, 20, 19) Orbs3971N14 Orbs3971N29
theorem Orbs397_1_n30_ok : Orbs3971N30.allOk = true := by simp [Orbs3971N30, OrbTree.allOk,
  Orbs397_1_n30_vok, Orbs397_1_n14_ok, Orbs397_1_n29_ok]
theorem Orbs397_1_n30_sz : Orbs3971N30.size = 44 := by simp [Orbs3971N30, OrbTree.size,
  Orbs397_1_n14_sz, Orbs397_1_n29_sz]

/-- Auxiliary def `orbTree1`. -/
def orbTree1 : OrbTree := Orbs3971N30
theorem orbTree_1_ok : orbTree1.allOk = true := Orbs397_1_n30_ok
theorem orbTree_1_sz : orbTree1.size = 44 := Orbs397_1_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
