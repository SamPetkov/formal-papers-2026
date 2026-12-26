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
# Orbs397_0
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_0` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3970S0`. -/
def Orbs3970S0 : OrbTree :=
  .node 1 (0, 1, 2, 3, 5, 4)
  (.node 0 (0, 1, 2, 3, 4, 5) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s0_ok : Orbs3970S0.allOk = true := by decide
private theorem Orbs397_0_s0_sz : Orbs3970S0.size = 2 := by decide

/-- Auxiliary def `Orbs3970S1`. -/
def Orbs3970S1 : OrbTree :=
  .node 4 (0, 1, 2, 4, 19, 19)
  (.node 3 (0, 1, 2, 4, 5, 3) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s1_ok : Orbs3970S1.allOk = true := by decide
private theorem Orbs397_0_s1_sz : Orbs3970S1.size = 2 := by decide

private theorem Orbs397_0_n2_vok : checkOrbRep (0, 1, 2, 3, 20, 20) = true := by decide
/-- Auxiliary def `Orbs3970N2`. -/
def Orbs3970N2 : OrbTree := .node 2 (0, 1, 2, 3, 20, 20) Orbs3970S0 Orbs3970S1
theorem Orbs397_0_n2_ok : Orbs3970N2.allOk = true := by simp [Orbs3970N2, OrbTree.allOk,
  Orbs397_0_n2_vok, Orbs397_0_s0_ok, Orbs397_0_s1_ok]
theorem Orbs397_0_n2_sz : Orbs3970N2.size = 5 := by simp [Orbs3970N2, OrbTree.size, Orbs397_0_s0_sz,
  Orbs397_0_s1_sz]

/-- Auxiliary def `Orbs3970S3`. -/
def Orbs3970S3 : OrbTree :=
  .node 7 (0, 1, 2, 20, 19, 18)
  (.node 6 (0, 1, 2, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s3_ok : Orbs3970S3.allOk = true := by decide
private theorem Orbs397_0_s3_sz : Orbs3970S3.size = 2 := by decide

/-- Auxiliary def `Orbs3970S4`. -/
def Orbs3970S4 : OrbTree :=
  .node 10 (0, 1, 3, 4, 5, 2)
  (.node 9 (0, 1, 3, 2, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s4_ok : Orbs3970S4.allOk = true := by decide
private theorem Orbs397_0_s4_sz : Orbs3970S4.size = 2 := by decide

private theorem Orbs397_0_n5_vok : checkOrbRep (0, 1, 3, 2, 5, 4) = true := by decide
/-- Auxiliary def `Orbs3970N5`. -/
def Orbs3970N5 : OrbTree := .node 8 (0, 1, 3, 2, 5, 4) Orbs3970S3 Orbs3970S4
theorem Orbs397_0_n5_ok : Orbs3970N5.allOk = true := by simp [Orbs3970N5, OrbTree.allOk,
  Orbs397_0_n5_vok, Orbs397_0_s3_ok, Orbs397_0_s4_ok]
theorem Orbs397_0_n5_sz : Orbs3970N5.size = 5 := by simp [Orbs3970N5, OrbTree.size, Orbs397_0_s3_sz,
  Orbs397_0_s4_sz]

private theorem Orbs397_0_n6_vok : checkOrbRep (0, 1, 2, 18, 19, 20) = true := by decide
/-- Auxiliary def `Orbs3970N6`. -/
def Orbs3970N6 : OrbTree := .node 5 (0, 1, 2, 18, 19, 20) Orbs3970N2 Orbs3970N5
theorem Orbs397_0_n6_ok : Orbs3970N6.allOk = true := by simp [Orbs3970N6, OrbTree.allOk,
  Orbs397_0_n6_vok, Orbs397_0_n2_ok, Orbs397_0_n5_ok]
theorem Orbs397_0_n6_sz : Orbs3970N6.size = 11 := by simp [Orbs3970N6, OrbTree.size,
  Orbs397_0_n2_sz, Orbs397_0_n5_sz]

/-- Auxiliary def `Orbs3970S7`. -/
def Orbs3970S7 : OrbTree :=
  .node 13 (0, 1, 3, 16, 17, 20)
  (.node 12 (0, 1, 3, 16, 5, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s7_ok : Orbs3970S7.allOk = true := by decide
private theorem Orbs397_0_s7_sz : Orbs3970S7.size = 2 := by decide

/-- Auxiliary def `Orbs3970S8`. -/
def Orbs3970S8 : OrbTree :=
  .node 16 (0, 1, 3, 20, 17, 16)
  (.node 15 (0, 1, 3, 20, 16, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s8_ok : Orbs3970S8.allOk = true := by decide
private theorem Orbs397_0_s8_sz : Orbs3970S8.size = 2 := by decide

private theorem Orbs397_0_n9_vok : checkOrbRep (0, 1, 3, 16, 20, 17) = true := by decide
/-- Auxiliary def `Orbs3970N9`. -/
def Orbs3970N9 : OrbTree := .node 14 (0, 1, 3, 16, 20, 17) Orbs3970S7 Orbs3970S8
theorem Orbs397_0_n9_ok : Orbs3970N9.allOk = true := by simp [Orbs3970N9, OrbTree.allOk,
  Orbs397_0_n9_vok, Orbs397_0_s7_ok, Orbs397_0_s8_ok]
theorem Orbs397_0_n9_sz : Orbs3970N9.size = 5 := by simp [Orbs3970N9, OrbTree.size, Orbs397_0_s7_sz,
  Orbs397_0_s8_sz]

/-- Auxiliary def `Orbs3970S10`. -/
def Orbs3970S10 : OrbTree :=
  .node 19 (0, 1, 15, 16, 20, 19)
  (.node 18 (0, 1, 15, 16, 19, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s10_ok : Orbs3970S10.allOk = true := by decide
private theorem Orbs397_0_s10_sz : Orbs3970S10.size = 2 := by decide

/-- Auxiliary def `Orbs3970S11`. -/
def Orbs3970S11 : OrbTree :=
  .node 21 (0, 1, 15, 20, 15, 20) .leaf .leaf
private theorem Orbs397_0_s11_ok : Orbs3970S11.allOk = true := by decide
private theorem Orbs397_0_s11_sz : Orbs3970S11.size = 1 := by decide

private theorem Orbs397_0_n12_vok : checkOrbRep (0, 1, 15, 18, 20, 17) = true := by decide
/-- Auxiliary def `Orbs3970N12`. -/
def Orbs3970N12 : OrbTree := .node 20 (0, 1, 15, 18, 20, 17) Orbs3970S10 Orbs3970S11
theorem Orbs397_0_n12_ok : Orbs3970N12.allOk = true := by simp [Orbs3970N12, OrbTree.allOk,
  Orbs397_0_n12_vok, Orbs397_0_s10_ok, Orbs397_0_s11_ok]
theorem Orbs397_0_n12_sz : Orbs3970N12.size = 4 := by simp [Orbs3970N12, OrbTree.size,
  Orbs397_0_s10_sz, Orbs397_0_s11_sz]

private theorem Orbs397_0_n13_vok : checkOrbRep (0, 1, 15, 15, 20, 20) = true := by decide
/-- Auxiliary def `Orbs3970N13`. -/
def Orbs3970N13 : OrbTree := .node 17 (0, 1, 15, 15, 20, 20) Orbs3970N9 Orbs3970N12
theorem Orbs397_0_n13_ok : Orbs3970N13.allOk = true := by simp [Orbs3970N13, OrbTree.allOk,
  Orbs397_0_n13_vok, Orbs397_0_n9_ok, Orbs397_0_n12_ok]
theorem Orbs397_0_n13_sz : Orbs3970N13.size = 10 := by simp [Orbs3970N13, OrbTree.size,
  Orbs397_0_n9_sz, Orbs397_0_n12_sz]

private theorem Orbs397_0_n14_vok : checkOrbRep (0, 1, 3, 4, 17, 17) = true := by decide
/-- Auxiliary def `Orbs3970N14`. -/
def Orbs3970N14 : OrbTree := .node 11 (0, 1, 3, 4, 17, 17) Orbs3970N6 Orbs3970N13
theorem Orbs397_0_n14_ok : Orbs3970N14.allOk = true := by simp [Orbs3970N14, OrbTree.allOk,
  Orbs397_0_n14_vok, Orbs397_0_n6_ok, Orbs397_0_n13_ok]
theorem Orbs397_0_n14_sz : Orbs3970N14.size = 22 := by simp [Orbs3970N14, OrbTree.size,
  Orbs397_0_n6_sz, Orbs397_0_n13_sz]

/-- Auxiliary def `Orbs3970S15`. -/
def Orbs3970S15 : OrbTree :=
  .node 24 (0, 1, 18, 17, 19, 16)
  (.node 23 (0, 1, 18, 17, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s15_ok : Orbs3970S15.allOk = true := by decide
private theorem Orbs397_0_s15_sz : Orbs3970S15.size = 2 := by decide

/-- Auxiliary def `Orbs3970S16`. -/
def Orbs3970S16 : OrbTree :=
  .node 27 (0, 2, 1, 18, 19, 20)
  (.node 26 (0, 2, 1, 4, 19, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s16_ok : Orbs3970S16.allOk = true := by decide
private theorem Orbs397_0_s16_sz : Orbs3970S16.size = 2 := by decide

private theorem Orbs397_0_n17_vok : checkOrbRep (0, 2, 1, 4, 5, 3) = true := by decide
/-- Auxiliary def `Orbs3970N17`. -/
def Orbs3970N17 : OrbTree := .node 25 (0, 2, 1, 4, 5, 3) Orbs3970S15 Orbs3970S16
theorem Orbs397_0_n17_ok : Orbs3970N17.allOk = true := by simp [Orbs3970N17, OrbTree.allOk,
  Orbs397_0_n17_vok, Orbs397_0_s15_ok, Orbs397_0_s16_ok]
theorem Orbs397_0_n17_sz : Orbs3970N17.size = 5 := by simp [Orbs3970N17, OrbTree.size,
  Orbs397_0_s15_sz, Orbs397_0_s16_sz]

/-- Auxiliary def `Orbs3970S18`. -/
def Orbs3970S18 : OrbTree :=
  .node 30 (0, 2, 3, 1, 20, 20)
  (.node 29 (0, 2, 1, 20, 19, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s18_ok : Orbs3970S18.allOk = true := by decide
private theorem Orbs397_0_s18_sz : Orbs3970S18.size = 2 := by decide

/-- Auxiliary def `Orbs3970S19`. -/
def Orbs3970S19 : OrbTree :=
  .node 32 (0, 2, 3, 4, 14, 14) .leaf .leaf
private theorem Orbs397_0_s19_ok : Orbs3970S19.allOk = true := by decide
private theorem Orbs397_0_s19_sz : Orbs3970S19.size = 1 := by decide

private theorem Orbs397_0_n20_vok : checkOrbRep (0, 2, 3, 4, 5, 1) = true := by decide
/-- Auxiliary def `Orbs3970N20`. -/
def Orbs3970N20 : OrbTree := .node 31 (0, 2, 3, 4, 5, 1) Orbs3970S18 Orbs3970S19
theorem Orbs397_0_n20_ok : Orbs3970N20.allOk = true := by simp [Orbs3970N20, OrbTree.allOk,
  Orbs397_0_n20_vok, Orbs397_0_s18_ok, Orbs397_0_s19_ok]
theorem Orbs397_0_n20_sz : Orbs3970N20.size = 4 := by simp [Orbs3970N20, OrbTree.size,
  Orbs397_0_s18_sz, Orbs397_0_s19_sz]

private theorem Orbs397_0_n21_vok : checkOrbRep (0, 2, 1, 18, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3970N21`. -/
def Orbs3970N21 : OrbTree := .node 28 (0, 2, 1, 18, 20, 19) Orbs3970N17 Orbs3970N20
theorem Orbs397_0_n21_ok : Orbs3970N21.allOk = true := by simp [Orbs3970N21, OrbTree.allOk,
  Orbs397_0_n21_vok, Orbs397_0_n17_ok, Orbs397_0_n20_ok]
theorem Orbs397_0_n21_sz : Orbs3970N21.size = 10 := by simp [Orbs3970N21, OrbTree.size,
  Orbs397_0_n17_sz, Orbs397_0_n20_sz]

/-- Auxiliary def `Orbs3970S22`. -/
def Orbs3970S22 : OrbTree :=
  .node 35 (0, 2, 3, 13, 20, 14)
  (.node 34 (0, 2, 3, 13, 14, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s22_ok : Orbs3970S22.allOk = true := by decide
private theorem Orbs397_0_s22_sz : Orbs3970S22.size = 2 := by decide

/-- Auxiliary def `Orbs3970S23`. -/
def Orbs3970S23 : OrbTree :=
  .node 38 (0, 2, 12, 4, 14, 19)
  (.node 37 (0, 2, 3, 20, 14, 13) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s23_ok : Orbs3970S23.allOk = true := by decide
private theorem Orbs397_0_s23_sz : Orbs3970S23.size = 2 := by decide

private theorem Orbs397_0_n24_vok : checkOrbRep (0, 2, 3, 20, 13, 14) = true := by decide
/-- Auxiliary def `Orbs3970N24`. -/
def Orbs3970N24 : OrbTree := .node 36 (0, 2, 3, 20, 13, 14) Orbs3970S22 Orbs3970S23
theorem Orbs397_0_n24_ok : Orbs3970N24.allOk = true := by simp [Orbs3970N24, OrbTree.allOk,
  Orbs397_0_n24_vok, Orbs397_0_s22_ok, Orbs397_0_s23_ok]
theorem Orbs397_0_n24_sz : Orbs3970N24.size = 5 := by simp [Orbs3970N24, OrbTree.size,
  Orbs397_0_s22_sz, Orbs397_0_s23_sz]

/-- Auxiliary def `Orbs3970S25`. -/
def Orbs3970S25 : OrbTree :=
  .node 41 (0, 2, 12, 13, 5, 18)
  (.node 40 (0, 2, 12, 12, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s25_ok : Orbs3970S25.allOk = true := by decide
private theorem Orbs397_0_s25_sz : Orbs3970S25.size = 2 := by decide

/-- Auxiliary def `Orbs3970S26`. -/
def Orbs3970S26 : OrbTree :=
  .node 43 (0, 2, 12, 13, 20, 19) .leaf .leaf
private theorem Orbs397_0_s26_ok : Orbs3970S26.allOk = true := by decide
private theorem Orbs397_0_s26_sz : Orbs3970S26.size = 1 := by decide

private theorem Orbs397_0_n27_vok : checkOrbRep (0, 2, 12, 13, 19, 20) = true := by decide
/-- Auxiliary def `Orbs3970N27`. -/
def Orbs3970N27 : OrbTree := .node 42 (0, 2, 12, 13, 19, 20) Orbs3970S25 Orbs3970S26
theorem Orbs397_0_n27_ok : Orbs3970N27.allOk = true := by simp [Orbs3970N27, OrbTree.allOk,
  Orbs397_0_n27_vok, Orbs397_0_s25_ok, Orbs397_0_s26_ok]
theorem Orbs397_0_n27_sz : Orbs3970N27.size = 4 := by simp [Orbs3970N27, OrbTree.size,
  Orbs397_0_s25_sz, Orbs397_0_s26_sz]

private theorem Orbs397_0_n28_vok : checkOrbRep (0, 2, 12, 4, 19, 14) = true := by decide
/-- Auxiliary def `Orbs3970N28`. -/
def Orbs3970N28 : OrbTree := .node 39 (0, 2, 12, 4, 19, 14) Orbs3970N24 Orbs3970N27
theorem Orbs397_0_n28_ok : Orbs3970N28.allOk = true := by simp [Orbs3970N28, OrbTree.allOk,
  Orbs397_0_n28_vok, Orbs397_0_n24_ok, Orbs397_0_n27_ok]
theorem Orbs397_0_n28_sz : Orbs3970N28.size = 10 := by simp [Orbs3970N28, OrbTree.size,
  Orbs397_0_n24_sz, Orbs397_0_n27_sz]

private theorem Orbs397_0_n29_vok : checkOrbRep (0, 2, 3, 13, 5, 13) = true := by decide
/-- Auxiliary def `Orbs3970N29`. -/
def Orbs3970N29 : OrbTree := .node 33 (0, 2, 3, 13, 5, 13) Orbs3970N21 Orbs3970N28
theorem Orbs397_0_n29_ok : Orbs3970N29.allOk = true := by simp [Orbs3970N29, OrbTree.allOk,
  Orbs397_0_n29_vok, Orbs397_0_n21_ok, Orbs397_0_n28_ok]
theorem Orbs397_0_n29_sz : Orbs3970N29.size = 21 := by simp [Orbs3970N29, OrbTree.size,
  Orbs397_0_n21_sz, Orbs397_0_n28_sz]

private theorem Orbs397_0_n30_vok : checkOrbRep (0, 1, 15, 20, 17, 18) = true := by decide
/-- Auxiliary def `Orbs3970N30`. -/
def Orbs3970N30 : OrbTree := .node 22 (0, 1, 15, 20, 17, 18) Orbs3970N14 Orbs3970N29
theorem Orbs397_0_n30_ok : Orbs3970N30.allOk = true := by simp [Orbs3970N30, OrbTree.allOk,
  Orbs397_0_n30_vok, Orbs397_0_n14_ok, Orbs397_0_n29_ok]
theorem Orbs397_0_n30_sz : Orbs3970N30.size = 44 := by simp [Orbs3970N30, OrbTree.size,
  Orbs397_0_n14_sz, Orbs397_0_n29_sz]

/-- Auxiliary def `orbTree0`. -/
def orbTree0 : OrbTree := Orbs3970N30
theorem orbTree_0_ok : orbTree0.allOk = true := Orbs397_0_n30_ok
theorem orbTree_0_sz : orbTree0.size = 44 := Orbs397_0_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
