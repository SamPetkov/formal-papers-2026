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
# Orbs397_2
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_2` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3972S0`. -/
def Orbs3972S0 : OrbTree :=
  .node 91 (1, 0, 3, 16, 20, 17)
  (.node 90 (1, 0, 3, 16, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s0_ok : Orbs3972S0.allOk = true := by decide
private theorem Orbs397_2_s0_sz : Orbs3972S0.size = 2 := by decide

/-- Auxiliary def `Orbs3972S1`. -/
def Orbs3972S1 : OrbTree :=
  .node 94 (1, 0, 15, 15, 20, 20)
  (.node 93 (1, 0, 3, 20, 17, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s1_ok : Orbs3972S1.allOk = true := by decide
private theorem Orbs397_2_s1_sz : Orbs3972S1.size = 2 := by decide

private theorem Orbs397_2_n2_vok : checkOrbRep (1, 0, 3, 20, 16, 17) = true := by decide
/-- Auxiliary def `Orbs3972N2`. -/
def Orbs3972N2 : OrbTree := .node 92 (1, 0, 3, 20, 16, 17) Orbs3972S0 Orbs3972S1
theorem Orbs397_2_n2_ok : Orbs3972N2.allOk = true := by simp [Orbs3972N2, OrbTree.allOk,
  Orbs397_2_n2_vok, Orbs397_2_s0_ok, Orbs397_2_s1_ok]
theorem Orbs397_2_n2_sz : Orbs3972N2.size = 5 := by simp [Orbs3972N2, OrbTree.size, Orbs397_2_s0_sz,
  Orbs397_2_s1_sz]

/-- Auxiliary def `Orbs3972S3`. -/
def Orbs3972S3 : OrbTree :=
  .node 97 (1, 0, 15, 18, 20, 17)
  (.node 96 (1, 0, 15, 16, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s3_ok : Orbs3972S3.allOk = true := by decide
private theorem Orbs397_2_s3_sz : Orbs3972S3.size = 2 := by decide

/-- Auxiliary def `Orbs3972S4`. -/
def Orbs3972S4 : OrbTree :=
  .node 100 (1, 0, 18, 17, 17, 18)
  (.node 99 (1, 0, 15, 20, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s4_ok : Orbs3972S4.allOk = true := by decide
private theorem Orbs397_2_s4_sz : Orbs3972S4.size = 2 := by decide

private theorem Orbs397_2_n5_vok : checkOrbRep (1, 0, 15, 20, 15, 20) = true := by decide
/-- Auxiliary def `Orbs3972N5`. -/
def Orbs3972N5 : OrbTree := .node 98 (1, 0, 15, 20, 15, 20) Orbs3972S3 Orbs3972S4
theorem Orbs397_2_n5_ok : Orbs3972N5.allOk = true := by simp [Orbs3972N5, OrbTree.allOk,
  Orbs397_2_n5_vok, Orbs397_2_s3_ok, Orbs397_2_s4_ok]
theorem Orbs397_2_n5_sz : Orbs3972N5.size = 5 := by simp [Orbs3972N5, OrbTree.size, Orbs397_2_s3_sz,
  Orbs397_2_s4_sz]

private theorem Orbs397_2_n6_vok : checkOrbRep (1, 0, 15, 16, 19, 20) = true := by decide
/-- Auxiliary def `Orbs3972N6`. -/
def Orbs3972N6 : OrbTree := .node 95 (1, 0, 15, 16, 19, 20) Orbs3972N2 Orbs3972N5
theorem Orbs397_2_n6_ok : Orbs3972N6.allOk = true := by simp [Orbs3972N6, OrbTree.allOk,
  Orbs397_2_n6_vok, Orbs397_2_n2_ok, Orbs397_2_n5_ok]
theorem Orbs397_2_n6_sz : Orbs3972N6.size = 11 := by simp [Orbs3972N6, OrbTree.size,
  Orbs397_2_n2_sz, Orbs397_2_n5_sz]

/-- Auxiliary def `Orbs3972S7`. -/
def Orbs3972S7 : OrbTree :=
  .node 103 (1, 2, 0, 4, 19, 19)
  (.node 102 (1, 2, 0, 4, 5, 3) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s7_ok : Orbs3972S7.allOk = true := by decide
private theorem Orbs397_2_s7_sz : Orbs3972S7.size = 2 := by decide

/-- Auxiliary def `Orbs3972S8`. -/
def Orbs3972S8 : OrbTree :=
  .node 106 (1, 2, 0, 20, 19, 18)
  (.node 105 (1, 2, 0, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s8_ok : Orbs3972S8.allOk = true := by decide
private theorem Orbs397_2_s8_sz : Orbs3972S8.size = 2 := by decide

private theorem Orbs397_2_n9_vok : checkOrbRep (1, 2, 0, 18, 19, 20) = true := by decide
/-- Auxiliary def `Orbs3972N9`. -/
def Orbs3972N9 : OrbTree := .node 104 (1, 2, 0, 18, 19, 20) Orbs3972S7 Orbs3972S8
theorem Orbs397_2_n9_ok : Orbs3972N9.allOk = true := by simp [Orbs3972N9, OrbTree.allOk,
  Orbs397_2_n9_vok, Orbs397_2_s7_ok, Orbs397_2_s8_ok]
theorem Orbs397_2_n9_sz : Orbs3972N9.size = 5 := by simp [Orbs3972N9, OrbTree.size, Orbs397_2_s7_sz,
  Orbs397_2_s8_sz]

/-- Auxiliary def `Orbs3972S10`. -/
def Orbs3972S10 : OrbTree :=
  .node 109 (1, 2, 3, 4, 10, 10)
  (.node 108 (1, 2, 3, 4, 5, 0) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s10_ok : Orbs3972S10.allOk = true := by decide
private theorem Orbs397_2_s10_sz : Orbs3972S10.size = 2 := by decide

/-- Auxiliary def `Orbs3972S11`. -/
def Orbs3972S11 : OrbTree :=
  .node 111 (1, 2, 3, 9, 10, 20) .leaf .leaf
private theorem Orbs397_2_s11_ok : Orbs3972S11.allOk = true := by decide
private theorem Orbs397_2_s11_sz : Orbs3972S11.size = 1 := by decide

private theorem Orbs397_2_n12_vok : checkOrbRep (1, 2, 3, 9, 5, 9) = true := by decide
/-- Auxiliary def `Orbs3972N12`. -/
def Orbs3972N12 : OrbTree := .node 110 (1, 2, 3, 9, 5, 9) Orbs3972S10 Orbs3972S11
theorem Orbs397_2_n12_ok : Orbs3972N12.allOk = true := by simp [Orbs3972N12, OrbTree.allOk,
  Orbs397_2_n12_vok, Orbs397_2_s10_ok, Orbs397_2_s11_ok]
theorem Orbs397_2_n12_sz : Orbs3972N12.size = 4 := by simp [Orbs3972N12, OrbTree.size,
  Orbs397_2_s10_sz, Orbs397_2_s11_sz]

private theorem Orbs397_2_n13_vok : checkOrbRep (1, 2, 3, 0, 20, 20) = true := by decide
/-- Auxiliary def `Orbs3972N13`. -/
def Orbs3972N13 : OrbTree := .node 107 (1, 2, 3, 0, 20, 20) Orbs3972N9 Orbs3972N12
theorem Orbs397_2_n13_ok : Orbs3972N13.allOk = true := by simp [Orbs3972N13, OrbTree.allOk,
  Orbs397_2_n13_vok, Orbs397_2_n9_ok, Orbs397_2_n12_ok]
theorem Orbs397_2_n13_sz : Orbs3972N13.size = 10 := by simp [Orbs3972N13, OrbTree.size,
  Orbs397_2_n9_sz, Orbs397_2_n12_sz]

private theorem Orbs397_2_n14_vok : checkOrbRep (1, 0, 18, 17, 19, 16) = true := by decide
/-- Auxiliary def `Orbs3972N14`. -/
def Orbs3972N14 : OrbTree := .node 101 (1, 0, 18, 17, 19, 16) Orbs3972N6 Orbs3972N13
theorem Orbs397_2_n14_ok : Orbs3972N14.allOk = true := by simp [Orbs3972N14, OrbTree.allOk,
  Orbs397_2_n14_vok, Orbs397_2_n6_ok, Orbs397_2_n13_ok]
theorem Orbs397_2_n14_sz : Orbs3972N14.size = 22 := by simp [Orbs3972N14, OrbTree.size,
  Orbs397_2_n6_sz, Orbs397_2_n13_sz]

/-- Auxiliary def `Orbs3972S15`. -/
def Orbs3972S15 : OrbTree :=
  .node 114 (1, 2, 3, 20, 10, 9)
  (.node 113 (1, 2, 3, 20, 9, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s15_ok : Orbs3972S15.allOk = true := by decide
private theorem Orbs397_2_s15_sz : Orbs3972S15.size = 2 := by decide

/-- Auxiliary def `Orbs3972S16`. -/
def Orbs3972S16 : OrbTree :=
  .node 117 (1, 2, 8, 4, 19, 10)
  (.node 116 (1, 2, 8, 4, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s16_ok : Orbs3972S16.allOk = true := by decide
private theorem Orbs397_2_s16_sz : Orbs3972S16.size = 2 := by decide

private theorem Orbs397_2_n17_vok : checkOrbRep (1, 2, 8, 4, 5, 8) = true := by decide
/-- Auxiliary def `Orbs3972N17`. -/
def Orbs3972N17 : OrbTree := .node 115 (1, 2, 8, 4, 5, 8) Orbs3972S15 Orbs3972S16
theorem Orbs397_2_n17_ok : Orbs3972N17.allOk = true := by simp [Orbs3972N17, OrbTree.allOk,
  Orbs397_2_n17_vok, Orbs397_2_s15_ok, Orbs397_2_s16_ok]
theorem Orbs397_2_n17_sz : Orbs3972N17.size = 5 := by simp [Orbs3972N17, OrbTree.size,
  Orbs397_2_s15_sz, Orbs397_2_s16_sz]

/-- Auxiliary def `Orbs3972S18`. -/
def Orbs3972S18 : OrbTree :=
  .node 120 (1, 2, 8, 9, 19, 20)
  (.node 119 (1, 2, 8, 9, 5, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s18_ok : Orbs3972S18.allOk = true := by decide
private theorem Orbs397_2_s18_sz : Orbs3972S18.size = 2 := by decide

/-- Auxiliary def `Orbs3972S19`. -/
def Orbs3972S19 : OrbTree :=
  .node 122 (1, 2, 8, 18, 5, 9) .leaf .leaf
private theorem Orbs397_2_s19_ok : Orbs3972S19.allOk = true := by decide
private theorem Orbs397_2_s19_sz : Orbs3972S19.size = 1 := by decide

private theorem Orbs397_2_n20_vok : checkOrbRep (1, 2, 8, 9, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3972N20`. -/
def Orbs3972N20 : OrbTree := .node 121 (1, 2, 8, 9, 20, 19) Orbs3972S18 Orbs3972S19
theorem Orbs397_2_n20_ok : Orbs3972N20.allOk = true := by simp [Orbs3972N20, OrbTree.allOk,
  Orbs397_2_n20_vok, Orbs397_2_s18_ok, Orbs397_2_s19_ok]
theorem Orbs397_2_n20_sz : Orbs3972N20.size = 4 := by simp [Orbs3972N20, OrbTree.size,
  Orbs397_2_s18_sz, Orbs397_2_s19_sz]

private theorem Orbs397_2_n21_vok : checkOrbRep (1, 2, 8, 8, 20, 20) = true := by decide
/-- Auxiliary def `Orbs3972N21`. -/
def Orbs3972N21 : OrbTree := .node 118 (1, 2, 8, 8, 20, 20) Orbs3972N17 Orbs3972N20
theorem Orbs397_2_n21_ok : Orbs3972N21.allOk = true := by simp [Orbs3972N21, OrbTree.allOk,
  Orbs397_2_n21_vok, Orbs397_2_n17_ok, Orbs397_2_n20_ok]
theorem Orbs397_2_n21_sz : Orbs3972N21.size = 10 := by simp [Orbs3972N21, OrbTree.size,
  Orbs397_2_n17_sz, Orbs397_2_n20_sz]

/-- Auxiliary def `Orbs3972S22`. -/
def Orbs3972S22 : OrbTree :=
  .node 125 (1, 2, 8, 20, 8, 20)
  (.node 124 (1, 2, 8, 18, 20, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s22_ok : Orbs3972S22.allOk = true := by decide
private theorem Orbs397_2_s22_sz : Orbs3972S22.size = 2 := by decide

/-- Auxiliary def `Orbs3972S23`. -/
def Orbs3972S23 : OrbTree :=
  .node 128 (1, 2, 18, 5, 8, 9)
  (.node 127 (1, 2, 8, 20, 10, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s23_ok : Orbs3972S23.allOk = true := by decide
private theorem Orbs397_2_s23_sz : Orbs3972S23.size = 2 := by decide

private theorem Orbs397_2_n24_vok : checkOrbRep (1, 2, 8, 20, 9, 19) = true := by decide
/-- Auxiliary def `Orbs3972N24`. -/
def Orbs3972N24 : OrbTree := .node 126 (1, 2, 8, 20, 9, 19) Orbs3972S22 Orbs3972S23
theorem Orbs397_2_n24_ok : Orbs3972N24.allOk = true := by simp [Orbs3972N24, OrbTree.allOk,
  Orbs397_2_n24_vok, Orbs397_2_s22_ok, Orbs397_2_s23_ok]
theorem Orbs397_2_n24_sz : Orbs3972N24.size = 5 := by simp [Orbs3972N24, OrbTree.size,
  Orbs397_2_s22_sz, Orbs397_2_s23_sz]

/-- Auxiliary def `Orbs3972S25`. -/
def Orbs3972S25 : OrbTree :=
  .node 131 (1, 2, 18, 8, 20, 10)
  (.node 130 (1, 2, 18, 8, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s25_ok : Orbs3972S25.allOk = true := by decide
private theorem Orbs397_2_s25_sz : Orbs3972S25.size = 2 := by decide

/-- Auxiliary def `Orbs3972S26`. -/
def Orbs3972S26 : OrbTree :=
  .node 133 (1, 2, 18, 9, 19, 10) .leaf .leaf
private theorem Orbs397_2_s26_ok : Orbs3972S26.allOk = true := by decide
private theorem Orbs397_2_s26_sz : Orbs3972S26.size = 1 := by decide

private theorem Orbs397_2_n27_vok : checkOrbRep (1, 2, 18, 9, 10, 19) = true := by decide
/-- Auxiliary def `Orbs3972N27`. -/
def Orbs3972N27 : OrbTree := .node 132 (1, 2, 18, 9, 10, 19) Orbs3972S25 Orbs3972S26
theorem Orbs397_2_n27_ok : Orbs3972N27.allOk = true := by simp [Orbs3972N27, OrbTree.allOk,
  Orbs397_2_n27_vok, Orbs397_2_s25_ok, Orbs397_2_s26_ok]
theorem Orbs397_2_n27_sz : Orbs3972N27.size = 4 := by simp [Orbs3972N27, OrbTree.size,
  Orbs397_2_s25_sz, Orbs397_2_s26_sz]

private theorem Orbs397_2_n28_vok : checkOrbRep (1, 2, 18, 5, 9, 8) = true := by decide
/-- Auxiliary def `Orbs3972N28`. -/
def Orbs3972N28 : OrbTree := .node 129 (1, 2, 18, 5, 9, 8) Orbs3972N24 Orbs3972N27
theorem Orbs397_2_n28_ok : Orbs3972N28.allOk = true := by simp [Orbs3972N28, OrbTree.allOk,
  Orbs397_2_n28_vok, Orbs397_2_n24_ok, Orbs397_2_n27_ok]
theorem Orbs397_2_n28_sz : Orbs3972N28.size = 10 := by simp [Orbs3972N28, OrbTree.size,
  Orbs397_2_n24_sz, Orbs397_2_n27_sz]

private theorem Orbs397_2_n29_vok : checkOrbRep (1, 2, 8, 18, 10, 20) = true := by decide
/-- Auxiliary def `Orbs3972N29`. -/
def Orbs3972N29 : OrbTree := .node 123 (1, 2, 8, 18, 10, 20) Orbs3972N21 Orbs3972N28
theorem Orbs397_2_n29_ok : Orbs3972N29.allOk = true := by simp [Orbs3972N29, OrbTree.allOk,
  Orbs397_2_n29_vok, Orbs397_2_n21_ok, Orbs397_2_n28_ok]
theorem Orbs397_2_n29_sz : Orbs3972N29.size = 21 := by simp [Orbs3972N29, OrbTree.size,
  Orbs397_2_n21_sz, Orbs397_2_n28_sz]

private theorem Orbs397_2_n30_vok : checkOrbRep (1, 2, 3, 9, 20, 10) = true := by decide
/-- Auxiliary def `Orbs3972N30`. -/
def Orbs3972N30 : OrbTree := .node 112 (1, 2, 3, 9, 20, 10) Orbs3972N14 Orbs3972N29
theorem Orbs397_2_n30_ok : Orbs3972N30.allOk = true := by simp [Orbs3972N30, OrbTree.allOk,
  Orbs397_2_n30_vok, Orbs397_2_n14_ok, Orbs397_2_n29_ok]
theorem Orbs397_2_n30_sz : Orbs3972N30.size = 44 := by simp [Orbs3972N30, OrbTree.size,
  Orbs397_2_n14_sz, Orbs397_2_n29_sz]

/-- Auxiliary def `orbTree2`. -/
def orbTree2 : OrbTree := Orbs3972N30
theorem orbTree_2_ok : orbTree2.allOk = true := Orbs397_2_n30_ok
theorem orbTree_2_sz : orbTree2.size = 44 := Orbs397_2_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
