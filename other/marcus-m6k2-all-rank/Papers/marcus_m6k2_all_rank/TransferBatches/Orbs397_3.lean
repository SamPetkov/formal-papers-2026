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
# Orbs397_3
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_3` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3973S0`. -/
def Orbs3973S0 : OrbTree :=
  .node 136 (1, 2, 18, 10, 19, 9)
  (.node 135 (1, 2, 18, 10, 18, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s0_ok : Orbs3973S0.allOk = true := by decide
private theorem Orbs397_3_s0_sz : Orbs3973S0.size = 2 := by decide

/-- Auxiliary def `Orbs3973S1`. -/
def Orbs3973S1 : OrbTree :=
  .node 139 (1, 7, 3, 9, 5, 16)
  (.node 138 (1, 7, 3, 7, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s1_ok : Orbs3973S1.allOk = true := by decide
private theorem Orbs397_3_s1_sz : Orbs3973S1.size = 2 := by decide

private theorem Orbs397_3_n2_vok : checkOrbRep (1, 2, 18, 10, 20, 8) = true := by decide
/-- Auxiliary def `Orbs3973N2`. -/
def Orbs3973N2 : OrbTree := .node 137 (1, 2, 18, 10, 20, 8) Orbs3973S0 Orbs3973S1
theorem Orbs397_3_n2_ok : Orbs3973N2.allOk = true := by simp [Orbs3973N2, OrbTree.allOk,
  Orbs397_3_n2_vok, Orbs397_3_s0_ok, Orbs397_3_s1_ok]
theorem Orbs397_3_n2_sz : Orbs3973N2.size = 5 := by simp [Orbs3973N2, OrbTree.size, Orbs397_3_s0_sz,
  Orbs397_3_s1_sz]

/-- Auxiliary def `Orbs3973S3`. -/
def Orbs3973S3 : OrbTree :=
  .node 142 (1, 7, 3, 16, 5, 9)
  (.node 141 (1, 7, 3, 9, 20, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s3_ok : Orbs3973S3.allOk = true := by decide
private theorem Orbs397_3_s3_sz : Orbs3973S3.size = 2 := by decide

/-- Auxiliary def `Orbs3973S4`. -/
def Orbs3973S4 : OrbTree :=
  .node 145 (1, 7, 3, 20, 7, 20)
  (.node 144 (1, 7, 3, 16, 20, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s4_ok : Orbs3973S4.allOk = true := by decide
private theorem Orbs397_3_s4_sz : Orbs3973S4.size = 2 := by decide

private theorem Orbs397_3_n5_vok : checkOrbRep (1, 7, 3, 16, 10, 20) = true := by decide
/-- Auxiliary def `Orbs3973N5`. -/
def Orbs3973N5 : OrbTree := .node 143 (1, 7, 3, 16, 10, 20) Orbs3973S3 Orbs3973S4
theorem Orbs397_3_n5_ok : Orbs3973N5.allOk = true := by simp [Orbs3973N5, OrbTree.allOk,
  Orbs397_3_n5_vok, Orbs397_3_s3_ok, Orbs397_3_s4_ok]
theorem Orbs397_3_n5_sz : Orbs3973N5.size = 5 := by simp [Orbs3973N5, OrbTree.size, Orbs397_3_s3_sz,
  Orbs397_3_s4_sz]

private theorem Orbs397_3_n6_vok : checkOrbRep (1, 7, 3, 9, 17, 20) = true := by decide
/-- Auxiliary def `Orbs3973N6`. -/
def Orbs3973N6 : OrbTree := .node 140 (1, 7, 3, 9, 17, 20) Orbs3973N2 Orbs3973N5
theorem Orbs397_3_n6_ok : Orbs3973N6.allOk = true := by simp [Orbs3973N6, OrbTree.allOk,
  Orbs397_3_n6_vok, Orbs397_3_n2_ok, Orbs397_3_n5_ok]
theorem Orbs397_3_n6_sz : Orbs3973N6.size = 11 := by simp [Orbs3973N6, OrbTree.size,
  Orbs397_3_n2_sz, Orbs397_3_n5_sz]

/-- Auxiliary def `Orbs3973S7`. -/
def Orbs3973S7 : OrbTree :=
  .node 148 (1, 7, 7, 4, 19, 19)
  (.node 147 (1, 7, 3, 20, 10, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s7_ok : Orbs3973S7.allOk = true := by decide
private theorem Orbs397_3_s7_sz : Orbs3973S7.size = 2 := by decide

/-- Auxiliary def `Orbs3973S8`. -/
def Orbs3973S8 : OrbTree :=
  .node 151 (1, 7, 7, 20, 19, 18)
  (.node 150 (1, 7, 7, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s8_ok : Orbs3973S8.allOk = true := by decide
private theorem Orbs397_3_s8_sz : Orbs3973S8.size = 2 := by decide

private theorem Orbs397_3_n9_vok : checkOrbRep (1, 7, 7, 18, 19, 20) = true := by decide
/-- Auxiliary def `Orbs3973N9`. -/
def Orbs3973N9 : OrbTree := .node 149 (1, 7, 7, 18, 19, 20) Orbs3973S7 Orbs3973S8
theorem Orbs397_3_n9_ok : Orbs3973N9.allOk = true := by simp [Orbs3973N9, OrbTree.allOk,
  Orbs397_3_n9_vok, Orbs397_3_s7_ok, Orbs397_3_s8_ok]
theorem Orbs397_3_n9_sz : Orbs3973N9.size = 5 := by simp [Orbs3973N9, OrbTree.size, Orbs397_3_s7_sz,
  Orbs397_3_s8_sz]

/-- Auxiliary def `Orbs3973S10`. -/
def Orbs3973S10 : OrbTree :=
  .node 154 (1, 7, 8, 15, 20, 20)
  (.node 153 (1, 7, 8, 4, 19, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s10_ok : Orbs3973S10.allOk = true := by decide
private theorem Orbs397_3_s10_sz : Orbs3973S10.size = 2 := by decide

/-- Auxiliary def `Orbs3973S11`. -/
def Orbs3973S11 : OrbTree :=
  .node 156 (1, 7, 8, 16, 19, 20) .leaf .leaf
private theorem Orbs397_3_s11_ok : Orbs3973S11.allOk = true := by decide
private theorem Orbs397_3_s11_sz : Orbs3973S11.size = 1 := by decide

private theorem Orbs397_3_n12_vok : checkOrbRep (1, 7, 8, 16, 5, 18) = true := by decide
/-- Auxiliary def `Orbs3973N12`. -/
def Orbs3973N12 : OrbTree := .node 155 (1, 7, 8, 16, 5, 18) Orbs3973S10 Orbs3973S11
theorem Orbs397_3_n12_ok : Orbs3973N12.allOk = true := by simp [Orbs3973N12, OrbTree.allOk,
  Orbs397_3_n12_vok, Orbs397_3_s10_ok, Orbs397_3_s11_ok]
theorem Orbs397_3_n12_sz : Orbs3973N12.size = 4 := by simp [Orbs3973N12, OrbTree.size,
  Orbs397_3_s10_sz, Orbs397_3_s11_sz]

private theorem Orbs397_3_n13_vok : checkOrbRep (1, 7, 8, 4, 17, 19) = true := by decide
/-- Auxiliary def `Orbs3973N13`. -/
def Orbs3973N13 : OrbTree := .node 152 (1, 7, 8, 4, 17, 19) Orbs3973N9 Orbs3973N12
theorem Orbs397_3_n13_ok : Orbs3973N13.allOk = true := by simp [Orbs3973N13, OrbTree.allOk,
  Orbs397_3_n13_vok, Orbs397_3_n9_ok, Orbs397_3_n12_ok]
theorem Orbs397_3_n13_sz : Orbs3973N13.size = 10 := by simp [Orbs3973N13, OrbTree.size,
  Orbs397_3_n9_sz, Orbs397_3_n12_sz]

private theorem Orbs397_3_n14_vok : checkOrbRep (1, 7, 3, 20, 9, 17) = true := by decide
/-- Auxiliary def `Orbs3973N14`. -/
def Orbs3973N14 : OrbTree := .node 146 (1, 7, 3, 20, 9, 17) Orbs3973N6 Orbs3973N13
theorem Orbs397_3_n14_ok : Orbs3973N14.allOk = true := by simp [Orbs3973N14, OrbTree.allOk,
  Orbs397_3_n14_vok, Orbs397_3_n6_ok, Orbs397_3_n13_ok]
theorem Orbs397_3_n14_sz : Orbs3973N14.size = 22 := by simp [Orbs3973N14, OrbTree.size,
  Orbs397_3_n6_sz, Orbs397_3_n13_sz]

/-- Auxiliary def `Orbs3973S15`. -/
def Orbs3973S15 : OrbTree :=
  .node 159 (1, 7, 8, 18, 17, 20)
  (.node 158 (1, 7, 8, 18, 5, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s15_ok : Orbs3973S15.allOk = true := by decide
private theorem Orbs397_3_s15_sz : Orbs3973S15.size = 2 := by decide

/-- Auxiliary def `Orbs3973S16`. -/
def Orbs3973S16 : OrbTree :=
  .node 162 (1, 7, 8, 20, 16, 19)
  (.node 161 (1, 7, 8, 20, 15, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s16_ok : Orbs3973S16.allOk = true := by decide
private theorem Orbs397_3_s16_sz : Orbs3973S16.size = 2 := by decide

private theorem Orbs397_3_n17_vok : checkOrbRep (1, 7, 8, 18, 20, 17) = true := by decide
/-- Auxiliary def `Orbs3973N17`. -/
def Orbs3973N17 : OrbTree := .node 160 (1, 7, 8, 18, 20, 17) Orbs3973S15 Orbs3973S16
theorem Orbs397_3_n17_ok : Orbs3973N17.allOk = true := by simp [Orbs3973N17, OrbTree.allOk,
  Orbs397_3_n17_vok, Orbs397_3_s15_ok, Orbs397_3_s16_ok]
theorem Orbs397_3_n17_sz : Orbs3973N17.size = 5 := by simp [Orbs3973N17, OrbTree.size,
  Orbs397_3_s15_sz, Orbs397_3_s16_sz]

/-- Auxiliary def `Orbs3973S18`. -/
def Orbs3973S18 : OrbTree :=
  .node 165 (1, 7, 15, 4, 19, 10)
  (.node 164 (1, 7, 15, 4, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s18_ok : Orbs3973S18.allOk = true := by decide
private theorem Orbs397_3_s18_sz : Orbs3973S18.size = 2 := by decide

/-- Auxiliary def `Orbs3973S19`. -/
def Orbs3973S19 : OrbTree :=
  .node 167 (1, 7, 15, 9, 19, 20) .leaf .leaf
private theorem Orbs397_3_s19_ok : Orbs3973S19.allOk = true := by decide
private theorem Orbs397_3_s19_sz : Orbs3973S19.size = 1 := by decide

private theorem Orbs397_3_n20_vok : checkOrbRep (1, 7, 15, 8, 20, 20) = true := by decide
/-- Auxiliary def `Orbs3973N20`. -/
def Orbs3973N20 : OrbTree := .node 166 (1, 7, 15, 8, 20, 20) Orbs3973S18 Orbs3973S19
theorem Orbs397_3_n20_ok : Orbs3973N20.allOk = true := by simp [Orbs3973N20, OrbTree.allOk,
  Orbs397_3_n20_vok, Orbs397_3_s18_ok, Orbs397_3_s19_ok]
theorem Orbs397_3_n20_sz : Orbs3973N20.size = 4 := by simp [Orbs3973N20, OrbTree.size,
  Orbs397_3_s18_sz, Orbs397_3_s19_sz]

private theorem Orbs397_3_n21_vok : checkOrbRep (1, 7, 8, 20, 17, 18) = true := by decide
/-- Auxiliary def `Orbs3973N21`. -/
def Orbs3973N21 : OrbTree := .node 163 (1, 7, 8, 20, 17, 18) Orbs3973N17 Orbs3973N20
theorem Orbs397_3_n21_ok : Orbs3973N21.allOk = true := by simp [Orbs3973N21, OrbTree.allOk,
  Orbs397_3_n21_vok, Orbs397_3_n17_ok, Orbs397_3_n20_ok]
theorem Orbs397_3_n21_sz : Orbs3973N21.size = 10 := by simp [Orbs3973N21, OrbTree.size,
  Orbs397_3_n17_sz, Orbs397_3_n20_sz]

/-- Auxiliary def `Orbs3973S22`. -/
def Orbs3973S22 : OrbTree :=
  .node 170 (1, 7, 15, 18, 20, 10)
  (.node 169 (1, 7, 15, 18, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s22_ok : Orbs3973S22.allOk = true := by decide
private theorem Orbs397_3_s22_sz : Orbs3973S22.size = 2 := by decide

/-- Auxiliary def `Orbs3973S23`. -/
def Orbs3973S23 : OrbTree :=
  .node 173 (1, 7, 15, 20, 10, 18)
  (.node 172 (1, 7, 15, 20, 9, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s23_ok : Orbs3973S23.allOk = true := by decide
private theorem Orbs397_3_s23_sz : Orbs3973S23.size = 2 := by decide

private theorem Orbs397_3_n24_vok : checkOrbRep (1, 7, 15, 20, 8, 20) = true := by decide
/-- Auxiliary def `Orbs3973N24`. -/
def Orbs3973N24 : OrbTree := .node 171 (1, 7, 15, 20, 8, 20) Orbs3973S22 Orbs3973S23
theorem Orbs397_3_n24_ok : Orbs3973N24.allOk = true := by simp [Orbs3973N24, OrbTree.allOk,
  Orbs397_3_n24_vok, Orbs397_3_s22_ok, Orbs397_3_s23_ok]
theorem Orbs397_3_n24_sz : Orbs3973N24.size = 5 := by simp [Orbs3973N24, OrbTree.size,
  Orbs397_3_s22_sz, Orbs397_3_s23_sz]

/-- Auxiliary def `Orbs3973S25`. -/
def Orbs3973S25 : OrbTree :=
  .node 176 (1, 7, 18, 5, 15, 9)
  (.node 175 (1, 7, 18, 5, 8, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s25_ok : Orbs3973S25.allOk = true := by decide
private theorem Orbs397_3_s25_sz : Orbs3973S25.size = 2 := by decide

/-- Auxiliary def `Orbs3973S26`. -/
def Orbs3973S26 : OrbTree :=
  .node 178 (1, 7, 18, 7, 19, 20) .leaf .leaf
private theorem Orbs397_3_s26_ok : Orbs3973S26.allOk = true := by decide
private theorem Orbs397_3_s26_sz : Orbs3973S26.size = 1 := by decide

private theorem Orbs397_3_n27_vok : checkOrbRep (1, 7, 18, 5, 18, 7) = true := by decide
/-- Auxiliary def `Orbs3973N27`. -/
def Orbs3973N27 : OrbTree := .node 177 (1, 7, 18, 5, 18, 7) Orbs3973S25 Orbs3973S26
theorem Orbs397_3_n27_ok : Orbs3973N27.allOk = true := by simp [Orbs3973N27, OrbTree.allOk,
  Orbs397_3_n27_vok, Orbs397_3_s25_ok, Orbs397_3_s26_ok]
theorem Orbs397_3_n27_sz : Orbs3973N27.size = 4 := by simp [Orbs3973N27, OrbTree.size,
  Orbs397_3_s25_sz, Orbs397_3_s26_sz]

private theorem Orbs397_3_n28_vok : checkOrbRep (1, 7, 18, 5, 7, 18) = true := by decide
/-- Auxiliary def `Orbs3973N28`. -/
def Orbs3973N28 : OrbTree := .node 174 (1, 7, 18, 5, 7, 18) Orbs3973N24 Orbs3973N27
theorem Orbs397_3_n28_ok : Orbs3973N28.allOk = true := by simp [Orbs3973N28, OrbTree.allOk,
  Orbs397_3_n28_vok, Orbs397_3_n24_ok, Orbs397_3_n27_ok]
theorem Orbs397_3_n28_sz : Orbs3973N28.size = 10 := by simp [Orbs3973N28, OrbTree.size,
  Orbs397_3_n24_sz, Orbs397_3_n27_sz]

private theorem Orbs397_3_n29_vok : checkOrbRep (1, 7, 15, 9, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3973N29`. -/
def Orbs3973N29 : OrbTree := .node 168 (1, 7, 15, 9, 20, 19) Orbs3973N21 Orbs3973N28
theorem Orbs397_3_n29_ok : Orbs3973N29.allOk = true := by simp [Orbs3973N29, OrbTree.allOk,
  Orbs397_3_n29_vok, Orbs397_3_n21_ok, Orbs397_3_n28_ok]
theorem Orbs397_3_n29_sz : Orbs3973N29.size = 21 := by simp [Orbs3973N29, OrbTree.size,
  Orbs397_3_n21_sz, Orbs397_3_n28_sz]

private theorem Orbs397_3_n30_vok : checkOrbRep (1, 7, 8, 16, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3973N30`. -/
def Orbs3973N30 : OrbTree := .node 157 (1, 7, 8, 16, 20, 19) Orbs3973N14 Orbs3973N29
theorem Orbs397_3_n30_ok : Orbs3973N30.allOk = true := by simp [Orbs3973N30, OrbTree.allOk,
  Orbs397_3_n30_vok, Orbs397_3_n14_ok, Orbs397_3_n29_ok]
theorem Orbs397_3_n30_sz : Orbs3973N30.size = 44 := by simp [Orbs3973N30, OrbTree.size,
  Orbs397_3_n14_sz, Orbs397_3_n29_sz]

/-- Auxiliary def `orbTree3`. -/
def orbTree3 : OrbTree := Orbs3973N30
theorem orbTree_3_ok : orbTree3.allOk = true := Orbs397_3_n30_ok
theorem orbTree_3_sz : orbTree3.size = 44 := Orbs397_3_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
