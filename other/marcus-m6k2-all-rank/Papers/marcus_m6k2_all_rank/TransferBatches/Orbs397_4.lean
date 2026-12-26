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
# Orbs397_4
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_4` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3974S0`. -/
def Orbs3974S0 : OrbTree :=
  .node 181 (1, 7, 18, 8, 20, 17)
  (.node 180 (1, 7, 18, 8, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s0_ok : Orbs3974S0.allOk = true := by decide
private theorem Orbs397_4_s0_sz : Orbs3974S0.size = 2 := by decide

/-- Auxiliary def `Orbs3974S1`. -/
def Orbs3974S1 : OrbTree :=
  .node 184 (1, 7, 18, 10, 15, 20)
  (.node 183 (1, 7, 18, 9, 19, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s1_ok : Orbs3974S1.allOk = true := by decide
private theorem Orbs397_4_s1_sz : Orbs3974S1.size = 2 := by decide

private theorem Orbs397_4_n2_vok : checkOrbRep (1, 7, 18, 9, 17, 19) = true := by decide
/-- Auxiliary def `Orbs3974N2`. -/
def Orbs3974N2 : OrbTree := .node 182 (1, 7, 18, 9, 17, 19) Orbs3974S0 Orbs3974S1
theorem Orbs397_4_n2_ok : Orbs3974N2.allOk = true := by simp [Orbs3974N2, OrbTree.allOk,
  Orbs397_4_n2_vok, Orbs397_4_s0_ok, Orbs397_4_s1_ok]
theorem Orbs397_4_n2_sz : Orbs3974N2.size = 5 := by simp [Orbs3974N2, OrbTree.size, Orbs397_4_s0_sz,
  Orbs397_4_s1_sz]

/-- Auxiliary def `Orbs3974S3`. -/
def Orbs3974S3 : OrbTree :=
  .node 187 (1, 7, 18, 10, 18, 17)
  (.node 186 (1, 7, 18, 10, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s3_ok : Orbs3974S3.allOk = true := by decide
private theorem Orbs397_4_s3_sz : Orbs3974S3.size = 2 := by decide

/-- Auxiliary def `Orbs3974S4`. -/
def Orbs3974S4 : OrbTree :=
  .node 190 (1, 7, 18, 15, 20, 10)
  (.node 189 (1, 7, 18, 10, 20, 15) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s4_ok : Orbs3974S4.allOk = true := by decide
private theorem Orbs397_4_s4_sz : Orbs3974S4.size = 2 := by decide

private theorem Orbs397_4_n5_vok : checkOrbRep (1, 7, 18, 10, 19, 16) = true := by decide
/-- Auxiliary def `Orbs3974N5`. -/
def Orbs3974N5 : OrbTree := .node 188 (1, 7, 18, 10, 19, 16) Orbs3974S3 Orbs3974S4
theorem Orbs397_4_n5_ok : Orbs3974N5.allOk = true := by simp [Orbs3974N5, OrbTree.allOk,
  Orbs397_4_n5_vok, Orbs397_4_s3_ok, Orbs397_4_s4_ok]
theorem Orbs397_4_n5_sz : Orbs3974N5.size = 5 := by simp [Orbs3974N5, OrbTree.size, Orbs397_4_s3_sz,
  Orbs397_4_s4_sz]

private theorem Orbs397_4_n6_vok : checkOrbRep (1, 7, 18, 10, 16, 19) = true := by decide
/-- Auxiliary def `Orbs3974N6`. -/
def Orbs3974N6 : OrbTree := .node 185 (1, 7, 18, 10, 16, 19) Orbs3974N2 Orbs3974N5
theorem Orbs397_4_n6_ok : Orbs3974N6.allOk = true := by simp [Orbs3974N6, OrbTree.allOk,
  Orbs397_4_n6_vok, Orbs397_4_n2_ok, Orbs397_4_n5_ok]
theorem Orbs397_4_n6_sz : Orbs3974N6.size = 11 := by simp [Orbs3974N6, OrbTree.size,
  Orbs397_4_n2_sz, Orbs397_4_n5_sz]

/-- Auxiliary def `Orbs3974S7`. -/
def Orbs3974S7 : OrbTree :=
  .node 193 (1, 7, 18, 17, 19, 9)
  (.node 192 (1, 7, 18, 17, 18, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s7_ok : Orbs3974S7.allOk = true := by decide
private theorem Orbs397_4_s7_sz : Orbs3974S7.size = 2 := by decide

/-- Auxiliary def `Orbs3974S8`. -/
def Orbs3974S8 : OrbTree :=
  .node 196 (1, 7, 18, 20, 19, 7)
  (.node 195 (1, 7, 18, 19, 20, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s8_ok : Orbs3974S8.allOk = true := by decide
private theorem Orbs397_4_s8_sz : Orbs3974S8.size = 2 := by decide

private theorem Orbs397_4_n9_vok : checkOrbRep (1, 7, 18, 17, 20, 8) = true := by decide
/-- Auxiliary def `Orbs3974N9`. -/
def Orbs3974N9 : OrbTree := .node 194 (1, 7, 18, 17, 20, 8) Orbs3974S7 Orbs3974S8
theorem Orbs397_4_n9_ok : Orbs3974N9.allOk = true := by simp [Orbs3974N9, OrbTree.allOk,
  Orbs397_4_n9_vok, Orbs397_4_s7_ok, Orbs397_4_s8_ok]
theorem Orbs397_4_n9_sz : Orbs3974N9.size = 5 := by simp [Orbs3974N9, OrbTree.size, Orbs397_4_s7_sz,
  Orbs397_4_s8_sz]

/-- Auxiliary def `Orbs3974S10`. -/
def Orbs3974S10 : OrbTree :=
  .node 199 (1, 15, 4, 7, 19, 10)
  (.node 198 (1, 15, 4, 7, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s10_ok : Orbs3974S10.allOk = true := by decide
private theorem Orbs397_4_s10_sz : Orbs3974S10.size = 2 := by decide

/-- Auxiliary def `Orbs3974S11`. -/
def Orbs3974S11 : OrbTree :=
  .node 201 (1, 15, 4, 10, 8, 17) .leaf .leaf
private theorem Orbs397_4_s11_ok : Orbs3974S11.allOk = true := by decide
private theorem Orbs397_4_s11_sz : Orbs3974S11.size = 1 := by decide

private theorem Orbs397_4_n12_vok : checkOrbRep (1, 15, 4, 8, 10, 17) = true := by decide
/-- Auxiliary def `Orbs3974N12`. -/
def Orbs3974N12 : OrbTree := .node 200 (1, 15, 4, 8, 10, 17) Orbs3974S10 Orbs3974S11
theorem Orbs397_4_n12_ok : Orbs3974N12.allOk = true := by simp [Orbs3974N12, OrbTree.allOk,
  Orbs397_4_n12_vok, Orbs397_4_s10_ok, Orbs397_4_s11_ok]
theorem Orbs397_4_n12_sz : Orbs3974N12.size = 4 := by simp [Orbs3974N12, OrbTree.size,
  Orbs397_4_s10_sz, Orbs397_4_s11_sz]

private theorem Orbs397_4_n13_vok : checkOrbRep (1, 15, 4, 5, 8, 7) = true := by decide
/-- Auxiliary def `Orbs3974N13`. -/
def Orbs3974N13 : OrbTree := .node 197 (1, 15, 4, 5, 8, 7) Orbs3974N9 Orbs3974N12
theorem Orbs397_4_n13_ok : Orbs3974N13.allOk = true := by simp [Orbs3974N13, OrbTree.allOk,
  Orbs397_4_n13_vok, Orbs397_4_n9_ok, Orbs397_4_n12_ok]
theorem Orbs397_4_n13_sz : Orbs3974N13.size = 10 := by simp [Orbs3974N13, OrbTree.size,
  Orbs397_4_n9_sz, Orbs397_4_n12_sz]

private theorem Orbs397_4_n14_vok : checkOrbRep (1, 7, 18, 16, 19, 10) = true := by decide
/-- Auxiliary def `Orbs3974N14`. -/
def Orbs3974N14 : OrbTree := .node 191 (1, 7, 18, 16, 19, 10) Orbs3974N6 Orbs3974N13
theorem Orbs397_4_n14_ok : Orbs3974N14.allOk = true := by simp [Orbs3974N14, OrbTree.allOk,
  Orbs397_4_n14_vok, Orbs397_4_n6_ok, Orbs397_4_n13_ok]
theorem Orbs397_4_n14_sz : Orbs3974N14.size = 22 := by simp [Orbs3974N14, OrbTree.size,
  Orbs397_4_n6_sz, Orbs397_4_n13_sz]

/-- Auxiliary def `Orbs3974S15`. -/
def Orbs3974S15 : OrbTree :=
  .node 204 (1, 15, 4, 15, 10, 10)
  (.node 203 (1, 15, 4, 10, 19, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s15_ok : Orbs3974S15.allOk = true := by decide
private theorem Orbs397_4_s15_sz : Orbs3974S15.size = 2 := by decide

/-- Auxiliary def `Orbs3974S16`. -/
def Orbs3974S16 : OrbTree :=
  .node 207 (1, 15, 7, 9, 19, 20)
  (.node 206 (1, 15, 7, 8, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s16_ok : Orbs3974S16.allOk = true := by decide
private theorem Orbs397_4_s16_sz : Orbs3974S16.size = 2 := by decide

private theorem Orbs397_4_n17_vok : checkOrbRep (1, 15, 4, 17, 10, 8) = true := by decide
/-- Auxiliary def `Orbs3974N17`. -/
def Orbs3974N17 : OrbTree := .node 205 (1, 15, 4, 17, 10, 8) Orbs3974S15 Orbs3974S16
theorem Orbs397_4_n17_ok : Orbs3974N17.allOk = true := by simp [Orbs3974N17, OrbTree.allOk,
  Orbs397_4_n17_vok, Orbs397_4_s15_ok, Orbs397_4_s16_ok]
theorem Orbs397_4_n17_sz : Orbs3974N17.size = 5 := by simp [Orbs3974N17, OrbTree.size,
  Orbs397_4_s15_sz, Orbs397_4_s16_sz]

/-- Auxiliary def `Orbs3974S18`. -/
def Orbs3974S18 : OrbTree :=
  .node 210 (1, 15, 7, 18, 20, 10)
  (.node 209 (1, 15, 7, 18, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s18_ok : Orbs3974S18.allOk = true := by decide
private theorem Orbs397_4_s18_sz : Orbs3974S18.size = 2 := by decide

/-- Auxiliary def `Orbs3974S19`. -/
def Orbs3974S19 : OrbTree :=
  .node 212 (1, 15, 7, 20, 9, 19) .leaf .leaf
private theorem Orbs397_4_s19_ok : Orbs3974S19.allOk = true := by decide
private theorem Orbs397_4_s19_sz : Orbs3974S19.size = 1 := by decide

private theorem Orbs397_4_n20_vok : checkOrbRep (1, 15, 7, 20, 8, 20) = true := by decide
/-- Auxiliary def `Orbs3974N20`. -/
def Orbs3974N20 : OrbTree := .node 211 (1, 15, 7, 20, 8, 20) Orbs3974S18 Orbs3974S19
theorem Orbs397_4_n20_ok : Orbs3974N20.allOk = true := by simp [Orbs3974N20, OrbTree.allOk,
  Orbs397_4_n20_vok, Orbs397_4_s18_ok, Orbs397_4_s19_ok]
theorem Orbs397_4_n20_sz : Orbs3974N20.size = 4 := by simp [Orbs3974N20, OrbTree.size,
  Orbs397_4_s18_sz, Orbs397_4_s19_sz]

private theorem Orbs397_4_n21_vok : checkOrbRep (1, 15, 7, 9, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3974N21`. -/
def Orbs3974N21 : OrbTree := .node 208 (1, 15, 7, 9, 20, 19) Orbs3974N17 Orbs3974N20
theorem Orbs397_4_n21_ok : Orbs3974N21.allOk = true := by simp [Orbs3974N21, OrbTree.allOk,
  Orbs397_4_n21_vok, Orbs397_4_n17_ok, Orbs397_4_n20_ok]
theorem Orbs397_4_n21_sz : Orbs3974N21.size = 10 := by simp [Orbs3974N21, OrbTree.size,
  Orbs397_4_n17_sz, Orbs397_4_n20_sz]

/-- Auxiliary def `Orbs3974S22`. -/
def Orbs3974S22 : OrbTree :=
  .node 215 (1, 15, 8, 9, 17, 20)
  (.node 214 (1, 15, 8, 7, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s22_ok : Orbs3974S22.allOk = true := by decide
private theorem Orbs397_4_s22_sz : Orbs3974S22.size = 2 := by decide

/-- Auxiliary def `Orbs3974S23`. -/
def Orbs3974S23 : OrbTree :=
  .node 218 (1, 15, 8, 16, 20, 10)
  (.node 217 (1, 15, 8, 16, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s23_ok : Orbs3974S23.allOk = true := by decide
private theorem Orbs397_4_s23_sz : Orbs3974S23.size = 2 := by decide

private theorem Orbs397_4_n24_vok : checkOrbRep (1, 15, 8, 9, 20, 17) = true := by decide
/-- Auxiliary def `Orbs3974N24`. -/
def Orbs3974N24 : OrbTree := .node 216 (1, 15, 8, 9, 20, 17) Orbs3974S22 Orbs3974S23
theorem Orbs397_4_n24_ok : Orbs3974N24.allOk = true := by simp [Orbs3974N24, OrbTree.allOk,
  Orbs397_4_n24_vok, Orbs397_4_s22_ok, Orbs397_4_s23_ok]
theorem Orbs397_4_n24_sz : Orbs3974N24.size = 5 := by simp [Orbs3974N24, OrbTree.size,
  Orbs397_4_s22_sz, Orbs397_4_s23_sz]

/-- Auxiliary def `Orbs3974S25`. -/
def Orbs3974S25 : OrbTree :=
  .node 221 (1, 15, 8, 20, 10, 16)
  (.node 220 (1, 15, 8, 20, 9, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s25_ok : Orbs3974S25.allOk = true := by decide
private theorem Orbs397_4_s25_sz : Orbs3974S25.size = 2 := by decide

/-- Auxiliary def `Orbs3974S26`. -/
def Orbs3974S26 : OrbTree :=
  .node 223 (1, 15, 9, 9, 17, 19) .leaf .leaf
private theorem Orbs397_4_s26_ok : Orbs3974S26.allOk = true := by decide
private theorem Orbs397_4_s26_sz : Orbs3974S26.size = 1 := by decide

private theorem Orbs397_4_n27_vok : checkOrbRep (1, 15, 9, 9, 5, 15) = true := by decide
/-- Auxiliary def `Orbs3974N27`. -/
def Orbs3974N27 : OrbTree := .node 222 (1, 15, 9, 9, 5, 15) Orbs3974S25 Orbs3974S26
theorem Orbs397_4_n27_ok : Orbs3974N27.allOk = true := by simp [Orbs3974N27, OrbTree.allOk,
  Orbs397_4_n27_vok, Orbs397_4_s25_ok, Orbs397_4_s26_ok]
theorem Orbs397_4_n27_sz : Orbs3974N27.size = 4 := by simp [Orbs3974N27, OrbTree.size,
  Orbs397_4_s25_sz, Orbs397_4_s26_sz]

private theorem Orbs397_4_n28_vok : checkOrbRep (1, 15, 8, 20, 7, 20) = true := by decide
/-- Auxiliary def `Orbs3974N28`. -/
def Orbs3974N28 : OrbTree := .node 219 (1, 15, 8, 20, 7, 20) Orbs3974N24 Orbs3974N27
theorem Orbs397_4_n28_ok : Orbs3974N28.allOk = true := by simp [Orbs3974N28, OrbTree.allOk,
  Orbs397_4_n28_vok, Orbs397_4_n24_ok, Orbs397_4_n27_ok]
theorem Orbs397_4_n28_sz : Orbs3974N28.size = 10 := by simp [Orbs3974N28, OrbTree.size,
  Orbs397_4_n24_sz, Orbs397_4_n27_sz]

private theorem Orbs397_4_n29_vok : checkOrbRep (1, 15, 7, 20, 10, 18) = true := by decide
/-- Auxiliary def `Orbs3974N29`. -/
def Orbs3974N29 : OrbTree := .node 213 (1, 15, 7, 20, 10, 18) Orbs3974N21 Orbs3974N28
theorem Orbs397_4_n29_ok : Orbs3974N29.allOk = true := by simp [Orbs3974N29, OrbTree.allOk,
  Orbs397_4_n29_vok, Orbs397_4_n21_ok, Orbs397_4_n28_ok]
theorem Orbs397_4_n29_sz : Orbs3974N29.size = 21 := by simp [Orbs3974N29, OrbTree.size,
  Orbs397_4_n21_sz, Orbs397_4_n28_sz]

private theorem Orbs397_4_n30_vok : checkOrbRep (1, 15, 4, 10, 10, 15) = true := by decide
/-- Auxiliary def `Orbs3974N30`. -/
def Orbs3974N30 : OrbTree := .node 202 (1, 15, 4, 10, 10, 15) Orbs3974N14 Orbs3974N29
theorem Orbs397_4_n30_ok : Orbs3974N30.allOk = true := by simp [Orbs3974N30, OrbTree.allOk,
  Orbs397_4_n30_vok, Orbs397_4_n14_ok, Orbs397_4_n29_ok]
theorem Orbs397_4_n30_sz : Orbs3974N30.size = 44 := by simp [Orbs3974N30, OrbTree.size,
  Orbs397_4_n14_sz, Orbs397_4_n29_sz]

/-- Auxiliary def `orbTree4`. -/
def orbTree4 : OrbTree := Orbs3974N30
theorem orbTree_4_ok : orbTree4.allOk = true := Orbs397_4_n30_ok
theorem orbTree_4_sz : orbTree4.size = 44 := Orbs397_4_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
