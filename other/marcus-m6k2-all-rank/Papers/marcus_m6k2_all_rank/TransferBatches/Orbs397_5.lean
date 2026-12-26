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
# Orbs397_5
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_5` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3975S0`. -/
def Orbs3975S0 : OrbTree :=
  .node 226 (1, 15, 9, 10, 17, 18)
  (.node 225 (1, 15, 9, 10, 16, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s0_ok : Orbs3975S0.allOk = true := by decide
private theorem Orbs397_5_s0_sz : Orbs3975S0.size = 2 := by decide

/-- Auxiliary def `Orbs3975S1`. -/
def Orbs3975S1 : OrbTree :=
  .node 229 (1, 15, 9, 15, 10, 20)
  (.node 228 (1, 15, 9, 10, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s1_ok : Orbs3975S1.allOk = true := by decide
private theorem Orbs397_5_s1_sz : Orbs3975S1.size = 2 := by decide

private theorem Orbs397_5_n2_vok : checkOrbRep (1, 15, 9, 10, 18, 17) = true := by decide
/-- Auxiliary def `Orbs3975N2`. -/
def Orbs3975N2 : OrbTree := .node 227 (1, 15, 9, 10, 18, 17) Orbs3975S0 Orbs3975S1
theorem Orbs397_5_n2_ok : Orbs3975N2.allOk = true := by simp [Orbs3975N2, OrbTree.allOk,
  Orbs397_5_n2_vok, Orbs397_5_s0_ok, Orbs397_5_s1_ok]
theorem Orbs397_5_n2_sz : Orbs3975N2.size = 5 := by simp [Orbs3975N2, OrbTree.size, Orbs397_5_s0_sz,
  Orbs397_5_s1_sz]

/-- Auxiliary def `Orbs3975S3`. -/
def Orbs3975S3 : OrbTree :=
  .node 232 (1, 15, 9, 16, 19, 10)
  (.node 231 (1, 15, 9, 16, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s3_ok : Orbs3975S3.allOk = true := by decide
private theorem Orbs397_5_s3_sz : Orbs3975S3.size = 2 := by decide

/-- Auxiliary def `Orbs3975S4`. -/
def Orbs3975S4 : OrbTree :=
  .node 235 (1, 15, 9, 17, 10, 18)
  (.node 234 (1, 15, 9, 17, 9, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s4_ok : Orbs3975S4.allOk = true := by decide
private theorem Orbs397_5_s4_sz : Orbs3975S4.size = 2 := by decide

private theorem Orbs397_5_n5_vok : checkOrbRep (1, 15, 9, 17, 8, 20) = true := by decide
/-- Auxiliary def `Orbs3975N5`. -/
def Orbs3975N5 : OrbTree := .node 233 (1, 15, 9, 17, 8, 20) Orbs3975S3 Orbs3975S4
theorem Orbs397_5_n5_ok : Orbs3975N5.allOk = true := by simp [Orbs3975N5, OrbTree.allOk,
  Orbs397_5_n5_vok, Orbs397_5_s3_ok, Orbs397_5_s4_ok]
theorem Orbs397_5_n5_sz : Orbs3975N5.size = 5 := by simp [Orbs3975N5, OrbTree.size, Orbs397_5_s3_sz,
  Orbs397_5_s4_sz]

private theorem Orbs397_5_n6_vok : checkOrbRep (1, 15, 9, 15, 20, 10) = true := by decide
/-- Auxiliary def `Orbs3975N6`. -/
def Orbs3975N6 : OrbTree := .node 230 (1, 15, 9, 15, 20, 10) Orbs3975N2 Orbs3975N5
theorem Orbs397_5_n6_ok : Orbs3975N6.allOk = true := by simp [Orbs3975N6, OrbTree.allOk,
  Orbs397_5_n6_vok, Orbs397_5_n2_ok, Orbs397_5_n5_ok]
theorem Orbs397_5_n6_sz : Orbs3975N6.size = 11 := by simp [Orbs3975N6, OrbTree.size,
  Orbs397_5_n2_sz, Orbs397_5_n5_sz]

/-- Auxiliary def `Orbs3975S7`. -/
def Orbs3975S7 : OrbTree :=
  .node 238 (1, 15, 9, 17, 20, 8)
  (.node 237 (1, 15, 9, 17, 19, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s7_ok : Orbs3975S7.allOk = true := by decide
private theorem Orbs397_5_s7_sz : Orbs3975S7.size = 2 := by decide

/-- Auxiliary def `Orbs3975S8`. -/
def Orbs3975S8 : OrbTree :=
  .node 241 (1, 15, 9, 19, 7, 20)
  (.node 240 (1, 15, 9, 18, 17, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s8_ok : Orbs3975S8.allOk = true := by decide
private theorem Orbs397_5_s8_sz : Orbs3975S8.size = 2 := by decide

private theorem Orbs397_5_n9_vok : checkOrbRep (1, 15, 9, 18, 10, 17) = true := by decide
/-- Auxiliary def `Orbs3975N9`. -/
def Orbs3975N9 : OrbTree := .node 239 (1, 15, 9, 18, 10, 17) Orbs3975S7 Orbs3975S8
theorem Orbs397_5_n9_ok : Orbs3975N9.allOk = true := by simp [Orbs3975N9, OrbTree.allOk,
  Orbs397_5_n9_vok, Orbs397_5_s7_ok, Orbs397_5_s8_ok]
theorem Orbs397_5_n9_sz : Orbs3975N9.size = 5 := by simp [Orbs3975N9, OrbTree.size, Orbs397_5_s7_sz,
  Orbs397_5_s8_sz]

/-- Auxiliary def `Orbs3975S10`. -/
def Orbs3975S10 : OrbTree :=
  .node 244 (1, 15, 9, 19, 16, 10)
  (.node 243 (1, 15, 9, 19, 10, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s10_ok : Orbs3975S10.allOk = true := by decide
private theorem Orbs397_5_s10_sz : Orbs3975S10.size = 2 := by decide

/-- Auxiliary def `Orbs3975S11`. -/
def Orbs3975S11 : OrbTree :=
  .node 246 (1, 15, 9, 19, 20, 7) .leaf .leaf
private theorem Orbs397_5_s11_ok : Orbs3975S11.allOk = true := by decide
private theorem Orbs397_5_s11_sz : Orbs3975S11.size = 1 := by decide

private theorem Orbs397_5_n12_vok : checkOrbRep (1, 15, 9, 19, 17, 9) = true := by decide
/-- Auxiliary def `Orbs3975N12`. -/
def Orbs3975N12 : OrbTree := .node 245 (1, 15, 9, 19, 17, 9) Orbs3975S10 Orbs3975S11
theorem Orbs397_5_n12_ok : Orbs3975N12.allOk = true := by simp [Orbs3975N12, OrbTree.allOk,
  Orbs397_5_n12_vok, Orbs397_5_s10_ok, Orbs397_5_s11_ok]
theorem Orbs397_5_n12_sz : Orbs3975N12.size = 4 := by simp [Orbs3975N12, OrbTree.size,
  Orbs397_5_s10_sz, Orbs397_5_s11_sz]

private theorem Orbs397_5_n13_vok : checkOrbRep (1, 15, 9, 19, 9, 17) = true := by decide
/-- Auxiliary def `Orbs3975N13`. -/
def Orbs3975N13 : OrbTree := .node 242 (1, 15, 9, 19, 9, 17) Orbs3975N9 Orbs3975N12
theorem Orbs397_5_n13_ok : Orbs3975N13.allOk = true := by simp [Orbs3975N13, OrbTree.allOk,
  Orbs397_5_n13_vok, Orbs397_5_n9_ok, Orbs397_5_n12_ok]
theorem Orbs397_5_n13_sz : Orbs3975N13.size = 10 := by simp [Orbs3975N13, OrbTree.size,
  Orbs397_5_n9_sz, Orbs397_5_n12_sz]

private theorem Orbs397_5_n14_vok : checkOrbRep (1, 15, 9, 17, 18, 10) = true := by decide
/-- Auxiliary def `Orbs3975N14`. -/
def Orbs3975N14 : OrbTree := .node 236 (1, 15, 9, 17, 18, 10) Orbs3975N6 Orbs3975N13
theorem Orbs397_5_n14_ok : Orbs3975N14.allOk = true := by simp [Orbs3975N14, OrbTree.allOk,
  Orbs397_5_n14_vok, Orbs397_5_n6_ok, Orbs397_5_n13_ok]
theorem Orbs397_5_n14_sz : Orbs3975N14.size = 22 := by simp [Orbs3975N14, OrbTree.size,
  Orbs397_5_n6_sz, Orbs397_5_n13_sz]

/-- Auxiliary def `Orbs3975S15`. -/
def Orbs3975S15 : OrbTree :=
  .node 249 (1, 15, 9, 20, 10, 15)
  (.node 248 (1, 15, 9, 20, 8, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s15_ok : Orbs3975S15.allOk = true := by decide
private theorem Orbs397_5_s15_sz : Orbs3975S15.size = 2 := by decide

/-- Auxiliary def `Orbs3975S16`. -/
def Orbs3975S16 : OrbTree :=
  .node 252 (1, 15, 9, 20, 19, 7)
  (.node 251 (1, 15, 9, 20, 17, 8) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s16_ok : Orbs3975S16.allOk = true := by decide
private theorem Orbs397_5_s16_sz : Orbs3975S16.size = 2 := by decide

private theorem Orbs397_5_n17_vok : checkOrbRep (1, 15, 9, 20, 15, 10) = true := by decide
/-- Auxiliary def `Orbs3975N17`. -/
def Orbs3975N17 : OrbTree := .node 250 (1, 15, 9, 20, 15, 10) Orbs3975S15 Orbs3975S16
theorem Orbs397_5_n17_ok : Orbs3975N17.allOk = true := by simp [Orbs3975N17, OrbTree.allOk,
  Orbs397_5_n17_vok, Orbs397_5_s15_ok, Orbs397_5_s16_ok]
theorem Orbs397_5_n17_sz : Orbs3975N17.size = 5 := by simp [Orbs3975N17, OrbTree.size,
  Orbs397_5_s15_sz, Orbs397_5_s16_sz]

/-- Auxiliary def `Orbs3975S18`. -/
def Orbs3975S18 : OrbTree :=
  .node 255 (1, 15, 16, 18, 10, 10)
  (.node 254 (1, 15, 15, 20, 10, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s18_ok : Orbs3975S18.allOk = true := by decide
private theorem Orbs397_5_s18_sz : Orbs3975S18.size = 2 := by decide

/-- Auxiliary def `Orbs3975S19`. -/
def Orbs3975S19 : OrbTree :=
  .node 257 (1, 15, 16, 19, 10, 9) .leaf .leaf
private theorem Orbs397_5_s19_ok : Orbs3975S19.allOk = true := by decide
private theorem Orbs397_5_s19_sz : Orbs3975S19.size = 1 := by decide

private theorem Orbs397_5_n20_vok : checkOrbRep (1, 15, 16, 19, 9, 10) = true := by decide
/-- Auxiliary def `Orbs3975N20`. -/
def Orbs3975N20 : OrbTree := .node 256 (1, 15, 16, 19, 9, 10) Orbs3975S18 Orbs3975S19
theorem Orbs397_5_n20_ok : Orbs3975N20.allOk = true := by simp [Orbs3975N20, OrbTree.allOk,
  Orbs397_5_n20_vok, Orbs397_5_s18_ok, Orbs397_5_s19_ok]
theorem Orbs397_5_n20_sz : Orbs3975N20.size = 4 := by simp [Orbs3975N20, OrbTree.size,
  Orbs397_5_s18_sz, Orbs397_5_s19_sz]

private theorem Orbs397_5_n21_vok : checkOrbRep (1, 15, 15, 20, 9, 10) = true := by decide
/-- Auxiliary def `Orbs3975N21`. -/
def Orbs3975N21 : OrbTree := .node 253 (1, 15, 15, 20, 9, 10) Orbs3975N17 Orbs3975N20
theorem Orbs397_5_n21_ok : Orbs3975N21.allOk = true := by simp [Orbs3975N21, OrbTree.allOk,
  Orbs397_5_n21_vok, Orbs397_5_n17_ok, Orbs397_5_n20_ok]
theorem Orbs397_5_n21_sz : Orbs3975N21.size = 10 := by simp [Orbs3975N21, OrbTree.size,
  Orbs397_5_n17_sz, Orbs397_5_n20_sz]

/-- Auxiliary def `Orbs3975S22`. -/
def Orbs3975S22 : OrbTree :=
  .node 260 (1, 15, 18, 16, 10, 10)
  (.node 259 (1, 15, 16, 20, 10, 8) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s22_ok : Orbs3975S22.allOk = true := by decide
private theorem Orbs397_5_s22_sz : Orbs3975S22.size = 2 := by decide

/-- Auxiliary def `Orbs3975S23`. -/
def Orbs3975S23 : OrbTree :=
  .node 263 (1, 15, 18, 20, 7, 10)
  (.node 262 (1, 15, 18, 17, 10, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s23_ok : Orbs3975S23.allOk = true := by decide
private theorem Orbs397_5_s23_sz : Orbs3975S23.size = 2 := by decide

private theorem Orbs397_5_n24_vok : checkOrbRep (1, 15, 18, 17, 9, 10) = true := by decide
/-- Auxiliary def `Orbs3975N24`. -/
def Orbs3975N24 : OrbTree := .node 261 (1, 15, 18, 17, 9, 10) Orbs3975S22 Orbs3975S23
theorem Orbs397_5_n24_ok : Orbs3975N24.allOk = true := by simp [Orbs3975N24, OrbTree.allOk,
  Orbs397_5_n24_vok, Orbs397_5_s22_ok, Orbs397_5_s23_ok]
theorem Orbs397_5_n24_sz : Orbs3975N24.size = 5 := by simp [Orbs3975N24, OrbTree.size,
  Orbs397_5_s22_sz, Orbs397_5_s23_sz]

/-- Auxiliary def `Orbs3975S25`. -/
def Orbs3975S25 : OrbTree :=
  .node 266 (6, 6, 15, 15, 20, 20)
  (.node 265 (1, 15, 20, 20, 7, 8) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s25_ok : Orbs3975S25.allOk = true := by decide
private theorem Orbs397_5_s25_sz : Orbs3975S25.size = 2 := by decide

/-- Auxiliary def `Orbs3975S26`. -/
def Orbs3975S26 : OrbTree :=
  .node 268 (6, 6, 15, 16, 20, 19) .leaf .leaf
private theorem Orbs397_5_s26_ok : Orbs3975S26.allOk = true := by decide
private theorem Orbs397_5_s26_sz : Orbs3975S26.size = 1 := by decide

private theorem Orbs397_5_n27_vok : checkOrbRep (6, 6, 15, 16, 19, 20) = true := by decide
/-- Auxiliary def `Orbs3975N27`. -/
def Orbs3975N27 : OrbTree := .node 267 (6, 6, 15, 16, 19, 20) Orbs3975S25 Orbs3975S26
theorem Orbs397_5_n27_ok : Orbs3975N27.allOk = true := by simp [Orbs3975N27, OrbTree.allOk,
  Orbs397_5_n27_vok, Orbs397_5_s25_ok, Orbs397_5_s26_ok]
theorem Orbs397_5_n27_sz : Orbs3975N27.size = 4 := by simp [Orbs3975N27, OrbTree.size,
  Orbs397_5_s25_sz, Orbs397_5_s26_sz]

private theorem Orbs397_5_n28_vok : checkOrbRep (1, 15, 18, 20, 10, 7) = true := by decide
/-- Auxiliary def `Orbs3975N28`. -/
def Orbs3975N28 : OrbTree := .node 264 (1, 15, 18, 20, 10, 7) Orbs3975N24 Orbs3975N27
theorem Orbs397_5_n28_ok : Orbs3975N28.allOk = true := by simp [Orbs3975N28, OrbTree.allOk,
  Orbs397_5_n28_vok, Orbs397_5_n24_ok, Orbs397_5_n27_ok]
theorem Orbs397_5_n28_sz : Orbs3975N28.size = 10 := by simp [Orbs3975N28, OrbTree.size,
  Orbs397_5_n24_sz, Orbs397_5_n27_sz]

private theorem Orbs397_5_n29_vok : checkOrbRep (1, 15, 16, 20, 8, 10) = true := by decide
/-- Auxiliary def `Orbs3975N29`. -/
def Orbs3975N29 : OrbTree := .node 258 (1, 15, 16, 20, 8, 10) Orbs3975N21 Orbs3975N28
theorem Orbs397_5_n29_ok : Orbs3975N29.allOk = true := by simp [Orbs3975N29, OrbTree.allOk,
  Orbs397_5_n29_vok, Orbs397_5_n21_ok, Orbs397_5_n28_ok]
theorem Orbs397_5_n29_sz : Orbs3975N29.size = 21 := by simp [Orbs3975N29, OrbTree.size,
  Orbs397_5_n21_sz, Orbs397_5_n28_sz]

private theorem Orbs397_5_n30_vok : checkOrbRep (1, 15, 9, 20, 7, 19) = true := by decide
/-- Auxiliary def `Orbs3975N30`. -/
def Orbs3975N30 : OrbTree := .node 247 (1, 15, 9, 20, 7, 19) Orbs3975N14 Orbs3975N29
theorem Orbs397_5_n30_ok : Orbs3975N30.allOk = true := by simp [Orbs3975N30, OrbTree.allOk,
  Orbs397_5_n30_vok, Orbs397_5_n14_ok, Orbs397_5_n29_ok]
theorem Orbs397_5_n30_sz : Orbs3975N30.size = 44 := by simp [Orbs3975N30, OrbTree.size,
  Orbs397_5_n14_sz, Orbs397_5_n29_sz]

/-- Auxiliary def `orbTree5`. -/
def orbTree5 : OrbTree := Orbs3975N30
theorem orbTree_5_ok : orbTree5.allOk = true := Orbs397_5_n30_ok
theorem orbTree_5_sz : orbTree5.size = 44 := Orbs397_5_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
