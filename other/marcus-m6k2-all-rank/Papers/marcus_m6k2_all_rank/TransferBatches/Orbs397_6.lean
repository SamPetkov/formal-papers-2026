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
# Orbs397_6
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_6` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3976S0`. -/
def Orbs3976S0 : OrbTree :=
  .node 271 (6, 6, 15, 20, 17, 18)
  (.node 270 (6, 6, 15, 20, 15, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s0_ok : Orbs3976S0.allOk = true := by decide
private theorem Orbs397_6_s0_sz : Orbs3976S0.size = 2 := by decide

/-- Auxiliary def `Orbs3976S1`. -/
def Orbs3976S1 : OrbTree :=
  .node 274 (6, 7, 11, 18, 19, 20)
  (.node 273 (6, 6, 18, 17, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s1_ok : Orbs3976S1.allOk = true := by decide
private theorem Orbs397_6_s1_sz : Orbs3976S1.size = 2 := by decide

private theorem Orbs397_6_n2_vok : checkOrbRep (6, 6, 18, 17, 17, 18) = true := by decide
/-- Auxiliary def `Orbs3976N2`. -/
def Orbs3976N2 : OrbTree := .node 272 (6, 6, 18, 17, 17, 18) Orbs3976S0 Orbs3976S1
theorem Orbs397_6_n2_ok : Orbs3976N2.allOk = true := by simp [Orbs3976N2, OrbTree.allOk,
  Orbs397_6_n2_vok, Orbs397_6_s0_ok, Orbs397_6_s1_ok]
theorem Orbs397_6_n2_sz : Orbs3976N2.size = 5 := by simp [Orbs3976N2, OrbTree.size, Orbs397_6_s0_sz,
  Orbs397_6_s1_sz]

/-- Auxiliary def `Orbs3976S3`. -/
def Orbs3976S3 : OrbTree :=
  .node 277 (6, 7, 12, 16, 19, 20)
  (.node 276 (6, 7, 11, 20, 19, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s3_ok : Orbs3976S3.allOk = true := by decide
private theorem Orbs397_6_s3_sz : Orbs3976S3.size = 2 := by decide

/-- Auxiliary def `Orbs3976S4`. -/
def Orbs3976S4 : OrbTree :=
  .node 280 (6, 7, 12, 18, 20, 17)
  (.node 279 (6, 7, 12, 18, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s4_ok : Orbs3976S4.allOk = true := by decide
private theorem Orbs397_6_s4_sz : Orbs3976S4.size = 2 := by decide

private theorem Orbs397_6_n5_vok : checkOrbRep (6, 7, 12, 16, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3976N5`. -/
def Orbs3976N5 : OrbTree := .node 278 (6, 7, 12, 16, 20, 19) Orbs3976S3 Orbs3976S4
theorem Orbs397_6_n5_ok : Orbs3976N5.allOk = true := by simp [Orbs3976N5, OrbTree.allOk,
  Orbs397_6_n5_vok, Orbs397_6_s3_ok, Orbs397_6_s4_ok]
theorem Orbs397_6_n5_sz : Orbs3976N5.size = 5 := by simp [Orbs3976N5, OrbTree.size, Orbs397_6_s3_sz,
  Orbs397_6_s4_sz]

private theorem Orbs397_6_n6_vok : checkOrbRep (6, 7, 11, 18, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3976N6`. -/
def Orbs3976N6 : OrbTree := .node 275 (6, 7, 11, 18, 20, 19) Orbs3976N2 Orbs3976N5
theorem Orbs397_6_n6_ok : Orbs3976N6.allOk = true := by simp [Orbs3976N6, OrbTree.allOk,
  Orbs397_6_n6_vok, Orbs397_6_n2_ok, Orbs397_6_n5_ok]
theorem Orbs397_6_n6_sz : Orbs3976N6.size = 11 := by simp [Orbs3976N6, OrbTree.size,
  Orbs397_6_n2_sz, Orbs397_6_n5_sz]

/-- Auxiliary def `Orbs3976S7`. -/
def Orbs3976S7 : OrbTree :=
  .node 283 (6, 7, 12, 20, 17, 18)
  (.node 282 (6, 7, 12, 20, 16, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s7_ok : Orbs3976S7.allOk = true := by decide
private theorem Orbs397_6_s7_sz : Orbs3976S7.size = 2 := by decide

/-- Auxiliary def `Orbs3976S8`. -/
def Orbs3976S8 : OrbTree :=
  .node 286 (6, 7, 15, 18, 20, 14)
  (.node 285 (6, 7, 15, 18, 14, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s8_ok : Orbs3976S8.allOk = true := by decide
private theorem Orbs397_6_s8_sz : Orbs3976S8.size = 2 := by decide

private theorem Orbs397_6_n9_vok : checkOrbRep (6, 7, 15, 13, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3976N9`. -/
def Orbs3976N9 : OrbTree := .node 284 (6, 7, 15, 13, 20, 19) Orbs3976S7 Orbs3976S8
theorem Orbs397_6_n9_ok : Orbs3976N9.allOk = true := by simp [Orbs3976N9, OrbTree.allOk,
  Orbs397_6_n9_vok, Orbs397_6_s7_ok, Orbs397_6_s8_ok]
theorem Orbs397_6_n9_sz : Orbs3976N9.size = 5 := by simp [Orbs3976N9, OrbTree.size, Orbs397_6_s7_sz,
  Orbs397_6_s8_sz]

/-- Auxiliary def `Orbs3976S10`. -/
def Orbs3976S10 : OrbTree :=
  .node 289 (6, 7, 15, 20, 14, 18)
  (.node 288 (6, 7, 15, 20, 13, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s10_ok : Orbs3976S10.allOk = true := by decide
private theorem Orbs397_6_s10_sz : Orbs3976S10.size = 2 := by decide

/-- Auxiliary def `Orbs3976S11`. -/
def Orbs3976S11 : OrbTree :=
  .node 291 (6, 7, 18, 11, 20, 19) .leaf .leaf
private theorem Orbs397_6_s11_ok : Orbs3976S11.allOk = true := by decide
private theorem Orbs397_6_s11_sz : Orbs3976S11.size = 1 := by decide

private theorem Orbs397_6_n12_vok : checkOrbRep (6, 7, 18, 11, 19, 20) = true := by decide
/-- Auxiliary def `Orbs3976N12`. -/
def Orbs3976N12 : OrbTree := .node 290 (6, 7, 18, 11, 19, 20) Orbs3976S10 Orbs3976S11
theorem Orbs397_6_n12_ok : Orbs3976N12.allOk = true := by simp [Orbs3976N12, OrbTree.allOk,
  Orbs397_6_n12_vok, Orbs397_6_s10_ok, Orbs397_6_s11_ok]
theorem Orbs397_6_n12_sz : Orbs3976N12.size = 4 := by simp [Orbs3976N12, OrbTree.size,
  Orbs397_6_s10_sz, Orbs397_6_s11_sz]

private theorem Orbs397_6_n13_vok : checkOrbRep (6, 7, 15, 20, 12, 20) = true := by decide
/-- Auxiliary def `Orbs3976N13`. -/
def Orbs3976N13 : OrbTree := .node 287 (6, 7, 15, 20, 12, 20) Orbs3976N9 Orbs3976N12
theorem Orbs397_6_n13_ok : Orbs3976N13.allOk = true := by simp [Orbs3976N13, OrbTree.allOk,
  Orbs397_6_n13_vok, Orbs397_6_n9_ok, Orbs397_6_n12_ok]
theorem Orbs397_6_n13_sz : Orbs3976N13.size = 10 := by simp [Orbs3976N13, OrbTree.size,
  Orbs397_6_n9_sz, Orbs397_6_n12_sz]

private theorem Orbs397_6_n14_vok : checkOrbRep (6, 7, 12, 20, 15, 20) = true := by decide
/-- Auxiliary def `Orbs3976N14`. -/
def Orbs3976N14 : OrbTree := .node 281 (6, 7, 12, 20, 15, 20) Orbs3976N6 Orbs3976N13
theorem Orbs397_6_n14_ok : Orbs3976N14.allOk = true := by simp [Orbs3976N14, OrbTree.allOk,
  Orbs397_6_n14_vok, Orbs397_6_n6_ok, Orbs397_6_n13_ok]
theorem Orbs397_6_n14_sz : Orbs3976N14.size = 22 := by simp [Orbs3976N14, OrbTree.size,
  Orbs397_6_n6_sz, Orbs397_6_n13_sz]

/-- Auxiliary def `Orbs3976S15`. -/
def Orbs3976S15 : OrbTree :=
  .node 294 (6, 7, 18, 13, 19, 17)
  (.node 293 (6, 7, 18, 13, 17, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s15_ok : Orbs3976S15.allOk = true := by decide
private theorem Orbs397_6_s15_sz : Orbs3976S15.size = 2 := by decide

/-- Auxiliary def `Orbs3976S16`. -/
def Orbs3976S16 : OrbTree :=
  .node 297 (6, 7, 18, 14, 17, 18)
  (.node 296 (6, 7, 18, 14, 16, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s16_ok : Orbs3976S16.allOk = true := by decide
private theorem Orbs397_6_s16_sz : Orbs3976S16.size = 2 := by decide

private theorem Orbs397_6_n17_vok : checkOrbRep (6, 7, 18, 14, 15, 20) = true := by decide
/-- Auxiliary def `Orbs3976N17`. -/
def Orbs3976N17 : OrbTree := .node 295 (6, 7, 18, 14, 15, 20) Orbs3976S15 Orbs3976S16
theorem Orbs397_6_n17_ok : Orbs3976N17.allOk = true := by simp [Orbs3976N17, OrbTree.allOk,
  Orbs397_6_n17_vok, Orbs397_6_s15_ok, Orbs397_6_s16_ok]
theorem Orbs397_6_n17_sz : Orbs3976N17.size = 5 := by simp [Orbs3976N17, OrbTree.size,
  Orbs397_6_s15_sz, Orbs397_6_s16_sz]

/-- Auxiliary def `Orbs3976S18`. -/
def Orbs3976S18 : OrbTree :=
  .node 300 (6, 7, 18, 14, 20, 15)
  (.node 299 (6, 7, 18, 14, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s18_ok : Orbs3976S18.allOk = true := by decide
private theorem Orbs397_6_s18_sz : Orbs3976S18.size = 2 := by decide

/-- Auxiliary def `Orbs3976S19`. -/
def Orbs3976S19 : OrbTree :=
  .node 302 (6, 7, 18, 17, 18, 14) .leaf .leaf
private theorem Orbs397_6_s19_ok : Orbs3976S19.allOk = true := by decide
private theorem Orbs397_6_s19_sz : Orbs3976S19.size = 1 := by decide

private theorem Orbs397_6_n20_vok : checkOrbRep (6, 7, 18, 16, 19, 14) = true := by decide
/-- Auxiliary def `Orbs3976N20`. -/
def Orbs3976N20 : OrbTree := .node 301 (6, 7, 18, 16, 19, 14) Orbs3976S18 Orbs3976S19
theorem Orbs397_6_n20_ok : Orbs3976N20.allOk = true := by simp [Orbs3976N20, OrbTree.allOk,
  Orbs397_6_n20_vok, Orbs397_6_s18_ok, Orbs397_6_s19_ok]
theorem Orbs397_6_n20_sz : Orbs3976N20.size = 4 := by simp [Orbs3976N20, OrbTree.size,
  Orbs397_6_s18_sz, Orbs397_6_s19_sz]

private theorem Orbs397_6_n21_vok : checkOrbRep (6, 7, 18, 14, 18, 17) = true := by decide
/-- Auxiliary def `Orbs3976N21`. -/
def Orbs3976N21 : OrbTree := .node 298 (6, 7, 18, 14, 18, 17) Orbs3976N17 Orbs3976N20
theorem Orbs397_6_n21_ok : Orbs3976N21.allOk = true := by simp [Orbs3976N21, OrbTree.allOk,
  Orbs397_6_n21_vok, Orbs397_6_n17_ok, Orbs397_6_n20_ok]
theorem Orbs397_6_n21_sz : Orbs3976N21.size = 10 := by simp [Orbs3976N21, OrbTree.size,
  Orbs397_6_n17_sz, Orbs397_6_n20_sz]

/-- Auxiliary def `Orbs3976S22`. -/
def Orbs3976S22 : OrbTree :=
  .node 305 (6, 7, 18, 19, 20, 11)
  (.node 304 (6, 7, 18, 17, 20, 12) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s22_ok : Orbs3976S22.allOk = true := by decide
private theorem Orbs397_6_s22_sz : Orbs3976S22.size = 2 := by decide

/-- Auxiliary def `Orbs3976S23`. -/
def Orbs3976S23 : OrbTree :=
  .node 308 (6, 11, 7, 20, 19, 18)
  (.node 307 (6, 11, 7, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s23_ok : Orbs3976S23.allOk = true := by decide
private theorem Orbs397_6_s23_sz : Orbs3976S23.size = 2 := by decide

private theorem Orbs397_6_n24_vok : checkOrbRep (6, 7, 18, 20, 19, 11) = true := by decide
/-- Auxiliary def `Orbs3976N24`. -/
def Orbs3976N24 : OrbTree := .node 306 (6, 7, 18, 20, 19, 11) Orbs3976S22 Orbs3976S23
theorem Orbs397_6_n24_ok : Orbs3976N24.allOk = true := by simp [Orbs3976N24, OrbTree.allOk,
  Orbs397_6_n24_vok, Orbs397_6_s22_ok, Orbs397_6_s23_ok]
theorem Orbs397_6_n24_sz : Orbs3976N24.size = 5 := by simp [Orbs3976N24, OrbTree.size,
  Orbs397_6_s22_sz, Orbs397_6_s23_sz]

/-- Auxiliary def `Orbs3976S25`. -/
def Orbs3976S25 : OrbTree :=
  .node 311 (6, 11, 8, 20, 15, 20)
  (.node 310 (6, 11, 8, 18, 20, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s25_ok : Orbs3976S25.allOk = true := by decide
private theorem Orbs397_6_s25_sz : Orbs3976S25.size = 2 := by decide

/-- Auxiliary def `Orbs3976S26`. -/
def Orbs3976S26 : OrbTree :=
  .node 313 (6, 11, 15, 18, 20, 10) .leaf .leaf
private theorem Orbs397_6_s26_ok : Orbs3976S26.allOk = true := by decide
private theorem Orbs397_6_s26_sz : Orbs3976S26.size = 1 := by decide

private theorem Orbs397_6_n27_vok : checkOrbRep (6, 11, 8, 20, 17, 18) = true := by decide
/-- Auxiliary def `Orbs3976N27`. -/
def Orbs3976N27 : OrbTree := .node 312 (6, 11, 8, 20, 17, 18) Orbs3976S25 Orbs3976S26
theorem Orbs397_6_n27_ok : Orbs3976N27.allOk = true := by simp [Orbs3976N27, OrbTree.allOk,
  Orbs397_6_n27_vok, Orbs397_6_s25_ok, Orbs397_6_s26_ok]
theorem Orbs397_6_n27_sz : Orbs3976N27.size = 4 := by simp [Orbs3976N27, OrbTree.size,
  Orbs397_6_s25_sz, Orbs397_6_s26_sz]

private theorem Orbs397_6_n28_vok : checkOrbRep (6, 11, 8, 16, 20, 19) = true := by decide
/-- Auxiliary def `Orbs3976N28`. -/
def Orbs3976N28 : OrbTree := .node 309 (6, 11, 8, 16, 20, 19) Orbs3976N24 Orbs3976N27
theorem Orbs397_6_n28_ok : Orbs3976N28.allOk = true := by simp [Orbs3976N28, OrbTree.allOk,
  Orbs397_6_n28_vok, Orbs397_6_n24_ok, Orbs397_6_n27_ok]
theorem Orbs397_6_n28_sz : Orbs3976N28.size = 10 := by simp [Orbs3976N28, OrbTree.size,
  Orbs397_6_n24_sz, Orbs397_6_n27_sz]

private theorem Orbs397_6_n29_vok : checkOrbRep (6, 7, 18, 17, 19, 13) = true := by decide
/-- Auxiliary def `Orbs3976N29`. -/
def Orbs3976N29 : OrbTree := .node 303 (6, 7, 18, 17, 19, 13) Orbs3976N21 Orbs3976N28
theorem Orbs397_6_n29_ok : Orbs3976N29.allOk = true := by simp [Orbs3976N29, OrbTree.allOk,
  Orbs397_6_n29_vok, Orbs397_6_n21_ok, Orbs397_6_n28_ok]
theorem Orbs397_6_n29_sz : Orbs3976N29.size = 21 := by simp [Orbs3976N29, OrbTree.size,
  Orbs397_6_n21_sz, Orbs397_6_n28_sz]

private theorem Orbs397_6_n30_vok : checkOrbRep (6, 7, 18, 12, 20, 17) = true := by decide
/-- Auxiliary def `Orbs3976N30`. -/
def Orbs3976N30 : OrbTree := .node 292 (6, 7, 18, 12, 20, 17) Orbs3976N14 Orbs3976N29
theorem Orbs397_6_n30_ok : Orbs3976N30.allOk = true := by simp [Orbs3976N30, OrbTree.allOk,
  Orbs397_6_n30_vok, Orbs397_6_n14_ok, Orbs397_6_n29_ok]
theorem Orbs397_6_n30_sz : Orbs3976N30.size = 44 := by simp [Orbs3976N30, OrbTree.size,
  Orbs397_6_n14_sz, Orbs397_6_n29_sz]

/-- Auxiliary def `orbTree6`. -/
def orbTree6 : OrbTree := Orbs3976N30
theorem orbTree_6_ok : orbTree6.allOk = true := Orbs397_6_n30_ok
theorem orbTree_6_sz : orbTree6.size = 44 := Orbs397_6_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
