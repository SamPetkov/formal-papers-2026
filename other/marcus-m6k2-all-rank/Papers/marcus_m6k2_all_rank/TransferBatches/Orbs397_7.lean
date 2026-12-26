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
# Orbs397_7
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_7` (44 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3977S0`. -/
def Orbs3977S0 : OrbTree :=
  .node 316 (6, 11, 18, 7, 20, 19)
  (.node 315 (6, 11, 15, 20, 10, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s0_ok : Orbs3977S0.allOk = true := by decide
private theorem Orbs397_7_s0_sz : Orbs3977S0.size = 2 := by decide

/-- Auxiliary def `Orbs3977S1`. -/
def Orbs3977S1 : OrbTree :=
  .node 319 (6, 11, 18, 10, 15, 20)
  (.node 318 (6, 11, 18, 9, 19, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s1_ok : Orbs3977S1.allOk = true := by decide
private theorem Orbs397_7_s1_sz : Orbs3977S1.size = 2 := by decide

private theorem Orbs397_7_n2_vok : checkOrbRep (6, 11, 18, 9, 17, 19) = true := by decide
/-- Auxiliary def `Orbs3977N2`. -/
def Orbs3977N2 : OrbTree := .node 317 (6, 11, 18, 9, 17, 19) Orbs3977S0 Orbs3977S1
theorem Orbs397_7_n2_ok : Orbs3977N2.allOk = true := by simp [Orbs3977N2, OrbTree.allOk,
  Orbs397_7_n2_vok, Orbs397_7_s0_ok, Orbs397_7_s1_ok]
theorem Orbs397_7_n2_sz : Orbs3977N2.size = 5 := by simp [Orbs3977N2, OrbTree.size, Orbs397_7_s0_sz,
  Orbs397_7_s1_sz]

/-- Auxiliary def `Orbs3977S3`. -/
def Orbs3977S3 : OrbTree :=
  .node 322 (6, 11, 18, 10, 19, 16)
  (.node 321 (6, 11, 18, 10, 18, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s3_ok : Orbs3977S3.allOk = true := by decide
private theorem Orbs397_7_s3_sz : Orbs3977S3.size = 2 := by decide

/-- Auxiliary def `Orbs3977S4`. -/
def Orbs3977S4 : OrbTree :=
  .node 325 (6, 11, 18, 17, 20, 8)
  (.node 324 (6, 11, 18, 17, 19, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s4_ok : Orbs3977S4.allOk = true := by decide
private theorem Orbs397_7_s4_sz : Orbs3977S4.size = 2 := by decide

private theorem Orbs397_7_n5_vok : checkOrbRep (6, 11, 18, 10, 20, 15) = true := by decide
/-- Auxiliary def `Orbs3977N5`. -/
def Orbs3977N5 : OrbTree := .node 323 (6, 11, 18, 10, 20, 15) Orbs3977S3 Orbs3977S4
theorem Orbs397_7_n5_ok : Orbs3977N5.allOk = true := by simp [Orbs3977N5, OrbTree.allOk,
  Orbs397_7_n5_vok, Orbs397_7_s3_ok, Orbs397_7_s4_ok]
theorem Orbs397_7_n5_sz : Orbs3977N5.size = 5 := by simp [Orbs3977N5, OrbTree.size, Orbs397_7_s3_sz,
  Orbs397_7_s4_sz]

private theorem Orbs397_7_n6_vok : checkOrbRep (6, 11, 18, 10, 17, 18) = true := by decide
/-- Auxiliary def `Orbs3977N6`. -/
def Orbs3977N6 : OrbTree := .node 320 (6, 11, 18, 10, 17, 18) Orbs3977N2 Orbs3977N5
theorem Orbs397_7_n6_ok : Orbs3977N6.allOk = true := by simp [Orbs3977N6, OrbTree.allOk,
  Orbs397_7_n6_vok, Orbs397_7_n2_ok, Orbs397_7_n5_ok]
theorem Orbs397_7_n6_sz : Orbs3977N6.size = 11 := by simp [Orbs3977N6, OrbTree.size,
  Orbs397_7_n2_sz, Orbs397_7_n5_sz]

/-- Auxiliary def `Orbs3977S7`. -/
def Orbs3977S7 : OrbTree :=
  .node 328 (6, 15, 6, 20, 15, 20)
  (.node 327 (6, 11, 18, 20, 19, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s7_ok : Orbs3977S7.allOk = true := by decide
private theorem Orbs397_7_s7_sz : Orbs3977S7.size = 2 := by decide

/-- Auxiliary def `Orbs3977S8`. -/
def Orbs3977S8 : OrbTree :=
  .node 331 (6, 15, 8, 20, 13, 17)
  (.node 330 (6, 15, 8, 20, 11, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s8_ok : Orbs3977S8.allOk = true := by decide
private theorem Orbs397_7_s8_sz : Orbs3977S8.size = 2 := by decide

private theorem Orbs397_7_n9_vok : checkOrbRep (6, 15, 6, 20, 17, 18) = true := by decide
/-- Auxiliary def `Orbs3977N9`. -/
def Orbs3977N9 : OrbTree := .node 329 (6, 15, 6, 20, 17, 18) Orbs3977S7 Orbs3977S8
theorem Orbs397_7_n9_ok : Orbs3977N9.allOk = true := by simp [Orbs3977N9, OrbTree.allOk,
  Orbs397_7_n9_vok, Orbs397_7_s7_ok, Orbs397_7_s8_ok]
theorem Orbs397_7_n9_sz : Orbs3977N9.size = 5 := by simp [Orbs3977N9, OrbTree.size, Orbs397_7_s7_sz,
  Orbs397_7_s8_sz]

/-- Auxiliary def `Orbs3977S10`. -/
def Orbs3977S10 : OrbTree :=
  .node 334 (6, 15, 9, 13, 19, 17)
  (.node 333 (6, 15, 9, 13, 17, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s10_ok : Orbs3977S10.allOk = true := by decide
private theorem Orbs397_7_s10_sz : Orbs3977S10.size = 2 := by decide

/-- Auxiliary def `Orbs3977S11`. -/
def Orbs3977S11 : OrbTree :=
  .node 336 (6, 15, 9, 14, 17, 18) .leaf .leaf
private theorem Orbs397_7_s11_ok : Orbs3977S11.allOk = true := by decide
private theorem Orbs397_7_s11_sz : Orbs3977S11.size = 1 := by decide

private theorem Orbs397_7_n12_vok : checkOrbRep (6, 15, 9, 14, 15, 20) = true := by decide
/-- Auxiliary def `Orbs3977N12`. -/
def Orbs3977N12 : OrbTree := .node 335 (6, 15, 9, 14, 15, 20) Orbs3977S10 Orbs3977S11
theorem Orbs397_7_n12_ok : Orbs3977N12.allOk = true := by simp [Orbs3977N12, OrbTree.allOk,
  Orbs397_7_n12_vok, Orbs397_7_s10_ok, Orbs397_7_s11_ok]
theorem Orbs397_7_n12_sz : Orbs3977N12.size = 4 := by simp [Orbs3977N12, OrbTree.size,
  Orbs397_7_s10_sz, Orbs397_7_s11_sz]

private theorem Orbs397_7_n13_vok : checkOrbRep (6, 15, 8, 20, 14, 16) = true := by decide
/-- Auxiliary def `Orbs3977N13`. -/
def Orbs3977N13 : OrbTree := .node 332 (6, 15, 8, 20, 14, 16) Orbs3977N9 Orbs3977N12
theorem Orbs397_7_n13_ok : Orbs3977N13.allOk = true := by simp [Orbs3977N13, OrbTree.allOk,
  Orbs397_7_n13_vok, Orbs397_7_n9_ok, Orbs397_7_n12_ok]
theorem Orbs397_7_n13_sz : Orbs3977N13.size = 10 := by simp [Orbs3977N13, OrbTree.size,
  Orbs397_7_n9_sz, Orbs397_7_n12_sz]

private theorem Orbs397_7_n14_vok : checkOrbRep (6, 11, 18, 19, 20, 7) = true := by decide
/-- Auxiliary def `Orbs3977N14`. -/
def Orbs3977N14 : OrbTree := .node 326 (6, 11, 18, 19, 20, 7) Orbs3977N6 Orbs3977N13
theorem Orbs397_7_n14_ok : Orbs3977N14.allOk = true := by simp [Orbs3977N14, OrbTree.allOk,
  Orbs397_7_n14_vok, Orbs397_7_n6_ok, Orbs397_7_n13_ok]
theorem Orbs397_7_n14_sz : Orbs3977N14.size = 22 := by simp [Orbs3977N14, OrbTree.size,
  Orbs397_7_n6_sz, Orbs397_7_n13_sz]

/-- Auxiliary def `Orbs3977S15`. -/
def Orbs3977S15 : OrbTree :=
  .node 339 (6, 15, 9, 14, 20, 15)
  (.node 338 (6, 15, 9, 14, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s15_ok : Orbs3977S15.allOk = true := by decide
private theorem Orbs397_7_s15_sz : Orbs3977S15.size = 2 := by decide

/-- Auxiliary def `Orbs3977S16`. -/
def Orbs3977S16 : OrbTree :=
  .node 342 (6, 15, 9, 17, 14, 18)
  (.node 341 (6, 15, 9, 16, 19, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s16_ok : Orbs3977S16.allOk = true := by decide
private theorem Orbs397_7_s16_sz : Orbs3977S16.size = 2 := by decide

private theorem Orbs397_7_n17_vok : checkOrbRep (6, 15, 9, 16, 14, 19) = true := by decide
/-- Auxiliary def `Orbs3977N17`. -/
def Orbs3977N17 : OrbTree := .node 340 (6, 15, 9, 16, 14, 19) Orbs3977S15 Orbs3977S16
theorem Orbs397_7_n17_ok : Orbs3977N17.allOk = true := by simp [Orbs3977N17, OrbTree.allOk,
  Orbs397_7_n17_vok, Orbs397_7_s15_ok, Orbs397_7_s16_ok]
theorem Orbs397_7_n17_sz : Orbs3977N17.size = 5 := by simp [Orbs3977N17, OrbTree.size,
  Orbs397_7_s15_sz, Orbs397_7_s16_sz]

/-- Auxiliary def `Orbs3977S18`. -/
def Orbs3977S18 : OrbTree :=
  .node 345 (6, 15, 9, 18, 14, 17)
  (.node 344 (6, 15, 9, 17, 20, 12) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s18_ok : Orbs3977S18.allOk = true := by decide
private theorem Orbs397_7_s18_sz : Orbs3977S18.size = 2 := by decide

/-- Auxiliary def `Orbs3977S19`. -/
def Orbs3977S19 : OrbTree :=
  .node 347 (6, 15, 9, 19, 14, 16) .leaf .leaf
private theorem Orbs397_7_s19_ok : Orbs3977S19.allOk = true := by decide
private theorem Orbs397_7_s19_sz : Orbs3977S19.size = 1 := by decide

private theorem Orbs397_7_n20_vok : checkOrbRep (6, 15, 9, 18, 17, 14) = true := by decide
/-- Auxiliary def `Orbs3977N20`. -/
def Orbs3977N20 : OrbTree := .node 346 (6, 15, 9, 18, 17, 14) Orbs3977S18 Orbs3977S19
theorem Orbs397_7_n20_ok : Orbs3977N20.allOk = true := by simp [Orbs3977N20, OrbTree.allOk,
  Orbs397_7_n20_vok, Orbs397_7_s18_ok, Orbs397_7_s19_ok]
theorem Orbs397_7_n20_sz : Orbs3977N20.size = 4 := by simp [Orbs3977N20, OrbTree.size,
  Orbs397_7_s18_sz, Orbs397_7_s19_sz]

private theorem Orbs397_7_n21_vok : checkOrbRep (6, 15, 9, 17, 19, 13) = true := by decide
/-- Auxiliary def `Orbs3977N21`. -/
def Orbs3977N21 : OrbTree := .node 343 (6, 15, 9, 17, 19, 13) Orbs3977N17 Orbs3977N20
theorem Orbs397_7_n21_ok : Orbs3977N21.allOk = true := by simp [Orbs3977N21, OrbTree.allOk,
  Orbs397_7_n21_vok, Orbs397_7_n17_ok, Orbs397_7_n20_ok]
theorem Orbs397_7_n21_sz : Orbs3977N21.size = 10 := by simp [Orbs3977N21, OrbTree.size,
  Orbs397_7_n17_sz, Orbs397_7_n20_sz]

/-- Auxiliary def `Orbs3977S22`. -/
def Orbs3977S22 : OrbTree :=
  .node 350 (6, 15, 9, 20, 15, 14)
  (.node 349 (6, 15, 9, 20, 14, 15) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s22_ok : Orbs3977S22.allOk = true := by decide
private theorem Orbs397_7_s22_sz : Orbs3977S22.size = 2 := by decide

/-- Auxiliary def `Orbs3977S23`. -/
def Orbs3977S23 : OrbTree :=
  .node 353 (6, 15, 12, 20, 7, 20)
  (.node 352 (6, 15, 9, 20, 19, 11) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s23_ok : Orbs3977S23.allOk = true := by decide
private theorem Orbs397_7_s23_sz : Orbs3977S23.size = 2 := by decide

private theorem Orbs397_7_n24_vok : checkOrbRep (6, 15, 9, 20, 17, 12) = true := by decide
/-- Auxiliary def `Orbs3977N24`. -/
def Orbs3977N24 : OrbTree := .node 351 (6, 15, 9, 20, 17, 12) Orbs3977S22 Orbs3977S23
theorem Orbs397_7_n24_ok : Orbs3977N24.allOk = true := by simp [Orbs3977N24, OrbTree.allOk,
  Orbs397_7_n24_vok, Orbs397_7_s22_ok, Orbs397_7_s23_ok]
theorem Orbs397_7_n24_sz : Orbs3977N24.size = 5 := by simp [Orbs3977N24, OrbTree.size,
  Orbs397_7_s22_sz, Orbs397_7_s23_sz]

/-- Auxiliary def `Orbs3977S25`. -/
def Orbs3977S25 : OrbTree :=
  .node 356 (6, 15, 13, 17, 19, 9)
  (.node 355 (6, 15, 13, 17, 10, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s25_ok : Orbs3977S25.allOk = true := by decide
private theorem Orbs397_7_s25_sz : Orbs3977S25.size = 2 := by decide

/-- Auxiliary def `Orbs3977S26`. -/
def Orbs3977S26 : OrbTree :=
  .node 358 (6, 15, 13, 19, 17, 9) .leaf .leaf
private theorem Orbs397_7_s26_ok : Orbs3977S26.allOk = true := by decide
private theorem Orbs397_7_s26_sz : Orbs3977S26.size = 1 := by decide

private theorem Orbs397_7_n27_vok : checkOrbRep (6, 15, 13, 17, 20, 8) = true := by decide
/-- Auxiliary def `Orbs3977N27`. -/
def Orbs3977N27 : OrbTree := .node 357 (6, 15, 13, 17, 20, 8) Orbs3977S25 Orbs3977S26
theorem Orbs397_7_n27_ok : Orbs3977N27.allOk = true := by simp [Orbs3977N27, OrbTree.allOk,
  Orbs397_7_n27_vok, Orbs397_7_s25_ok, Orbs397_7_s26_ok]
theorem Orbs397_7_n27_sz : Orbs3977N27.size = 4 := by simp [Orbs3977N27, OrbTree.size,
  Orbs397_7_s25_sz, Orbs397_7_s26_sz]

private theorem Orbs397_7_n28_vok : checkOrbRep (6, 15, 12, 20, 10, 16) = true := by decide
/-- Auxiliary def `Orbs3977N28`. -/
def Orbs3977N28 : OrbTree := .node 354 (6, 15, 12, 20, 10, 16) Orbs3977N24 Orbs3977N27
theorem Orbs397_7_n28_ok : Orbs3977N28.allOk = true := by simp [Orbs3977N28, OrbTree.allOk,
  Orbs397_7_n28_vok, Orbs397_7_n24_ok, Orbs397_7_n27_ok]
theorem Orbs397_7_n28_sz : Orbs3977N28.size = 10 := by simp [Orbs3977N28, OrbTree.size,
  Orbs397_7_n24_sz, Orbs397_7_n27_sz]

private theorem Orbs397_7_n29_vok : checkOrbRep (6, 15, 9, 20, 12, 17) = true := by decide
/-- Auxiliary def `Orbs3977N29`. -/
def Orbs3977N29 : OrbTree := .node 348 (6, 15, 9, 20, 12, 17) Orbs3977N21 Orbs3977N28
theorem Orbs397_7_n29_ok : Orbs3977N29.allOk = true := by simp [Orbs3977N29, OrbTree.allOk,
  Orbs397_7_n29_vok, Orbs397_7_n21_ok, Orbs397_7_n28_ok]
theorem Orbs397_7_n29_sz : Orbs3977N29.size = 21 := by simp [Orbs3977N29, OrbTree.size,
  Orbs397_7_n21_sz, Orbs397_7_n28_sz]

private theorem Orbs397_7_n30_vok : checkOrbRep (6, 15, 9, 14, 18, 17) = true := by decide
/-- Auxiliary def `Orbs3977N30`. -/
def Orbs3977N30 : OrbTree := .node 337 (6, 15, 9, 14, 18, 17) Orbs3977N14 Orbs3977N29
theorem Orbs397_7_n30_ok : Orbs3977N30.allOk = true := by simp [Orbs3977N30, OrbTree.allOk,
  Orbs397_7_n30_vok, Orbs397_7_n14_ok, Orbs397_7_n29_ok]
theorem Orbs397_7_n30_sz : Orbs3977N30.size = 44 := by simp [Orbs3977N30, OrbTree.size,
  Orbs397_7_n14_sz, Orbs397_7_n29_sz]

/-- Auxiliary def `orbTree7`. -/
def orbTree7 : OrbTree := Orbs3977N30
theorem orbTree_7_ok : orbTree7.allOk = true := Orbs397_7_n30_ok
theorem orbTree_7_sz : orbTree7.size = 44 := Orbs397_7_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
