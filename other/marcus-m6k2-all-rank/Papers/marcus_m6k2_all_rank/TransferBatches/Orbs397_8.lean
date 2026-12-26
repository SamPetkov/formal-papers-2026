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
# Orbs397_8
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Pure-kernel verification batch `Orbs397_8` (37 pure `S_6`-orbit representatives). -/


namespace Marcus62

/-- Auxiliary def `Orbs3978S0`. -/
def Orbs3978S0 : OrbTree :=
  .node 361 (6, 15, 13, 20, 17, 8)
  (.node 360 (6, 15, 13, 20, 10, 15) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s0_ok : Orbs3978S0.allOk = true := by decide
private theorem Orbs397_8_s0_sz : Orbs3978S0.size = 2 := by decide

/-- Auxiliary def `Orbs3978S1`. -/
def Orbs3978S1 : OrbTree :=
  .node 363 (6, 15, 15, 20, 6, 20) .leaf .leaf
private theorem Orbs397_8_s1_ok : Orbs3978S1.allOk = true := by decide
private theorem Orbs397_8_s1_sz : Orbs3978S1.size = 1 := by decide

private theorem Orbs397_8_n2_vok : checkOrbRep (6, 15, 13, 20, 19, 7) = true := by decide
/-- Auxiliary def `Orbs3978N2`. -/
def Orbs3978N2 : OrbTree := .node 362 (6, 15, 13, 20, 19, 7) Orbs3978S0 Orbs3978S1
theorem Orbs397_8_n2_ok : Orbs3978N2.allOk = true := by simp [Orbs3978N2, OrbTree.allOk,
  Orbs397_8_n2_vok, Orbs397_8_s0_ok, Orbs397_8_s1_ok]
theorem Orbs397_8_n2_sz : Orbs3978N2.size = 4 := by simp [Orbs3978N2, OrbTree.size, Orbs397_8_s0_sz,
  Orbs397_8_s1_sz]

/-- Auxiliary def `Orbs3978S3`. -/
def Orbs3978S3 : OrbTree :=
  .node 366 (6, 15, 16, 20, 10, 12)
  (.node 365 (6, 15, 16, 18, 10, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s3_ok : Orbs3978S3.allOk = true := by decide
private theorem Orbs397_8_s3_sz : Orbs3978S3.size = 2 := by decide

/-- Auxiliary def `Orbs3978S4`. -/
def Orbs3978S4 : OrbTree :=
  .node 368 (6, 15, 18, 17, 10, 13) .leaf .leaf
private theorem Orbs397_8_s4_ok : Orbs3978S4.allOk = true := by decide
private theorem Orbs397_8_s4_sz : Orbs3978S4.size = 1 := by decide

private theorem Orbs397_8_n5_vok : checkOrbRep (6, 15, 18, 16, 10, 14) = true := by decide
/-- Auxiliary def `Orbs3978N5`. -/
def Orbs3978N5 : OrbTree := .node 367 (6, 15, 18, 16, 10, 14) Orbs3978S3 Orbs3978S4
theorem Orbs397_8_n5_ok : Orbs3978N5.allOk = true := by simp [Orbs3978N5, OrbTree.allOk,
  Orbs397_8_n5_vok, Orbs397_8_s3_ok, Orbs397_8_s4_ok]
theorem Orbs397_8_n5_sz : Orbs3978N5.size = 4 := by simp [Orbs3978N5, OrbTree.size, Orbs397_8_s3_sz,
  Orbs397_8_s4_sz]

private theorem Orbs397_8_n6_vok : checkOrbRep (6, 15, 15, 20, 10, 13) = true := by decide
/-- Auxiliary def `Orbs3978N6`. -/
def Orbs3978N6 : OrbTree := .node 364 (6, 15, 15, 20, 10, 13) Orbs3978N2 Orbs3978N5
theorem Orbs397_8_n6_ok : Orbs3978N6.allOk = true := by simp [Orbs3978N6, OrbTree.allOk,
  Orbs397_8_n6_vok, Orbs397_8_n2_ok, Orbs397_8_n5_ok]
theorem Orbs397_8_n6_sz : Orbs3978N6.size = 9 := by simp [Orbs3978N6, OrbTree.size, Orbs397_8_n2_sz,
  Orbs397_8_n5_sz]

/-- Auxiliary def `Orbs3978S7`. -/
def Orbs3978S7 : OrbTree :=
  .node 371 (6, 15, 18, 20, 17, 6)
  (.node 370 (6, 15, 18, 20, 14, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s7_ok : Orbs3978S7.allOk = true := by decide
private theorem Orbs397_8_s7_sz : Orbs3978S7.size = 2 := by decide

/-- Auxiliary def `Orbs3978S8`. -/
def Orbs3978S8 : OrbTree :=
  .node 373 (6, 15, 20, 20, 7, 12) .leaf .leaf
private theorem Orbs397_8_s8_ok : Orbs3978S8.allOk = true := by decide
private theorem Orbs397_8_s8_sz : Orbs3978S8.size = 1 := by decide

private theorem Orbs397_8_n9_vok : checkOrbRep (6, 15, 20, 20, 6, 15) = true := by decide
/-- Auxiliary def `Orbs3978N9`. -/
def Orbs3978N9 : OrbTree := .node 372 (6, 15, 20, 20, 6, 15) Orbs3978S7 Orbs3978S8
theorem Orbs397_8_n9_ok : Orbs3978N9.allOk = true := by simp [Orbs3978N9, OrbTree.allOk,
  Orbs397_8_n9_vok, Orbs397_8_s7_ok, Orbs397_8_s8_ok]
theorem Orbs397_8_n9_sz : Orbs3978N9.size = 4 := by simp [Orbs3978N9, OrbTree.size, Orbs397_8_s7_sz,
  Orbs397_8_s8_sz]

/-- Auxiliary def `Orbs3978S10`. -/
def Orbs3978S10 : OrbTree :=
  .node 375 (11, 7, 8, 20, 14, 18) .leaf .leaf
private theorem Orbs397_8_s10_ok : Orbs3978S10.allOk = true := by decide
private theorem Orbs397_8_s10_sz : Orbs3978S10.size = 1 := by decide

/-- Auxiliary def `Orbs3978S11`. -/
def Orbs3978S11 : OrbTree :=
  .node 377 (11, 7, 18, 10, 19, 13) .leaf .leaf
private theorem Orbs397_8_s11_ok : Orbs3978S11.allOk = true := by decide
private theorem Orbs397_8_s11_sz : Orbs3978S11.size = 1 := by decide

private theorem Orbs397_8_n12_vok : checkOrbRep (11, 7, 18, 10, 14, 18) = true := by decide
/-- Auxiliary def `Orbs3978N12`. -/
def Orbs3978N12 : OrbTree := .node 376 (11, 7, 18, 10, 14, 18) Orbs3978S10 Orbs3978S11
theorem Orbs397_8_n12_ok : Orbs3978N12.allOk = true := by simp [Orbs3978N12, OrbTree.allOk,
  Orbs397_8_n12_vok, Orbs397_8_s10_ok, Orbs397_8_s11_ok]
theorem Orbs397_8_n12_sz : Orbs3978N12.size = 3 := by simp [Orbs3978N12, OrbTree.size,
  Orbs397_8_s10_sz, Orbs397_8_s11_sz]

private theorem Orbs397_8_n13_vok : checkOrbRep (11, 7, 6, 20, 19, 18) = true := by decide
/-- Auxiliary def `Orbs3978N13`. -/
def Orbs3978N13 : OrbTree := .node 374 (11, 7, 6, 20, 19, 18) Orbs3978N9 Orbs3978N12
theorem Orbs397_8_n13_ok : Orbs3978N13.allOk = true := by simp [Orbs3978N13, OrbTree.allOk,
  Orbs397_8_n13_vok, Orbs397_8_n9_ok, Orbs397_8_n12_ok]
theorem Orbs397_8_n13_sz : Orbs3978N13.size = 8 := by simp [Orbs3978N13, OrbTree.size,
  Orbs397_8_n9_sz, Orbs397_8_n12_sz]

private theorem Orbs397_8_n14_vok : checkOrbRep (6, 15, 18, 20, 10, 11) = true := by decide
/-- Auxiliary def `Orbs3978N14`. -/
def Orbs3978N14 : OrbTree := .node 369 (6, 15, 18, 20, 10, 11) Orbs3978N6 Orbs3978N13
theorem Orbs397_8_n14_ok : Orbs3978N14.allOk = true := by simp [Orbs3978N14, OrbTree.allOk,
  Orbs397_8_n14_vok, Orbs397_8_n6_ok, Orbs397_8_n13_ok]
theorem Orbs397_8_n14_sz : Orbs3978N14.size = 18 := by simp [Orbs3978N14, OrbTree.size,
  Orbs397_8_n6_sz, Orbs397_8_n13_sz]

/-- Auxiliary def `Orbs3978S15`. -/
def Orbs3978S15 : OrbTree :=
  .node 380 (11, 8, 9, 14, 17, 18)
  (.node 379 (11, 8, 8, 20, 14, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s15_ok : Orbs3978S15.allOk = true := by decide
private theorem Orbs397_8_s15_sz : Orbs3978S15.size = 2 := by decide

/-- Auxiliary def `Orbs3978S16`. -/
def Orbs3978S16 : OrbTree :=
  .node 382 (11, 8, 9, 17, 14, 18) .leaf .leaf
private theorem Orbs397_8_s16_ok : Orbs3978S16.allOk = true := by decide
private theorem Orbs397_8_s16_sz : Orbs3978S16.size = 1 := by decide

private theorem Orbs397_8_n17_vok : checkOrbRep (11, 8, 9, 14, 19, 16) = true := by decide
/-- Auxiliary def `Orbs3978N17`. -/
def Orbs3978N17 : OrbTree := .node 381 (11, 8, 9, 14, 19, 16) Orbs3978S15 Orbs3978S16
theorem Orbs397_8_n17_ok : Orbs3978N17.allOk = true := by simp [Orbs3978N17, OrbTree.allOk,
  Orbs397_8_n17_vok, Orbs397_8_s15_ok, Orbs397_8_s16_ok]
theorem Orbs397_8_n17_sz : Orbs3978N17.size = 4 := by simp [Orbs3978N17, OrbTree.size,
  Orbs397_8_s15_sz, Orbs397_8_s16_sz]

/-- Auxiliary def `Orbs3978S18`. -/
def Orbs3978S18 : OrbTree :=
  .node 385 (11, 8, 13, 10, 19, 16)
  (.node 384 (11, 8, 12, 20, 10, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s18_ok : Orbs3978S18.allOk = true := by decide
private theorem Orbs397_8_s18_sz : Orbs3978S18.size = 2 := by decide

/-- Auxiliary def `Orbs3978S19`. -/
def Orbs3978S19 : OrbTree :=
  .node 387 (11, 8, 13, 20, 17, 8) .leaf .leaf
private theorem Orbs397_8_s19_ok : Orbs3978S19.allOk = true := by decide
private theorem Orbs397_8_s19_sz : Orbs3978S19.size = 1 := by decide

private theorem Orbs397_8_n20_vok : checkOrbRep (11, 8, 13, 17, 19, 9) = true := by decide
/-- Auxiliary def `Orbs3978N20`. -/
def Orbs3978N20 : OrbTree := .node 386 (11, 8, 13, 17, 19, 9) Orbs3978S18 Orbs3978S19
theorem Orbs397_8_n20_ok : Orbs3978N20.allOk = true := by simp [Orbs3978N20, OrbTree.allOk,
  Orbs397_8_n20_vok, Orbs397_8_s18_ok, Orbs397_8_s19_ok]
theorem Orbs397_8_n20_sz : Orbs3978N20.size = 4 := by simp [Orbs3978N20, OrbTree.size,
  Orbs397_8_s18_sz, Orbs397_8_s19_sz]

private theorem Orbs397_8_n21_vok : checkOrbRep (11, 8, 9, 17, 19, 13) = true := by decide
/-- Auxiliary def `Orbs3978N21`. -/
def Orbs3978N21 : OrbTree := .node 383 (11, 8, 9, 17, 19, 13) Orbs3978N17 Orbs3978N20
theorem Orbs397_8_n21_ok : Orbs3978N21.allOk = true := by simp [Orbs3978N21, OrbTree.allOk,
  Orbs397_8_n21_vok, Orbs397_8_n17_ok, Orbs397_8_n20_ok]
theorem Orbs397_8_n21_sz : Orbs3978N21.size = 9 := by simp [Orbs3978N21, OrbTree.size,
  Orbs397_8_n17_sz, Orbs397_8_n20_sz]

/-- Auxiliary def `Orbs3978S22`. -/
def Orbs3978S22 : OrbTree :=
  .node 390 (11, 8, 18, 20, 10, 11)
  (.node 389 (11, 8, 18, 17, 14, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s22_ok : Orbs3978S22.allOk = true := by decide
private theorem Orbs397_8_s22_sz : Orbs3978S22.size = 2 := by decide

/-- Auxiliary def `Orbs3978S23`. -/
def Orbs3978S23 : OrbTree :=
  .node 392 (11, 8, 20, 20, 8, 11) .leaf .leaf
private theorem Orbs397_8_s23_ok : Orbs3978S23.allOk = true := by decide
private theorem Orbs397_8_s23_sz : Orbs3978S23.size = 1 := by decide

private theorem Orbs397_8_n24_vok : checkOrbRep (11, 8, 18, 20, 14, 7) = true := by decide
/-- Auxiliary def `Orbs3978N24`. -/
def Orbs3978N24 : OrbTree := .node 391 (11, 8, 18, 20, 14, 7) Orbs3978S22 Orbs3978S23
theorem Orbs397_8_n24_ok : Orbs3978N24.allOk = true := by simp [Orbs3978N24, OrbTree.allOk,
  Orbs397_8_n24_vok, Orbs397_8_s22_ok, Orbs397_8_s23_ok]
theorem Orbs397_8_n24_sz : Orbs3978N24.size = 4 := by simp [Orbs3978N24, OrbTree.size,
  Orbs397_8_s22_sz, Orbs397_8_s23_sz]

/-- Auxiliary def `Orbs3978S25`. -/
def Orbs3978S25 : OrbTree :=
  .node 394 (11, 15, 20, 9, 10, 12) .leaf .leaf
private theorem Orbs397_8_s25_ok : Orbs3978S25.allOk = true := by decide
private theorem Orbs397_8_s25_sz : Orbs3978S25.size = 1 := by decide

/-- Auxiliary def `Orbs3978S26`. -/
def Orbs3978S26 : OrbTree :=
  .node 396 (11, 18, 18, 10, 10, 11) .leaf .leaf
private theorem Orbs397_8_s26_ok : Orbs3978S26.allOk = true := by decide
private theorem Orbs397_8_s26_sz : Orbs3978S26.size = 1 := by decide

private theorem Orbs397_8_n27_vok : checkOrbRep (11, 15, 20, 9, 14, 8) = true := by decide
/-- Auxiliary def `Orbs3978N27`. -/
def Orbs3978N27 : OrbTree := .node 395 (11, 15, 20, 9, 14, 8) Orbs3978S25 Orbs3978S26
theorem Orbs397_8_n27_ok : Orbs3978N27.allOk = true := by simp [Orbs3978N27, OrbTree.allOk,
  Orbs397_8_n27_vok, Orbs397_8_s25_ok, Orbs397_8_s26_ok]
theorem Orbs397_8_n27_sz : Orbs3978N27.size = 3 := by simp [Orbs3978N27, OrbTree.size,
  Orbs397_8_s25_sz, Orbs397_8_s26_sz]

private theorem Orbs397_8_n28_vok : checkOrbRep (11, 15, 18, 20, 10, 6) = true := by decide
/-- Auxiliary def `Orbs3978N28`. -/
def Orbs3978N28 : OrbTree := .node 393 (11, 15, 18, 20, 10, 6) Orbs3978N24 Orbs3978N27
theorem Orbs397_8_n28_ok : Orbs3978N28.allOk = true := by simp [Orbs3978N28, OrbTree.allOk,
  Orbs397_8_n28_vok, Orbs397_8_n24_ok, Orbs397_8_n27_ok]
theorem Orbs397_8_n28_sz : Orbs3978N28.size = 8 := by simp [Orbs3978N28, OrbTree.size,
  Orbs397_8_n24_sz, Orbs397_8_n27_sz]

private theorem Orbs397_8_n29_vok : checkOrbRep (11, 8, 18, 17, 10, 13) = true := by decide
/-- Auxiliary def `Orbs3978N29`. -/
def Orbs3978N29 : OrbTree := .node 388 (11, 8, 18, 17, 10, 13) Orbs3978N21 Orbs3978N28
theorem Orbs397_8_n29_ok : Orbs3978N29.allOk = true := by simp [Orbs3978N29, OrbTree.allOk,
  Orbs397_8_n29_vok, Orbs397_8_n21_ok, Orbs397_8_n28_ok]
theorem Orbs397_8_n29_sz : Orbs3978N29.size = 18 := by simp [Orbs3978N29, OrbTree.size,
  Orbs397_8_n21_sz, Orbs397_8_n28_sz]

private theorem Orbs397_8_n30_vok : checkOrbRep (11, 7, 18, 20, 19, 6) = true := by decide
/-- Auxiliary def `Orbs3978N30`. -/
def Orbs3978N30 : OrbTree := .node 378 (11, 7, 18, 20, 19, 6) Orbs3978N14 Orbs3978N29
theorem Orbs397_8_n30_ok : Orbs3978N30.allOk = true := by simp [Orbs3978N30, OrbTree.allOk,
  Orbs397_8_n30_vok, Orbs397_8_n14_ok, Orbs397_8_n29_ok]
theorem Orbs397_8_n30_sz : Orbs3978N30.size = 37 := by simp [Orbs3978N30, OrbTree.size,
  Orbs397_8_n14_sz, Orbs397_8_n29_sz]

/-- Auxiliary def `orbTree8`. -/
def orbTree8 : OrbTree := Orbs3978N30
theorem orbTree_8_ok : orbTree8.allOk = true := Orbs397_8_n30_ok
theorem orbTree_8_sz : orbTree8.size = 37 := Orbs397_8_n30_sz

end Marcus62

end

end Papers.marcus_m6k2_all_rank
