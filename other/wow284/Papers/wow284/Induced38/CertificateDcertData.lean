module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

public import Papers.wow284.FastEval

/-!
# Exact BFS distance matrix data for Induced38
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced38

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `Dcert`. -/
def DcertRow0 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 0 1 2 2) (.node 6 (.b2 4 2 3) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 3) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 3) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 3 1 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 3 1))))
    (.node 33
      (.node 30 (.b2 28 1 2) (.node 31 (.leaf 2) (.b2 31 2 3)))
      (.node 35 (.b2 33 3 1) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `1` of `Dcert`. -/
def DcertRow1 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 1 0 1 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 3) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 3) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 3) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 1) (.node 25 (.b2 23 1 2) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 1) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 1) (.b2 36 2 2)))))

/-- Balanced binary tree for row `2` of `Dcert`. -/
def DcertRow2 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 1 0 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 3 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 3 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 3 1)))))
  (.node 28
    (.node 23 (.b4 19 3 2 2 2) (.node 25 (.b2 23 2 1) (.node 26 (.leaf 3) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 1) (.b2 31 3 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 1 3)))))

/-- Balanced binary tree for row `3` of `Dcert`. -/
def DcertRow3 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 2 0) (.node 6 (.b2 4 1 2) (.node 7 (.leaf 2) (.b2 7 1 3))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 2 3)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 1 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 2 1))))
    (.node 33
      (.node 30 (.b2 28 2 1) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 1 2)))))

/-- Balanced binary tree for row `4` of `Dcert`. -/
def DcertRow4 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 2 1) (.node 6 (.b2 4 0 1) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 3 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 3 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 1 2) (.node 25 (.b2 23 1 2) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 1) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 2 1)))))

/-- Balanced binary tree for row `5` of `Dcert`. -/
def DcertRow5 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 3 2 2 2) (.node 6 (.b2 4 1 0) (.node 7 (.leaf 1) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 3) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 3) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 1) (.node 25 (.b2 23 2 1) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 1 2)))
      (.node 35 (.b2 33 1 2) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `6` of `Dcert`. -/
def DcertRow6 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 3 2 2) (.node 6 (.b2 4 2 1) (.node 7 (.leaf 0) (.b2 7 1 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 3) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 3) (.b2 17 2 1)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 1) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 2 1)))
      (.node 35 (.b2 33 2 1) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `7` of `Dcert`. -/
def DcertRow7 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 3 1) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 1) (.b2 7 0 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 3 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 3 2)))))
  (.node 28
    (.node 23 (.b4 19 1 2 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 1 2))))
    (.node 33
      (.node 30 (.b2 28 1 2) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 1) (.b2 36 2 2)))))

/-- Balanced binary tree for row `8` of `Dcert`. -/
def DcertRow8 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 2 3) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 2 0))))
    (.node 14
      (.node 11 (.b2 9 1 2) (.node 12 (.leaf 2) (.b2 12 1 3)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 1 2) (.node 25 (.b2 23 2 1) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 2 1)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 1) (.b2 36 2 2)))))

/-- Balanced binary tree for row `9` of `Dcert`. -/
def DcertRow9 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 2 2) (.node 6 (.b2 4 3 2) (.node 7 (.leaf 2) (.b2 7 2 1))))
    (.node 14
      (.node 11 (.b2 9 0 1) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 3 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 1) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 1) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 1 2) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 1 2)))))

/-- Balanced binary tree for row `10` of `Dcert`. -/
def DcertRow10 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 3 2 2 2) (.node 6 (.b2 4 2 3) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 1 0) (.node 12 (.leaf 1) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 3) (.node 17 (.leaf 2) (.b2 17 2 1)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 1 2))))
    (.node 33
      (.node 30 (.b2 28 2 1) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 2 1)))))

/-- Balanced binary tree for row `11` of `Dcert`. -/
def DcertRow11 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 3 2 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 3) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 1) (.node 12 (.leaf 0) (.b2 12 1 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 3) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 1 2 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 2 1))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 1) (.b2 31 2 2)))
      (.node 35 (.b2 33 1 2) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `12` of `Dcert`. -/
def DcertRow12 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 3 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 3 1))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 1) (.b2 12 0 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 3 2)))))
  (.node 28
    (.node 23 (.b4 19 2 1 2 2) (.node 25 (.b2 23 1 2) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 1 2)))
      (.node 35 (.b2 33 2 1) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `13` of `Dcert`. -/
def DcertRow13 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 2 3) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 2 3))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 2 0)))
      (.node 16 (.b2 14 1 2) (.node 17 (.leaf 2) (.b2 17 1 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 1) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 1 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 1) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 1) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `14` of `Dcert`. -/
def DcertRow14 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 2 2) (.node 6 (.b2 4 3 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 3 2) (.node 12 (.leaf 2) (.b2 12 2 1)))
      (.node 16 (.b2 14 0 1) (.node 17 (.leaf 2) (.b2 17 2 1)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 2 1))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 1 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 1) (.b2 36 2 2)))))

/-- Balanced binary tree for row `15` of `Dcert`. -/
def DcertRow15 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 3 2 2 2) (.node 6 (.b2 4 2 3) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 3) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 1 0) (.node 17 (.leaf 1) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 1 2 2 2) (.node 25 (.b2 23 1 2) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 2 1)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 1 2)))))

/-- Balanced binary tree for row `16` of `Dcert`. -/
def DcertRow16 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 3 2 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 3) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 3) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 1) (.node 17 (.leaf 0) (.b2 17 1 2)))))
  (.node 28
    (.node 23 (.b4 19 2 1 2 2) (.node 25 (.b2 23 2 1) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 1 2) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 2 1)))))

/-- Balanced binary tree for row `17` of `Dcert`. -/
def DcertRow17 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 3 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 3 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 3 1)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 1) (.b2 17 0 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 1 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 1) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 1) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 1 2) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `18` of `Dcert`. -/
def DcertRow18 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 1 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 1) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 1) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 1 2) (.node 17 (.leaf 2) (.b2 17 2 0)))))
  (.node 28
    (.node 23 (.b4 19 2 1 1 2) (.node 25 (.b2 23 3 2) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 3 2) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 3 2) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `19` of `Dcert`. -/
def DcertRow19 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 3 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 1 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 1) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 1) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 0 2 1 1) (.node 25 (.b2 23 2 3) (.node 26 (.leaf 3) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 3) (.node 31 (.leaf 2) (.b2 31 3 2)))
      (.node 35 (.b2 33 2 3) (.node 36 (.leaf 2) (.b2 36 2 3)))))

/-- Balanced binary tree for row `20` of `Dcert`. -/
def DcertRow20 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 3 2 2 1) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 1 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 1) (.b2 17 2 1)))))
  (.node 28
    (.node 23 (.b4 19 2 0 2 1) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 3) (.b2 26 3 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 3) (.b2 31 2 3)))
      (.node 35 (.b2 33 3 2) (.node 36 (.leaf 3) (.b2 36 2 2)))))

/-- Balanced binary tree for row `21` of `Dcert`. -/
def DcertRow21 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 1 2 2 2) (.node 6 (.b2 4 1 2) (.node 7 (.leaf 2) (.b2 7 2 1))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 1 1)))))
  (.node 28
    (.node 23 (.b4 19 1 2 0 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 3 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 3 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 3 2)))))

/-- Balanced binary tree for row `22` of `Dcert`. -/
def DcertRow22 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 1 2 2) (.node 6 (.b2 4 2 1) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 1 2) (.node 12 (.leaf 2) (.b2 12 2 1)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 1 1 2 0) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 2 3))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 2 3)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 2 3)))))

/-- Balanced binary tree for row `23` of `Dcert`. -/
def DcertRow23 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 1 2 2) (.node 6 (.b2 4 1 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 1 2)))
      (.node 16 (.b2 14 2 1) (.node 17 (.leaf 2) (.b2 17 2 3)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 2) (.node 25 (.b2 23 0 2) (.node 26 (.leaf 1) (.b2 26 1 2))))
    (.node 33
      (.node 30 (.b2 28 3 2) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 3 2) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `24` of `Dcert`. -/
def DcertRow24 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 1 2) (.node 6 (.b2 4 2 1) (.node 7 (.leaf 2) (.b2 7 2 1))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 1) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 3 2 2 2) (.node 25 (.b2 23 2 0) (.node 26 (.leaf 2) (.b2 26 1 1))))
    (.node 33
      (.node 30 (.b2 28 2 3) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 3) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `25` of `Dcert`. -/
def DcertRow25 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 3 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 1) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 1 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 1 2)))))
  (.node 28
    (.node 23 (.b4 19 3 3 2 2) (.node 25 (.b2 23 1 2) (.node 26 (.leaf 0) (.b2 26 2 1))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 3) (.b2 31 3 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 3) (.b2 36 2 3)))))

/-- Balanced binary tree for row `26` of `Dcert`. -/
def DcertRow26 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 3 2 2 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 1 2))))
    (.node 14
      (.node 11 (.b2 9 2 1) (.node 12 (.leaf 2) (.b2 12 2 1)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 3 3 2) (.node 25 (.b2 23 1 1) (.node 26 (.leaf 2) (.b2 26 0 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 3 3)))
      (.node 35 (.b2 33 3 2) (.node 36 (.leaf 2) (.b2 36 3 2)))))

/-- Balanced binary tree for row `27` of `Dcert`. -/
def DcertRow27 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 1 2 2 1) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 1) (.b2 12 2 2)))
      (.node 16 (.b2 14 1 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 3) (.node 25 (.b2 23 2 1) (.node 26 (.leaf 1) (.b2 26 2 0))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 2 3)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 2 3)))))

/-- Balanced binary tree for row `28` of `Dcert`. -/
def DcertRow28 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 1 2 2 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 1 2))))
    (.node 14
      (.node 11 (.b2 9 1 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 1) (.b2 17 2 3)))))
  (.node 28
    (.node 23 (.b4 19 2 2 2 2) (.node 25 (.b2 23 3 2) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 0 2) (.node 31 (.leaf 1) (.b2 31 1 2)))
      (.node 35 (.b2 33 3 2) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `29` of `Dcert`. -/
def DcertRow29 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 1 2 1) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 1) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 1 2)))))
  (.node 28
    (.node 23 (.b4 19 3 2 2 2) (.node 25 (.b2 23 2 3) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 0) (.node 31 (.leaf 2) (.b2 31 1 1)))
      (.node 35 (.b2 33 2 3) (.node 36 (.leaf 2) (.b2 36 2 2)))))

/-- Balanced binary tree for row `30` of `Dcert`. -/
def DcertRow30 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 1 2) (.node 6 (.b2 4 1 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 1) (.b2 12 2 1)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 3 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 3) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 1 2) (.node 31 (.leaf 0) (.b2 31 2 1)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 3) (.b2 36 2 2)))))

/-- Balanced binary tree for row `31` of `Dcert`. -/
def DcertRow31 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 3 2) (.node 6 (.b2 4 2 1) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 1 2)))
      (.node 16 (.b2 14 1 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 3 2 3 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 3) (.b2 26 3 2))))
    (.node 33
      (.node 30 (.b2 28 1 1) (.node 31 (.leaf 2) (.b2 31 0 2)))
      (.node 35 (.b2 33 2 2) (.node 36 (.leaf 2) (.b2 36 3 3)))))

/-- Balanced binary tree for row `32` of `Dcert`. -/
def DcertRow32 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 3 2 2 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 1) (.b2 7 2 1))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 1) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 3 2 3) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 3 3))))
    (.node 33
      (.node 30 (.b2 28 2 1) (.node 31 (.leaf 1) (.b2 31 2 0)))
      (.node 35 (.b2 33 3 2) (.node 36 (.leaf 2) (.b2 36 2 3)))))

/-- Balanced binary tree for row `33` of `Dcert`. -/
def DcertRow33 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 3 2 2 2) (.node 6 (.b2 4 2 1) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 1) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 1 3)))))
  (.node 28
    (.node 23 (.b4 19 2 3 2 2) (.node 25 (.b2 23 3 2) (.node 26 (.leaf 2) (.b2 26 3 2))))
    (.node 33
      (.node 30 (.b2 28 3 2) (.node 31 (.leaf 2) (.b2 31 2 3)))
      (.node 35 (.b2 33 0 2) (.node 36 (.leaf 1) (.b2 36 1 2)))))

/-- Balanced binary tree for row `34` of `Dcert`. -/
def DcertRow34 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 1 2 2 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 1) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 1 1)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 3 2 2 2) (.node 25 (.b2 23 2 3) (.node 26 (.leaf 2) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 3) (.node 31 (.leaf 2) (.b2 31 2 2)))
      (.node 35 (.b2 33 2 0) (.node 36 (.leaf 2) (.b2 36 1 1)))))

/-- Balanced binary tree for row `35` of `Dcert`. -/
def DcertRow35 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 1 2 2) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 1 1))))
    (.node 14
      (.node 11 (.b2 9 2 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 1 2) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 3 2 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 3) (.b2 26 2 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 3) (.b2 31 2 2)))
      (.node 35 (.b2 33 1 2) (.node 36 (.leaf 0) (.b2 36 2 1)))))

/-- Balanced binary tree for row `36` of `Dcert`. -/
def DcertRow36 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 1 1) (.node 6 (.b2 4 2 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 1 2) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 1) (.node 17 (.leaf 2) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 2 2 3 2) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 2) (.b2 26 3 2))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 3 2)))
      (.node 35 (.b2 33 1 1) (.node 36 (.leaf 2) (.b2 36 0 2)))))

/-- Balanced binary tree for row `37` of `Dcert`. -/
def DcertRow37 : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 2 2 3 2) (.node 6 (.b2 4 1 2) (.node 7 (.leaf 2) (.b2 7 2 2))))
    (.node 14
      (.node 11 (.b2 9 2 1) (.node 12 (.leaf 2) (.b2 12 2 2)))
      (.node 16 (.b2 14 2 2) (.node 17 (.leaf 1) (.b2 17 2 2)))))
  (.node 28
    (.node 23 (.b4 19 3 2 2 3) (.node 25 (.b2 23 2 2) (.node 26 (.leaf 3) (.b2 26 2 3))))
    (.node 33
      (.node 30 (.b2 28 2 2) (.node 31 (.leaf 2) (.b2 31 3 3)))
      (.node 35 (.b2 33 2 1) (.node 36 (.leaf 1) (.b2 36 2 0)))))

/-- Balanced binary tree backing the integer distance matrix `Dcert`. -/
def DcertTree : BTree (BTree ℤ) :=
  .node 19
  (.node 9
    (.node 4
      (.b4 0 DcertRow0 DcertRow1 DcertRow2 DcertRow3)
      (.node 6
        (.b2 4 DcertRow4 DcertRow5)
        (.node 7 (.leaf DcertRow6) (.b2 7 DcertRow7 DcertRow8))))
    (.node 14
      (.node 11
        (.b2 9 DcertRow9 DcertRow10)
        (.node 12 (.leaf DcertRow11) (.b2 12 DcertRow12 DcertRow13)))
      (.node 16
        (.b2 14 DcertRow14 DcertRow15)
        (.node 17 (.leaf DcertRow16) (.b2 17 DcertRow17 DcertRow18)))))
  (.node 28
    (.node 23
      (.b4 19 DcertRow19 DcertRow20 DcertRow21 DcertRow22)
      (.node 25
        (.b2 23 DcertRow23 DcertRow24)
        (.node 26 (.leaf DcertRow25) (.b2 26 DcertRow26 DcertRow27))))
    (.node 33
      (.node 30
        (.b2 28 DcertRow28 DcertRow29)
        (.node 31 (.leaf DcertRow30) (.b2 31 DcertRow31 DcertRow32)))
      (.node 35
        (.b2 33 DcertRow33 DcertRow34)
        (.node 36 (.leaf DcertRow35) (.b2 36 DcertRow36 DcertRow37)))))

end Wow284.Induced38

end

end Papers.wow284
