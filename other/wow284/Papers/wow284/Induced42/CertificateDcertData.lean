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
# Exact BFS distance matrix data for Induced42
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced42

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `Dcert`. -/
def DcertRow0 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 0 1) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 3) (.node 24 (.leaf 1) (.b2 24 2 2)))
      (.node 28 (.b2 26 3 1) (.node 29 (.leaf 2) (.b2 29 2 3))))
    (.node 36
      (.node 33 (.b2 31 1 2) (.node 34 (.leaf 2) (.b2 34 3 1)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 3)) (.node 40 (.leaf 1) (.b2 40 2 2)))))

/-- Balanced binary tree for row `1` of `Dcert`. -/
def DcertRow1 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 1 3)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 1) (.b2 29 3 2))))
    (.node 36
      (.node 33 (.b2 31 2 1) (.node 34 (.leaf 3) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 1) (.b2 37 3 2)) (.node 40 (.leaf 2) (.b2 40 1 3)))))

/-- Balanced binary tree for row `2` of `Dcert`. -/
def DcertRow2 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 0) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 3) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 3) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 3)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 3) (.b2 24 3 2)))
      (.node 28 (.b2 26 1 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 1 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 1) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 1)))))

/-- Balanced binary tree for row `3` of `Dcert`. -/
def DcertRow3 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 1) (.b2 3 0 1)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 3) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 3 1) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 1) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 1) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 1 2)) (.node 40 (.leaf 3) (.b2 40 3 2)))))

/-- Balanced binary tree for row `4` of `Dcert`. -/
def DcertRow4 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 1 0)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 3)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 1) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 1) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 1) (.b2 34 2 3)))
      (.node 39 (.node 37 (.leaf 3) (.b2 37 2 1)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `5` of `Dcert`. -/
def DcertRow5 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 0 1) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 3 2)) (.node 19 (.leaf 2) (.b2 19 3 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 1 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 1 2))))
    (.node 36
      (.node 33 (.b2 31 3 3) (.node 34 (.leaf 2) (.b2 34 1 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 1) (.b2 40 2 2)))))

/-- Balanced binary tree for row `6` of `Dcert`. -/
def DcertRow6 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 1 0) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 3) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 1)))
      (.node 28 (.b2 26 2 3) (.node 29 (.leaf 3) (.b2 29 2 1))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 1)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 1 2)))))

/-- Balanced binary tree for row `7` of `Dcert`. -/
def DcertRow7 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 3) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 0) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 3) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 3)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 3) (.b2 24 3 2)))
      (.node 28 (.b2 26 2 1) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 1) (.b2 34 1 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 1 2)))))

/-- Balanced binary tree for row `8` of `Dcert`. -/
def DcertRow8 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 1) (.b2 8 0 1))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 3 2)) (.node 19 (.leaf 2) (.b2 19 3 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 1) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 1) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 3 3) (.node 34 (.leaf 2) (.b2 34 2 1)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 1)))))

/-- Balanced binary tree for row `9` of `Dcert`. -/
def DcertRow9 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 1 0))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 3) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 3 2) (.node 24 (.leaf 1) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 1 1))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 1) (.b2 37 2 2)) (.node 40 (.leaf 3) (.b2 40 3 2)))))

/-- Balanced binary tree for row `10` of `Dcert`. -/
def DcertRow10 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 0 1) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 3) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 1 2)))
      (.node 28 (.b2 26 2 3) (.node 29 (.leaf 3) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 1 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 1 1)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `11` of `Dcert`. -/
def DcertRow11 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 3)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 1 0) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 3)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 1)))
      (.node 28 (.b2 26 1 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 1) (.node 34 (.leaf 2) (.b2 34 2 3)))
      (.node 39 (.node 37 (.leaf 3) (.b2 37 2 2)) (.node 40 (.leaf 1) (.b2 40 2 2)))))

/-- Balanced binary tree for row `12` of `Dcert`. -/
def DcertRow12 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 3) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 3) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 0) (.b2 13 1 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 1 3)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 3) (.b2 24 3 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 1) (.b2 29 2 1))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 1 2)) (.node 40 (.leaf 1) (.b2 40 2 2)))))

/-- Balanced binary tree for row `13` of `Dcert`. -/
def DcertRow13 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 3)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 1) (.b2 13 0 1)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 3)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 1) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 1 2))))
    (.node 36
      (.node 33 (.b2 31 1 2) (.node 34 (.leaf 2) (.b2 34 2 3)))
      (.node 39 (.node 37 (.leaf 3) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 1 2)))))

/-- Balanced binary tree for row `14` of `Dcert`. -/
def DcertRow14 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 2) (.b2 13 1 0)))
      (.node 18 (.node 16 (.leaf 1) (.b2 16 2 2)) (.node 19 (.leaf 3) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 1) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 3) (.node 29 (.leaf 3) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 1) (.node 34 (.leaf 2) (.b2 34 1 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 1)))))

/-- Balanced binary tree for row `15` of `Dcert`. -/
def DcertRow15 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 18 (.node 16 (.leaf 0) (.b2 16 1 2)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 3 2) (.node 24 (.leaf 2) (.b2 24 1 2)))
      (.node 28 (.b2 26 1 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 1) (.b2 34 2 1)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 3) (.b2 40 3 2)))))

/-- Balanced binary tree for row `16` of `Dcert`. -/
def DcertRow16 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 1) (.b2 16 0 2)) (.node 19 (.leaf 2) (.b2 19 3 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 1)))
      (.node 28 (.b2 26 2 1) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 3 3) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 1) (.b2 37 2 1)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `17` of `Dcert`. -/
def DcertRow17 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 3) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 3) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 3) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 0)) (.node 19 (.leaf 1) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 1 2) (.node 24 (.leaf 3) (.b2 24 3 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 1 2))))
    (.node 36
      (.node 33 (.b2 31 2 1) (.node 34 (.leaf 2) (.b2 34 2 1)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 1)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `18` of `Dcert`. -/
def DcertRow18 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 1)) (.node 19 (.leaf 0) (.b2 19 1 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 1) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 3) (.node 29 (.leaf 3) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 1) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 1) (.b2 37 2 2)) (.node 40 (.leaf 1) (.b2 40 2 2)))))

/-- Balanced binary tree for row `19` of `Dcert`. -/
def DcertRow19 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 3 2)) (.node 19 (.leaf 1) (.b2 19 0 1)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 1) (.b2 24 2 2)))
      (.node 28 (.b2 26 1 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 3 3) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 1 2)) (.node 40 (.leaf 2) (.b2 40 1 2)))))

/-- Balanced binary tree for row `20` of `Dcert`. -/
def DcertRow20 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 3)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 1 0)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 1 2) (.node 24 (.leaf 2) (.b2 24 1 2)))
      (.node 28 (.b2 26 2 1) (.node 29 (.leaf 2) (.b2 29 2 1))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 3)))
      (.node 39 (.node 37 (.leaf 3) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 1)))))

/-- Balanced binary tree for row `21` of `Dcert`. -/
def DcertRow21 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 3) (.b2 16 2 1)) (.node 19 (.leaf 2) (.b2 19 2 1)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 0 2) (.node 24 (.leaf 2) (.b2 24 2 1)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 1) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 1 2) (.node 34 (.leaf 2) (.b2 34 1 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 3) (.b2 40 3 2)))))

/-- Balanced binary tree for row `22` of `Dcert`. -/
def DcertRow22 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 1) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 0) (.node 24 (.leaf 2) (.b2 24 1 1)))
      (.node 28 (.b2 26 3 2) (.node 29 (.leaf 2) (.b2 29 2 3))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 3 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 3)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `23` of `Dcert`. -/
def DcertRow23 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 3) (.b2 3 2 1)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 3) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 3) (.b2 13 2 1)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 3)) (.node 19 (.leaf 2) (.b2 19 1 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 0) (.b2 24 3 1)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `24` of `Dcert`. -/
def DcertRow24 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 3) (.b2 3 2 2)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 3) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 3) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 1) (.b2 16 2 3)) (.node 19 (.leaf 2) (.b2 19 2 1)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 1) (.node 24 (.leaf 3) (.b2 24 0 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `25` of `Dcert`. -/
def DcertRow25 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 1 2)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 1 1) (.node 24 (.leaf 1) (.b2 24 2 0)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 3 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 3) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 3 2)) (.node 40 (.leaf 2) (.b2 40 2 3)))))

/-- Balanced binary tree for row `26` of `Dcert`. -/
def DcertRow26 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 1) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 1 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 3) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 0 2) (.node 29 (.leaf 1) (.b2 29 1 3))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 3 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 3)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `27` of `Dcert`. -/
def DcertRow27 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 1 2)) (.node 19 (.leaf 3) (.b2 19 2 1)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 0) (.node 29 (.leaf 3) (.b2 29 1 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `28` of `Dcert`. -/
def DcertRow28 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 1) (.b2 13 2 3)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 3) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 1 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 1 3) (.node 29 (.leaf 0) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `29` of `Dcert`. -/
def DcertRow29 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 1)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 3)))
      (.node 28 (.b2 26 1 1) (.node 29 (.leaf 2) (.b2 29 0 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 3) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 3 2)) (.node 40 (.leaf 2) (.b2 40 2 3)))))

/-- Balanced binary tree for row `30` of `Dcert`. -/
def DcertRow30 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 1)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 3) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 3 2) (.node 29 (.leaf 2) (.b2 29 2 0))))
    (.node 36
      (.node 33 (.b2 31 2 1) (.node 34 (.leaf 1) (.b2 34 3 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 3)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `31` of `Dcert`. -/
def DcertRow31 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 3 2)) (.node 19 (.leaf 2) (.b2 19 3 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 1 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 0 3) (.node 34 (.leaf 1) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `32` of `Dcert`. -/
def DcertRow32 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 3 1)) (.node 19 (.leaf 2) (.b2 19 3 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 1))))
    (.node 36
      (.node 33 (.b2 31 3 0) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `33` of `Dcert`. -/
def DcertRow33 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 1) (.b2 16 2 2)) (.node 19 (.leaf 1) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 3)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 3 1))))
    (.node 36
      (.node 33 (.b2 31 1 2) (.node 34 (.leaf 0) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 3 2)) (.node 40 (.leaf 2) (.b2 40 2 3)))))

/-- Balanced binary tree for row `34` of `Dcert`. -/
def DcertRow34 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 1 3) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 3 2) (.node 29 (.leaf 2) (.b2 29 2 3))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 0 2)))
      (.node 39 (.node 37 (.leaf 1) (.b2 37 1 3)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `35` of `Dcert`. -/
def DcertRow35 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 2 3)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 18 (.node 16 (.leaf 1) (.b2 16 2 1)) (.node 19 (.leaf 2) (.b2 19 2 3)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 0)))
      (.node 39 (.node 37 (.leaf 3) (.b2 37 1 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `36` of `Dcert`. -/
def DcertRow36 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 1) (.b2 3 2 3)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 1 2)) (.node 19 (.leaf 1) (.b2 19 2 3)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 1 3)))
      (.node 39 (.node 37 (.leaf 0) (.b2 37 2 2)) (.node 40 (.leaf 2) (.b2 40 2 2)))))

/-- Balanced binary tree for row `37` of `Dcert`. -/
def DcertRow37 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 1 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 3)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 3 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 3) (.b2 34 1 1)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 0 2)) (.node 40 (.leaf 2) (.b2 40 2 3)))))

/-- Balanced binary tree for row `38` of `Dcert`. -/
def DcertRow38 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 1 1)) (.node 19 (.leaf 2) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 3) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 3 2) (.node 29 (.leaf 2) (.b2 29 2 3))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 3 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 0)) (.node 40 (.leaf 2) (.b2 40 1 1)))))

/-- Balanced binary tree for row `39` of `Dcert`. -/
def DcertRow39 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 18 (.node 16 (.leaf 3) (.b2 16 2 2)) (.node 19 (.leaf 1) (.b2 19 2 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 3 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 2)) (.node 40 (.leaf 0) (.b2 40 3 1)))))

/-- Balanced binary tree for row `40` of `Dcert`. -/
def DcertRow40 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 1) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 18 (.node 16 (.leaf 3) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 1 2)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 3 2) (.node 24 (.leaf 2) (.b2 24 2 2)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 2 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 2) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 2 1)) (.node 40 (.leaf 3) (.b2 40 0 2)))))

/-- Balanced binary tree for row `41` of `Dcert`. -/
def DcertRow41 : BTree ℤ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 18 (.node 16 (.leaf 2) (.b2 16 2 2)) (.node 19 (.leaf 2) (.b2 19 2 1)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 2 2) (.node 24 (.leaf 2) (.b2 24 2 3)))
      (.node 28 (.b2 26 2 2) (.node 29 (.leaf 2) (.b2 29 3 2))))
    (.node 36
      (.node 33 (.b2 31 2 2) (.node 34 (.leaf 3) (.b2 34 2 2)))
      (.node 39 (.node 37 (.leaf 2) (.b2 37 3 1)) (.node 40 (.leaf 1) (.b2 40 2 0)))))

/-- Balanced binary tree backing the integer distance matrix `Dcert`. -/
def DcertTree : BTree (BTree ℤ) :=
  .node 21
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 DcertRow0 DcertRow1)
        (.node 3 (.leaf DcertRow2) (.b2 3 DcertRow3 DcertRow4)))
      (.node 7
        (.b2 5 DcertRow5 DcertRow6)
        (.node 8 (.leaf DcertRow7) (.b2 8 DcertRow8 DcertRow9))))
    (.node 15
      (.node 12
        (.b2 10 DcertRow10 DcertRow11)
        (.node 13 (.leaf DcertRow12) (.b2 13 DcertRow13 DcertRow14)))
      (.node 18
        (.node 16 (.leaf DcertRow15) (.b2 16 DcertRow16 DcertRow17))
        (.node 19 (.leaf DcertRow18) (.b2 19 DcertRow19 DcertRow20)))))
  (.node 31
    (.node 26
      (.node 23
        (.b2 21 DcertRow21 DcertRow22)
        (.node 24 (.leaf DcertRow23) (.b2 24 DcertRow24 DcertRow25)))
      (.node 28
        (.b2 26 DcertRow26 DcertRow27)
        (.node 29 (.leaf DcertRow28) (.b2 29 DcertRow29 DcertRow30))))
    (.node 36
      (.node 33
        (.b2 31 DcertRow31 DcertRow32)
        (.node 34 (.leaf DcertRow33) (.b2 34 DcertRow34 DcertRow35)))
      (.node 39
        (.node 37 (.leaf DcertRow36) (.b2 37 DcertRow37 DcertRow38))
        (.node 40 (.leaf DcertRow39) (.b2 40 DcertRow40 DcertRow41)))))

end Wow284.Induced42

end

end Papers.wow284
