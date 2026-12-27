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
# Exact BFS distance matrix data for the 40-vertex graph
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `Dcert`. -/
def DcertRow0 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 0 1) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 3 2) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 1) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 1) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 1 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 2 1)))))

/-- Balanced binary tree for row `1` of `Dcert`. -/
def DcertRow1 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 3) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 1) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 2 1)))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `2` of `Dcert`. -/
def DcertRow2 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 0) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 3) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 3) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 3) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 1 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 2 1))))
    (.node 35
      (.node 32 (.b2 30 1 2) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 1) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `3` of `Dcert`. -/
def DcertRow3 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 1) (.b2 3 0 1)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 3 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 2 1)))
      (.node 27 (.b2 25 1 2) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 1) (.b2 38 2 2)))))

/-- Balanced binary tree for row `4` of `Dcert`. -/
def DcertRow4 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 1 0)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 2 3)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 2) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 1) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 1) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 1 2)))))

/-- Balanced binary tree for row `5` of `Dcert`. -/
def DcertRow5 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 0 1) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 3 2) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 1) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 2 1))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 1 2)))))

/-- Balanced binary tree for row `6` of `Dcert`. -/
def DcertRow6 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 1 0) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 3) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 1 2)))
      (.node 27 (.b2 25 1 2) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 1) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 2 1)))))

/-- Balanced binary tree for row `7` of `Dcert`. -/
def DcertRow7 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 3) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 0) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 3) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 3) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 2 1)))
      (.node 27 (.b2 25 2 1) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 1 2)))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `8` of `Dcert`. -/
def DcertRow8 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 1) (.b2 8 0 1))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 3 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 2) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 1) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 2 1)))
      (.node 37 (.b2 35 2 1) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `9` of `Dcert`. -/
def DcertRow9 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 3)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 1 0))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 2 3)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 1) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 1 2) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 1) (.b2 38 2 2)))))

/-- Balanced binary tree for row `10` of `Dcert`. -/
def DcertRow10 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 0 1) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 17 (.b2 15 3 2) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 1 2)))
      (.node 27 (.b2 25 2 1) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 2 1)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 1) (.b2 38 2 2)))))

/-- Balanced binary tree for row `11` of `Dcert`. -/
def DcertRow11 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 1 0) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 3) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 2 1)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 1) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 1 2) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 1 2)))))

/-- Balanced binary tree for row `12` of `Dcert`. -/
def DcertRow12 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 3) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 3) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 0) (.b2 13 1 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 3) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 2) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 2 1)))))

/-- Balanced binary tree for row `13` of `Dcert`. -/
def DcertRow13 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 1) (.b2 13 0 1)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 3 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 1) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 2 1))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 1) (.b2 33 2 2)))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `14` of `Dcert`. -/
def DcertRow14 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 3)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 1 0)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 2 3)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 1) (.b2 23 2 2)))
      (.node 27 (.b2 25 1 2) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 1 2)))
      (.node 37 (.b2 35 2 1) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `15` of `Dcert`. -/
def DcertRow15 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 3 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 3 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 3 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 0 1) (.node 18 (.leaf 2) (.b2 18 2 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 2 1)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 1) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 1) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `16` of `Dcert`. -/
def DcertRow16 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 3) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 3) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 1 0) (.node 18 (.leaf 1) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 2) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 2 1))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 1 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 1) (.b2 38 2 2)))))

/-- Balanced binary tree for row `17` of `Dcert`. -/
def DcertRow17 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 3) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 3) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 3) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 1) (.node 18 (.leaf 0) (.b2 18 1 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 1) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 1 2) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 2 1)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 1 2)))))

/-- Balanced binary tree for row `18` of `Dcert`. -/
def DcertRow18 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 3 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 3 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 3 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 1) (.b2 18 0 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 1) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 1) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 1 2) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 2 1)))))

/-- Balanced binary tree for row `19` of `Dcert`. -/
def DcertRow19 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 3)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 3))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 17 (.b2 15 1 2) (.node 18 (.leaf 2) (.b2 18 1 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 1 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 1) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `20` of `Dcert`. -/
def DcertRow20 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 1) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 2) (.node 23 (.leaf 1) (.b2 23 1 2)))
      (.node 27 (.b2 25 3 2) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 3 2) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 3 2) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `21` of `Dcert`. -/
def DcertRow21 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 1) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 0) (.node 23 (.leaf 2) (.b2 23 1 1)))
      (.node 27 (.b2 25 2 3) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 3) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 3) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `22` of `Dcert`. -/
def DcertRow22 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 1 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 2) (.node 23 (.leaf 0) (.b2 23 2 1)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 3) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 3) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 3) (.b2 38 2 2)))))

/-- Balanced binary tree for row `23` of `Dcert`. -/
def DcertRow23 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 2 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 1) (.node 23 (.leaf 2) (.b2 23 0 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 3 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 3 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 3 2)))))

/-- Balanced binary tree for row `24` of `Dcert`. -/
def DcertRow24 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 1 2) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 1) (.node 23 (.leaf 1) (.b2 23 2 0)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 2 3))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 2 3)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 2 3)))))

/-- Balanced binary tree for row `25` of `Dcert`. -/
def DcertRow25 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 1) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 3 2) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 0 2) (.node 28 (.leaf 1) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 3 2) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 3 2) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `26` of `Dcert`. -/
def DcertRow26 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 1 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 3) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 0) (.node 28 (.leaf 2) (.b2 28 1 1))))
    (.node 35
      (.node 32 (.b2 30 2 3) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 3) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `27` of `Dcert`. -/
def DcertRow27 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 2 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 3) (.b2 23 2 2)))
      (.node 27 (.b2 25 1 2) (.node 28 (.leaf 0) (.b2 28 2 1))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 3) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 3) (.b2 38 2 2)))))

/-- Balanced binary tree for row `28` of `Dcert`. -/
def DcertRow28 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 17 (.b2 15 1 2) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 3 2)))
      (.node 27 (.b2 25 1 1) (.node 28 (.leaf 2) (.b2 28 0 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 3 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 3 2)))))

/-- Balanced binary tree for row `29` of `Dcert`. -/
def DcertRow29 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 17 (.b2 15 2 1) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 2 3)))
      (.node 27 (.b2 25 2 1) (.node 28 (.leaf 1) (.b2 28 2 0))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 2 3)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 2 3)))))

/-- Balanced binary tree for row `30` of `Dcert`. -/
def DcertRow30 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 1 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 3 2) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 3 2) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 0 2) (.node 33 (.leaf 1) (.b2 33 1 2)))
      (.node 37 (.b2 35 3 2) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `31` of `Dcert`. -/
def DcertRow31 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 2 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 3) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 3) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 0) (.node 33 (.leaf 2) (.b2 33 1 1)))
      (.node 37 (.b2 35 2 3) (.node 38 (.leaf 2) (.b2 38 2 2)))))

/-- Balanced binary tree for row `32` of `Dcert`. -/
def DcertRow32 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 17 (.b2 15 1 2) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 3) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 3) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 1 2) (.node 33 (.leaf 0) (.b2 33 2 1)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 3) (.b2 38 2 2)))))

/-- Balanced binary tree for row `33` of `Dcert`. -/
def DcertRow33 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 17 (.b2 15 2 1) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 3 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 3 2))))
    (.node 35
      (.node 32 (.b2 30 1 1) (.node 33 (.leaf 2) (.b2 33 0 2)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 3 2)))))

/-- Balanced binary tree for row `34` of `Dcert`. -/
def DcertRow34 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 1) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 2 3)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 2 3))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 1) (.b2 33 2 0)))
      (.node 37 (.b2 35 2 2) (.node 38 (.leaf 2) (.b2 38 2 3)))))

/-- Balanced binary tree for row `35` of `Dcert`. -/
def DcertRow35 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 1) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 1) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 1 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 2 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 3 2) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 3 2) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 3 2) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 0 2) (.node 38 (.leaf 1) (.b2 38 1 2)))))

/-- Balanced binary tree for row `36` of `Dcert`. -/
def DcertRow36 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 1) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 2 1)))
      (.node 17 (.b2 15 1 2) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 3) (.node 23 (.leaf 2) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 3) (.node 28 (.leaf 2) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 3) (.node 33 (.leaf 2) (.b2 33 2 2)))
      (.node 37 (.b2 35 2 0) (.node 38 (.leaf 2) (.b2 38 1 1)))))

/-- Balanced binary tree for row `37` of `Dcert`. -/
def DcertRow37 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 1 2)))
      (.node 7 (.b2 5 2 2) (.node 8 (.leaf 2) (.b2 8 2 1))))
    (.node 15
      (.node 12 (.b2 10 1 2) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 1) (.node 18 (.leaf 2) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 3) (.b2 23 2 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 3) (.b2 28 2 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 3) (.b2 33 2 2)))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf 0) (.b2 38 2 1)))))

/-- Balanced binary tree for row `38` of `Dcert`. -/
def DcertRow38 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 2) (.node 3 (.leaf 2) (.b2 3 2 1)))
      (.node 7 (.b2 5 1 2) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 1) (.node 13 (.leaf 2) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 1) (.b2 18 2 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 3 2)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 3 2))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 3 2)))
      (.node 37 (.b2 35 1 1) (.node 38 (.leaf 2) (.b2 38 0 2)))))

/-- Balanced binary tree for row `39` of `Dcert`. -/
def DcertRow39 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 2) (.node 3 (.leaf 2) (.b2 3 2 2)))
      (.node 7 (.b2 5 2 1) (.node 8 (.leaf 2) (.b2 8 2 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 1) (.b2 13 2 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 1 2)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 2 2) (.node 23 (.leaf 2) (.b2 23 2 3)))
      (.node 27 (.b2 25 2 2) (.node 28 (.leaf 2) (.b2 28 2 3))))
    (.node 35
      (.node 32 (.b2 30 2 2) (.node 33 (.leaf 2) (.b2 33 2 3)))
      (.node 37 (.b2 35 2 1) (.node 38 (.leaf 1) (.b2 38 2 0)))))

/-- Balanced binary tree backing the integer distance matrix `Dcert`. -/
def DcertTree : BTree (BTree ℤ) :=
  .node 20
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
      (.node 17
        (.b2 15 DcertRow15 DcertRow16)
        (.node 18 (.leaf DcertRow17) (.b2 18 DcertRow18 DcertRow19)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 DcertRow20 DcertRow21)
        (.node 23 (.leaf DcertRow22) (.b2 23 DcertRow23 DcertRow24)))
      (.node 27
        (.b2 25 DcertRow25 DcertRow26)
        (.node 28 (.leaf DcertRow27) (.b2 28 DcertRow28 DcertRow29))))
    (.node 35
      (.node 32
        (.b2 30 DcertRow30 DcertRow31)
        (.node 33 (.leaf DcertRow32) (.b2 33 DcertRow33 DcertRow34)))
      (.node 37
        (.b2 35 DcertRow35 DcertRow36)
        (.node 38 (.leaf DcertRow37) (.b2 38 DcertRow38 DcertRow39)))))

end Wow284.Induced40

end

end Papers.wow284
