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
# Exact integer eigenbasis data for the 40-vertex graph
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `eigenbasisInt`. -/
def eigenbasisIntRow0 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 (-1)) (.node 3 (.leaf (-1)) (.b2 3 (-1) 1)))
      (.node 7 (.b2 5 (-4) 1) (.node 8 (.leaf 1) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 (-3) (-3)) (.node 13 (.leaf 2) (.b2 13 2 3)))
      (.node 17 (.b2 15 (-2) (-2)) (.node 18 (.leaf (-2)) (.b2 18 3 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 0) (.node 23 (.leaf 0) (.b2 23 (-1) (-1))))
      (.node 27 (.b2 25 3 2) (.node 28 (.leaf 1) (.b2 28 3 1))))
    (.node 35
      (.node 32 (.b2 30 4 2) (.node 33 (.leaf 2) (.b2 33 4 1)))
      (.node 37 (.b2 35 3 1) (.node 38 (.leaf 2) (.b2 38 3 (-1))))))

/-- Balanced binary tree for row `1` of `eigenbasisInt`. -/
def eigenbasisIntRow1 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 (-1)) (.node 3 (.leaf (-1)) (.b2 3 (-1) 2)))
      (.node 7 (.b2 5 (-3) (-3)) (.node 8 (.leaf 2) (.b2 8 2 4))))
    (.node 15
      (.node 12 (.b2 10 (-1) (-6)) (.node 13 (.leaf (-1)) (.b2 13 4 6)))
      (.node 17 (.b2 15 1 (-4)) (.node 18 (.leaf (-4)) (.b2 18 1 (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 (-1)) (.node 23 (.leaf 0) (.b2 23 0 (-1))))
      (.node 27 (.b2 25 (-2) 2) (.node 28 (.leaf 1) (.b2 28 (-2) 1))))
    (.node 35
      (.node 32 (.b2 30 (-1) 2) (.node 33 (.leaf (-3)) (.b2 33 (-1) 1)))
      (.node 37 (.b2 35 (-2) 1) (.node 38 (.leaf 2) (.b2 38 3 4)))))

/-- Balanced binary tree for row `2` of `eigenbasisInt`. -/
def eigenbasisIntRow2 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 (-1)) (.node 3 (.leaf (-1)) (.b2 3 (-1) 3)))
      (.node 7 (.b2 5 (-2) (-2)) (.node 8 (.leaf (-2)) (.b2 8 3 6))))
    (.node 15
      (.node 12 (.b2 10 1 (-4)) (.node 13 (.leaf (-4)) (.b2 13 1 4)))
      (.node 17 (.b2 15 4 (-1)) (.node 18 (.leaf (-6)) (.b2 18 (-1) 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 1) (.node 23 (.leaf (-1)) (.b2 23 0 (-1))))
      (.node 27 (.b2 25 (-2) (-3)) (.node 28 (.leaf 1) (.b2 28 (-2) (-4)))))
    (.node 35
      (.node 32 (.b2 30 (-1) (-3)) (.node 33 (.leaf 2) (.b2 33 (-1) 1)))
      (.node 37 (.b2 35 3 (-4)) (.node 38 (.leaf (-3)) (.b2 38 (-2) (-1))))))

/-- Balanced binary tree for row `3` of `eigenbasisInt`. -/
def eigenbasisIntRow3 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 (-1)) (.node 3 (.leaf (-1)) (.b2 3 (-1) 4)))
      (.node 7 (.b2 5 (-1) (-1)) (.node 8 (.leaf (-1)) (.b2 8 (-1) 3))))
    (.node 15
      (.node 12 (.b2 10 3 (-2)) (.node 13 (.leaf (-2)) (.b2 13 (-2) 2)))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf (-3)) (.b2 18 (-3) 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-1)) (.node 23 (.leaf 1) (.b2 23 (-1) (-1))))
      (.node 27 (.b2 25 (-2) (-3)) (.node 28 (.leaf (-4)) (.b2 28 3 1))))
    (.node 35
      (.node 32 (.b2 30 (-1) 2) (.node 33 (.leaf (-3)) (.b2 33 (-1) (-4))))
      (.node 37 (.b2 35 (-2) 1) (.node 38 (.leaf (-3)) (.b2 38 (-2) (-1))))))

/-- Balanced binary tree for row `4` of `eigenbasisInt`. -/
def eigenbasisIntRow4 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 (-1)) (.node 3 (.leaf (-1)) (.b2 3 (-1) 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf (-1)) (.b2 23 1 4)))
      (.node 27 (.b2 25 3 2) (.node 28 (.leaf 1) (.b2 28 (-2) 1))))
    (.node 35
      (.node 32 (.b2 30 (-1) (-3)) (.node 33 (.leaf 2) (.b2 33 (-1) 1)))
      (.node 37 (.b2 35 (-2) 1) (.node 38 (.leaf 2) (.b2 38 (-2) (-1))))))

/-- Balanced binary tree for row `5` of `eigenbasisInt`. -/
def eigenbasisIntRow5 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 1) (.node 3 (.leaf 0) (.b2 3 0 2)))
      (.node 7 (.b2 5 2 (-3)) (.node 8 (.leaf (-3)) (.b2 8 2 (-1)))))
    (.node 15
      (.node 12 (.b2 10 4 (-1)) (.node 13 (.leaf (-1)) (.b2 13 (-1) 1)))
      (.node 17 (.b2 15 1 (-4)) (.node 18 (.leaf 1) (.b2 18 1 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 0) (.node 23 (.leaf 0) (.b2 23 (-1) 3)))
      (.node 27 (.b2 25 1 4) (.node 28 (.leaf 2) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 3 (-1)) (.node 33 (.leaf (-1)) (.b2 33 3 2)))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf 4) (.b2 38 1 3)))))

/-- Balanced binary tree for row `6` of `eigenbasisInt`. -/
def eigenbasisIntRow6 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 1) (.node 3 (.leaf 0) (.b2 3 0 4)))
      (.node 7 (.b2 5 4 (-1)) (.node 8 (.leaf (-6)) (.b2 8 (-1) (-2)))))
    (.node 15
      (.node 12 (.b2 10 3 3) (.node 13 (.leaf (-2)) (.b2 13 (-2) 2)))
      (.node 17 (.b2 15 2 (-3)) (.node 18 (.leaf (-3)) (.b2 18 2 (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 (-1)) (.node 23 (.leaf 0) (.b2 23 0 (-2))))
      (.node 27 (.b2 25 1 (-1)) (.node 28 (.leaf 2) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 3 4) (.node 33 (.leaf (-1)) (.b2 33 (-2) 2)))
      (.node 37 (.b2 35 1 (-3)) (.node 38 (.leaf (-1)) (.b2 38 1 (-2))))))

/-- Balanced binary tree for row `7` of `eigenbasisInt`. -/
def eigenbasisIntRow7 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 1) (.node 3 (.leaf 0) (.b2 3 0 1)))
      (.node 7 (.b2 5 6 1) (.node 8 (.leaf (-4)) (.b2 8 (-4) (-3)))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf 2) (.b2 13 (-3) 3)))
      (.node 17 (.b2 15 3 (-2)) (.node 18 (.leaf (-2)) (.b2 18 (-2) 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 1) (.node 23 (.leaf (-1)) (.b2 23 0 (-2))))
      (.node 27 (.b2 25 (-4) (-1)) (.node 28 (.leaf (-3)) (.b2 28 (-4) (-3)))))
    (.node 35
      (.node 32 (.b2 30 (-2) (-1)) (.node 33 (.leaf (-1)) (.b2 33 (-2) (-3))))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf (-1)) (.b2 38 1 3)))))

/-- Balanced binary tree for row `8` of `eigenbasisInt`. -/
def eigenbasisIntRow8 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 1) (.node 3 (.leaf 0) (.b2 3 0 (-2))))
      (.node 7 (.b2 5 3 3) (.node 8 (.leaf (-2)) (.b2 8 (-2) (-4)))))
    (.node 15
      (.node 12 (.b2 10 1 1) (.node 13 (.leaf 1) (.b2 13 1 (-1))))
      (.node 17 (.b2 15 4 (-1)) (.node 18 (.leaf (-1)) (.b2 18 (-1) 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-1)) (.node 23 (.leaf 1) (.b2 23 (-1) 3)))
      (.node 27 (.b2 25 1 (-1)) (.node 28 (.leaf 2) (.b2 28 1 (-3)))))
    (.node 35
      (.node 32 (.b2 30 (-2) (-1)) (.node 33 (.leaf (-1)) (.b2 33 (-2) (-3))))
      (.node 37 (.b2 35 (-4) (-3)) (.node 38 (.leaf (-1)) (.b2 38 (-4) (-2))))))

/-- Balanced binary tree for row `9` of `eigenbasisInt`. -/
def eigenbasisIntRow9 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 1) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf (-1)) (.b2 23 1 (-2))))
      (.node 27 (.b2 25 1 (-1)) (.node 28 (.leaf (-3)) (.b2 28 1 2))))
    (.node 35
      (.node 32 (.b2 30 (-2) (-1)) (.node 33 (.leaf 4) (.b2 33 3 2)))
      (.node 37 (.b2 35 1 2) (.node 38 (.leaf (-1)) (.b2 38 1 (-2))))))

/-- Balanced binary tree for row `10` of `eigenbasisInt`. -/
def eigenbasisIntRow10 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 1) (.b2 3 0 (-2))))
      (.node 7 (.b2 5 3 3) (.node 8 (.leaf (-2)) (.b2 8 (-2) 1))))
    (.node 15
      (.node 12 (.b2 10 1 1) (.node 13 (.leaf (-4)) (.b2 13 1 (-1))))
      (.node 17 (.b2 15 (-1) 4) (.node 18 (.leaf (-1)) (.b2 18 (-1) 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 0) (.node 23 (.leaf 0) (.b2 23 (-1) 2)))
      (.node 27 (.b2 25 4 1) (.node 28 (.leaf 3) (.b2 28 (-1) 3))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 1) (.b2 33 2 3)))
      (.node 37 (.b2 35 (-1) 3) (.node 38 (.leaf 1) (.b2 38 4 2)))))

/-- Balanced binary tree for row `11` of `eigenbasisInt`. -/
def eigenbasisIntRow11 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 1) (.b2 3 0 (-4))))
      (.node 7 (.b2 5 1 6) (.node 8 (.leaf 1) (.b2 8 (-4) 2))))
    (.node 15
      (.node 12 (.b2 10 2 2) (.node 13 (.leaf (-3)) (.b2 13 (-3) (-2))))
      (.node 17 (.b2 15 (-2) 3) (.node 18 (.leaf 3) (.b2 18 (-2) (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 (-1)) (.node 23 (.leaf 0) (.b2 23 0 (-3))))
      (.node 27 (.b2 25 (-1) 1) (.node 28 (.leaf (-2)) (.b2 28 (-1) (-2)))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 1) (.b2 33 2 3)))
      (.node 37 (.b2 35 4 (-2)) (.node 38 (.leaf 1) (.b2 38 (-1) 2)))))

/-- Balanced binary tree for row `12` of `eigenbasisInt`. -/
def eigenbasisIntRow12 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 1) (.b2 3 0 (-6))))
      (.node 7 (.b2 5 (-1) 4) (.node 8 (.leaf 4) (.b2 8 (-1) (-2)))))
    (.node 15
      (.node 12 (.b2 10 3 3) (.node 13 (.leaf (-2)) (.b2 13 (-2) (-3))))
      (.node 17 (.b2 15 (-3) 2) (.node 18 (.leaf 2) (.b2 18 2 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 1) (.node 23 (.leaf (-1)) (.b2 23 0 2)))
      (.node 27 (.b2 25 (-1) 1) (.node 28 (.leaf 3) (.b2 28 (-1) (-2)))))
    (.node 35
      (.node 32 (.b2 30 (-3) 1) (.node 33 (.leaf (-4)) (.b2 33 (-3) (-2))))
      (.node 37 (.b2 35 (-1) (-2)) (.node 38 (.leaf (-4)) (.b2 38 (-1) (-3))))))

/-- Balanced binary tree for row `13` of `eigenbasisInt`. -/
def eigenbasisIntRow13 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 1) (.b2 3 0 (-3))))
      (.node 7 (.b2 5 (-3) 2) (.node 8 (.leaf 2) (.b2 8 2 (-1)))))
    (.node 15
      (.node 12 (.b2 10 (-1) 4) (.node 13 (.leaf (-1)) (.b2 13 (-1) 1)))
      (.node 17 (.b2 15 (-4) 1) (.node 18 (.leaf 1) (.b2 18 1 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-1)) (.node 23 (.leaf 1) (.b2 23 (-1) (-3))))
      (.node 27 (.b2 25 (-1) (-4)) (.node 28 (.leaf (-2)) (.b2 28 (-1) (-2)))))
    (.node 35
      (.node 32 (.b2 30 (-3) (-4)) (.node 33 (.leaf 1) (.b2 33 (-3) (-2))))
      (.node 37 (.b2 35 (-1) 3) (.node 38 (.leaf 1) (.b2 38 (-1) 2)))))

/-- Balanced binary tree for row `14` of `eigenbasisInt`. -/
def eigenbasisIntRow14 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 1) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf (-1)) (.b2 23 1 2)))
      (.node 27 (.b2 25 (-1) 1) (.node 28 (.leaf (-2)) (.b2 28 4 3))))
    (.node 35
      (.node 32 (.b2 30 2 1) (.node 33 (.leaf 1) (.b2 33 2 (-2))))
      (.node 37 (.b2 35 (-1) (-2)) (.node 38 (.leaf 1) (.b2 38 (-1) (-3))))))

/-- Balanced binary tree for row `15` of `eigenbasisInt`. -/
def eigenbasisIntRow15 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 1 (-1))))
      (.node 7 (.b2 5 (-1) (-1)) (.node 8 (.leaf 4) (.b2 8 (-1) (-2)))))
    (.node 15
      (.node 12 (.b2 10 (-2) 3) (.node 13 (.leaf 3) (.b2 13 (-2) (-3))))
      (.node 17 (.b2 15 2 2) (.node 18 (.leaf 2) (.b2 18 (-3) 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 0) (.node 23 (.leaf 0) (.b2 23 (-1) 1)))
      (.node 27 (.b2 25 2 3) (.node 28 (.leaf (-1)) (.b2 28 2 4))))
    (.node 35
      (.node 32 (.b2 30 1 3) (.node 33 (.leaf 3) (.b2 33 1 4)))
      (.node 37 (.b2 35 2 (-1)) (.node 38 (.leaf 3) (.b2 38 2 1)))))

/-- Balanced binary tree for row `16` of `eigenbasisInt`. -/
def eigenbasisIntRow16 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 1 (-2))))
      (.node 7 (.b2 5 (-2) (-2)) (.node 8 (.leaf 3) (.b2 8 3 (-4)))))
    (.node 15
      (.node 12 (.b2 10 (-4) 1) (.node 13 (.leaf 6) (.b2 13 1 (-6))))
      (.node 17 (.b2 15 (-1) 4) (.node 18 (.leaf 4) (.b2 18 (-1) (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 (-1)) (.node 23 (.leaf 0) (.b2 23 0 1)))
      (.node 27 (.b2 25 2 3) (.node 28 (.leaf 4) (.b2 28 (-3) (-1)))))
    (.node 35
      (.node 32 (.b2 30 1 (-2)) (.node 33 (.leaf (-2)) (.b2 33 1 (-1))))
      (.node 37 (.b2 35 2 (-1)) (.node 38 (.leaf (-2)) (.b2 38 2 1)))))

/-- Balanced binary tree for row `17` of `eigenbasisInt`. -/
def eigenbasisIntRow17 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 1 2)))
      (.node 7 (.b2 5 (-3) (-3)) (.node 8 (.leaf 2) (.b2 8 2 (-1)))))
    (.node 15
      (.node 12 (.b2 10 (-6) (-1)) (.node 13 (.leaf 4) (.b2 13 4 (-4))))
      (.node 17 (.b2 15 (-4) 1) (.node 18 (.leaf 6) (.b2 18 1 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-1) 1) (.node 23 (.leaf (-1)) (.b2 23 0 (-4))))
      (.node 27 (.b2 25 (-3) (-2)) (.node 28 (.leaf (-1)) (.b2 28 2 (-1)))))
    (.node 35
      (.node 32 (.b2 30 1 3) (.node 33 (.leaf (-2)) (.b2 33 (-4) (-1))))
      (.node 37 (.b2 35 (-3) (-1)) (.node 38 (.leaf (-2)) (.b2 38 (-3) 1)))))

/-- Balanced binary tree for row `18` of `eigenbasisInt`. -/
def eigenbasisIntRow18 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 1 1)))
      (.node 7 (.b2 5 1 (-4)) (.node 8 (.leaf 1) (.b2 8 1 2))))
    (.node 15
      (.node 12 (.b2 10 (-3) (-3)) (.node 13 (.leaf 2) (.b2 13 2 (-2))))
      (.node 17 (.b2 15 (-2) (-2)) (.node 18 (.leaf 3) (.b2 18 3 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-1)) (.node 23 (.leaf 1) (.b2 23 (-1) 1)))
      (.node 27 (.b2 25 (-3) (-2)) (.node 28 (.leaf (-1)) (.b2 28 (-3) (-1)))))
    (.node 35
      (.node 32 (.b2 30 (-4) (-2)) (.node 33 (.leaf 3) (.b2 33 1 (-1))))
      (.node 37 (.b2 35 2 (-1)) (.node 38 (.leaf (-2)) (.b2 38 (-3) (-4))))))

/-- Balanced binary tree for row `19` of `eigenbasisInt`. -/
def eigenbasisIntRow19 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 1 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 (-1))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf (-1)) (.b2 23 1 1)))
      (.node 27 (.b2 25 2 (-2)) (.node 28 (.leaf (-1)) (.b2 28 2 (-1)))))
    (.node 35
      (.node 32 (.b2 30 1 (-2)) (.node 33 (.leaf (-2)) (.b2 33 1 (-1))))
      (.node 37 (.b2 35 (-3) 4) (.node 38 (.leaf 3) (.b2 38 2 1)))))

/-- Balanced binary tree for row `20` of `eigenbasisInt`. -/
def eigenbasisIntRow20 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 (-5))))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 (-5)))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 (-5))))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 0 (-5))))
      (.node 27 (.b2 25 (-5) (-5)) (.node 28 (.leaf (-5)) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `21` of `eigenbasisInt`. -/
def eigenbasisIntRow21 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 (-5) 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 (-5) 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 (-5) 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 0) (.node 23 (.leaf 0) (.b2 23 0 5)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `22` of `eigenbasisInt`. -/
def eigenbasisIntRow22 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 (-5)) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 (-5)) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 (-5)) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 1) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 5 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `23` of `eigenbasisInt`. -/
def eigenbasisIntRow23 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf (-5)) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf (-5)) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf (-5)) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 1) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 5) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `24` of `eigenbasisInt`. -/
def eigenbasisIntRow24 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 (-5) 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 (-5) 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 (-5) 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 1 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 5) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `25` of `eigenbasisInt`. -/
def eigenbasisIntRow25 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 5)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 (-5) (-5)))))
    (.node 35
      (.node 32 (.b2 30 (-5) (-5)) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `26` of `eigenbasisInt`. -/
def eigenbasisIntRow26 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 5 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 0) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 5 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `27` of `eigenbasisInt`. -/
def eigenbasisIntRow27 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 5) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 1) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 5))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `28` of `eigenbasisInt`. -/
def eigenbasisIntRow28 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 5) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 1) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 5 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `29` of `eigenbasisInt`. -/
def eigenbasisIntRow29 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 5 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 1 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 5) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `30` of `eigenbasisInt`. -/
def eigenbasisIntRow30 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 5))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf (-5)) (.b2 33 (-5) (-5))))
      (.node 37 (.b2 35 (-5) 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `31` of `eigenbasisInt`. -/
def eigenbasisIntRow31 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 5 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 0) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 5) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `32` of `eigenbasisInt`. -/
def eigenbasisIntRow32 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 5) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 1) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 5 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `33` of `eigenbasisInt`. -/
def eigenbasisIntRow33 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 5) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 1) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 5)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `34` of `eigenbasisInt`. -/
def eigenbasisIntRow34 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 5 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 1 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 5 0) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `35` of `eigenbasisInt`. -/
def eigenbasisIntRow35 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 5)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 0 1)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 (-5)) (.node 38 (.leaf (-5)) (.b2 38 (-5) (-5))))))

/-- Balanced binary tree for row `36` of `eigenbasisInt`. -/
def eigenbasisIntRow36 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 5 0) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 1 0) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 5) (.node 38 (.leaf 0) (.b2 38 0 0)))))

/-- Balanced binary tree for row `37` of `eigenbasisInt`. -/
def eigenbasisIntRow37 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 5) (.node 18 (.leaf 0) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 1) (.node 23 (.leaf 0) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 5) (.b2 38 0 0)))))

/-- Balanced binary tree for row `38` of `eigenbasisInt`. -/
def eigenbasisIntRow38 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 5) (.b2 18 0 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 1) (.b2 23 0 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 5 0)))))

/-- Balanced binary tree for row `39` of `eigenbasisInt`. -/
def eigenbasisIntRow39 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 1 0) (.node 3 (.leaf 0) (.b2 3 0 0)))
      (.node 7 (.b2 5 0 0) (.node 8 (.leaf 0) (.b2 8 0 0))))
    (.node 15
      (.node 12 (.b2 10 0 0) (.node 13 (.leaf 0) (.b2 13 0 0)))
      (.node 17 (.b2 15 0 0) (.node 18 (.leaf 0) (.b2 18 5 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 0) (.node 23 (.leaf 0) (.b2 23 1 0)))
      (.node 27 (.b2 25 0 0) (.node 28 (.leaf 0) (.b2 28 0 0))))
    (.node 35
      (.node 32 (.b2 30 0 0) (.node 33 (.leaf 0) (.b2 33 0 0)))
      (.node 37 (.b2 35 0 0) (.node 38 (.leaf 0) (.b2 38 0 5)))))

/-- Balanced binary tree backing `eigenbasisInt`. -/
def eigenbasisIntTree : BTree (BTree ℤ) :=
  .node 20
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 eigenbasisIntRow0 eigenbasisIntRow1)
        (.node 3 (.leaf eigenbasisIntRow2) (.b2 3 eigenbasisIntRow3 eigenbasisIntRow4)))
      (.node 7
        (.b2 5 eigenbasisIntRow5 eigenbasisIntRow6)
        (.node 8 (.leaf eigenbasisIntRow7) (.b2 8 eigenbasisIntRow8 eigenbasisIntRow9))))
    (.node 15
      (.node 12
        (.b2 10 eigenbasisIntRow10 eigenbasisIntRow11)
        (.node 13
          (.leaf eigenbasisIntRow12)
          (.b2 13 eigenbasisIntRow13 eigenbasisIntRow14)))
      (.node 17
        (.b2 15 eigenbasisIntRow15 eigenbasisIntRow16)
        (.node 18
          (.leaf eigenbasisIntRow17)
          (.b2 18 eigenbasisIntRow18 eigenbasisIntRow19)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 eigenbasisIntRow20 eigenbasisIntRow21)
        (.node 23
          (.leaf eigenbasisIntRow22)
          (.b2 23 eigenbasisIntRow23 eigenbasisIntRow24)))
      (.node 27
        (.b2 25 eigenbasisIntRow25 eigenbasisIntRow26)
        (.node 28
          (.leaf eigenbasisIntRow27)
          (.b2 28 eigenbasisIntRow28 eigenbasisIntRow29))))
    (.node 35
      (.node 32
        (.b2 30 eigenbasisIntRow30 eigenbasisIntRow31)
        (.node 33
          (.leaf eigenbasisIntRow32)
          (.b2 33 eigenbasisIntRow33 eigenbasisIntRow34)))
      (.node 37
        (.b2 35 eigenbasisIntRow35 eigenbasisIntRow36)
        (.node 38
          (.leaf eigenbasisIntRow37)
          (.b2 38 eigenbasisIntRow38 eigenbasisIntRow39)))))

end Wow284.Induced40

end

end Papers.wow284
