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
# Exact integer eigenbasis data for the 50-vertex Hoffman-Singleton graph
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `eigenbasisInt`. -/
def eigenbasisIntRow0 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 14 4)) (.node 4 (.leaf (-1)) (.b2 4 (-1) 4)))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 4) (.b2 26 4 4)) (.node 29 (.leaf 4) (.b2 29 21 (-9))))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 (-9))) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `1` of `eigenbasisInt`. -/
def eigenbasisIntRow1 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 4 14)) (.node 4 (.leaf 4) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 (-9) 21)))
      (.node 34 (.node 32 (.leaf (-9)) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `2` of `eigenbasisInt`. -/
def eigenbasisIntRow2 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) 4)) (.node 4 (.leaf 14) (.b2 4 4 (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 (-9))))
      (.node 34 (.node 32 (.leaf 21) (.b2 32 (-9) 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `3` of `eigenbasisInt`. -/
def eigenbasisIntRow3 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf 4) (.b2 4 14 4)))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf (-9)) (.b2 32 21 (-9))) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `4` of `eigenbasisInt`. -/
def eigenbasisIntRow4 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 4 (-1))) (.node 4 (.leaf (-1)) (.b2 4 4 14)))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 (-9) 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 (-9) 21)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `5` of `eigenbasisInt`. -/
def eigenbasisIntRow5 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf 14) (.b2 7 4 (-1))) (.node 10 (.leaf (-1)) (.b2 10 4 (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 4) (.b2 26 (-1) (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 21) (.b2 35 (-9) 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `6` of `eigenbasisInt`. -/
def eigenbasisIntRow6 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf 4) (.b2 7 14 4)) (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf (-9)) (.b2 35 21 (-9)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `7` of `eigenbasisInt`. -/
def eigenbasisIntRow7 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf (-1)) (.b2 7 4 14)) (.node 10 (.leaf 4) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1))) (.node 29 (.leaf 4) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 (-9) 21))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-9)) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `8` of `eigenbasisInt`. -/
def eigenbasisIntRow8 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf (-1)) (.b2 7 (-1) 4)) (.node 10 (.leaf 14) (.b2 10 4 (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) 4)) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 (-9)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 21) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `9` of `eigenbasisInt`. -/
def eigenbasisIntRow9 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf 4) (.b2 7 (-1) (-1))) (.node 10 (.leaf 4) (.b2 10 14 (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 4 (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf (-9)) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-9)) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `10` of `eigenbasisInt`. -/
def eigenbasisIntRow10 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) 14))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 4) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf 4) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 4) (.b2 26 (-1) (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 21 (-9))) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `11` of `eigenbasisInt`. -/
def eigenbasisIntRow11 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) 4))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 14) (.b2 13 4 (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) 4)) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 (-9) 21)) (.node 41 (.leaf (-9)) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `12` of `eigenbasisInt`. -/
def eigenbasisIntRow12 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15 (.node 13 (.leaf 4) (.b2 13 14 4)) (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 (-9))) (.node 41 (.leaf 21) (.b2 41 (-9) 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `13` of `eigenbasisInt`. -/
def eigenbasisIntRow13 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15 (.node 13 (.leaf (-1)) (.b2 13 4 14)) (.node 16 (.leaf 4) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 4 (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf (-9)) (.b2 41 21 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `14` of `eigenbasisInt`. -/
def eigenbasisIntRow14 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) 4))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) 4))
        (.node 16 (.leaf 14) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1))) (.node 29 (.leaf 4) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 (-9) 1)) (.node 41 (.leaf 1) (.b2 41 (-9) 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `15` of `eigenbasisInt`. -/
def eigenbasisIntRow15 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 14 4)))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) 4)) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 4) (.b2 26 (-1) (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 21)))
      (.node 46 (.node 44 (.leaf (-9)) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `16` of `eigenbasisInt`. -/
def eigenbasisIntRow16 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 4 14)))
      (.node 21 (.node 19 (.leaf 4) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1))) (.node 29 (.leaf 4) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 (-9))))
      (.node 46 (.node 44 (.leaf 21) (.b2 44 (-9) 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `17` of `eigenbasisInt`. -/
def eigenbasisIntRow17 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) 4)))
      (.node 21 (.node 19 (.leaf 14) (.b2 19 4 (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 4 (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf (-9)) (.b2 44 21 (-9))) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `18` of `eigenbasisInt`. -/
def eigenbasisIntRow18 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf 4) (.b2 19 14 4)) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 (-9) 21)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `19` of `eigenbasisInt`. -/
def eigenbasisIntRow19 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 4 (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 4 14)) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) 4)) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 (-9))))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 (-9))) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `20` of `eigenbasisInt`. -/
def eigenbasisIntRow20 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 14 4 (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 4) (.b2 26 (-1) (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 21 (-9) 1 1))))

/-- Balanced binary tree for row `21` of `eigenbasisInt`. -/
def eigenbasisIntRow21 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 4 14 4 (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 4 (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 (-9) 21 (-9) 1))))

/-- Balanced binary tree for row `22` of `eigenbasisInt`. -/
def eigenbasisIntRow22 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) 4 14 4))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) 4)) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 (-9) 21 (-9)))))

/-- Balanced binary tree for row `23` of `eigenbasisInt`. -/
def eigenbasisIntRow23 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) 4 14))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1))) (.node 29 (.leaf 4) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 (-9) 21))))

/-- Balanced binary tree for row `24` of `eigenbasisInt`. -/
def eigenbasisIntRow24 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 4 (-1) (-1) 4))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 (-9) 1 1 (-9)))))

/-- Balanced binary tree for row `25` of `eigenbasisInt`. -/
def eigenbasisIntRow25 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 4 (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf 4) (.b2 7 (-1) (-1))) (.node 10 (.leaf (-1)) (.b2 10 (-1) 4))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 4 (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 4 (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf 14) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 (-9) 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf (-9)) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 (-9) 1)) (.node 41 (.leaf 1) (.b2 41 1 (-9))))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 (-9) 1 1 1))))

/-- Balanced binary tree for row `26` of `eigenbasisInt`. -/
def eigenbasisIntRow26 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) 4)) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 4 (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 4) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) 4)))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) 4 (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 (-9))))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 (-9) 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 (-9))) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf (-9)) (.b2 44 1 1)) (.b4 46 1 (-9) 1 1))))

/-- Balanced binary tree for row `27` of `eigenbasisInt`. -/
def eigenbasisIntRow27 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf 4) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) 4))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 4 (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf 4) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) 4 (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 4) (.b2 26 (-1) (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf (-9)) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 (-9)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf (-9)) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 (-9) 1)) (.b4 46 1 1 (-9) 1))))

/-- Balanced binary tree for row `28` of `eigenbasisInt`. -/
def eigenbasisIntRow28 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 4 (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf 4) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) 4))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 4 (-1))) (.b4 21 (-1) (-1) (-1) 4))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 4) (.b2 26 (-1) (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 (-9) 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-9)) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 (-9) 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 (-9))) (.b4 46 1 1 1 (-9)))))

/-- Balanced binary tree for row `29` of `eigenbasisInt`. -/
def eigenbasisIntRow29 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) 4)))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 4 (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf 4) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) 4)) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 (-9))) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `30` of `eigenbasisInt`. -/
def eigenbasisIntRow30 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 4 (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 4 (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) 4))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf 4) (.b2 19 (-1) (-1))) (.b4 21 (-1) 4 (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 14 (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 (-9) 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 (-9) 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 (-9) 1)) (.b4 46 1 (-9) 1 1))))

/-- Balanced binary tree for row `31` of `eigenbasisInt`. -/
def eigenbasisIntRow31 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) 4)) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf 4) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf 4) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 4 (-1))) (.b4 21 (-1) (-1) 4 (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 (-9))))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf (-9)) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 (-9))) (.b4 46 1 1 (-9) 1))))

/-- Balanced binary tree for row `32` of `eigenbasisInt`. -/
def eigenbasisIntRow32 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf 4) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf (-1)) (.b2 7 4 (-1))) (.node 10 (.leaf (-1)) (.b2 10 (-1) 4))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) 4)) (.b4 21 (-1) (-1) (-1) 4))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 4 (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf (-9)) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 (-9) 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 (-9) 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 (-9)))))

/-- Balanced binary tree for row `33` of `eigenbasisInt`. -/
def eigenbasisIntRow33 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 4 (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) 4))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 4) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 4 (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 4 (-1))) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 (-9) 1)) (.node 35 (.leaf 1) (.b2 35 1 (-9)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 (-9))) (.node 41 (.leaf 1) (.b2 41 1 (-9))))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `34` of `eigenbasisInt`. -/
def eigenbasisIntRow34 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) 4)))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf 4) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 4 (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) 4)))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 4 (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 (-9))) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-9)) (.b2 38 1 1)) (.node 41 (.leaf (-9)) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf (-9)) (.b2 44 1 1)) (.b4 46 (-9) 1 1 1))))

/-- Balanced binary tree for row `35` of `eigenbasisInt`. -/
def eigenbasisIntRow35 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 4 (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf 4) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 4) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) 4)) (.b4 21 (-1) (-1) 4 (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) 14))
        (.node 29 (.leaf (-1)) (.b2 29 (-9) 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-9)) (.b2 38 1 (-9))) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 (-9) 1))))

/-- Balanced binary tree for row `36` of `eigenbasisInt`. -/
def eigenbasisIntRow36 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) 4)) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 4 (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 4 (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 4 (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) 4))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 (-9))))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf (-9)) (.b2 41 1 (-9))))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 1 (-9)))))

/-- Balanced binary tree for row `37` of `eigenbasisInt`. -/
def eigenbasisIntRow37 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf 4) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf 4) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) 4))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) 4)))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) 4)) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf (-9)) (.b2 32 1 1)) (.node 35 (.leaf (-9)) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 (-9) 1)))
      (.node 46 (.node 44 (.leaf (-9)) (.b2 44 1 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `38` of `eigenbasisInt`. -/
def eigenbasisIntRow38 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 4 (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 4 (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf 4) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf 4) (.b2 19 (-1) (-1))) (.b4 21 4 (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) 4)) (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 (-9) 1)) (.node 35 (.leaf 1) (.b2 35 (-9) 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 (-9) 1)) (.b4 46 (-9) 1 1 1))))

/-- Balanced binary tree for row `39` of `eigenbasisInt`. -/
def eigenbasisIntRow39 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) 4)))
      (.node 9 (.node 7 (.leaf (-1)) (.b2 7 (-1) 4)) (.node 10 (.leaf (-1)) (.b2 10 (-1) 4))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 4 (-1))) (.b4 21 (-1) 4 (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 (-9))) (.node 35 (.leaf 1) (.b2 35 1 (-9)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 (-9) 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 (-9))) (.b4 46 1 (-9) 1 1))))

/-- Balanced binary tree for row `40` of `eigenbasisInt`. -/
def eigenbasisIntRow40 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 4 (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) 4))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf 4) (.b2 16 (-1) 4)))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) 4))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf 14) (.b2 29 (-9) 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 (-9)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf (-9)) (.b2 44 1 1)) (.b4 46 1 1 1 (-9)))))

/-- Balanced binary tree for row `41` of `eigenbasisInt`. -/
def eigenbasisIntRow41 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) 4)) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9 (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1))) (.node 10 (.leaf 4) (.b2 10 (-1) 4))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf 4) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 (-9))))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-9)) (.b2 38 (-9) 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 (-9) 1)) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `42` of `eigenbasisInt`. -/
def eigenbasisIntRow42 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf 4) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 4 (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 4) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 4 (-1))) (.b4 21 4 (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1))) (.node 29 (.leaf 4) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf (-9)) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 (-9))) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 (-9))) (.b4 46 (-9) 1 1 1))))

/-- Balanced binary tree for row `43` of `eigenbasisInt`. -/
def eigenbasisIntRow43 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 4 (-1))))
      (.node 9
        (.node 7 (.leaf 4) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 4 (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) 4)) (.b4 21 (-1) 4 (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1))) (.node 29 (.leaf 4) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 (-9) 1)) (.node 35 (.leaf (-9)) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf (-9)) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 (-9) 1 1))))

/-- Balanced binary tree for row `44` of `eigenbasisInt`. -/
def eigenbasisIntRow44 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) 4)))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 4 (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) 4))
        (.node 16 (.leaf (-1)) (.b2 16 4 (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) 4 (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 (-9))) (.node 35 (.leaf 1) (.b2 35 (-9) 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 (-9) (-9))))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 1 (-9) 1))))

/-- Balanced binary tree for row `45` of `eigenbasisInt`. -/
def eigenbasisIntRow45 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 4 (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 4 (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 4 (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 4 (-1))) (.b4 21 (-1) (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 (-9) 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 (-9) 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf (-9)) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 (-9))) (.b4 46 1 1 1 1))))

/-- Balanced binary tree for row `46` of `eigenbasisInt`. -/
def eigenbasisIntRow46 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) 4)) (.node 4 (.leaf (-1)) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) 4))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) 4))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) 4)) (.b4 21 4 (-1) (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 (-9))))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 (-9)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 (-9) 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 (-9) 1 1 1))))

/-- Balanced binary tree for row `47` of `eigenbasisInt`. -/
def eigenbasisIntRow47 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf 4) (.b2 4 (-1) (-1))))
      (.node 9
        (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf 4) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf 4) (.b2 16 4 (-1))))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) 4 (-1) (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf (-9)) (.b2 32 1 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-9)) (.b2 38 1 1)) (.node 41 (.leaf 1) (.b2 41 1 (-9))))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 1 1)) (.b4 46 1 (-9) 1 1))))

/-- Balanced binary tree for row `48` of `eigenbasisInt`. -/
def eigenbasisIntRow48 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 4 (-1))))
      (.node 9 (.node 7 (.leaf (-1)) (.b2 7 (-1) (-1))) (.node 10 (.leaf (-1)) (.b2 10 4 4))))
    (.node 18
      (.node 15
        (.node 13 (.leaf (-1)) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) 4)))
      (.node 21 (.node 19 (.leaf (-1)) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) 4 (-1)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 (-9) 1)) (.node 35 (.leaf 1) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 (-9) 1)) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf (-9)) (.b2 44 1 1)) (.b4 46 1 1 (-9) 1))))

/-- Balanced binary tree for row `49` of `eigenbasisInt`. -/
def eigenbasisIntRow49 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 1) (.b2 1 (-1) (-1))) (.node 4 (.leaf (-1)) (.b2 4 (-1) 4)))
      (.node 9
        (.node 7 (.leaf 4) (.b2 7 (-1) (-1)))
        (.node 10 (.leaf (-1)) (.b2 10 (-1) (-1)))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 4) (.b2 13 (-1) (-1)))
        (.node 16 (.leaf (-1)) (.b2 16 (-1) (-1))))
      (.node 21 (.node 19 (.leaf 4) (.b2 19 (-1) (-1))) (.b4 21 (-1) (-1) (-1) 4))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 (-1) (-1)))
        (.node 29 (.leaf (-1)) (.b2 29 1 1)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 1 (-9))) (.node 35 (.leaf (-9)) (.b2 35 1 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 1 (-9))) (.node 41 (.leaf 1) (.b2 41 1 1)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 (-9) 1)) (.b4 46 1 1 1 (-9)))))

/-- Balanced binary tree backing `eigenbasisInt`. -/
def eigenbasisIntTree : BTree (BTree ℤ) :=
  .node 25
  (.node 12
    (.node 6
      (.node 3
        (.node 1 (.leaf eigenbasisIntRow0) (.b2 1 eigenbasisIntRow1 eigenbasisIntRow2))
        (.node 4 (.leaf eigenbasisIntRow3) (.b2 4 eigenbasisIntRow4 eigenbasisIntRow5)))
      (.node 9
        (.node 7 (.leaf eigenbasisIntRow6) (.b2 7 eigenbasisIntRow7 eigenbasisIntRow8))
        (.node 10
          (.leaf eigenbasisIntRow9)
          (.b2 10 eigenbasisIntRow10 eigenbasisIntRow11))))
    (.node 18
      (.node 15
        (.node 13
          (.leaf eigenbasisIntRow12)
          (.b2 13 eigenbasisIntRow13 eigenbasisIntRow14))
        (.node 16
          (.leaf eigenbasisIntRow15)
          (.b2 16 eigenbasisIntRow16 eigenbasisIntRow17)))
      (.node 21
        (.node 19
          (.leaf eigenbasisIntRow18)
          (.b2 19 eigenbasisIntRow19 eigenbasisIntRow20))
        (.node 23
          (.b2 21 eigenbasisIntRow21 eigenbasisIntRow22)
          (.b2 23 eigenbasisIntRow23 eigenbasisIntRow24)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26
          (.leaf eigenbasisIntRow25)
          (.b2 26 eigenbasisIntRow26 eigenbasisIntRow27))
        (.node 29
          (.leaf eigenbasisIntRow28)
          (.b2 29 eigenbasisIntRow29 eigenbasisIntRow30)))
      (.node 34
        (.node 32
          (.leaf eigenbasisIntRow31)
          (.b2 32 eigenbasisIntRow32 eigenbasisIntRow33))
        (.node 35
          (.leaf eigenbasisIntRow34)
          (.b2 35 eigenbasisIntRow35 eigenbasisIntRow36))))
    (.node 43
      (.node 40
        (.node 38
          (.leaf eigenbasisIntRow37)
          (.b2 38 eigenbasisIntRow38 eigenbasisIntRow39))
        (.node 41
          (.leaf eigenbasisIntRow40)
          (.b2 41 eigenbasisIntRow41 eigenbasisIntRow42)))
      (.node 46
        (.node 44
          (.leaf eigenbasisIntRow43)
          (.b2 44 eigenbasisIntRow44 eigenbasisIntRow45))
        (.node 48
          (.b2 46 eigenbasisIntRow46 eigenbasisIntRow47)
          (.b2 48 eigenbasisIntRow48 eigenbasisIntRow49)))))

end Wow284

end

end Papers.wow284
