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
# Exact integer inverse eigenbasis numerator for the 50-vertex Hoffman-Singleton graph
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow0 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 5) (.b2 1 5 5)) (.node 4 (.leaf 5) (.b2 4 5 5)))
      (.node 9 (.node 7 (.leaf 5) (.b2 7 5 5)) (.node 10 (.leaf 5) (.b2 10 5 5))))
    (.node 18
      (.node 15 (.node 13 (.leaf 5) (.b2 13 5 5)) (.node 16 (.leaf 5) (.b2 16 5 5)))
      (.node 21 (.node 19 (.leaf 5) (.b2 19 5 5)) (.b4 21 5 5 5 5))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 5) (.b2 26 5 5)) (.node 29 (.leaf 5) (.b2 29 5 5)))
      (.node 34 (.node 32 (.leaf 5) (.b2 32 5 5)) (.node 35 (.leaf 5) (.b2 35 5 5))))
    (.node 43
      (.node 40 (.node 38 (.leaf 5) (.b2 38 5 5)) (.node 41 (.leaf 5) (.b2 41 5 5)))
      (.node 46 (.node 44 (.leaf 5) (.b2 44 5 5)) (.b4 46 5 5 5 5))))

/-- Balanced binary tree for row `1` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow1 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 10) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf 0) (.b2 26 (-8) (-6)))
        (.node 29 (.leaf (-4)) (.b2 29 (-12) 0)))
      (.node 34
        (.node 32 (.leaf (-6)) (.b2 32 (-2) (-8)))
        (.node 35 (.leaf (-4)) (.b2 35 0 (-4)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-8)) (.b2 38 (-2) (-6)))
        (.node 41 (.leaf 0) (.b2 41 (-12) (-4))))
      (.node 46 (.node 44 (.leaf (-6)) (.b2 44 (-8) 20)) (.b4 46 20 20 20 20))))

/-- Balanced binary tree for row `2` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow2 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 10 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 4 (-2))) (.node 29 (.leaf 2) (.b2 29 (-4) 0)))
      (.node 34 (.node 32 (.leaf 6) (.b2 32 2 (-2))) (.node 35 (.leaf 4) (.b2 35 0 8))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-4)) (.b2 38 4 2)) (.node 41 (.leaf 0) (.b2 41 0 0)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 0 (-10))) (.b4 46 2 (-6) (-4) (-2)))))

/-- Balanced binary tree for row `3` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow3 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 10)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-4) 2)) (.node 29 (.leaf (-2)) (.b2 29 (-6) 0)))
      (.node 34 (.node 32 (.leaf (-2)) (.b2 32 6 (-6))) (.node 35 (.leaf 2) (.b2 35 0 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 0 0)) (.node 41 (.leaf 0) (.b2 41 (-8) 4)))
      (.node 46 (.node 44 (.leaf (-4)) (.b2 44 (-2) 0)) (.b4 46 4 8 2 6))))

/-- Balanced binary tree for row `4` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow4 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 10) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-2) (-4))) (.node 29 (.leaf 4) (.b2 29 (-8) 0)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 0 0)) (.node 35 (.leaf 0) (.b2 35 0 2))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-6)) (.b2 38 6 (-2)))
        (.node 41 (.leaf 0) (.b2 41 (-6) (-2))))
      (.node 46 (.node 44 (.leaf 2) (.b2 44 (-4) 0)) (.b4 46 6 2 8 4))))

/-- Balanced binary tree for row `5` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow5 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 10 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 0 0)) (.node 29 (.leaf 0) (.b2 29 0 0)))
      (.node 34 (.node 32 (.leaf 2) (.b2 32 4 (-4))) (.node 35 (.leaf 8) (.b2 35 0 4))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-2)) (.b2 38 2 6)) (.node 41 (.leaf 0) (.b2 41 (-4) 2)))
      (.node 46 (.node 44 (.leaf (-2)) (.b2 44 4 (-10))) (.b4 46 (-2) (-4) (-6) 2))))

/-- Balanced binary tree for row `6` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow6 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 10)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf 0) (.b2 26 (-8) (-6)))
        (.node 29 (.leaf (-4)) (.b2 29 (-12) 0)))
      (.node 34 (.node 32 (.leaf 6) (.b2 32 2 (-2))) (.node 35 (.leaf 4) (.b2 35 0 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 0 0)) (.node 41 (.leaf 0) (.b2 41 (-6) (-2))))
      (.node 46 (.node 44 (.leaf 2) (.b2 44 (-4) 0)) (.b4 46 8 6 4 12))))

/-- Balanced binary tree for row `7` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow7 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 10) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 4 (-2))) (.node 29 (.leaf 2) (.b2 29 (-4) 0)))
      (.node 34 (.node 32 (.leaf (-2)) (.b2 32 6 (-6))) (.node 35 (.leaf 2) (.b2 35 0 2))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-6)) (.b2 38 6 (-2))) (.node 41 (.leaf 0) (.b2 41 (-4) 2)))
      (.node 46 (.node 44 (.leaf (-2)) (.b2 44 4 0)) (.b4 46 0 0 0 0))))

/-- Balanced binary tree for row `8` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow8 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 10 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-4) 2)) (.node 29 (.leaf (-2)) (.b2 29 (-6) 0)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 0 0)) (.node 35 (.leaf 0) (.b2 35 0 4))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-2)) (.b2 38 2 6)) (.node 41 (.leaf 0) (.b2 41 (-12) (-4))))
      (.node 46 (.node 44 (.leaf (-6)) (.b2 44 (-8) 0)) (.b4 46 12 4 6 8))))

/-- Balanced binary tree for row `9` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow9 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 10)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-2) (-4))) (.node 29 (.leaf 4) (.b2 29 (-8) 0)))
      (.node 34 (.node 32 (.leaf 2) (.b2 32 4 (-4))) (.node 35 (.leaf 8) (.b2 35 0 (-4)))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-8)) (.b2 38 (-2) (-6))) (.node 41 (.leaf 0) (.b2 41 0 0)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 0 0)) (.b4 46 4 8 2 6))))

/-- Balanced binary tree for row `10` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow10 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 10) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 0 0)) (.node 29 (.leaf 0) (.b2 29 0 0)))
      (.node 34
        (.node 32 (.leaf (-6)) (.b2 32 (-2) (-8)))
        (.node 35 (.leaf (-4)) (.b2 35 0 8))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-4)) (.b2 38 4 2)) (.node 41 (.leaf 0) (.b2 41 (-8) 4)))
      (.node 46 (.node 44 (.leaf (-4)) (.b2 44 (-2) 0)) (.b4 46 6 2 8 4))))

/-- Balanced binary tree for row `11` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow11 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 10 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf 0) (.b2 26 (-8) (-6)))
        (.node 29 (.leaf (-4)) (.b2 29 (-12) 0)))
      (.node 34 (.node 32 (.leaf (-2)) (.b2 32 6 (-6))) (.node 35 (.leaf 2) (.b2 35 0 4))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-2)) (.b2 38 2 6)) (.node 41 (.leaf 0) (.b2 41 0 0)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 0 0)) (.b4 46 6 2 8 4))))

/-- Balanced binary tree for row `12` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow12 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 10))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 4 (-2))) (.node 29 (.leaf 2) (.b2 29 (-4) 0)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 0 0)) (.node 35 (.leaf 0) (.b2 35 0 (-4)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-8)) (.b2 38 (-2) (-6)))
        (.node 41 (.leaf 0) (.b2 41 (-8) 4)))
      (.node 46 (.node 44 (.leaf (-4)) (.b2 44 (-2) 0)) (.b4 46 8 6 4 12))))

/-- Balanced binary tree for row `13` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow13 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 10) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-4) 2)) (.node 29 (.leaf (-2)) (.b2 29 (-6) 0)))
      (.node 34 (.node 32 (.leaf 2) (.b2 32 4 (-4))) (.node 35 (.leaf 8) (.b2 35 0 8))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-4)) (.b2 38 4 2)) (.node 41 (.leaf 0) (.b2 41 (-6) (-2))))
      (.node 46 (.node 44 (.leaf 2) (.b2 44 (-4) 0)) (.b4 46 0 0 0 0))))

/-- Balanced binary tree for row `14` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow14 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 10 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-2) (-4))) (.node 29 (.leaf 4) (.b2 29 (-8) 0)))
      (.node 34
        (.node 32 (.leaf (-6)) (.b2 32 (-2) (-8)))
        (.node 35 (.leaf (-4)) (.b2 35 0 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 0 0)) (.node 41 (.leaf 0) (.b2 41 (-4) 2)))
      (.node 46 (.node 44 (.leaf (-2)) (.b2 44 4 0)) (.b4 46 12 4 6 8))))

/-- Balanced binary tree for row `15` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow15 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 10)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 0 0)) (.node 29 (.leaf 0) (.b2 29 0 0)))
      (.node 34 (.node 32 (.leaf 6) (.b2 32 2 (-2))) (.node 35 (.leaf 4) (.b2 35 0 2))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-6)) (.b2 38 6 (-2)))
        (.node 41 (.leaf 0) (.b2 41 (-12) (-4))))
      (.node 46 (.node 44 (.leaf (-6)) (.b2 44 (-8) 0)) (.b4 46 4 8 2 6))))

/-- Balanced binary tree for row `16` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow16 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 10) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf 0) (.b2 26 (-8) (-6)))
        (.node 29 (.leaf (-4)) (.b2 29 (-12) 0)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 0 0)) (.node 35 (.leaf 0) (.b2 35 0 8))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-4)) (.b2 38 4 2)) (.node 41 (.leaf 0) (.b2 41 (-4) 2)))
      (.node 46 (.node 44 (.leaf (-2)) (.b2 44 4 0)) (.b4 46 4 8 2 6))))

/-- Balanced binary tree for row `17` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow17 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 10 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 4 (-2))) (.node 29 (.leaf 2) (.b2 29 (-4) 0)))
      (.node 34 (.node 32 (.leaf 2) (.b2 32 4 (-4))) (.node 35 (.leaf 8) (.b2 35 0 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 0 0)) (.node 41 (.leaf 0) (.b2 41 (-12) (-4))))
      (.node 46 (.node 44 (.leaf (-6)) (.b2 44 (-8) 0)) (.b4 46 6 2 8 4))))

/-- Balanced binary tree for row `18` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow18 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 10)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-4) 2)) (.node 29 (.leaf (-2)) (.b2 29 (-6) 0)))
      (.node 34
        (.node 32 (.leaf (-6)) (.b2 32 (-2) (-8)))
        (.node 35 (.leaf (-4)) (.b2 35 0 2))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-6)) (.b2 38 6 (-2))) (.node 41 (.leaf 0) (.b2 41 0 0)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 0 0)) (.b4 46 8 6 4 12))))

/-- Balanced binary tree for row `19` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow19 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 10) (.b2 19 0 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-2) (-4))) (.node 29 (.leaf 4) (.b2 29 (-8) 0)))
      (.node 34 (.node 32 (.leaf 6) (.b2 32 2 (-2))) (.node 35 (.leaf 4) (.b2 35 0 4))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-2)) (.b2 38 2 6)) (.node 41 (.leaf 0) (.b2 41 (-8) 4)))
      (.node 46 (.node 44 (.leaf (-4)) (.b2 44 (-2) 0)) (.b4 46 0 0 0 0))))

/-- Balanced binary tree for row `20` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow20 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 10 0)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 0 0)) (.node 29 (.leaf 0) (.b2 29 0 0)))
      (.node 34 (.node 32 (.leaf (-2)) (.b2 32 6 (-6))) (.node 35 (.leaf 2) (.b2 35 0 (-4)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-8)) (.b2 38 (-2) (-6)))
        (.node 41 (.leaf 0) (.b2 41 (-6) (-2))))
      (.node 46 (.node 44 (.leaf 2) (.b2 44 (-4) 0)) (.b4 46 12 4 6 8))))

/-- Balanced binary tree for row `21` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow21 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 10)) (.b4 21 0 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf 0) (.b2 26 (-8) (-6)))
        (.node 29 (.leaf (-4)) (.b2 29 (-12) 0)))
      (.node 34 (.node 32 (.leaf 2) (.b2 32 4 (-4))) (.node 35 (.leaf 8) (.b2 35 0 2))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-6)) (.b2 38 6 (-2))) (.node 41 (.leaf 0) (.b2 41 (-8) 4)))
      (.node 46 (.node 44 (.leaf (-4)) (.b2 44 (-2) 0)) (.b4 46 12 4 6 8))))

/-- Balanced binary tree for row `22` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow22 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 10 0 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 4 (-2))) (.node 29 (.leaf 2) (.b2 29 (-4) 0)))
      (.node 34
        (.node 32 (.leaf (-6)) (.b2 32 (-2) (-8)))
        (.node 35 (.leaf (-4)) (.b2 35 0 4))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-2)) (.b2 38 2 6)) (.node 41 (.leaf 0) (.b2 41 (-6) (-2))))
      (.node 46 (.node 44 (.leaf 2) (.b2 44 (-4) 0)) (.b4 46 4 8 2 6))))

/-- Balanced binary tree for row `23` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow23 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 10 0 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-4) 2)) (.node 29 (.leaf (-2)) (.b2 29 (-6) 0)))
      (.node 34 (.node 32 (.leaf 6) (.b2 32 2 (-2))) (.node 35 (.leaf 4) (.b2 35 0 (-4)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-8)) (.b2 38 (-2) (-6)))
        (.node 41 (.leaf 0) (.b2 41 (-4) 2)))
      (.node 46 (.node 44 (.leaf (-2)) (.b2 44 4 0)) (.b4 46 6 2 8 4))))

/-- Balanced binary tree for row `24` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow24 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 10 (-10)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-2) (-4))) (.node 29 (.leaf 4) (.b2 29 (-8) 0)))
      (.node 34 (.node 32 (.leaf (-2)) (.b2 32 6 (-6))) (.node 35 (.leaf 2) (.b2 35 0 8))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-4)) (.b2 38 4 2)) (.node 41 (.leaf 0) (.b2 41 (-12) (-4))))
      (.node 46 (.node 44 (.leaf (-6)) (.b2 44 (-8) 0)) (.b4 46 8 6 4 12))))

/-- Balanced binary tree for row `25` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow25 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 10) (.b2 26 10 10)) (.node 29 (.leaf 10) (.b2 29 10 0)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 0 0)) (.node 35 (.leaf 0) (.b2 35 0 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 0 0)) (.node 41 (.leaf 0) (.b2 41 0 0)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 0 (-10))) (.b4 46 (-10) (-10) (-10) (-10)))))

/-- Balanced binary tree for row `26` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow26 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 0 0)) (.node 29 (.leaf 0) (.b2 29 0 10)))
      (.node 34 (.node 32 (.leaf 10) (.b2 32 10 10)) (.node 35 (.leaf 10) (.b2 35 0 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 0 0)) (.node 41 (.leaf 0) (.b2 41 0 0)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 0 (-10))) (.b4 46 (-10) (-10) (-10) (-10)))))

/-- Balanced binary tree for row `27` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow27 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 0 0)) (.node 29 (.leaf 0) (.b2 29 0 0)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 0 0)) (.node 35 (.leaf 0) (.b2 35 10 10))))
    (.node 43
      (.node 40 (.node 38 (.leaf 10) (.b2 38 10 10)) (.node 41 (.leaf 0) (.b2 41 0 0)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 0 (-10))) (.b4 46 (-10) (-10) (-10) (-10)))))

/-- Balanced binary tree for row `28` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow28 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 0 0)) (.node 29 (.leaf 0) (.b2 29 0 0)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 0 0)) (.node 35 (.leaf 0) (.b2 35 0 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 0 0)) (.node 41 (.leaf 10) (.b2 41 10 10)))
      (.node 46 (.node 44 (.leaf 10) (.b2 44 10 (-10))) (.b4 46 (-10) (-10) (-10) (-10)))))

/-- Balanced binary tree for row `29` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow29 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 5) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 5) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 5)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 5 0)) (.b4 21 0 0 0 5))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-3)) (.b2 26 3 4)) (.node 29 (.leaf 0) (.b2 29 (-9) (-3))))
      (.node 34
        (.node 32 (.leaf (-2)) (.b2 32 (-1) 0))
        (.node 35 (.leaf 1) (.b2 35 (-3) (-2)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-1)) (.b2 38 0 1))
        (.node 41 (.leaf (-3)) (.b2 41 (-2) (-1))))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 1 (-3))) (.b4 46 (-2) (-1) 0 1))))

/-- Balanced binary tree for row `30` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow30 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 5 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 5) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 5)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 5 0)) (.b4 21 0 0 0 5))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-1)) (.b2 26 1 3)) (.node 29 (.leaf 0) (.b2 29 (-8) (-1))))
      (.node 34
        (.node 32 (.leaf (-4)) (.b2 32 (-2) 0))
        (.node 35 (.leaf 2) (.b2 35 (-1) (-4)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-2)) (.b2 38 0 2))
        (.node 41 (.leaf (-1)) (.b2 41 (-4) (-2))))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 2 (-1))) (.b4 46 (-4) (-2) 0 2))))

/-- Balanced binary tree for row `31` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow31 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 5)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 5) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 5)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 5 0)) (.b4 21 0 0 0 5))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 3 1)) (.node 29 (.leaf (-1)) (.b2 29 (-8) 0)))
      (.node 34
        (.node 32 (.leaf (-2)) (.b2 32 (-4) (-1)))
        (.node 35 (.leaf 2) (.b2 35 0 (-2)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-4)) (.b2 38 (-1) 2))
        (.node 41 (.leaf 0) (.b2 41 (-2) (-4))))
      (.node 46 (.node 44 (.leaf (-1)) (.b2 44 2 0)) (.b4 46 (-2) (-4) (-1) 2))))

/-- Balanced binary tree for row `32` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow32 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 5) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 5) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 5)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 5 0)) (.b4 21 0 0 0 5))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 4 3)) (.node 29 (.leaf (-3)) (.b2 29 (-9) 0)))
      (.node 34
        (.node 32 (.leaf (-1)) (.b2 32 (-2) (-3)))
        (.node 35 (.leaf 1) (.b2 35 0 (-1)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-2)) (.b2 38 (-3) 1))
        (.node 41 (.leaf 0) (.b2 41 (-1) (-2))))
      (.node 46 (.node 44 (.leaf (-3)) (.b2 44 1 0)) (.b4 46 (-1) (-2) (-3) 1))))

/-- Balanced binary tree for row `33` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow33 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 5 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 5) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 5)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 5 0)) (.b4 21 0 0 0 5))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf (-1)) (.b2 26 4 4))
        (.node 29 (.leaf (-1)) (.b2 29 (-11) (-1))))
      (.node 34
        (.node 32 (.leaf (-1)) (.b2 32 (-1) (-1)))
        (.node 35 (.leaf (-1)) (.b2 35 (-1) (-1)))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-1)) (.b2 38 (-1) (-1)))
        (.node 41 (.leaf (-1)) (.b2 41 (-1) (-1))))
      (.node 46 (.node 44 (.leaf (-1)) (.b2 44 (-1) (-1))) (.b4 46 (-1) (-1) (-1) (-1)))))

/-- Balanced binary tree for row `34` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow34 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 5)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf (-5)) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-2)) (.b2 26 (-1) 0)) (.node 29 (.leaf 1) (.b2 29 2 2)))
      (.node 34 (.node 32 (.leaf (-2)) (.b2 32 (-1) 0)) (.node 35 (.leaf 1) (.b2 35 1 2))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-2)) (.b2 38 (-1) 0)) (.node 41 (.leaf 0) (.b2 41 1 2)))
      (.node 46 (.node 44 (.leaf (-2)) (.b2 44 (-1) (-1))) (.b4 46 0 1 2 (-2)))))

/-- Balanced binary tree for row `35` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow35 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 5) (.b2 7 0 0)) (.node 10 (.leaf (-5)) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-3) (-1))) (.node 29 (.leaf 1) (.b2 29 3 3)))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 (-3) (-1))) (.node 35 (.leaf 1) (.b2 35 1 3))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 (-3) (-1))) (.node 41 (.leaf (-1)) (.b2 41 1 3)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 (-3) (-3))) (.b4 46 (-1) 1 3 0))))

/-- Balanced binary tree for row `36` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow36 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 5 0)) (.node 10 (.leaf (-5)) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 (-1) (-3))) (.node 29 (.leaf 0) (.b2 29 3 3)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 (-1) (-3))) (.node 35 (.leaf 0) (.b2 35 0 3))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 (-1) (-3))) (.node 41 (.leaf (-3)) (.b2 41 0 3)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 (-1) (-1))) (.b4 46 (-3) 0 3 1))))

/-- Balanced binary tree for row `37` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow37 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 5)) (.node 10 (.leaf (-5)) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 0 (-1))) (.node 29 (.leaf (-2)) (.b2 29 2 2)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 0 (-1))) (.node 35 (.leaf (-2)) (.b2 35 (-2) 2))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 0 (-1))) (.node 41 (.leaf (-1)) (.b2 41 (-2) 2)))
      (.node 46 (.node 44 (.leaf 1) (.b2 44 0 0)) (.b4 46 (-1) (-2) 2 1))))

/-- Balanced binary tree for row `38` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow38 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 5 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 (-5))) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-2)) (.b2 26 (-1) 0)) (.node 29 (.leaf 1) (.b2 29 2 1)))
      (.node 34 (.node 32 (.leaf 2) (.b2 32 (-2) (-1))) (.node 35 (.leaf 0) (.b2 35 (-1) 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 2 (-2))) (.node 41 (.leaf 2) (.b2 41 (-2) (-1))))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 1 0)) (.b4 46 1 2 (-2) (-1)))))

/-- Balanced binary tree for row `39` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow39 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 5))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 (-5))) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-3) (-1))) (.node 29 (.leaf 1) (.b2 29 3 1)))
      (.node 34
        (.node 32 (.leaf 3) (.b2 32 0 (-3)))
        (.node 35 (.leaf (-1)) (.b2 35 (-3) (-1)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 1) (.b2 38 3 0)) (.node 41 (.leaf 3) (.b2 41 0 (-3))))
      (.node 46 (.node 44 (.leaf (-1)) (.b2 44 1 (-1))) (.b4 46 1 3 0 (-3)))))

/-- Balanced binary tree for row `40` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow40 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 5) (.b2 13 0 (-5))) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 (-1) (-3))) (.node 29 (.leaf 0) (.b2 29 3 0)))
      (.node 34
        (.node 32 (.leaf 3) (.b2 32 1 (-1)))
        (.node 35 (.leaf (-3)) (.b2 35 (-1) (-3)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 0) (.b2 38 3 1)) (.node 41 (.leaf 3) (.b2 41 1 (-1))))
      (.node 46 (.node 44 (.leaf (-3)) (.b2 44 0 (-3))) (.b4 46 0 3 1 (-1)))))

/-- Balanced binary tree for row `41` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow41 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 5 (-5))) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 0 (-1))) (.node 29 (.leaf (-2)) (.b2 29 2 (-2))))
      (.node 34 (.node 32 (.leaf 2) (.b2 32 1 0)) (.node 35 (.leaf (-1)) (.b2 35 0 (-1)))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-2)) (.b2 38 2 1)) (.node 41 (.leaf 2) (.b2 41 1 0)))
      (.node 46 (.node 44 (.leaf (-1)) (.b2 44 (-2) (-1))) (.b4 46 (-2) 2 1 0))))

/-- Balanced binary tree for row `42` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow42 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 5) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 (-5) 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-2)) (.b2 26 (-1) 0)) (.node 29 (.leaf 1) (.b2 29 2 0)))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 2 (-2))) (.node 35 (.leaf (-1)) (.b2 35 2 (-2)))))
    (.node 43
      (.node 40 (.node 38 (.leaf (-1)) (.b2 38 0 1)) (.node 41 (.leaf (-1)) (.b2 41 0 1)))
      (.node 46 (.node 44 (.leaf 2) (.b2 44 (-2) 1)) (.b4 46 2 (-2) (-1) 0))))

/-- Balanced binary tree for row `43` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow43 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 5 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 (-5) 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-3) (-1))) (.node 29 (.leaf 1) (.b2 29 3 (-1))))
      (.node 34 (.node 32 (.leaf 1) (.b2 32 3 0)) (.node 35 (.leaf (-3)) (.b2 35 3 0))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-3)) (.b2 38 (-1) 1))
        (.node 41 (.leaf (-3)) (.b2 41 (-1) 1)))
      (.node 46 (.node 44 (.leaf 3) (.b2 44 0 1)) (.b4 46 3 0 (-3) (-1)))))

/-- Balanced binary tree for row `44` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow44 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 5)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 (-5) 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 (-1) (-3))) (.node 29 (.leaf 0) (.b2 29 3 (-3))))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 3 1)) (.node 35 (.leaf (-1)) (.b2 35 3 1))))
    (.node 43
      (.node 40
        (.node 38 (.leaf (-1)) (.b2 38 (-3) 0))
        (.node 41 (.leaf (-1)) (.b2 41 (-3) 0)))
      (.node 46 (.node 44 (.leaf 3) (.b2 44 1 0)) (.b4 46 3 1 (-1) (-3)))))

/-- Balanced binary tree for row `45` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow45 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 5) (.b2 19 (-5) 0)) (.b4 21 0 0 0 0))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 0 (-1))) (.node 29 (.leaf (-2)) (.b2 29 2 (-1))))
      (.node 34 (.node 32 (.leaf (-2)) (.b2 32 2 1)) (.node 35 (.leaf 0) (.b2 35 2 1))))
    (.node 43
      (.node 40
        (.node 38 (.leaf 0) (.b2 38 (-1) (-2)))
        (.node 41 (.leaf 0) (.b2 41 (-1) (-2))))
      (.node 46 (.node 44 (.leaf 2) (.b2 44 1 (-2))) (.b4 46 2 1 0 (-1)))))

/-- Balanced binary tree for row `46` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow46 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 5)) (.b4 21 0 0 0 (-5)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf (-2)) (.b2 26 (-1) 0)) (.node 29 (.leaf 1) (.b2 29 2 (-1))))
      (.node 34 (.node 32 (.leaf 0) (.b2 32 1 2)) (.node 35 (.leaf (-2)) (.b2 35 0 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 2) (.b2 38 (-2) (-1))) (.node 41 (.leaf 1) (.b2 41 2 (-2))))
      (.node 46 (.node 44 (.leaf (-1)) (.b2 44 0 2)) (.b4 46 (-2) (-1) 0 1))))

/-- Balanced binary tree for row `47` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow47 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 5 0 0 (-5)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 0) (.b2 26 (-3) (-1))) (.node 29 (.leaf 1) (.b2 29 3 (-3))))
      (.node 34 (.node 32 (.leaf (-1)) (.b2 32 1 3)) (.node 35 (.leaf 0) (.b2 35 (-1) 1))))
    (.node 43
      (.node 40 (.node 38 (.leaf 3) (.b2 38 0 (-3))) (.node 41 (.leaf 1) (.b2 41 3 0)))
      (.node 46 (.node 44 (.leaf (-3)) (.b2 44 (-1) 3)) (.b4 46 0 (-3) (-1) 1))))

/-- Balanced binary tree for row `48` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow48 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 5 0 (-5)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 (-1) (-3))) (.node 29 (.leaf 0) (.b2 29 3 (-1))))
      (.node 34 (.node 32 (.leaf (-3)) (.b2 32 0 3)) (.node 35 (.leaf 1) (.b2 35 (-3) 0))))
    (.node 43
      (.node 40 (.node 38 (.leaf 3) (.b2 38 1 (-1))) (.node 41 (.leaf 0) (.b2 41 3 1)))
      (.node 46 (.node 44 (.leaf (-1)) (.b2 44 (-3) 3)) (.b4 46 1 (-1) (-3) 0))))

/-- Balanced binary tree for row `49` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow49 : BTree ℤ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3 (.node 1 (.leaf 0) (.b2 1 0 0)) (.node 4 (.leaf 0) (.b2 4 0 0)))
      (.node 9 (.node 7 (.leaf 0) (.b2 7 0 0)) (.node 10 (.leaf 0) (.b2 10 0 0))))
    (.node 18
      (.node 15 (.node 13 (.leaf 0) (.b2 13 0 0)) (.node 16 (.leaf 0) (.b2 16 0 0)))
      (.node 21 (.node 19 (.leaf 0) (.b2 19 0 0)) (.b4 21 0 0 5 (-5)))))
  (.node 37
    (.node 31
      (.node 28 (.node 26 (.leaf 1) (.b2 26 0 (-1))) (.node 29 (.leaf (-2)) (.b2 29 2 0)))
      (.node 34
        (.node 32 (.leaf (-1)) (.b2 32 (-2) 2))
        (.node 35 (.leaf 1) (.b2 35 (-1) (-2)))))
    (.node 43
      (.node 40 (.node 38 (.leaf 2) (.b2 38 1 0)) (.node 41 (.leaf (-2)) (.b2 41 2 1)))
      (.node 46 (.node 44 (.leaf 0) (.b2 44 (-1) 2)) (.b4 46 1 0 (-1) (-2)))))

/-- Balanced binary tree backing `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorTree : BTree (BTree ℤ) :=
  .node 25
  (.node 12
    (.node 6
      (.node 3
        (.node 1
          (.leaf eigenbasisInvNumeratorRow0)
          (.b2 1 eigenbasisInvNumeratorRow1 eigenbasisInvNumeratorRow2))
        (.node 4
          (.leaf eigenbasisInvNumeratorRow3)
          (.b2 4 eigenbasisInvNumeratorRow4 eigenbasisInvNumeratorRow5)))
      (.node 9
        (.node 7
          (.leaf eigenbasisInvNumeratorRow6)
          (.b2 7 eigenbasisInvNumeratorRow7 eigenbasisInvNumeratorRow8))
        (.node 10
          (.leaf eigenbasisInvNumeratorRow9)
          (.b2 10 eigenbasisInvNumeratorRow10 eigenbasisInvNumeratorRow11))))
    (.node 18
      (.node 15
        (.node 13
          (.leaf eigenbasisInvNumeratorRow12)
          (.b2 13 eigenbasisInvNumeratorRow13 eigenbasisInvNumeratorRow14))
        (.node 16
          (.leaf eigenbasisInvNumeratorRow15)
          (.b2 16 eigenbasisInvNumeratorRow16 eigenbasisInvNumeratorRow17)))
      (.node 21
        (.node 19
          (.leaf eigenbasisInvNumeratorRow18)
          (.b2 19 eigenbasisInvNumeratorRow19 eigenbasisInvNumeratorRow20))
        (.node 23
          (.b2 21 eigenbasisInvNumeratorRow21 eigenbasisInvNumeratorRow22)
          (.b2 23 eigenbasisInvNumeratorRow23 eigenbasisInvNumeratorRow24)))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26
          (.leaf eigenbasisInvNumeratorRow25)
          (.b2 26 eigenbasisInvNumeratorRow26 eigenbasisInvNumeratorRow27))
        (.node 29
          (.leaf eigenbasisInvNumeratorRow28)
          (.b2 29 eigenbasisInvNumeratorRow29 eigenbasisInvNumeratorRow30)))
      (.node 34
        (.node 32
          (.leaf eigenbasisInvNumeratorRow31)
          (.b2 32 eigenbasisInvNumeratorRow32 eigenbasisInvNumeratorRow33))
        (.node 35
          (.leaf eigenbasisInvNumeratorRow34)
          (.b2 35 eigenbasisInvNumeratorRow35 eigenbasisInvNumeratorRow36))))
    (.node 43
      (.node 40
        (.node 38
          (.leaf eigenbasisInvNumeratorRow37)
          (.b2 38 eigenbasisInvNumeratorRow38 eigenbasisInvNumeratorRow39))
        (.node 41
          (.leaf eigenbasisInvNumeratorRow40)
          (.b2 41 eigenbasisInvNumeratorRow41 eigenbasisInvNumeratorRow42)))
      (.node 46
        (.node 44
          (.leaf eigenbasisInvNumeratorRow43)
          (.b2 44 eigenbasisInvNumeratorRow44 eigenbasisInvNumeratorRow45))
        (.node 48
          (.b2 46 eigenbasisInvNumeratorRow46 eigenbasisInvNumeratorRow47)
          (.b2 48 eigenbasisInvNumeratorRow48 eigenbasisInvNumeratorRow49)))))

end Wow284

end

end Papers.wow284
