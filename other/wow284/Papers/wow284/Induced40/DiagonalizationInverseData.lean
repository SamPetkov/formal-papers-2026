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
# Exact integer inverse eigenbasis numerator for the 40-vertex graph
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow0 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 15 15) (.node 3 (.leaf 15) (.b2 3 15 15)))
      (.node 7 (.b2 5 15 15) (.node 8 (.leaf 15) (.b2 8 15 15))))
    (.node 15
      (.node 12 (.b2 10 15 15) (.node 13 (.leaf 15) (.b2 13 15 15)))
      (.node 17 (.b2 15 15 15) (.node 18 (.leaf 15) (.b2 18 15 15)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 15 15) (.node 23 (.leaf 15) (.b2 23 15 15)))
      (.node 27 (.b2 25 15 15) (.node 28 (.leaf 15) (.b2 28 15 15))))
    (.node 35
      (.node 32 (.b2 30 15 15) (.node 33 (.leaf 15) (.b2 33 15 15)))
      (.node 37 (.b2 35 15 15) (.node 38 (.leaf 15) (.b2 38 15 15)))))

/-- Balanced binary tree for row `1` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow1 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-30) 0) (.node 3 (.leaf 0) (.b2 3 (-30) (-90))))
      (.node 7 (.b2 5 90 0) (.node 8 (.leaf 0) (.b2 8 90 270))))
    (.node 15
      (.node 12 (.b2 10 (-30) 0) (.node 13 (.leaf 0) (.b2 13 (-30) (-90))))
      (.node 17 (.b2 15 (-30) 0) (.node 18 (.leaf 0) (.b2 18 (-30) (-90))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-30) 90) (.node 23 (.leaf (-30)) (.b2 23 (-30) 0)))
      (.node 27 (.b2 25 (-30) (-30)) (.node 28 (.leaf (-30)) (.b2 28 90 0))))
    (.node 35
      (.node 32 (.b2 30 90 (-30)) (.node 33 (.leaf (-30)) (.b2 33 (-30) 0)))
      (.node 37 (.b2 35 (-30) (-30)) (.node 38 (.leaf 90) (.b2 38 (-30) 0)))))

/-- Balanced binary tree for row `2` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow2 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-30) 0) (.node 3 (.leaf 0) (.b2 3 (-30) (-90))))
      (.node 7 (.b2 5 (-30) 0) (.node 8 (.leaf 0) (.b2 8 (-30) (-90)))))
    (.node 15
      (.node 12 (.b2 10 90 0) (.node 13 (.leaf 0) (.b2 13 90 270)))
      (.node 17 (.b2 15 (-30) 0) (.node 18 (.leaf 0) (.b2 18 (-30) (-90))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-30) (-30)) (.node 23 (.leaf 90) (.b2 23 (-30) 0)))
      (.node 27 (.b2 25 90 (-30)) (.node 28 (.leaf (-30)) (.b2 28 (-30) 0))))
    (.node 35
      (.node 32 (.b2 30 (-30) (-30)) (.node 33 (.leaf (-30)) (.b2 33 90 0)))
      (.node 37 (.b2 35 (-30) 90) (.node 38 (.leaf (-30)) (.b2 38 (-30) 0)))))

/-- Balanced binary tree for row `3` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow3 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-30) 0) (.node 3 (.leaf 0) (.b2 3 (-30) (-90))))
      (.node 7 (.b2 5 (-30) 0) (.node 8 (.leaf 0) (.b2 8 (-30) (-90)))))
    (.node 15
      (.node 12 (.b2 10 (-30) 0) (.node 13 (.leaf 0) (.b2 13 (-30) (-90))))
      (.node 17 (.b2 15 90 0) (.node 18 (.leaf 0) (.b2 18 90 270)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-30) (-30)) (.node 23 (.leaf (-30)) (.b2 23 90 0)))
      (.node 27 (.b2 25 (-30) (-30)) (.node 28 (.leaf 90) (.b2 28 (-30) 0))))
    (.node 35
      (.node 32 (.b2 30 (-30) 90) (.node 33 (.leaf (-30)) (.b2 33 (-30) 0)))
      (.node 37 (.b2 35 90 (-30)) (.node 38 (.leaf (-30)) (.b2 38 (-30) 0)))))

/-- Balanced binary tree for row `4` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow4 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 0 (-6)) (.node 3 (.leaf (-6)) (.b2 3 18 (-6))))
      (.node 7 (.b2 5 0 18) (.node 8 (.leaf (-6)) (.b2 8 (-6) (-6)))))
    (.node 15
      (.node 12 (.b2 10 0 (-6)) (.node 13 (.leaf (-6)) (.b2 13 (-6) 18)))
      (.node 17 (.b2 15 0 (-6)) (.node 18 (.leaf 18) (.b2 18 (-6) (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-18) 0) (.node 23 (.leaf (-6)) (.b2 23 (-6) 0)))
      (.node 27 (.b2 25 54 0) (.node 28 (.leaf 18) (.b2 28 18 0))))
    (.node 35
      (.node 32 (.b2 30 (-18) 0) (.node 33 (.leaf (-6)) (.b2 33 (-6) 0)))
      (.node 37 (.b2 35 (-18) 0) (.node 38 (.leaf (-6)) (.b2 38 (-6) 0)))))

/-- Balanced binary tree for row `5` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow5 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) 0) (.node 3 (.leaf (-6)) (.b2 3 (-6) 18)))
      (.node 7 (.b2 5 (-6) 0) (.node 8 (.leaf 18) (.b2 8 (-6) (-6)))))
    (.node 15
      (.node 12 (.b2 10 18 0) (.node 13 (.leaf (-6)) (.b2 13 (-6) (-6))))
      (.node 17 (.b2 15 (-6) 0) (.node 18 (.leaf (-6)) (.b2 18 18 (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-18)) (.node 23 (.leaf 0) (.b2 23 (-6) (-6))))
      (.node 27 (.b2 25 0 54) (.node 28 (.leaf 0) (.b2 28 18 18))))
    (.node 35
      (.node 32 (.b2 30 0 (-18)) (.node 33 (.leaf 0) (.b2 33 (-6) (-6))))
      (.node 37 (.b2 35 0 (-18)) (.node 38 (.leaf 0) (.b2 38 (-6) (-6))))))

/-- Balanced binary tree for row `6` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow6 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 18 (-6)) (.node 3 (.leaf 0) (.b2 3 (-6) (-6))))
      (.node 7 (.b2 5 (-6) (-6)) (.node 8 (.leaf 0) (.b2 8 18 (-6)))))
    (.node 15
      (.node 12 (.b2 10 (-6) 18) (.node 13 (.leaf 0) (.b2 13 (-6) (-6))))
      (.node 17 (.b2 15 (-6) (-6)) (.node 18 (.leaf 0) (.b2 18 (-6) 18)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-6) 0) (.node 23 (.leaf (-18)) (.b2 23 0 (-6))))
      (.node 27 (.b2 25 18 0) (.node 28 (.leaf 54) (.b2 28 0 18))))
    (.node 35
      (.node 32 (.b2 30 (-6) 0) (.node 33 (.leaf (-18)) (.b2 33 0 (-6))))
      (.node 37 (.b2 35 (-6) 0) (.node 38 (.leaf (-18)) (.b2 38 0 (-6))))))

/-- Balanced binary tree for row `7` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow7 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) 18) (.node 3 (.leaf (-6)) (.b2 3 0 (-6))))
      (.node 7 (.b2 5 (-6) (-6)) (.node 8 (.leaf (-6)) (.b2 8 0 18))))
    (.node 15
      (.node 12 (.b2 10 (-6) (-6)) (.node 13 (.leaf 18) (.b2 13 0 (-6))))
      (.node 17 (.b2 15 18 (-6)) (.node 18 (.leaf (-6)) (.b2 18 0 (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-6) (-6)) (.node 23 (.leaf 0) (.b2 23 (-18) 0)))
      (.node 27 (.b2 25 18 18) (.node 28 (.leaf 0) (.b2 28 54 0))))
    (.node 35
      (.node 32 (.b2 30 (-6) (-6)) (.node 33 (.leaf 0) (.b2 33 (-18) 0)))
      (.node 37 (.b2 35 (-6) (-6)) (.node 38 (.leaf 0) (.b2 38 (-18) 0)))))

/-- Balanced binary tree for row `8` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow8 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) (-6)) (.node 3 (.leaf 18) (.b2 3 (-6) 0)))
      (.node 7 (.b2 5 18 (-6)) (.node 8 (.leaf (-6)) (.b2 8 (-6) 0))))
    (.node 15
      (.node 12 (.b2 10 (-6) (-6)) (.node 13 (.leaf (-6)) (.b2 13 18 0)))
      (.node 17 (.b2 15 (-6) 18) (.node 18 (.leaf (-6)) (.b2 18 (-6) 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-6)) (.node 23 (.leaf (-6)) (.b2 23 0 (-18))))
      (.node 27 (.b2 25 0 18) (.node 28 (.leaf 18) (.b2 28 0 54))))
    (.node 35
      (.node 32 (.b2 30 0 (-6)) (.node 33 (.leaf (-6)) (.b2 33 0 (-18))))
      (.node 37 (.b2 35 0 (-6)) (.node 38 (.leaf (-6)) (.b2 38 0 (-18))))))

/-- Balanced binary tree for row `9` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow9 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 0 (-6)) (.node 3 (.leaf 18) (.b2 3 (-6) (-6))))
      (.node 7 (.b2 5 0 (-6)) (.node 8 (.leaf (-6)) (.b2 8 (-6) 18))))
    (.node 15
      (.node 12 (.b2 10 0 18) (.node 13 (.leaf (-6)) (.b2 13 (-6) (-6))))
      (.node 17 (.b2 15 0 (-6)) (.node 18 (.leaf (-6)) (.b2 18 18 (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-18) 0) (.node 23 (.leaf (-6)) (.b2 23 (-6) 0)))
      (.node 27 (.b2 25 (-18) 0) (.node 28 (.leaf (-6)) (.b2 28 (-6) 0))))
    (.node 35
      (.node 32 (.b2 30 54 0) (.node 33 (.leaf 18) (.b2 33 18 0)))
      (.node 37 (.b2 35 (-18) 0) (.node 38 (.leaf (-6)) (.b2 38 (-6) 0)))))

/-- Balanced binary tree for row `10` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow10 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) 0) (.node 3 (.leaf (-6)) (.b2 3 18 (-6))))
      (.node 7 (.b2 5 18 0) (.node 8 (.leaf (-6)) (.b2 8 (-6) (-6)))))
    (.node 15
      (.node 12 (.b2 10 (-6) 0) (.node 13 (.leaf 18) (.b2 13 (-6) (-6))))
      (.node 17 (.b2 15 (-6) 0) (.node 18 (.leaf (-6)) (.b2 18 (-6) 18)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-18)) (.node 23 (.leaf 0) (.b2 23 (-6) (-6))))
      (.node 27 (.b2 25 0 (-18)) (.node 28 (.leaf 0) (.b2 28 (-6) (-6)))))
    (.node 35
      (.node 32 (.b2 30 0 54) (.node 33 (.leaf 0) (.b2 33 18 18)))
      (.node 37 (.b2 35 0 (-18)) (.node 38 (.leaf 0) (.b2 38 (-6) (-6))))))

/-- Balanced binary tree for row `11` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow11 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) (-6)) (.node 3 (.leaf 0) (.b2 3 (-6) 18)))
      (.node 7 (.b2 5 (-6) 18) (.node 8 (.leaf 0) (.b2 8 (-6) (-6)))))
    (.node 15
      (.node 12 (.b2 10 (-6) (-6)) (.node 13 (.leaf 0) (.b2 13 18 (-6))))
      (.node 17 (.b2 15 18 (-6)) (.node 18 (.leaf 0) (.b2 18 (-6) (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-6) 0) (.node 23 (.leaf (-18)) (.b2 23 0 (-6))))
      (.node 27 (.b2 25 (-6) 0) (.node 28 (.leaf (-18)) (.b2 28 0 (-6)))))
    (.node 35
      (.node 32 (.b2 30 18 0) (.node 33 (.leaf 54) (.b2 33 0 18)))
      (.node 37 (.b2 35 (-6) 0) (.node 38 (.leaf (-18)) (.b2 38 0 (-6))))))

/-- Balanced binary tree for row `12` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow12 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 18 (-6)) (.node 3 (.leaf (-6)) (.b2 3 0 (-6))))
      (.node 7 (.b2 5 (-6) (-6)) (.node 8 (.leaf 18) (.b2 8 0 (-6)))))
    (.node 15
      (.node 12 (.b2 10 (-6) (-6)) (.node 13 (.leaf (-6)) (.b2 13 0 18)))
      (.node 17 (.b2 15 (-6) 18) (.node 18 (.leaf (-6)) (.b2 18 0 (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-6) (-6)) (.node 23 (.leaf 0) (.b2 23 (-18) 0)))
      (.node 27 (.b2 25 (-6) (-6)) (.node 28 (.leaf 0) (.b2 28 (-18) 0))))
    (.node 35
      (.node 32 (.b2 30 18 18) (.node 33 (.leaf 0) (.b2 33 54 0)))
      (.node 37 (.b2 35 (-6) (-6)) (.node 38 (.leaf 0) (.b2 38 (-18) 0)))))

/-- Balanced binary tree for row `13` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow13 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) 18) (.node 3 (.leaf (-6)) (.b2 3 (-6) 0)))
      (.node 7 (.b2 5 (-6) (-6)) (.node 8 (.leaf (-6)) (.b2 8 18 0))))
    (.node 15
      (.node 12 (.b2 10 18 (-6)) (.node 13 (.leaf (-6)) (.b2 13 (-6) 0)))
      (.node 17 (.b2 15 (-6) (-6)) (.node 18 (.leaf 18) (.b2 18 (-6) 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-6)) (.node 23 (.leaf (-6)) (.b2 23 0 (-18))))
      (.node 27 (.b2 25 0 (-6)) (.node 28 (.leaf (-6)) (.b2 28 0 (-18)))))
    (.node 35
      (.node 32 (.b2 30 0 18) (.node 33 (.leaf 18) (.b2 33 0 54)))
      (.node 37 (.b2 35 0 (-6)) (.node 38 (.leaf (-6)) (.b2 38 0 (-18))))))

/-- Balanced binary tree for row `14` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow14 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 0 18) (.node 3 (.leaf (-6)) (.b2 3 (-6) (-6))))
      (.node 7 (.b2 5 0 (-6)) (.node 8 (.leaf 18) (.b2 8 (-6) (-6)))))
    (.node 15
      (.node 12 (.b2 10 0 (-6)) (.node 13 (.leaf (-6)) (.b2 13 18 (-6))))
      (.node 17 (.b2 15 0 (-6)) (.node 18 (.leaf (-6)) (.b2 18 (-6) 18)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-18) 0) (.node 23 (.leaf (-6)) (.b2 23 (-6) 0)))
      (.node 27 (.b2 25 (-18) 0) (.node 28 (.leaf (-6)) (.b2 28 (-6) 0))))
    (.node 35
      (.node 32 (.b2 30 (-18) 0) (.node 33 (.leaf (-6)) (.b2 33 (-6) 0)))
      (.node 37 (.b2 35 54 0) (.node 38 (.leaf 18) (.b2 38 18 0)))))

/-- Balanced binary tree for row `15` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow15 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) 0) (.node 3 (.leaf 18) (.b2 3 (-6) (-6))))
      (.node 7 (.b2 5 (-6) 0) (.node 8 (.leaf (-6)) (.b2 8 18 (-6)))))
    (.node 15
      (.node 12 (.b2 10 (-6) 0) (.node 13 (.leaf (-6)) (.b2 13 (-6) 18)))
      (.node 17 (.b2 15 18 0) (.node 18 (.leaf (-6)) (.b2 18 (-6) (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-18)) (.node 23 (.leaf 0) (.b2 23 (-6) (-6))))
      (.node 27 (.b2 25 0 (-18)) (.node 28 (.leaf 0) (.b2 28 (-6) (-6)))))
    (.node 35
      (.node 32 (.b2 30 0 (-18)) (.node 33 (.leaf 0) (.b2 33 (-6) (-6))))
      (.node 37 (.b2 35 0 54) (.node 38 (.leaf 0) (.b2 38 18 18)))))

/-- Balanced binary tree for row `16` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow16 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) (-6)) (.node 3 (.leaf 0) (.b2 3 18 (-6))))
      (.node 7 (.b2 5 (-6) (-6)) (.node 8 (.leaf 0) (.b2 8 (-6) 18))))
    (.node 15
      (.node 12 (.b2 10 18 (-6)) (.node 13 (.leaf 0) (.b2 13 (-6) (-6))))
      (.node 17 (.b2 15 (-6) 18) (.node 18 (.leaf 0) (.b2 18 (-6) (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-6) 0) (.node 23 (.leaf (-18)) (.b2 23 0 (-6))))
      (.node 27 (.b2 25 (-6) 0) (.node 28 (.leaf (-18)) (.b2 28 0 (-6)))))
    (.node 35
      (.node 32 (.b2 30 (-6) 0) (.node 33 (.leaf (-18)) (.b2 33 0 (-6))))
      (.node 37 (.b2 35 18 0) (.node 38 (.leaf 54) (.b2 38 0 18)))))

/-- Balanced binary tree for row `17` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow17 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-6) (-6)) (.node 3 (.leaf (-6)) (.b2 3 0 18)))
      (.node 7 (.b2 5 18 (-6)) (.node 8 (.leaf (-6)) (.b2 8 0 (-6)))))
    (.node 15
      (.node 12 (.b2 10 (-6) 18) (.node 13 (.leaf (-6)) (.b2 13 0 (-6))))
      (.node 17 (.b2 15 (-6) (-6)) (.node 18 (.leaf 18) (.b2 18 0 (-6))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-6) (-6)) (.node 23 (.leaf 0) (.b2 23 (-18) 0)))
      (.node 27 (.b2 25 (-6) (-6)) (.node 28 (.leaf 0) (.b2 28 (-18) 0))))
    (.node 35
      (.node 32 (.b2 30 (-6) (-6)) (.node 33 (.leaf 0) (.b2 33 (-18) 0)))
      (.node 37 (.b2 35 18 18) (.node 38 (.leaf 0) (.b2 38 54 0)))))

/-- Balanced binary tree for row `18` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow18 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 18 (-6)) (.node 3 (.leaf (-6)) (.b2 3 (-6) 0)))
      (.node 7 (.b2 5 (-6) 18) (.node 8 (.leaf (-6)) (.b2 8 (-6) 0))))
    (.node 15
      (.node 12 (.b2 10 (-6) (-6)) (.node 13 (.leaf 18) (.b2 13 (-6) 0)))
      (.node 17 (.b2 15 (-6) (-6)) (.node 18 (.leaf (-6)) (.b2 18 18 0)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 0 (-6)) (.node 23 (.leaf (-6)) (.b2 23 0 (-18))))
      (.node 27 (.b2 25 0 (-6)) (.node 28 (.leaf (-6)) (.b2 28 0 (-18)))))
    (.node 35
      (.node 32 (.b2 30 0 (-6)) (.node 33 (.leaf (-6)) (.b2 33 0 (-18))))
      (.node 37 (.b2 35 0 18) (.node 38 (.leaf 18) (.b2 38 0 54)))))

/-- Balanced binary tree for row `19` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow19 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 25 (-25)) (.node 3 (.leaf (-25)) (.b2 3 (-25) (-25))))
      (.node 7 (.b2 5 25 (-25)) (.node 8 (.leaf (-25)) (.b2 8 (-25) (-25)))))
    (.node 15
      (.node 12 (.b2 10 25 (-25)) (.node 13 (.leaf (-25)) (.b2 13 (-25) (-25))))
      (.node 17 (.b2 15 25 (-25)) (.node 18 (.leaf (-25)) (.b2 18 (-25) (-25))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 75 25) (.node 23 (.leaf (-25)) (.b2 23 (-25) 25)))
      (.node 27 (.b2 25 75 25) (.node 28 (.leaf (-25)) (.b2 28 (-25) 25))))
    (.node 35
      (.node 32 (.b2 30 75 25) (.node 33 (.leaf (-25)) (.b2 33 (-25) 25)))
      (.node 37 (.b2 35 75 25) (.node 38 (.leaf (-25)) (.b2 38 (-25) 25)))))

/-- Balanced binary tree for row `20` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow20 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-25) 25) (.node 3 (.leaf (-25)) (.b2 3 (-25) (-25))))
      (.node 7 (.b2 5 (-25) 25) (.node 8 (.leaf (-25)) (.b2 8 (-25) (-25)))))
    (.node 15
      (.node 12 (.b2 10 (-25) 25) (.node 13 (.leaf (-25)) (.b2 13 (-25) (-25))))
      (.node 17 (.b2 15 (-25) 25) (.node 18 (.leaf (-25)) (.b2 18 (-25) (-25))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 25 75) (.node 23 (.leaf 25) (.b2 23 (-25) (-25))))
      (.node 27 (.b2 25 25 75) (.node 28 (.leaf 25) (.b2 28 (-25) (-25)))))
    (.node 35
      (.node 32 (.b2 30 25 75) (.node 33 (.leaf 25) (.b2 33 (-25) (-25))))
      (.node 37 (.b2 35 25 75) (.node 38 (.leaf 25) (.b2 38 (-25) (-25))))))

/-- Balanced binary tree for row `21` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow21 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-25) (-25)) (.node 3 (.leaf 25) (.b2 3 (-25) (-25))))
      (.node 7 (.b2 5 (-25) (-25)) (.node 8 (.leaf 25) (.b2 8 (-25) (-25)))))
    (.node 15
      (.node 12 (.b2 10 (-25) (-25)) (.node 13 (.leaf 25) (.b2 13 (-25) (-25))))
      (.node 17 (.b2 15 (-25) (-25)) (.node 18 (.leaf 25) (.b2 18 (-25) (-25))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-25) 25) (.node 23 (.leaf 75) (.b2 23 25 (-25))))
      (.node 27 (.b2 25 (-25) 25) (.node 28 (.leaf 75) (.b2 28 25 (-25)))))
    (.node 35
      (.node 32 (.b2 30 (-25) 25) (.node 33 (.leaf 75) (.b2 33 25 (-25))))
      (.node 37 (.b2 35 (-25) 25) (.node 38 (.leaf 75) (.b2 38 25 (-25))))))

/-- Balanced binary tree for row `22` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow22 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-25) (-25)) (.node 3 (.leaf (-25)) (.b2 3 25 (-25))))
      (.node 7 (.b2 5 (-25) (-25)) (.node 8 (.leaf (-25)) (.b2 8 25 (-25)))))
    (.node 15
      (.node 12 (.b2 10 (-25) (-25)) (.node 13 (.leaf (-25)) (.b2 13 25 (-25))))
      (.node 17 (.b2 15 (-25) (-25)) (.node 18 (.leaf (-25)) (.b2 18 25 (-25))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-25) (-25)) (.node 23 (.leaf 25) (.b2 23 75 25)))
      (.node 27 (.b2 25 (-25) (-25)) (.node 28 (.leaf 25) (.b2 28 75 25))))
    (.node 35
      (.node 32 (.b2 30 (-25) (-25)) (.node 33 (.leaf 25) (.b2 33 75 25)))
      (.node 37 (.b2 35 (-25) (-25)) (.node 38 (.leaf 25) (.b2 38 75 25)))))

/-- Balanced binary tree for row `23` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow23 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-25) (-25)) (.node 3 (.leaf (-25)) (.b2 3 (-25) 25)))
      (.node 7 (.b2 5 (-25) (-25)) (.node 8 (.leaf (-25)) (.b2 8 (-25) 25))))
    (.node 15
      (.node 12 (.b2 10 (-25) (-25)) (.node 13 (.leaf (-25)) (.b2 13 (-25) 25)))
      (.node 17 (.b2 15 (-25) (-25)) (.node 18 (.leaf (-25)) (.b2 18 (-25) 25)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 25 (-25)) (.node 23 (.leaf (-25)) (.b2 23 25 75)))
      (.node 27 (.b2 25 25 (-25)) (.node 28 (.leaf (-25)) (.b2 28 25 75))))
    (.node 35
      (.node 32 (.b2 30 25 (-25)) (.node 33 (.leaf (-25)) (.b2 33 25 75)))
      (.node 37 (.b2 35 25 (-25)) (.node 38 (.leaf (-25)) (.b2 38 25 75)))))

/-- Balanced binary tree for row `24` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow24 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-16) (-8)) (.node 3 (.leaf 8) (.b2 3 8 8)))
      (.node 7 (.b2 5 8 (-8)) (.node 8 (.leaf 8) (.b2 8 8 (-16)))))
    (.node 15
      (.node 12 (.b2 10 8 (-8)) (.node 13 (.leaf 8) (.b2 13 (-16) 8)))
      (.node 17 (.b2 15 8 (-8)) (.node 18 (.leaf (-16)) (.b2 18 8 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) 48) (.node 23 (.leaf (-8)) (.b2 23 (-16) (-16))))
      (.node 27 (.b2 25 (-8) 0) (.node 28 (.leaf (-8)) (.b2 28 8 8))))
    (.node 35
      (.node 32 (.b2 30 (-8) 0) (.node 33 (.leaf (-8)) (.b2 33 8 8)))
      (.node 37 (.b2 35 (-8) 0) (.node 38 (.leaf (-8)) (.b2 38 8 8)))))

/-- Balanced binary tree for row `25` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow25 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 (-16)) (.node 3 (.leaf (-8)) (.b2 3 8 8)))
      (.node 7 (.b2 5 (-16) 8) (.node 8 (.leaf (-8)) (.b2 8 8 8))))
    (.node 15
      (.node 12 (.b2 10 8 8) (.node 13 (.leaf (-8)) (.b2 13 8 (-16))))
      (.node 17 (.b2 15 8 8) (.node 18 (.leaf (-8)) (.b2 18 (-16) 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-16) (-8)) (.node 23 (.leaf 48) (.b2 23 (-8) (-16))))
      (.node 27 (.b2 25 8 (-8)) (.node 28 (.leaf 0) (.b2 28 (-8) 8))))
    (.node 35
      (.node 32 (.b2 30 8 (-8)) (.node 33 (.leaf 0) (.b2 33 (-8) 8)))
      (.node 37 (.b2 35 8 (-8)) (.node 38 (.leaf 0) (.b2 38 (-8) 8)))))

/-- Balanced binary tree for row `26` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow26 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 8) (.node 3 (.leaf (-16)) (.b2 3 (-8) 8)))
      (.node 7 (.b2 5 8 (-16)) (.node 8 (.leaf 8) (.b2 8 (-8) 8))))
    (.node 15
      (.node 12 (.b2 10 (-16) 8) (.node 13 (.leaf 8) (.b2 13 (-8) 8)))
      (.node 17 (.b2 15 8 8) (.node 18 (.leaf 8) (.b2 18 (-8) (-16))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-16) (-16)) (.node 23 (.leaf (-8)) (.b2 23 48 (-8))))
      (.node 27 (.b2 25 8 8) (.node 28 (.leaf (-8)) (.b2 28 0 (-8)))))
    (.node 35
      (.node 32 (.b2 30 8 8) (.node 33 (.leaf (-8)) (.b2 33 0 (-8))))
      (.node 37 (.b2 35 8 8) (.node 38 (.leaf (-8)) (.b2 38 0 (-8))))))

/-- Balanced binary tree for row `27` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow27 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 8) (.node 3 (.leaf 8) (.b2 3 (-16) (-8))))
      (.node 7 (.b2 5 8 8) (.node 8 (.leaf (-16)) (.b2 8 8 (-8)))))
    (.node 15
      (.node 12 (.b2 10 8 (-16)) (.node 13 (.leaf 8) (.b2 13 8 (-8))))
      (.node 17 (.b2 15 (-16) 8) (.node 18 (.leaf 8) (.b2 18 8 (-8))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) (-16)) (.node 23 (.leaf (-16)) (.b2 23 (-8) 48)))
      (.node 27 (.b2 25 (-8) 8) (.node 28 (.leaf 8) (.b2 28 (-8) 0))))
    (.node 35
      (.node 32 (.b2 30 (-8) 8) (.node 33 (.leaf 8) (.b2 33 (-8) 0)))
      (.node 37 (.b2 35 (-8) 8) (.node 38 (.leaf 8) (.b2 38 (-8) 0)))))

/-- Balanced binary tree for row `28` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow28 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 (-8)) (.node 3 (.leaf 8) (.b2 3 8 (-16))))
      (.node 7 (.b2 5 8 (-8)) (.node 8 (.leaf (-16)) (.b2 8 8 8))))
    (.node 15
      (.node 12 (.b2 10 (-16) (-8)) (.node 13 (.leaf 8) (.b2 13 8 8)))
      (.node 17 (.b2 15 8 (-8)) (.node 18 (.leaf 8) (.b2 18 (-16) 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) 0) (.node 23 (.leaf (-8)) (.b2 23 8 8)))
      (.node 27 (.b2 25 (-8) 48) (.node 28 (.leaf (-8)) (.b2 28 (-16) (-16)))))
    (.node 35
      (.node 32 (.b2 30 (-8) 0) (.node 33 (.leaf (-8)) (.b2 33 8 8)))
      (.node 37 (.b2 35 (-8) 0) (.node 38 (.leaf (-8)) (.b2 38 8 8)))))

/-- Balanced binary tree for row `29` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow29 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-16) 8) (.node 3 (.leaf (-8)) (.b2 3 8 8)))
      (.node 7 (.b2 5 8 8) (.node 8 (.leaf (-8)) (.b2 8 (-16) 8))))
    (.node 15
      (.node 12 (.b2 10 8 (-16)) (.node 13 (.leaf (-8)) (.b2 13 8 8)))
      (.node 17 (.b2 15 8 8) (.node 18 (.leaf (-8)) (.b2 18 8 (-16))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 8 (-8)) (.node 23 (.leaf 0) (.b2 23 (-8) 8)))
      (.node 27 (.b2 25 (-16) (-8)) (.node 28 (.leaf 48) (.b2 28 (-8) (-16)))))
    (.node 35
      (.node 32 (.b2 30 8 (-8)) (.node 33 (.leaf 0) (.b2 33 (-8) 8)))
      (.node 37 (.b2 35 8 (-8)) (.node 38 (.leaf 0) (.b2 38 (-8) 8)))))

/-- Balanced binary tree for row `30` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow30 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 (-16)) (.node 3 (.leaf 8) (.b2 3 (-8) 8)))
      (.node 7 (.b2 5 8 8) (.node 8 (.leaf 8) (.b2 8 (-8) (-16)))))
    (.node 15
      (.node 12 (.b2 10 8 8) (.node 13 (.leaf (-16)) (.b2 13 (-8) 8)))
      (.node 17 (.b2 15 (-16) 8) (.node 18 (.leaf 8) (.b2 18 (-8) 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 8 8) (.node 23 (.leaf (-8)) (.b2 23 0 (-8))))
      (.node 27 (.b2 25 (-16) (-16)) (.node 28 (.leaf (-8)) (.b2 28 48 (-8)))))
    (.node 35
      (.node 32 (.b2 30 8 8) (.node 33 (.leaf (-8)) (.b2 33 0 (-8))))
      (.node 37 (.b2 35 8 8) (.node 38 (.leaf (-8)) (.b2 38 0 (-8))))))

/-- Balanced binary tree for row `31` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow31 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 8) (.node 3 (.leaf (-16)) (.b2 3 8 (-8))))
      (.node 7 (.b2 5 (-16) 8) (.node 8 (.leaf 8) (.b2 8 8 (-8)))))
    (.node 15
      (.node 12 (.b2 10 8 8) (.node 13 (.leaf 8) (.b2 13 (-16) (-8))))
      (.node 17 (.b2 15 8 (-16)) (.node 18 (.leaf 8) (.b2 18 8 (-8))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) 8) (.node 23 (.leaf 8) (.b2 23 (-8) 0)))
      (.node 27 (.b2 25 (-8) (-16)) (.node 28 (.leaf (-16)) (.b2 28 (-8) 48))))
    (.node 35
      (.node 32 (.b2 30 (-8) 8) (.node 33 (.leaf 8) (.b2 33 (-8) 0)))
      (.node 37 (.b2 35 (-8) 8) (.node 38 (.leaf 8) (.b2 38 (-8) 0)))))

/-- Balanced binary tree for row `32` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow32 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 (-8)) (.node 3 (.leaf 8) (.b2 3 (-16) 8)))
      (.node 7 (.b2 5 (-16) (-8)) (.node 8 (.leaf 8) (.b2 8 8 8))))
    (.node 15
      (.node 12 (.b2 10 8 (-8)) (.node 13 (.leaf (-16)) (.b2 13 8 8)))
      (.node 17 (.b2 15 8 (-8)) (.node 18 (.leaf 8) (.b2 18 8 (-16))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) 0) (.node 23 (.leaf (-8)) (.b2 23 8 8)))
      (.node 27 (.b2 25 (-8) 0) (.node 28 (.leaf (-8)) (.b2 28 8 8))))
    (.node 35
      (.node 32 (.b2 30 (-8) 48) (.node 33 (.leaf (-8)) (.b2 33 (-16) (-16))))
      (.node 37 (.b2 35 (-8) 0) (.node 38 (.leaf (-8)) (.b2 38 8 8)))))

/-- Balanced binary tree for row `33` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow33 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 8) (.node 3 (.leaf (-8)) (.b2 3 8 (-16))))
      (.node 7 (.b2 5 8 (-16)) (.node 8 (.leaf (-8)) (.b2 8 8 8))))
    (.node 15
      (.node 12 (.b2 10 8 8) (.node 13 (.leaf (-8)) (.b2 13 (-16) 8)))
      (.node 17 (.b2 15 (-16) 8) (.node 18 (.leaf (-8)) (.b2 18 8 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 8 (-8)) (.node 23 (.leaf 0) (.b2 23 (-8) 8)))
      (.node 27 (.b2 25 8 (-8)) (.node 28 (.leaf 0) (.b2 28 (-8) 8))))
    (.node 35
      (.node 32 (.b2 30 (-16) (-8)) (.node 33 (.leaf 48) (.b2 33 (-8) (-16))))
      (.node 37 (.b2 35 8 (-8)) (.node 38 (.leaf 0) (.b2 38 (-8) 8)))))

/-- Balanced binary tree for row `34` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow34 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-16) 8) (.node 3 (.leaf 8) (.b2 3 (-8) 8)))
      (.node 7 (.b2 5 8 8) (.node 8 (.leaf (-16)) (.b2 8 (-8) 8))))
    (.node 15
      (.node 12 (.b2 10 8 8) (.node 13 (.leaf 8) (.b2 13 (-8) (-16))))
      (.node 17 (.b2 15 8 (-16)) (.node 18 (.leaf 8) (.b2 18 (-8) 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 8 8) (.node 23 (.leaf (-8)) (.b2 23 0 (-8))))
      (.node 27 (.b2 25 8 8) (.node 28 (.leaf (-8)) (.b2 28 0 (-8)))))
    (.node 35
      (.node 32 (.b2 30 (-16) (-16)) (.node 33 (.leaf (-8)) (.b2 33 48 (-8))))
      (.node 37 (.b2 35 8 8) (.node 38 (.leaf (-8)) (.b2 38 0 (-8))))))

/-- Balanced binary tree for row `35` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow35 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 (-16)) (.node 3 (.leaf 8) (.b2 3 8 (-8))))
      (.node 7 (.b2 5 8 8) (.node 8 (.leaf 8) (.b2 8 (-16) (-8)))))
    (.node 15
      (.node 12 (.b2 10 (-16) 8) (.node 13 (.leaf 8) (.b2 13 8 (-8))))
      (.node 17 (.b2 15 8 8) (.node 18 (.leaf (-16)) (.b2 18 8 (-8))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) 8) (.node 23 (.leaf 8) (.b2 23 (-8) 0)))
      (.node 27 (.b2 25 (-8) 8) (.node 28 (.leaf 8) (.b2 28 (-8) 0))))
    (.node 35
      (.node 32 (.b2 30 (-8) (-16)) (.node 33 (.leaf (-16)) (.b2 33 (-8) 48)))
      (.node 37 (.b2 35 (-8) 8) (.node 38 (.leaf 8) (.b2 38 (-8) 0)))))

/-- Balanced binary tree for row `36` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow36 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 (-8)) (.node 3 (.leaf (-16)) (.b2 3 8 8)))
      (.node 7 (.b2 5 8 (-8)) (.node 8 (.leaf 8) (.b2 8 (-16) 8))))
    (.node 15
      (.node 12 (.b2 10 8 (-8)) (.node 13 (.leaf 8) (.b2 13 8 (-16))))
      (.node 17 (.b2 15 (-16) (-8)) (.node 18 (.leaf 8) (.b2 18 8 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) 0) (.node 23 (.leaf (-8)) (.b2 23 8 8)))
      (.node 27 (.b2 25 (-8) 0) (.node 28 (.leaf (-8)) (.b2 28 8 8))))
    (.node 35
      (.node 32 (.b2 30 (-8) 0) (.node 33 (.leaf (-8)) (.b2 33 8 8)))
      (.node 37 (.b2 35 (-8) 48) (.node 38 (.leaf (-8)) (.b2 38 (-16) (-16))))))

/-- Balanced binary tree for row `37` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow37 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 8) (.node 3 (.leaf (-8)) (.b2 3 (-16) 8)))
      (.node 7 (.b2 5 8 8) (.node 8 (.leaf (-8)) (.b2 8 8 (-16)))))
    (.node 15
      (.node 12 (.b2 10 (-16) 8) (.node 13 (.leaf (-8)) (.b2 13 8 8)))
      (.node 17 (.b2 15 8 (-16)) (.node 18 (.leaf (-8)) (.b2 18 8 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 8 (-8)) (.node 23 (.leaf 0) (.b2 23 (-8) 8)))
      (.node 27 (.b2 25 8 (-8)) (.node 28 (.leaf 0) (.b2 28 (-8) 8))))
    (.node 35
      (.node 32 (.b2 30 8 (-8)) (.node 33 (.leaf 0) (.b2 33 (-8) 8)))
      (.node 37 (.b2 35 (-16) (-8)) (.node 38 (.leaf 48) (.b2 38 (-8) (-16))))))

/-- Balanced binary tree for row `38` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow38 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 8 8) (.node 3 (.leaf 8) (.b2 3 (-8) (-16))))
      (.node 7 (.b2 5 (-16) 8) (.node 8 (.leaf 8) (.b2 8 (-8) 8))))
    (.node 15
      (.node 12 (.b2 10 8 (-16)) (.node 13 (.leaf 8) (.b2 13 (-8) 8)))
      (.node 17 (.b2 15 8 8) (.node 18 (.leaf (-16)) (.b2 18 (-8) 8)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 8 8) (.node 23 (.leaf (-8)) (.b2 23 0 (-8))))
      (.node 27 (.b2 25 8 8) (.node 28 (.leaf (-8)) (.b2 28 0 (-8)))))
    (.node 35
      (.node 32 (.b2 30 8 8) (.node 33 (.leaf (-8)) (.b2 33 0 (-8))))
      (.node 37 (.b2 35 (-16) (-16)) (.node 38 (.leaf (-8)) (.b2 38 48 (-8))))))

/-- Balanced binary tree for row `39` of `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorRow39 : BTree ℤ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 (-16) 8) (.node 3 (.leaf 8) (.b2 3 8 (-8))))
      (.node 7 (.b2 5 8 (-16)) (.node 8 (.leaf 8) (.b2 8 8 (-8)))))
    (.node 15
      (.node 12 (.b2 10 8 8) (.node 13 (.leaf (-16)) (.b2 13 8 (-8))))
      (.node 17 (.b2 15 8 8) (.node 18 (.leaf 8) (.b2 18 (-16) (-8))))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 (-8) 8) (.node 23 (.leaf 8) (.b2 23 (-8) 0)))
      (.node 27 (.b2 25 (-8) 8) (.node 28 (.leaf 8) (.b2 28 (-8) 0))))
    (.node 35
      (.node 32 (.b2 30 (-8) 8) (.node 33 (.leaf 8) (.b2 33 (-8) 0)))
      (.node 37 (.b2 35 (-8) (-16)) (.node 38 (.leaf (-16)) (.b2 38 (-8) 48)))))

/-- Balanced binary tree backing `eigenbasisInvNumerator`. -/
def eigenbasisInvNumeratorTree : BTree (BTree ℤ) :=
  .node 20
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 eigenbasisInvNumeratorRow0 eigenbasisInvNumeratorRow1)
        (.node 3
          (.leaf eigenbasisInvNumeratorRow2)
          (.b2 3 eigenbasisInvNumeratorRow3 eigenbasisInvNumeratorRow4)))
      (.node 7
        (.b2 5 eigenbasisInvNumeratorRow5 eigenbasisInvNumeratorRow6)
        (.node 8
          (.leaf eigenbasisInvNumeratorRow7)
          (.b2 8 eigenbasisInvNumeratorRow8 eigenbasisInvNumeratorRow9))))
    (.node 15
      (.node 12
        (.b2 10 eigenbasisInvNumeratorRow10 eigenbasisInvNumeratorRow11)
        (.node 13
          (.leaf eigenbasisInvNumeratorRow12)
          (.b2 13 eigenbasisInvNumeratorRow13 eigenbasisInvNumeratorRow14)))
      (.node 17
        (.b2 15 eigenbasisInvNumeratorRow15 eigenbasisInvNumeratorRow16)
        (.node 18
          (.leaf eigenbasisInvNumeratorRow17)
          (.b2 18 eigenbasisInvNumeratorRow18 eigenbasisInvNumeratorRow19)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 eigenbasisInvNumeratorRow20 eigenbasisInvNumeratorRow21)
        (.node 23
          (.leaf eigenbasisInvNumeratorRow22)
          (.b2 23 eigenbasisInvNumeratorRow23 eigenbasisInvNumeratorRow24)))
      (.node 27
        (.b2 25 eigenbasisInvNumeratorRow25 eigenbasisInvNumeratorRow26)
        (.node 28
          (.leaf eigenbasisInvNumeratorRow27)
          (.b2 28 eigenbasisInvNumeratorRow28 eigenbasisInvNumeratorRow29))))
    (.node 35
      (.node 32
        (.b2 30 eigenbasisInvNumeratorRow30 eigenbasisInvNumeratorRow31)
        (.node 33
          (.leaf eigenbasisInvNumeratorRow32)
          (.b2 33 eigenbasisInvNumeratorRow33 eigenbasisInvNumeratorRow34)))
      (.node 37
        (.b2 35 eigenbasisInvNumeratorRow35 eigenbasisInvNumeratorRow36)
        (.node 38
          (.leaf eigenbasisInvNumeratorRow37)
          (.b2 38 eigenbasisInvNumeratorRow38 eigenbasisInvNumeratorRow39)))))

end Wow284.Induced40

end

end Papers.wow284
