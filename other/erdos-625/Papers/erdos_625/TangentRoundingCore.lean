module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Full-Sequence Quantitative Gap Between the Chromatic and
Cochromatic Numbers of a Random Graph", Hexagon 2611.00562v1 (2026),
https://hexagonmath.org/2611.00562v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos625-formalization
(commit e9035271c5ccffa3ee351412b0864ed7017e1904).
-/

public import Mathlib

/-!
# Four-coordinate tangent rounding core

This source is deliberately independent of the Erdős--625 graph and
probability development.  Indices `0,1,2,3` encode manuscript deficits
`2,3,4,5`.  The four raw values are the floors `a_i = floor (K * p_i)`.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section

/-- The manuscript deficit attached to coordinate `i = 0,1,2,3`. -/
def tangentDeficit (i : Fin 4) : Int := (i.val : Int) + 2

/-- Natural-number version of `tangentDeficit`. -/
def tangentDeficitNat (i : Fin 4) : Nat := i.val + 2

/-- The four preliminary floors `a_i = floor (K * p_i)`. -/
def tangentRawFloors (K : Nat) (p : Fin 4 → Real) : Fin 4 → Int :=
  fun i ↦ Int.floor ((K : Real) * p i)

/-- Signed error in the part-count constraint, for arbitrary integral raw data. -/
def tangentE0Raw (a : Fin 4 → Int) (K : Int) : Int :=
  (∑ i, a i) - K

/-- Signed error in the deficit constraint, for arbitrary integral raw data. -/
def tangentE1Raw (a : Fin 4 → Int) (D : Int) : Int :=
  (∑ i, tangentDeficit i * a i) - D

/-- The correction at manuscript deficit two: `c_0 = e_1 - 3 e_0`. -/
def tangentC0Raw (a : Fin 4 → Int) (K D : Int) : Int :=
  tangentE1Raw a D - 3 * tangentE0Raw a K

/-- The correction at manuscript deficit three: `c_1 = 2 e_0 - e_1`. -/
def tangentC1Raw (a : Fin 4 → Int) (K D : Int) : Int :=
  2 * tangentE0Raw a K - tangentE1Raw a D

/-- The correction vector `(c_0,c_1,0,0)`. -/
def tangentCorrectionRaw (a : Fin 4 → Int) (K D : Int) : Fin 4 → Int :=
  fun i ↦
    if i.val = 0 then tangentC0Raw a K D
    else if i.val = 1 then tangentC1Raw a K D
    else 0

/-- Correct arbitrary integral raw counts by the two tangent coordinates. -/
def tangentCorrectedRaw (a : Fin 4 → Int) (K D : Int) : Fin 4 → Int :=
  fun i ↦ a i + tangentCorrectionRaw a K D i

/-- Count error of the four raw floors. -/
def tangentE0 (K : Nat) (p : Fin 4 → Real) : Int :=
  tangentE0Raw (tangentRawFloors K p) (K : Int)

/-- Deficit error of the four raw floors. -/
def tangentE1 (K D : Nat) (p : Fin 4 → Real) : Int :=
  tangentE1Raw (tangentRawFloors K p) (D : Int)

/-- The first floor-rounding correction. -/
def tangentC0 (K D : Nat) (p : Fin 4 → Real) : Int :=
  tangentC0Raw (tangentRawFloors K p) (K : Int) (D : Int)

/-- The second floor-rounding correction. -/
def tangentC1 (K D : Nat) (p : Fin 4 → Real) : Int :=
  tangentC1Raw (tangentRawFloors K p) (K : Int) (D : Int)

/-- The corrected four-coordinate profile, still represented in `Int`. -/
def tangentCorrectedInt (K D : Nat) (p : Fin 4 → Real) : Fin 4 → Int :=
  tangentCorrectedRaw (tangentRawFloors K p) (K : Int) (D : Int)

/-- The corrected four-coordinate profile as natural numbers.  Its equality
with `tangentCorrectedInt` is only used after nonnegativity is proved. -/
def tangentCorrectedNat (K D : Nat) (p : Fin 4 → Real) : Fin 4 → Nat :=
  fun i ↦ (tangentCorrectedInt K D p i).toNat

/-- The two prescribed corrections restore both affine constraints exactly.
This is the pure integral tangent identity behind manuscript equation (5.16).
-/
theorem tangent_rounding_integer_conservation
    (a : Fin 4 → Int) (K D : Int) :
    (∑ i, tangentCorrectedRaw a K D i) = K ∧
      (∑ i, tangentDeficit i * tangentCorrectedRaw a K D i) = D := by
  simp [tangentCorrectedRaw, tangentCorrectionRaw, tangentC0Raw, tangentC1Raw,
    tangentE0Raw, tangentE1Raw, tangentDeficit, Fin.sum_univ_succ]
  ring_nf
  simp

end

end Erdos625

end

end Papers.erdos_625
