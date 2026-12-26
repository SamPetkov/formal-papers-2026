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

public import Papers.erdos_625.FullCornerWeights
public import Papers.erdos_625.PartialDiagonalDecayReindexing
public import Mathlib.Tactic

/-!
# Exact full-corner sum reindexing

This module records the exact finite reindexing used downstream.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section


variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact finite reindexing of all partial-diagonal weights by complementary
residual profiles.  The full-mass hypothesis is essential: without it,
`partialDiagonalWeight n` uses a different ambient factorial expression than
the complete moment in `fullCornerWeight`. -/
theorem sum_partialDiagonalWeight_fullCorner_eq
    (n : ℕ) (u k : I → ℕ)
    (hfullMass : selectedVertexMass u k = n) :
    ∑ ell ∈ partialSubprofileBox k,
      partialDiagonalWeight n u k ell =
    ∑ h ∈ partialSubprofileBox k,
      fullCornerWeight u k h / completeSignedFirstMoment u k := by
  apply Finset.sum_bij'
    (fun ell _ ↦ complementaryProfile k ell)
    (fun h _ ↦ complementaryProfile k h)
  · intro ell _
    exact mem_partialSubprofileBox.mpr (fun i ↦ Nat.sub_le _ _)
  · intro h _
    exact mem_partialSubprofileBox.mpr (fun i ↦ Nat.sub_le _ _)
  · intro ell hell
    funext i
    exact Nat.sub_sub_self (mem_partialSubprofileBox.mp hell i)
  · intro h hh
    funext i
    exact Nat.sub_sub_self (mem_partialSubprofileBox.mp hh i)
  · intro ell hell
    have hinvolution :
        complementaryProfile k (complementaryProfile k ell) = ell := by
      funext i
      exact Nat.sub_sub_self (mem_partialSubprofileBox.mp hell i)
    simpa only [hinvolution] using
      (partialDiagonalWeight_complement_eq_fullCorner_div
        n u k (complementaryProfile k ell) (fun i ↦ Nat.sub_le _ _) hfullMass)

end

end Erdos625

end

end Papers.erdos_625
