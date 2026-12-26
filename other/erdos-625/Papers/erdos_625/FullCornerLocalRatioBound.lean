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
public import Mathlib.Tactic

/-!
# Finite full-corner local-ratio bound

This is the exact finite induction used at the full corner of Section VII.
It assumes the ratio bound only along coordinate prefixes of the particular
residual profile; it does not assume or prove the later midpoint asymptotics.

The induction is stated directly at the finite level needed downstream.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section


variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Finite full-corner induction.  It is enough to check the exact ratio
from (7.6) along the coordinate prefixes of the particular residual profile
`h`; a global ratio bound on every subprofile of `k` would be unnecessarily
strong and is not what the full-corner argument establishes. -/
theorem fullCornerWeight_le_one_of_local_ratio
    (u k h : I → ℕ)
    (hprofile : IsPartialSubprofile k h)
    (hlocal : ∀ g i, IsPartialSubprofile h g → g i < h i →
      fullCornerWeight u k (incrementProfile g i) /
          fullCornerWeight u k g ≤ 1) :
    fullCornerWeight u k h ≤ 1 := by
  generalize hm : ∑ i, h i = m
  induction m using Nat.strong_induction_on generalizing h with
  | ind m ih =>
  by_cases h_zero : ∀ i, h i = 0
  · simpa [show h = fun _ ↦ 0 from funext h_zero,
      fullCornerWeight, residualMarkingCount, completeSignedFirstMoment,
      partialSignedFirstMoment, selectedVertexMass, selectedBlockCount,
      selectedInternalEdgeCount, partialProfileFactorialProduct] using
        div_self_le_one _
  · obtain ⟨i, hi⟩ : ∃ i, h i > 0 := by
      push Not at h_zero
      exact h_zero.imp fun i hi ↦ Nat.pos_of_ne_zero hi
    obtain ⟨g, hg⟩ : ∃ g : I → ℕ,
        IsPartialSubprofile h g ∧ g i < h i ∧ incrementProfile g i = h := by
      refine ⟨fun j ↦ if j = i then h i - 1 else h j, ?_, ?_, ?_⟩
      · intro j; dsimp; grind
      · simpa using hi
      · funext j; simp only [incrementProfile]; grind
    have h_ind : fullCornerWeight u k g ≤ 1 := by
      apply ih (∑ i, g i)
      · rw [← hm]
        refine Finset.sum_lt_sum (fun i _ ↦ hg.1 i) ?_
        exact ⟨i, Finset.mem_univ _, hg.2.1⟩
      · exact fun j ↦ le_trans (hg.1 j) (hprofile j)
      · exact fun g' i hg' hg'' ↦
          hlocal g' i (fun j ↦ le_trans (hg' j) (hg.1 j))
            (lt_of_lt_of_le hg'' (hg.1 i))
      · rfl
    have h_pos : 0 < fullCornerWeight u k g := by
      apply fullCornerWeight_pos
      exact fun j ↦ le_trans (hg.1 j) (hprofile j)
    have hstep := hlocal g i hg.1 hg.2.1
    rw [hg.2.2, div_le_iff₀ h_pos] at hstep
    linarith

end

end Erdos625

end

end Papers.erdos_625
