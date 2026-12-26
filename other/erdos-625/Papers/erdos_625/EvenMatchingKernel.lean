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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

/-!
# Even matrices supported on a matching

An even bipartite edge set supported on a row matching is empty.  This is the
kernel statement needed before restriction to residual edges can be shown
injective in the small-residual branch of Section IX.
-/

/-- Auxiliary definition `BipartiteEvenMatrix` (bipartite even matrix). -/
def BipartiteEvenMatrix {A B : Type*} [Fintype A] [Fintype B]
    (x : A → B → ZMod 2) : Prop :=
  (∀ a, ∑ b, x a b = 0) ∧ (∀ b, ∑ a, x a b = 0)

theorem evenMatrix_eq_zero_of_support_rowMatching
    {A B : Type*} [Fintype A] [Fintype B]
    (x : A → B → ZMod 2) (M : A → B → Prop)
    (heven : BipartiteEvenMatrix x)
    (hmatching : ∀ a b₁ b₂, M a b₁ → M a b₂ → b₁ = b₂)
    (hsupport : ∀ a b, x a b ≠ 0 → M a b) :
    x = 0 := by
  funext a b
  simp only [Pi.zero_apply]
  by_contra hb
  have hrow : ∑ b', x a b' = x a b := by
    refine Finset.sum_eq_single b ?_ ?_
    · intro b' _ hne
      by_contra hb'
      exact hne (hmatching a b' b (hsupport a b' hb') (hsupport a b hb))
    · intro hmem
      exact absurd (Finset.mem_univ b) hmem
  have hzero := heven.1 a
  rw [hrow] at hzero
  exact hb hzero

end Erdos625

end

end Papers.erdos_625
