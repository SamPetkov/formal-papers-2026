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

public import Papers.erdos_625.Section8ResidualEventToSection9
public import Papers.erdos_625.ConfigurationModelProbability
public import Mathlib.Tactic

/-!
# Section IX: positive-support mass bound

This deterministic lemma converts the strict half-cap condition on every
positive demand cell into a support-cardinality bound. It keeps the literal
natural-number floor `U / 2`, including odd `U` and `U = 0`.

The proof treats the natural-number floor exactly, including boundary cases.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators


/-- Strict half-cap support forces the support-cardinality/cap product below
twice the literal total demand. -/
theorem positiveDemandSupport_card_mul_cap_le_two_total
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (demand : A → B → ℕ) (U : ℕ)
    (hhigh : ∀ a b, demand a b ≠ 0 → U / 2 < demand a b) :
    (positiveDemandSupport demand).card * U ≤ 2 * totalDemand demand := by
  have h_sum : ∑ p ∈ positiveDemandSupport demand, U ≤
      ∑ p ∈ positiveDemandSupport demand, 2 * demand p.1 p.2 := by
    exact Finset.sum_le_sum fun p hp => by
      linarith [Nat.div_add_mod U 2, Nat.mod_lt U two_pos,
        hhigh p.1 p.2 (Finset.mem_filter.mp hp).2]
  calc
    (positiveDemandSupport demand).card * U =
        ∑ p ∈ positiveDemandSupport demand, U := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ positiveDemandSupport demand, 2 * demand p.1 p.2 := h_sum
    _ ≤ 2 * totalDemand demand := by
      simp only [totalDemand, Finset.mul_sum]
      rw [← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Erdos625

end

end Papers.erdos_625
