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

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

/-!
# Product of local sign rewards

This module isolates the finite exponent arithmetic in the local part of the
signed overlap reward.  It does not include the component-sign factor or the
global second-moment assembly.
-/

/-- Auxiliary definition `localSignRewardNat` (local sign reward nat). -/
def localSignRewardNat (x : ℕ) : ℕ :=
  if 3 ≤ x then 2 ^ (x.choose 2 - 1) else 1

theorem prod_localSignRewardNat_eq_pow
    {E : Type*}
    (S : Finset E) (r : E → ℕ)
    (hlarge : ∀ e ∈ S, 3 ≤ r e) :
    (∏ e ∈ S, localSignRewardNat (r e)) =
      2 ^ ((∑ e ∈ S, (r e).choose 2) - S.card) := by
  have hone : ∀ e ∈ S, 1 ≤ (r e).choose 2 := by
    intro e he
    have h3 : (3 : ℕ).choose 2 ≤ (r e).choose 2 :=
      Nat.choose_le_choose 2 (hlarge e he)
    have : (3 : ℕ).choose 2 = 3 := by decide
    omega
  have hprod :
      (∏ e ∈ S, localSignRewardNat (r e)) =
        ∏ e ∈ S, 2 ^ ((r e).choose 2 - 1) := by
    refine Finset.prod_congr rfl ?_
    intro e he
    simp only [localSignRewardNat, ite_eq_left (hlarge e he)]
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsub := Finset.sum_tsub_distrib (s := S)
    (f := fun e => (r e).choose 2) (g := fun _ => 1) hone
  rw [hsub]
  simp

end Erdos625

end

end Papers.erdos_625
