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

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section


theorem fourEndpoint_rowAssignment_product_expansion
    {R : Type*} [CommSemiring R]
    (r : Fin 4 → Nat) (q : Fin 4 → Fin 4 → R) :
    (∑ f : ((i : Fin 4) → Fin (r i) → Fin 4),
      ∏ i : Fin 4, ∏ x : Fin (r i), q i (f i x)) =
    ∏ i : Fin 4, (∑ j : Fin 4, q i j) ^ r i := by
  simp_rw [Fintype.sum_pow]
  rw [Fintype.prod_sum]

end

end Erdos625

end

end Papers.erdos_625
