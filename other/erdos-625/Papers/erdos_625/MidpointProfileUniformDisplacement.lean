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

public import Papers.erdos_625.MidpointProfileRoundingCast
public import Papers.erdos_625.MidpointProfileRoundingIntDisplacement

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section


/-- The actual natural midpoint multiplicities remain uniformly within five
of their real optimizer coordinates. -/
theorem midpointMultiplicity_uniform_displacement
    (n alpha K : Nat)
    (h : MidpointRoundingAdmissible n alpha K) :
    ∀ i : Fin 4,
      |((midpointMultiplicity n alpha K i : Nat) : Real) -
          (K : Real) * midpointOptimizer n alpha K i| ≤ (5 : Real) := by
  intro i
  rw [midpointMultiplicity_cast_eq_correctedInt n alpha K h i]
  exact (midpointMultiplicity_count_deficit_intDisplacement n alpha K h).2.2 i

end

end Erdos625

end

end Papers.erdos_625
