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

public import Papers.erdos_625.MidpointProfileRounding

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators

noncomputable section


/-- Safe transport from the corrected integer count to its natural-number
representation.  The proof deliberately establishes nonnegativity before
using `Int.toNat_of_nonneg`, so no negative count can be silently truncated. -/
theorem midpointMultiplicity_cast_eq_correctedInt
    (n alpha K : Nat)
    (h : MidpointRoundingAdmissible n alpha K)
    (i : Fin 4) :
    ((midpointMultiplicity n alpha K i : Nat) : Real) =
      ((tangentCorrectedInt K (midpointDeficit n alpha K)
          (midpointOptimizer n alpha K) i : Int) : Real) := by
  rcases h with ⟨hAlpha, hK, hn, hTarget, hLower⟩
  have hCountMoment :
      (∑ j : Fin 4,
          (K : Real) * midpointOptimizer n alpha K j) =
            (K : Real) ∧
      (∑ j : Fin 4,
          (tangentDeficit j : Real) *
            ((K : Real) * midpointOptimizer n alpha K j)) =
            (midpointDeficit n alpha K : Real) := by
    constructor
    · calc
        (∑ j : Fin 4,
            (K : Real) * midpointOptimizer n alpha K j) =
            (K : Real) *
              (∑ j : Fin 4, midpointOptimizer n alpha K j) := by
                rw [Finset.mul_sum]
        _ = (K : Real) := by
          rw [midpointOptimizer, ProfileEntropyS4.sum_optimizer]
          ring
    · calc
        (∑ j : Fin 4,
            (tangentDeficit j : Real) *
              ((K : Real) * midpointOptimizer n alpha K j)) =
            (K : Real) *
              (∑ j : Fin 4,
                midpointOptimizer n alpha K j *
                  ProfileEntropyS4.support j) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [← fourDeficit_cast_eq_support]
                    simp only [tangentDeficit, fourDeficit]
                    push_cast
                    ring
        _ = (K : Real) * fourSizeTarget n alpha (K : Real) := by
          rw [midpointOptimizer,
            ProfileEntropyS4.sum_optimizer_mul_support
              (fourDeficitScore alpha) hTarget]
        _ = (midpointDeficit n alpha K : Real) := by
          rw [midpointDeficit,
            deficit_cast_eq_parts_mul_fourSizeTarget n alpha K hK hn]
  have hNonneg :
      (0 : Int) ≤
        tangentCorrectedInt K (midpointDeficit n alpha K)
          (midpointOptimizer n alpha K) i :=
    tangent_corrected_counts_nonnegative_of_fourteen
      K (midpointDeficit n alpha K) (midpointOptimizer n alpha K)
      hCountMoment.1 hCountMoment.2 hLower i
  unfold midpointMultiplicity tangentCorrectedNat
  norm_cast
  exact Int.toNat_of_nonneg hNonneg

end

end Erdos625

end

end Papers.erdos_625
