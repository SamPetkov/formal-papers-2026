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

public import Papers.erdos_625.Section8EndpointFoundation
public import Mathlib.Tactic

/-!
# Section VIII: endpoint canonical-high bridge

For an endpoint-only physical skeleton, every literal full endpoint cell is
strictly above the endpoint high threshold.  The separate block-matching
conclusion is intentionally not included here.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625


theorem fourEndpoint_endpointOnly_isCanonicalHigh
    (alpha : Nat) (hAlpha : 5 < alpha) (hHigh : 8 < alpha)
    (k : ColoringProfile (alpha + 1))
    (S : UnlabelledTypedSkeleton (profileBlockMargin k) (profileBlockMargin k))
    (hOnly : IsFourEndpointOnlyPhysicalSkeleton alpha hAlpha k S) :
    IsCanonicalHighFourEndpointSkeleton alpha hAlpha k S := by
  refine ⟨hOnly, ?_⟩
  intro ab hab
  simp only [fourEndpointFullPairs, Finset.mem_filter] at hab
  rcases hab with ⟨_, i, j, _, _, hij⟩
  rw [hij]
  fin_cases i <;> fin_cases j <;>
    simp [fourEndpointHighCutoff, fourEndpointOverlapSize, fourEndpointSize,
      fourEndpointCoordinate, fourDeficitCoordinate, fourDeficit] <;> omega

end Erdos625

end

end Papers.erdos_625
