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

public import Papers.erdos_625.Section9MidpointSecondMomentSeed
public import Papers.erdos_625.Section6SignedPaleyZygmundSeed
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

theorem eventually_signedProfile_real_seed_of_midpointCanonicalPolymer_bound
    (b U : Nat → Nat)
    (k : (n : Nat) → ColoringProfile (b n))
    (row0 : (n : Nat) → OrderedProfilePartition n (k n))
    (Lambda : Nat → Real)
    (hU : ∀ n, 2 ≤ U n)
    (hcap : ∀ n (a : ProfileBlockIndex (k n)),
      profileBlockMargin (k n) a ≤ U n)
    (hpolymer : ∀ᶠ n in atTop,
      midpointCanonicalPolymerSum (row0 n) (U n) ≤
        ENNReal.ofReal (Real.exp (Lambda n))) :
    ∀ᶠ n in atTop,
      Real.exp (-Lambda n) ≤
        (randomGraphMeasure n).real
          {G | CoColorable G (ColoringProfile.partCount (k n))} := by
  filter_upwards [hpolymer] with n hn
  apply signedProfile_real_seed_of_tableSum_bound (row0 n) (Lambda n)
  rw [← normalizedSignedProfileSecondMoment_eq_tableSum (row0 n)]
  exact normalizedSignedProfileSecondMoment_le_exp_of_polymerSum
    (row0 n) (U n) (hU n) (Lambda n) (hcap n) hn


end

end Erdos625

end

end Papers.erdos_625
