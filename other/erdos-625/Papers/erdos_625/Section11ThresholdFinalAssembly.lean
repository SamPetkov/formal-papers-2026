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

public import Papers.erdos_625.Section11AsymptoticAssembly
public import Mathlib.Tactic

/-!
# Section XI: two-tail threshold assembly

This module closes the generic final event seam.  Both probability-one
tails and the exact eventual threshold separation remain explicit inputs.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Two probability-one threshold events and the exact Section XI separation
imply the formal Erdős 625 target. -/
theorem erdos625Statement_of_chromatic_cochromatic_thresholds
    (kChi kCo : Nat -> Nat) (a : Nat -> Real)
    (hChromaticTail : Tendsto
      (fun n => randomGraphMeasure n (chromaticLowerEvent n (kChi n)))
      atTop (nhds 1))
    (hCochromaticTail : Tendsto
      (fun n => randomGraphMeasure n
        (cochromaticUpperEvent n (kCo n) (a n)))
      atTop (nhds 1))
    (hGapThreshold : ∀ᶠ n in atTop,
      gapScale n ≤
        (((kChi n) + 1 : Nat) : Real) - ((kCo n : Real) + a n)) :
    Erdos625Statement := by
  have hThresholdIntersection : Tendsto
      (fun n => randomGraphMeasure n
        (chromaticLowerEvent n (kChi n) ∩
          cochromaticUpperEvent n (kCo n) (a n)))
      atTop (nhds 1) :=
    tendsto_measure_inter_one randomGraphMeasure
      (fun n => chromaticLowerEvent n (kChi n))
      (fun n => cochromaticUpperEvent n (kCo n) (a n))
      (fun n => Set.toFinite
        (chromaticLowerEvent n (kChi n)) |>.measurableSet)
      (fun n => Set.toFinite
        (cochromaticUpperEvent n (kCo n) (a n)) |>.measurableSet)
      hChromaticTail hCochromaticTail
  unfold Erdos625Statement
  change Tendsto (fun n => randomGraphMeasure n (gapEvent n))
    atTop (nhds 1)
  apply tendsto_measure_one_of_eventually_subset randomGraphMeasure
    (fun n => chromaticLowerEvent n (kChi n) ∩
      cochromaticUpperEvent n (kCo n) (a n))
    gapEvent hThresholdIntersection
  filter_upwards [hGapThreshold] with n hThreshold
  exact thresholdIntersection_subset_gapEvent hThreshold


end Erdos625

end

end Papers.erdos_625
