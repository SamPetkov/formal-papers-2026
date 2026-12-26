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

public import Papers.erdos_625.Section11ChromaticLowerTailBridge
public import Papers.erdos_625.Section11EventAssembly
public import Mathlib.Tactic

/-!
# Section XI: graph-specific chromatic-tail adapter

This module specializes the generic strict-lower-tail complement lemma
to the actual random-graph chromatic number and Section XI event.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- A probability-zero upper bound for the actual chromatic at-most event is
exactly the probability-one strict chromatic lower event used in Section XI.
-/
theorem chromaticLowerEvent_probability_tendsto_one_of_atMost_tendsto_zero
    (kChi : Nat -> Nat)
    (hAtMost : Tendsto
      (fun n => randomGraphMeasure n
        {G : LabeledGraph n | chromaticNumberNat G ≤ kChi n})
      atTop (nhds 0)) :
    Tendsto
      (fun n => randomGraphMeasure n (chromaticLowerEvent n (kChi n)))
      atTop (nhds 1) := by
  simpa only [chromaticLowerEvent] using
    (strictLower_probability_tendsto_one_of_atMost_tendsto_zero
      (Ω := fun n => LabeledGraph n)
      (mu := fun n => randomGraphMeasure n)
      (X := fun _ G => chromaticNumberNat G)
      (k := kChi)
      (hMeas := fun _ => Set.toFinite _ |>.measurableSet)
      hAtMost)


end Erdos625

end

end Papers.erdos_625
