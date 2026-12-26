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

public import Papers.erdos_625.Section10QuarterDensityLift
public import Papers.erdos_625.Section10QuarterDensityLimit
public import Mathlib.Tactic

/-!
# Section X: high-probability all-larger quarter-density event

This module packages the proved literal cutoff event, its probability-one
limit, and its deterministic larger-subset lift into one event whose
probability tends to one.  It does not construct a clique chain, transfer a
complement clique to an independent set, or invoke greedy colouring.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

/-- The event on which every vertex subset at least as large as the cutoff is
quarter-dense in the complement graph. -/
def cutoffComplementAllLargerQuarterDenseEvent (n : ℕ) : Set (LabeledGraph n) :=
  {G | ∀ S : Finset (Fin n), quarterDensityCutoff n ≤ S.card →
    QuarterDenseOn Gᶜ S}

/-- Once the cutoff is at least two, the literal cutoff event is contained in
the all-larger quarter-density event. -/
theorem cutoffComplementQuarterDensityEvent_subset_allLargerQuarterDenseEvent
    (n : ℕ) (hcutoff : 2 ≤ quarterDensityCutoff n) :
    cutoffComplementQuarterDensityEvent n ⊆
      cutoffComplementAllLargerQuarterDenseEvent n := by
  intro G hG S hS
  exact cutoffComplementQuarterDensityEvent_quarterDense_all_larger n G hG
    hcutoff S hS

/-- The all-larger complement quarter-density event has probability tending to
one along the full natural sequence. -/
theorem cutoffComplementAllLargerQuarterDenseEvent_probability_tendsto_one :
    Tendsto
      (fun n ↦ randomGraphMeasure n
        (cutoffComplementAllLargerQuarterDenseEvent n))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    cutoffComplementQuarterDensityEvent_probability_tendsto_one
    tendsto_const_nhds ?_ ?_
  · filter_upwards [quarterDensityCutoff_tendsto_atTop.eventually_ge_atTop 2]
      with n hn
    exact measure_mono
      (cutoffComplementQuarterDensityEvent_subset_allLargerQuarterDenseEvent n hn)
  · exact Filter.Eventually.of_forall fun n ↦ by
      calc
        randomGraphMeasure n (cutoffComplementAllLargerQuarterDenseEvent n) ≤
            randomGraphMeasure n Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ


end

end Erdos625

end

end Papers.erdos_625
