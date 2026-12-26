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

public import Papers.erdos_625.Section13GlobalFixedOffsetSeed
public import Papers.erdos_625.Section10_11UniformSeedRootFinal
public import Papers.erdos_625.Section11ConcreteChromaticLowerTail
public import Papers.erdos_625.Section8FixedOffsetPhaseInputs

/-!
# Section XV: final Erdős 625 instantiation

This module supplies the concrete seed, chromatic tail, rounding budget, and
root corridor to the final theorem. No quantitative hypothesis remains.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal Topology

noncomputable section

/-- Erdős Problem 625: the manuscript-scale chromatic/cochromatic gap event
has probability tending to one along the full sequence. -/
theorem erdos625 : Erdos625Statement := by
  obtain ⟨Lambda, hLambdaNonneg, hLambdaSmall, hSeed⟩ :=
    exists_phaseCochromaticFixedOffset_real_seed
  refine erdos625Statement_of_uniform_seed_and_root
    phaseChromaticLowerIndex phaseCochromaticFixedOffsetIndex
    Lambda fixedOffsetRoundingBudget
    hLambdaNonneg hLambdaSmall hSeed
    randomGraphMeasure_chromaticNumberAtMost_phaseChromaticLowerIndex_tendsto_zero
    fixedOffset_rounding_budget_spec.1 ?_
  obtain ⟨c, hc, hgap⟩ :=
    exists_eventually_concrete_phase_fixedOffset_root_gap
  refine ⟨c, ?_, hgap⟩
  simpa only [gapConstant, q] using hc


end


end Erdos625

end

end Papers.erdos_625
