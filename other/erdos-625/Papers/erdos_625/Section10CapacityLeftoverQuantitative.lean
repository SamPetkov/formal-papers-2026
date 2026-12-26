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

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Section 10: quantitative capacity/leftover intersection

This module records the elementary quantitative probability seam used when a
capacity event and the simultaneous leftover-colouring event are combined.
No independence hypothesis is needed: failure of their common consequence is
contained in the union of the two failure events.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open MeasureTheory Set

/-- If two success events together imply `Good`, then the failure probability
of `Good` is at most the sum of their two failure-probability bounds. -/
theorem failure_probability_le_add_of_two_success_events
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (A B Good : Set Ω)
    (_hAmeas : MeasurableSet A) (_hBmeas : MeasurableSet B)
    (hInter : A ∩ B ⊆ Good)
    (delta epsilon : ℝ)
    (hA : mu.real Aᶜ ≤ delta)
    (hB : mu.real Bᶜ ≤ epsilon) :
    mu.real Goodᶜ ≤ delta + epsilon := by
  have hcompl : Goodᶜ ⊆ Aᶜ ∪ Bᶜ := by
    simpa only [compl_inter] using Set.compl_subset_compl.mpr hInter
  calc
    mu.real Goodᶜ ≤ mu.real (Aᶜ ∪ Bᶜ) := measureReal_mono hcompl
    _ ≤ mu.real Aᶜ + mu.real Bᶜ := measureReal_union_le _ _
    _ ≤ delta + epsilon := add_le_add hA hB


end Erdos625

end

end Papers.erdos_625
