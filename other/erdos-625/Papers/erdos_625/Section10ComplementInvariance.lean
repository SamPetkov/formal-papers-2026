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

public import Papers.erdos_625.Target
public import Mathlib.Tactic

/-!
# Section X: complement invariance of the half-random graph law

Complementation is a measure-preserving involution of the finite labelled
`G(n, 1/2)` sample space.  This is only a symmetry of the ambient law; it does
not establish the fixed-induced-subgraph restriction law or any simultaneous
quarter-density event.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Complementation preserves the labelled `G(n, 1/2)` law exactly. -/
theorem randomGraphMeasure_map_compl (n : ℕ) :
    (randomGraphMeasure n).map (fun G : LabeledGraph n => Gᶜ) =
      randomGraphMeasure n := by
  classical
  apply Measure.ext_of_singleton
  intro G
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton G)]
  have hpre :
      (fun H : LabeledGraph n => Hᶜ) ⁻¹' ({G} : Set (LabeledGraph n)) =
        {Gᶜ} := by
    ext H
    constructor <;> intro h
    · rw [← h]
      simp
    · rw [h]
      simp
  rw [hpre, randomGraphMeasure_singleton_uniform,
    randomGraphMeasure_singleton_uniform]


end

end Erdos625

end

end Papers.erdos_625
