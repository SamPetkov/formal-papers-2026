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

public import Papers.erdos_625.Section10UniformAmplificationSpecialization
public import Papers.erdos_625.Section11ChromaticTailAdapter
public import Papers.erdos_625.Section11ThresholdFinalAssembly
public import Mathlib.Tactic

/-!
# Sections X--XI: uniform seed/root final wrapper

The substantive seed, chromatic at-most tail, and root separation remain
explicit hypotheses.  This module composes the proved amplification and
event-assembly theorems.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal Topology

noncomputable section

/-- A concrete nonnegative little-o cocolouring seed, a probability-zero
chromatic at-most tail, and the explicit root corridor imply the final target
through uniform amplification at the manuscript scales. -/
theorem erdos625Statement_of_uniform_seed_and_root
    (kChi kCo : Nat -> Nat) (Lambda rho : Nat -> Real)
    (hLambdaNonneg : ∀ᶠ n in atTop, 0 ≤ Lambda n)
    (hLambdaSmall : Lambda =o[atTop] amplificationBase)
    (hSeed : ∀ᶠ n in atTop,
      Real.exp (-Lambda n) ≤
        (randomGraphMeasure n).real {G | CoColorable G (kCo n)})
    (hChromaticAtMost : Tendsto
      (fun n => randomGraphMeasure n
        {G : LabeledGraph n | chromaticNumberNat G ≤ kChi n})
      atTop (nhds 0))
    (hrho : Tendsto rho atTop (nhds 0))
    (hroot : ∃ c : ℝ,
      gapConstant < c ∧
      ∀ᶠ n in atTop,
        (c - rho n) * baseScale n ≤
          (kChi n : ℝ) - (kCo n : ℝ)) :
    Erdos625Statement := by
  obtain ⟨C, epsilon, hC, hEpsilon, hEpsilonNonneg, hUniform⟩ :=
    exists_uniform_cochromatic_amplification_at_manuscript_scales
  have hAmplification :=
    hUniform kCo Lambda hLambdaNonneg hLambdaSmall hSeed
  let a : ℕ → ℝ := fun n =>
    uniformAmplificationError C n (Lambda n) (amplificationRadius n)
  have haGap : a =o[atTop] gapBase := by
    simpa only [a] using hAmplification.1
  have haBase : a =o[atTop] baseScale := by
    change a =o[atTop]
      (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
    change a =o[atTop]
      (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 3) at haGap
    exact haGap
  have hGapThreshold : ∀ᶠ n in atTop,
      gapScale n ≤
        ((kChi n + 1 : ℕ) : ℝ) - ((kCo n : ℝ) + a n) := by
    exact eventually_explicit_gap_threshold
      kChi kCo a rho hrho haBase hroot
  have hCochromaticTail : Tendsto
      (fun n => randomGraphMeasure n
        (cochromaticUpperEvent n (kCo n) (a n)))
      atTop (nhds 1) := by
    simpa only [a] using hAmplification.2
  have hChromaticTail :=
    chromaticLowerEvent_probability_tendsto_one_of_atMost_tendsto_zero
      kChi hChromaticAtMost
  exact erdos625Statement_of_chromatic_cochromatic_thresholds
    kChi kCo a hChromaticTail hCochromaticTail hGapThreshold


end


end Erdos625

end

end Papers.erdos_625
