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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Generic exponential-tail transport

This module transports a real exponential tail through `ENNReal.ofReal`.
It intentionally contains no phase-specific asymptotic input.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter

/-- If a real exponent tends to `-∞`, then its exponential tends to `0` after
embedding into `ENNReal`. -/
theorem tendsto_ennrealOfReal_exp_atTop_of_tendsto_atBot
    {f : Nat -> Real} (hf : Tendsto f atTop atBot) :
    Tendsto (fun n : Nat => ENNReal.ofReal (Real.exp (f n))) atTop (nhds 0) := by
  change Tendsto (ENNReal.ofReal ∘ Real.exp ∘ f) atTop (nhds 0)
  simpa only [ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hf)

end Erdos625

end

end Papers.erdos_625
