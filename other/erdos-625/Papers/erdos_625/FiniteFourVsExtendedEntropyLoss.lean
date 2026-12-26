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

public import Papers.erdos_625.FourDeficitGaussianBound
public import Papers.erdos_625.ProfileValueMonotonicityS4
public import Papers.erdos_625.SPlusEntropySupremumDualInterior
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section


/-- The mixed comparison between the exact finite four-size entropy value and
the limiting unrestricted extended entropy value.  This is not a finite-cutoff
`S₊` entropy loss. -/
noncomputable def finiteFourVsExtendedEntropyLoss
    (alpha : ℕ) (target : ℝ) : ℝ :=
  extendedGaussianEntropyValue target -
    ProfileEntropyS4.optimizedValue (fourDeficitScore alpha) target

/-- The mixed finite-four versus limiting-extended entropy loss is
nonnegative on the interior target interval. -/
theorem finiteFourVsExtendedEntropyLoss_nonneg
    (alpha : ℕ) (hAlpha : 5 < alpha) {target : ℝ}
    (hT : target ∈ Set.Ioo (2 : ℝ) 5) :
    0 ≤ finiteFourVsExtendedEntropyLoss alpha target := by
  unfold finiteFourVsExtendedEntropyLoss
  have hFiniteGaussian :
      ProfileEntropyS4.optimizedValue (fourDeficitScore alpha) target ≤
        ProfileEntropyS4.optimizedValue fourGaussianScore target :=
    ProfileEntropyS4.optimizedValue_mono_scores
      (fourDeficitScore alpha) fourGaussianScore hT
      (fourDeficitScore_le_fourGaussianScore alpha hAlpha)
  have hGaussianExtended :
      ProfileEntropyS4.optimizedValue fourGaussianScore target ≤
        extendedGaussianEntropyValue target :=
    fourGaussian_optimizedValue_le_extendedGaussianEntropyValue hT
  linarith

end

end Erdos625

end

end Papers.erdos_625
