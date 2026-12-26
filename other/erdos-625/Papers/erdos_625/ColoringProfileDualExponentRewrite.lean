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

public import Papers.erdos_625.ColoringProfileDualAsymptotic

/-!
# Exact exponent normalization for the coloring-profile dual bound

This is an algebraic rewrite only. It does not claim that the resulting
exponent tends to `-∞`; that analytic estimate remains a separate obligation.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- The polynomial prefactor in the finite profile-dual bound can be absorbed
exactly into the exponential. The base `n + 1` is strictly positive, so this
does not need an eventual or asymptotic side condition. -/
theorem coloringProfileDualExponentRewrite
    (n b : ℕ) (L : ℝ) :
    ENNReal.ofReal (((n : ℝ) + 1) ^ b) * ENNReal.ofReal (Real.exp L) =
      ENNReal.ofReal
        (Real.exp ((b : ℝ) * Real.log ((n : ℝ) + 1) + L)) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [← ENNReal.ofReal_mul (le_of_lt (pow_pos hpos b))]
  congr 1
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hpos]


end

end Erdos625

end

end Papers.erdos_625
