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

public import Papers.erdos_625.ColoringProfileDualOptimalValue
public import Papers.erdos_625.Phase

/-!
# The selected phase/profile objective

This small adapter packages the phase entropy term together with the attained
finite profile optimum.  It identifies that package with the selected dual
core which occurs in the logarithmic first-moment reduction.  No asymptotic
estimate, root statement, or chromatic tail conclusion is supplied here.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- The phase entropy term plus the attained finite profile optimum at a real
part count. -/
def profilePhaseObjective (n : ℕ) (parts : ℝ) : ℝ :=
  ((phaseNat n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) +
    profileDualOptimalValue (phaseNat n + 1) (n : ℝ) parts

/-- At nonzero part count, the phase/profile objective is exactly the
phase-and-dual core evaluated at its selected tilt. -/
theorem profilePhaseObjective_eq_selected_core
    (n : ℕ) {parts : ℝ} (hparts : parts ≠ 0) :
    profilePhaseObjective n parts =
      ((phaseNat n + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) +
        profileDualUpper (phaseNat n + 1) (n : ℝ) parts
          (profileDualTilt (phaseNat n + 1) ((n : ℝ) / parts)) := by
  unfold profilePhaseObjective
  rw [profileDualOptimalValue_eq_profileDualUpper (phaseNat n + 1) hparts]


end

end Erdos625

end

end Papers.erdos_625
