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

public import Papers.erdos_625.ColoringProfilePhaseRootCenter
public import Papers.erdos_625.ColoringProfileDeficitTilt
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Set

noncomputable section


/-- The deficit-target corridor gives the corresponding size-coordinate
corridor and forces the phase support endpoint to be at least two. -/
theorem phaseDeficitTarget_domain_coordinates
    {n : ℕ} {k : ℝ}
    (hT : profileDeficitTarget (phaseNat n) (n : ℝ) k ∈
      Ioo (-1 : ℝ) ((phaseNat n : ℝ) - 1)) :
    (n : ℝ) / k ∈
        Ioo (1 : ℝ) ((((phaseNat n) + 1 : ℕ) : ℝ)) ∧
      2 ≤ phaseNat n + 1 := by
  rw [Set.mem_Ioo] at hT
  unfold profileDeficitTarget at hT
  obtain ⟨h1, h2⟩ := hT
  have hpos : (0 : ℝ) < (phaseNat n : ℝ) := by linarith
  have hpn : 0 < phaseNat n := by exact_mod_cast hpos
  refine ⟨?_, ?_⟩
  · rw [Set.mem_Ioo]
    push_cast
    constructor <;> linarith
  · omega

end

end Erdos625

end

end Papers.erdos_625
