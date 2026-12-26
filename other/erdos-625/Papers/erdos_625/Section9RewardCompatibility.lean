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

public import Papers.erdos_625.LocalSignReward
public import Papers.erdos_625.Section9CappedFixedFExpansion

/-!
# Section IX: compatibility of the two local reward presentations

The fixed-`F` threshold expansion and the small-residual deterministic bound
were developed from two syntactically different presentations of the same
local reward.  This module records their exact equality.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

/-- The fixed-`F` residual reward is exactly the local sign reward. -/
theorem residualReward_eq_localSignRewardNat (x : ℕ) :
    residualReward x = localSignRewardNat x := by
  by_cases h : x ≤ 2
  · have hnot : ¬ 3 ≤ x := by omega
    simp [residualReward, localSignRewardNat, h, hnot]
  · have hthree : 3 ≤ x := by omega
    simp [residualReward, localSignRewardNat, h, hthree]

/-- Consequently, the threshold increment is the discrete increment of the
local sign reward. -/
theorem residualRewardIncrement_eq_localSignRewardNat_sub (x : ℕ) :
    residualRewardIncrement x =
      localSignRewardNat x - localSignRewardNat (x - 1) := by
  simp only [residualRewardIncrement, residualReward_eq_localSignRewardNat]


end Erdos625

end

end Papers.erdos_625
