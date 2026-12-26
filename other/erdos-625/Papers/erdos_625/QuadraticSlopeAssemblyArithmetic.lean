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

public import Papers.erdos_625.PhaseEstimates
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625


/--
Three errors bounded by one sixteenth of the positive `q`-quadratic scale
leave at least one quarter of that quadratic scale in the main term.
-/
theorem quadraticMain_sub_three_errors_ge_quarter
    {a selected centerLog factorialError : ℝ}
    (ha : 0 ≤ a)
    (hselected : |selected| ≤ q / 16 * a ^ 2)
    (hcenterLog : |centerLog| ≤ q / 16 * a ^ 2)
    (hfactorialNonneg : 0 ≤ factorialError)
    (hfactorial : factorialError ≤ q / 16 * a ^ 2) :
    q / 4 * a ^ 2 ≤
      q / 2 * a ^ 2 + a + selected - centerLog - factorialError := by
  have hsel := (abs_le.mp hselected).1
  have hcen := (abs_le.mp hcenterLog).2
  nlinarith [q_pos, ha, hsel, hcen, hfactorialNonneg, hfactorial, sq_nonneg a,
    mul_nonneg q_pos.le (sq_nonneg a)]

end Erdos625

end

end Papers.erdos_625
