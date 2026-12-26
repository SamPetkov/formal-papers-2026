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

public import Papers.erdos_625.ColoringProfileDeficitScoreBounds

/-!
# Fixed-deficit convergence of the factorial correction

This module proves that the exact descending-factorial correction in the
deficit-coordinate score vanishes when the deficit is fixed and the ambient
class size tends to infinity.  Values below the finite threshold needed for
the product rewrite are discarded by eventual equality at `Filter.atTop`.
-/

namespace Papers.erdos_625

@[expose] public section

open Filter
open scoped Topology

namespace Erdos625

/-- For every fixed deficit, the logarithmic descending-factorial correction
vanishes as the ambient class size grows. -/
theorem tendsto_log_descFactorial_sub_mul_log (d : ℕ) :
    Tendsto
      (fun a : ℕ ↦
        Real.log (a.descFactorial d : ℝ) -
          (d : ℝ) * Real.log (a : ℝ))
      atTop (𝓝 0) := by
  have h_log_prod :
      ∀ a ≥ d,
        Real.log (Nat.descFactorial a d) =
          ∑ i ∈ Finset.range d, Real.log (a - i) := by
    intro a ha
    rw [← Real.log_prod]
    · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact congr_arg Real.log <|
        Finset.prod_congr rfl fun x hx =>
          Nat.cast_sub (by linarith [Finset.mem_range.mp hx])
    · intro i hi
      exact sub_ne_zero.mpr (by
        have : i < a := lt_of_lt_of_le (Finset.mem_range.mp hi) ha
        exact_mod_cast this.ne')
  have h_log_diff :
      ∀ a ≥ d + 1,
        ∑ i ∈ Finset.range d, (Real.log (a - i) - Real.log a) =
          ∑ i ∈ Finset.range d, Real.log (1 - i / (a : ℝ)) := by
    intro a ha
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [one_sub_div (by
      norm_cast
      linarith [Finset.mem_range.mp hi])]
    rw [Real.log_div] <;>
      norm_num <;>
      linarith [Finset.mem_range.mp hi,
        show (a : ℝ) ≥ i + 1 by
          norm_cast
          linarith [Finset.mem_range.mp hi]]
  have h_log_zero :
      Tendsto
        (fun a : ℕ => ∑ i ∈ Finset.range d, Real.log (1 - i / (a : ℝ)))
        atTop (nhds 0) := by
    exact le_trans
      (tendsto_finsetSum _ fun i _ =>
        Tendsto.log
          (tendsto_const_nhds.sub <|
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          (by norm_num))
      (by norm_num)
  exact h_log_zero.congr' (by
    filter_upwards [eventually_ge_atTop (d + 1)] with a ha
    rw [← h_log_diff a ha, Finset.sum_sub_distrib,
      h_log_prod a (by linarith)]
    simp +decide)

end Erdos625

end

end Papers.erdos_625
