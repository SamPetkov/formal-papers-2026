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

public import Papers.erdos_625.Section10CoColorablePaleyZygmundSeed

/-!
# Section X: logarithmic seed adapter

This module converts the displayed logarithmic lower bound for a
strictly positive real seed probability into the exponential seed inequality
used by the uniform amplification theorem. It intentionally supplies no
probabilistic or Section IX input.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter
open scoped Topology

/-- Along the full natural-number sequence, an eventual logarithmic lower
bound for a strictly positive real seed probability implies the corresponding
exponential lower bound. -/
theorem eventually_exp_neg_le_of_eventually_neg_le_log
    (Lambda p : Nat -> Real)
    (hpos : ∀ᶠ n in atTop, 0 < p n)
    (hlog : ∀ᶠ n in atTop, -Lambda n ≤ Real.log (p n)) :
    ∀ᶠ n in atTop, Real.exp (-Lambda n) ≤ p n := by
  filter_upwards [hpos, hlog] with n hn hn'
  exact (Real.exp_le_exp.mpr hn').trans_eq (Real.exp_log hn)


end Erdos625

end

end Papers.erdos_625
