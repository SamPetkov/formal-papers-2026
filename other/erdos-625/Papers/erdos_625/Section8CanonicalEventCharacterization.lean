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

public import Papers.erdos_625.Section8CanonicalEventResidual

/-!
# Section 8: canonical-event characterization

This names the event-level form of the existing exact support/cap
characterization for a full configuration matching.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

/-- A matching has the prescribed canonical high-demand table exactly when it
equals that table on its nonzero support and is half-capped off the support. -/
theorem mem_canonicalDemandEvent_iff_exact_support_and_capped_off
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (demand : A → B → ℕ) (row : A → ℕ) (col : B → ℕ) (U : ℕ)
    (hhigh : ∀ a b, demand a b ≠ 0 → U / 2 < demand a b)
    (matching : ConfigurationMatching row col) :
    matching ∈ canonicalDemandEvent demand row col U ↔
      (∀ a b, demand a b ≠ 0 →
        configurationCellCount matching a b = demand a b) ∧
      (∀ a b, demand a b = 0 →
        configurationCellCount matching a b ≤ U / 2) := by
  exact canonicalHighDemand_eq_iff_exact_support_and_capped_off
    (configurationCellCount matching) demand U hhigh


end Erdos625

end

end Papers.erdos_625
