module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Quantitative Borsuk Partitions in Dimensions Six and Eight
via Contact-Point Covariance",
Hexagon 2612.02355v1 (2026), https://hexagonmath.org/2612.02355v1, CC BY 4.0.
Adapted from
https://github.com/SamPetkov/borsuk-d6-d8-lean/tree/ba2728ae552a4087ca613e52076ebb5a2dbf3526
-/

public import Papers.borsuk_d6_d8.Assembly
public import Papers.borsuk_d6_d8.Section7Metric

/-!
# Section 7 Metric-Partition Bridge

Connects the Section 7 assembled cover (`Assembly`) with the metric-partition helper
(`Section7Metric`).
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

/-- Sufficient radius inequalities yield an exact partition for an arbitrary
horizontal cover satisfying the angular bound. -/
theorem partition_of_sweep {k M : ℕ} {μ : ℝ} (sweep : Sweep (k + 1) μ)
    (C : Fin M → Set (EuclideanSpace ℝ (Fin k))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -μ * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin (k + 1)))) (hK : Bornology.IsBounded K)
    (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin (k + 1)))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin (k + 1))))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin (k + 1))))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K :=
  metric_sweep (μ := μ) (sweep_cover (M := M) sweep) C hc ha K hK hD

end BorsukCov

end

end Papers.borsuk_d6_d8
