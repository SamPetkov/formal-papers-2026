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

public import Papers.borsuk_d6_d8.CovarianceLemma
public import Papers.borsuk_d6_d8.LowerLayer
public import Papers.borsuk_d6_d8.Cones
public import Papers.borsuk_d6_d8.MainTheorems
public import Papers.borsuk_d6_d8.JungContact
public import Papers.borsuk_d6_d8.PartitionMetric

/-!
# Quantitative Borsuk partitions in dimensions six and eight

These conclusions concern the nonempty parts of an exact partition. Each
hypothesis refers only to the initial set. The diameter need not be attained.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

/-- Any bounded set of positive diameter in dimension six admits a partition
into at most 27 nonempty parts with the stated quantitative contraction. -/
theorem borsuk_six_partition
    (K : Set (EuclideanSpace ℝ (Fin 6))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 6))),
      P.card ≤ 27 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 6)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 6)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ≤ Real.sqrt (9999 / 10000) * Metric.diam K ∧
        Metric.diam A < Metric.diam K :=
  metric_partition_of_cover K hK hD (borsuk_six hD)

/-- Any bounded set of positive diameter in dimension eight admits a partition
into at most 79 nonempty parts with the stated quantitative contraction. -/
theorem borsuk_eight_partition
    (K : Set (EuclideanSpace ℝ (Fin 8))) (hK : Bornology.IsBounded K) (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin 8))),
      P.card ≤ 79 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin 8)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin 8)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ≤ Real.sqrt (9999 / 10000) * Metric.diam K ∧
        Metric.diam A < Metric.diam K :=
  metric_partition_of_cover K hK hD (borsuk_eight hD)

end BorsukCov

end

end Papers.borsuk_d6_d8
