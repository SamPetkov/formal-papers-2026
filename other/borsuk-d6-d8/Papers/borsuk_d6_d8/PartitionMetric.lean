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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Disjointed
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Disjoint partitions with a quantitative diameter contraction

Start with a coordinate cover, intersect with the given set, assign each point to the
first available cell and remove all empty cells. The final claims use the metric on
Euclidean space, where the ambient distance is the Euclidean norm.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

/-- The factor on distances is the square root of the factor on squared distances. -/
theorem contraction_lt : Real.sqrt (9999 / 10000) < 19999 / 20000 :=
  (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 19999 / 20000)).2 (by norm_num)

private lemma coord_dist_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (∑ i, (x i - y i) ^ 2) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

/-- A cover of bounded coordinate diameter gives a genuine metric partition. -/
theorem metric_partition_of_cover {d n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : Bornology.IsBounded K)
    (hD : 0 < Metric.diam K)
    (cover : ∀ S : Set (Fin d → ℝ),
      (∀ x ∈ S, ∀ y ∈ S, (∑ j, (x j - y j) ^ 2) ≤ Metric.diam K ^ 2) →
      ∃ c : Fin n → Set (Fin d → ℝ), (∀ x ∈ S, ∃ i, x ∈ c i) ∧
        ∀ i, ∀ x ∈ c i, ∀ y ∈ c i, (∑ j, (x j - y j) ^ 2) ≤
          9999 / 10000 * Metric.diam K ^ 2) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin d))),
      P.card ≤ n ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin d)))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin d)))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ≤ Real.sqrt (9999 / 10000) * Metric.diam K ∧
        Metric.diam A < Metric.diam K := by
  classical
  let coord : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun x j => x j
  have bound : ∀ x ∈ coord '' K, ∀ y ∈ coord '' K,
      (∑ j, (x j - y j) ^ 2) ≤ Metric.diam K ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (coord_dist_sq x y).trans_le
      ((sq_le_sq₀ dist_nonneg hD.le).2 (Metric.dist_le_diam_of_mem hK hx hy))
  obtain ⟨c, hc, hdiam⟩ := cover (coord '' K) bound
  let f : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun i => K ∩ coord ⁻¹' c i
  have hu : ⋃ i, disjointed f i = K := by
    rw [iUnion_disjointed]
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hx
      obtain ⟨i, hi⟩ := hc (coord x) ⟨x, hx, rfl⟩
      exact ⟨i, hx, hi⟩
  let P := (Finset.univ.image (disjointed f)).filter Set.Nonempty
  have cell {A : Set (EuclideanSpace ℝ (Fin d))} (ha : A ∈ P) :
      ∃ i, disjointed f i = A := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    exact ⟨i, hi⟩
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
      (by rw [Finset.card_univ, Fintype.card_fin]))
  · ext x
    rw [Set.mem_sUnion, ← hu, Set.mem_iUnion]
    constructor
    · rintro ⟨A, ha, hx⟩
      obtain ⟨i, rfl⟩ := cell ha
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨disjointed f i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ⟨x, hx⟩⟩, hx⟩
  · intro A ha B hb hne
    obtain ⟨i, hi⟩ := cell ha
    obtain ⟨j, hj⟩ := cell hb
    subst A B
    exact disjoint_disjointed f (fun hij => hne (congrArg (disjointed f) hij))
  · intro A ha
    refine ⟨(Finset.mem_filter.mp ha).2, ?_⟩
    obtain ⟨i, rfl⟩ := cell ha
    have nonneg := mul_nonneg (Real.sqrt_nonneg (9999 / 10000)) hD.le
    have hpart : Metric.diam (disjointed f i) ≤ Real.sqrt (9999 / 10000) * Metric.diam K := by
      apply Metric.diam_le_of_forall_dist_le nonneg
      intro x hx y hy
      apply (sq_le_sq₀ dist_nonneg nonneg).1
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9999 / 10000), ← coord_dist_sq]
      exact hdiam i (coord x) ((disjointed_subset f i) hx).2
        (coord y) ((disjointed_subset f i) hy).2
    have hlt : Real.sqrt (9999 / 10000) < 1 := contraction_lt.trans (by norm_num)
    exact ⟨hpart, hpart.trans_lt (mul_lt_of_lt_one_left hD hlt)⟩

end BorsukCov

end

end Papers.borsuk_d6_d8
