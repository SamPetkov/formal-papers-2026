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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Disjointed
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Euclidean partitions for the angular tolerance sweep

Pull back each horizontal cell to coordinates. Apply the coordinate theorem,
then intersect the covering cells with the original Euclidean set and keep
each point in its first cell. The quantitative estimate concerns squared
diameters, including when neither diameter is attained.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

private lemma section7_coord_inner {k : ℕ} (u v : Fin k → ℝ) :
    inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k)) (WithLp.toLp 2 v) = dot u v := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, dot]

private lemma section7_coord_norm {k : ℕ} (u : Fin k → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k))‖ = Real.sqrt (normSq u) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, normSq]

private lemma section7_coord_dist_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (∑ i, (x i - y i) ^ 2) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

/-- Convert the coordinate implication for a fixed angular tolerance into
a Euclidean partition theorem. No topological assumption on the cells is used. -/
theorem metric_sweep {k M : ℕ} {μ : ℝ}
    (cover : ∀ C : Fin M → Set (Fin k → ℝ),
      (∀ u, ∃ i, u ∈ C i) →
      (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -μ * Real.sqrt (normSq u) * Real.sqrt (normSq v) ≤ dot u v) →
      ∀ {D : ℝ}, 0 < D → ∀ S : Set (Fin (k + 1) → ℝ),
      (∀ x ∈ S, ∀ y ∈ S, normSq (fun j => x j - y j) ≤ D ^ 2) →
      ∃ c : Fin (M + 1) → Set (Fin (k + 1) → ℝ), (∀ x ∈ S, ∃ i, x ∈ c i) ∧
        ∀ i, ∀ x ∈ c i, ∀ y ∈ c i, normSq (fun j => x j - y j) ≤ (1 - 1 / 1000000) * D ^ 2)
    (C : Fin M → Set (EuclideanSpace ℝ (Fin k))) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, -μ * ‖u‖ * ‖v‖ ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin (k + 1)))) (hK : Bornology.IsBounded K)
    (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin (k + 1)))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin (k + 1))))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin (k + 1))))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K := by
  classical
  let cells : Fin M → Set (Fin k → ℝ) :=
    fun i => {u | (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k)) ∈ C i}
  have covers : ∀ u, ∃ i, u ∈ cells i := fun u => hc (WithLp.toLp 2 u)
  have angle : ∀ i, ∀ u ∈ cells i, ∀ v ∈ cells i,
      -μ * Real.sqrt (normSq u) * Real.sqrt (normSq v) ≤ dot u v := by
    intro i u hu v hv
    rw [← section7_coord_inner u v, ← section7_coord_norm u, ← section7_coord_norm v]
    exact ha i _ hu _ hv
  let coord : EuclideanSpace ℝ (Fin (k + 1)) → Fin (k + 1) → ℝ := fun x j => x j
  have bound : ∀ x ∈ coord '' K, ∀ y ∈ coord '' K,
      (∑ j, (x j - y j) ^ 2) ≤ Metric.diam K ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (section7_coord_dist_sq x y).trans_le
      ((sq_le_sq₀ dist_nonneg hD.le).2 (Metric.dist_le_diam_of_mem hK hx hy))
  obtain ⟨c, hc, hdiam⟩ := cover cells covers angle hD (coord '' K) bound
  let f : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin (k + 1))) := fun i => K ∩ coord ⁻¹' c i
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
  have cell {A : Set (EuclideanSpace ℝ (Fin (k + 1)))} (ha : A ∈ P) :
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
    have nonneg := mul_nonneg (Real.sqrt_nonneg (1 - 1 / 1000000)) hD.le
    have hpart : Metric.diam (disjointed f i) ≤ Real.sqrt (1 - 1 / 1000000) * Metric.diam K := by
      apply Metric.diam_le_of_forall_dist_le nonneg
      intro x hx y hy
      apply (sq_le_sq₀ dist_nonneg nonneg).1
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 1 / 1000000), ← section7_coord_dist_sq]
      exact hdiam i (coord x) ((disjointed_subset f i) hx).2
        (coord y) ((disjointed_subset f i) hy).2
    have hlt : Real.sqrt (1 - 1 / 1000000) < 1 :=
      (Real.sqrt_lt' zero_lt_one).2 (by norm_num)
    have hsq := (sq_le_sq₀ Metric.diam_nonneg nonneg).2 hpart
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 1 / 1000000)] at hsq
    exact ⟨hsq, hpart.trans_lt (mul_lt_of_lt_one_left hD hlt)⟩

end BorsukCov

end

end Papers.borsuk_d6_d8
