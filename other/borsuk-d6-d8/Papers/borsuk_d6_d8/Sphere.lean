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

public import Papers.borsuk_d6_d8.Bridge

/-!
# Spherical Cover Extension to Horizontal Cones

Extends spherical covers along rays to produce horizontal-space covers for Section 7.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

/-- Extend an angular cover on the unit sphere by positive rays, and include
the origin in all cells. -/
theorem sphere_partition_of_sweep {k M : ℕ} {μ ν : ℝ} (sweep : Sweep (k + 1) μ)
    (hk : 0 < k) (hν : ν ≤ μ)
    (C : Fin M → Set (EuclideanSpace ℝ (Fin k)))
    (hc : ∀ u, ‖u‖ = 1 → ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ‖u‖ = 1 → ∀ v ∈ C i, ‖v‖ = 1 → -ν ≤ inner ℝ u v)
    (K : Set (EuclideanSpace ℝ (Fin (k + 1)))) (hK : Bornology.IsBounded K)
    (hD : 0 < Metric.diam K) :
    ∃ P : Finset (Set (EuclideanSpace ℝ (Fin (k + 1)))),
      P.card ≤ M + 1 ∧ ⋃₀ (P : Set (Set (EuclideanSpace ℝ (Fin (k + 1))))) = K ∧
      (P : Set (Set (EuclideanSpace ℝ (Fin (k + 1))))).PairwiseDisjoint id ∧
      ∀ A ∈ P, A.Nonempty ∧
        Metric.diam A ^ 2 ≤ (1 - 1 / 1000000) * Metric.diam K ^ 2 ∧
        Metric.diam A < Metric.diam K := by
  let unit : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun x => ‖x‖⁻¹ • x
  have unit_norm : ∀ x, x ≠ 0 → ‖unit x‖ = 1 := by
    intro x hx
    rw [show unit x = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let F : Fin M → Set (EuclideanSpace ℝ (Fin k)) := fun i => {x | x = 0 ∨ unit x ∈ C i}
  have covers : ∀ u, ∃ i, u ∈ F i := by
    intro u
    by_cases hu : u = 0
    · let e : EuclideanSpace ℝ (Fin k) := PiLp.single 2 (⟨0, hk⟩ : Fin k) (1 : ℝ)
      have he : ‖e‖ = 1 := by simp [e]
      obtain ⟨i, _⟩ := hc e he
      exact ⟨i, Or.inl hu⟩
    · obtain ⟨i, hi⟩ := hc (unit u) (unit_norm u hu)
      exact ⟨i, Or.inr hi⟩
  have angular : ∀ i, ∀ u ∈ F i, ∀ v ∈ F i, -μ * ‖u‖ * ‖v‖ ≤ inner ℝ u v := by
    intro i u hu v hv
    by_cases hx : u = 0
    · simp [hx]
    by_cases hy : v = 0
    · simp [hy]
    have hn : -μ ≤ inner ℝ (unit u) (unit v) :=
      (neg_le_neg hν).trans (ha i (unit u) (Or.resolve_left hu hx) (unit_norm u hx)
        (unit v) (Or.resolve_left hv hy) (unit_norm v hy))
    rw [show unit u = ‖u‖⁻¹ • u from rfl, show unit v = ‖v‖⁻¹ • v from rfl,
      real_inner_smul_left, real_inner_smul_right] at hn
    have hu' := norm_pos_iff.mpr hx
    have hv' := norm_pos_iff.mpr hy
    field_simp at hn
    linarith only [hn]
  exact partition_of_sweep sweep F covers angular K hK hD

end BorsukCov

end

end Papers.borsuk_d6_d8
