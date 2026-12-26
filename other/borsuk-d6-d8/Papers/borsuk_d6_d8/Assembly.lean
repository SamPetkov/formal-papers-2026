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

public import Papers.borsuk_d6_d8.Regime
public import Papers.borsuk_d6_d8.Endpoint

/-!
# A single upper part and an arbitrary lower angular cover

The lower-layer proof uses only a cover of horizontal space by sets satisfying the
pairwise angular condition. Neither closure nor homogeneity enters the argument.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov


/-- A radius interval controls the translated upper piece. -/
private theorem upper_from_regime {k m : ℕ} {r μ lo R t a0 b0 : ℝ}
    (h : Regime (k + 1) μ lo R t a0 b0)
    (cs : ContactSystem (k + 1) m r) (i0 : Fin m)
    (hr : 0 ≤ r) (hlo : lo ≤ r) (hR : r ≤ R)
    (hw : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ cs.w i0)
    (hu : ∀ i, cs.u i0 i = if i = Fin.last k then r else 0)
    (x y : Fin (k + 1) → ℝ)
    (hx : normSq x ≤ r ^ 2) (hy : normSq y ≤ r ^ 2)
    (hxy : normSq (fun j => x j - y j) ≤ 1)
    (hxu : ∀ j, normSq (fun i => x i - cs.u j i) ≤ 1)
    (hyu : ∀ j, normSq (fun i => y i - cs.u j i) ≤ 1)
    (htx : t ≤ x (Fin.last k) + (R - r))
    (hty : t ≤ y (Fin.last k) + (R - r)) :
    normSq (fun j => x j - y j) ≤ 1 - 1 / 1000000 := by
  rcases h.upper with hsimple | ⟨hl, hm, hgap⟩
  · let T : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
      fun z i => z i + if i = Fin.last k then R - r else 0
    have hballx : normSq (T x) ≤ R ^ 2 :=
      (translate_into_lens hr hR x hx (by simpa only [hu] using hxu i0)).1
    have hbally : normSq (T y) ≤ R ^ 2 :=
      (translate_into_lens hr hR y hy (by simpa only [hu] using hyu i0)).1
    rw [← translate_dist_eq (R - r) x y]
    exact (single_cap_diam_sq_le h.ht_pos.le (T x) (T y) hballx hbally
      (by simpa only [T, ite_true] using htx)
      (by simpa only [T, ite_true] using hty)).trans hsimple
  · exact regime_cap_diam_sq_le (r_lo := lo) (R := R) (xm := t - R + lo)
      (eps := 1 / 1000000) cs i0 (Fin.last k) hl hlo hR h.hR2_lt
      (jung_bound_of_contactSystem (Nat.succ_pos k) cs) hm hw hu (by norm_num) x y
      hx hy hxy hxu hyu (by linarith only [htx, hlo]) (by linarith only [hty, hlo]) hgap

/-- Apply the radius sweep to every coordinate set of squared diameter at most one. -/
theorem sweep_unit_cover {k M : ℕ} {μ : ℝ} (sweep : Sweep (k + 1) μ)
    (C : Fin M → Set (Fin k → ℝ)) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i,
      -μ * Real.sqrt (normSq u) * Real.sqrt (normSq v) ≤ dot u v)
    (K : Set (Fin (k + 1) → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, normSq (fun j => x j - y j) ≤ 1) :
    ∃ c : Fin (M + 1) → Set (Fin (k + 1) → ℝ), (∀ x ∈ K, ∃ i, x ∈ c i) ∧
      ∀ i, ∀ x ∈ c i, ∀ y ∈ c i, normSq (fun j => x j - y j) ≤ 1 - 1 / 1000000 := by
  by_cases hne : K.Nonempty
  · obtain ⟨r, cs, i0, Φ, hr, hw, hu, hiso, hball, hcontact⟩ :=
      exists_aligned_contactSystem K hne hK
    obtain ⟨lo, R, t, a0, b0, hlo, hR, h⟩ :=
      sweep r hr (jung_bound_of_contactSystem (Nat.succ_pos k) cs)
    let T : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
      fun x j => Φ x j + if j = Fin.last k then R - r else 0
    have lens : ∀ x ∈ K, normSq (T x) ≤ R ^ 2 ∧
        normSq (fun i => T x i - if i = Fin.last k then R else 0) ≤ 1 := by
      intro x hx
      exact translate_into_lens hr hR (Φ x) (hball x hx)
        (by simpa only [hu] using hcontact x hx i0)
    let p : Option (Fin M) → Set (Fin (k + 1) → ℝ) := fun tag =>
      match tag with
      | none => {x ∈ K | t ≤ T x (Fin.last k)}
      | some i => {x ∈ K | T x (Fin.last k) ≤ t ∧ horiz (T x) ∈ C i}
    have hp : ∀ x ∈ K, ∃ i, x ∈ p i := by
      intro x hx
      rcases le_total t (T x (Fin.last k)) with ht | ht
      · exact ⟨none, hx, ht⟩
      · obtain ⟨i, hi⟩ := hc (horiz (T x))
        exact ⟨some i, hx, ht, hi⟩
    have hd : ∀ i, ∀ x ∈ p i, ∀ y ∈ p i,
        normSq (fun j => x j - y j) ≤ 1 - 1 / 1000000 := by
      intro tag x hx y hy
      rw [← hiso x y]
      cases tag with
      | none =>
        have hxy : normSq (fun j => Φ x j - Φ y j) ≤ 1 := by
          rw [hiso]
          exact hK x hx.1 y hy.1
        exact upper_from_regime h cs i0 hr hlo hR hw hu (Φ x) (Φ y)
          (hball x hx.1) (hball y hy.1) hxy (hcontact x hx.1) (hcontact y hy.1)
          (by simpa only [T, ite_true] using hx.2)
          (by simpa only [T, ite_true] using hy.2)
      | some i =>
        rw [← translate_dist_eq (R - r) (Φ x) (Φ y)]
        exact lower_layer_diam_sq_le h.hR_pos h.hμ_nonneg h.ht_pos h.ht_lt_R
          h.ha0_pos h.ha0_le_t h.hb0_pos h.hR2_lt h.hb_ge_b0 h.hb_lt_R h.hss
          h.hcrude_a h.hcrude_b h.hderiv_a h.hderiv_b h.hcorner_rhs h.hcorner_sq
          (T x) (T y) (lens x hx.1).1 (lens y hy.1).1 (lens x hx.1).2 (lens y hy.1).2
          hx.2.1 hy.2.1 (ha i _ hx.2.2 _ hy.2.2)
    let e : Option (Fin M) ≃ Fin (M + 1) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_option, Fintype.card_fin])
    refine ⟨fun i => p (e.symm i), ?_, fun i => hd (e.symm i)⟩
    intro x hx
    obtain ⟨i, hi⟩ := hp x hx
    exact ⟨e i, by simpa only [Equiv.symm_apply_apply] using hi⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => ∅, ?_, ?_⟩
    · exact fun x hx => False.elim (by rw [hne] at hx; exact hx)
    · exact fun _ _ hx => False.elim hx

/-- The angular condition suffices at every positive diameter scale. -/
theorem sweep_cover {k M : ℕ} {μ : ℝ} (sweep : Sweep (k + 1) μ)
    (C : Fin M → Set (Fin k → ℝ)) (hc : ∀ u, ∃ i, u ∈ C i)
    (ha : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i,
      -μ * Real.sqrt (normSq u) * Real.sqrt (normSq v) ≤ dot u v)
    {D : ℝ} (hD : 0 < D) (K : Set (Fin (k + 1) → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, normSq (fun j => x j - y j) ≤ D ^ 2) :
    ∃ c : Fin (M + 1) → Set (Fin (k + 1) → ℝ), (∀ x ∈ K, ∃ i, x ∈ c i) ∧
      ∀ i, ∀ x ∈ c i, ∀ y ∈ c i, normSq (fun j => x j - y j) ≤
        (1 - 1 / 1000000) * D ^ 2 := by
  let scale : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x j => x j / D
  have rescale : ∀ x y : Fin (k + 1) → ℝ,
      normSq (fun j => scale x j - scale y j) = normSq (fun j => x j - y j) / D ^ 2 := by
    intro x y
    simp only [normSq, scale, ← sub_div, div_pow]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hs : ∀ x ∈ scale '' K, ∀ y ∈ scale '' K,
      normSq (fun j => x j - y j) ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [rescale, div_le_one (sq_pos_of_pos hD)]
    exact hK x hx y hy
  obtain ⟨p, hp, hd⟩ := sweep_unit_cover sweep C hc ha (scale '' K) hs
  refine ⟨fun i => {x ∈ K | scale x ∈ p i}, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hp (scale x) ⟨x, hx, rfl⟩
    exact ⟨i, hx, hi⟩
  · intro i x hx y hy
    have h := hd i (scale x) hx.2 (scale y) hy.2
    rw [rescale, div_le_iff₀ (sq_pos_of_pos hD)] at h
    exact h

end BorsukCov

end

end Papers.borsuk_d6_d8
