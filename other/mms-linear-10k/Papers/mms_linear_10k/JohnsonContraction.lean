module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Manickam-Miklos-Singhi Conjecture for All n >= 10k via Quartic SOS Moments,
Johnson Down-Up Contraction, and Three-Layer Abel Double-Counting",
Hexagon 2612.01626v1 (2026), https://hexagonmath.org/2612.01626v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/mms-linear-10k-lean/tree/b7d408f300801f907cf73f121be5cdf0a8010497
-/

public import Papers.mms_linear_10k.WeakMMS

/-!
# Johnson Down-Up Contraction and Expander Mixing (Lemma 6)

Sections 1-2 of Module 4: finite-sum Cauchy-Schwarz, binomial helpers, Johnson down-up
contraction, and centered expander mixing on Johnson spaces.
-/

namespace Papers.mms_linear_10k

@[expose] public section

open scoped BigOperators

namespace MMS10k

/-! ## Section 1: Finite-Sum Cauchy–Schwarz & Binomial Helpers -/

/-- Finite-sum Cauchy–Schwarz inequality. -/
lemma finset_sum_mul_sq_le {β : Type*} (s : Finset β) (f g : β → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) := by
  by_cases hg : ∑ i ∈ s, (g i) ^ 2 = 0
  · have hzero : ∀ i ∈ s, g i = 0 := fun i hi => by
      have hle : (g i) ^ 2 ≤ ∑ j ∈ s, (g j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (g j)) hi
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hfg : ∑ i ∈ s, f i * g i = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [hzero i hi])
    rw [hg, hfg]; simp
  · have hg_pos : 0 < ∑ i ∈ s, (g i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hg)
    let A : ℝ := ∑ i ∈ s, (f i) ^ 2
    let B : ℝ := ∑ i ∈ s, (g i) ^ 2
    let C : ℝ := ∑ i ∈ s, f i * g i
    let t : ℝ := C / B
    have hnn : 0 ≤ ∑ i ∈ s, (f i - t * g i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ i ∈ s, (f i - t * g i) ^ 2 = A - 2 * t * C + t ^ 2 * B := by
      have hpt : ∀ i ∈ s,
          (f i - t * g i) ^ 2 = (f i) ^ 2 - (2 * t) * (f i * g i) + t ^ 2 * (g i) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hBne : B ≠ 0 := ne_of_gt hg_pos
    have hsimp : A - 2 * t * C + t ^ 2 * B = (A * B - C ^ 2) / B := by
      simp only [t]; field_simp [hBne]; ring
    rw [hexp, hsimp] at hnn
    have hnum : 0 ≤ A * B - C ^ 2 := by
      have := mul_nonneg hnn (le_of_lt hg_pos)
      rwa [div_mul_cancel₀ _ hBne] at this
    linarith

/-- Corollary: `(∑_{i ∈ s} f_i)^2 ≤ |s| · ∑_{i ∈ s} f_i^2`. -/
lemma finset_sq_sum_le_card_mul_sum_sq {β : Type*} (s : Finset β) (f : β → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := finset_sum_mul_sq_le s f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith

lemma sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Binomial product identity `C(m, k) * C(k, s) = C(m, s) * C(m - s, k - s)` for `s ≤ k ≤ m`,
proved directly by double-counting chains `S ⊆ U ⊆ V`. -/
lemma choose_mul_choose_eq {α : Type*}
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (_hkm : k ≤ V.card) :
    (Nat.choose V.card k : ℝ) * (Nat.choose k s : ℝ) =
      (Nat.choose V.card s : ℝ) * (Nat.choose (V.card - s) (k - s) : ℝ) := by
  classical
  have hnat : Nat.choose V.card k * Nat.choose k s =
      Nat.choose V.card s * Nat.choose (V.card - s) (k - s) := by
    let P := ((V.powersetCard s) ×ˢ (V.powersetCard k)).filter (fun p => p.1 ⊆ p.2)
    have hL : P.card = Nat.choose V.card s * Nat.choose (V.card - s) (k - s) := by
      rw [Finset.card_filter, Finset.sum_product]
      have hinner : ∀ S ∈ V.powersetCard s,
          (∑ U ∈ V.powersetCard k, if S ⊆ U then 1 else 0) = Nat.choose (V.card - s) (k - s) := by
        intro S hS
        have hS' := Finset.mem_powersetCard.mp hS
        rw [← Finset.card_filter, card_powersetCard_filter_subset hS'.1 k, hS'.2]
        simp [hsk]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    have hR : P.card = Nat.choose V.card k * Nat.choose k s := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have hinner : ∀ U ∈ V.powersetCard k,
          (∑ S ∈ V.powersetCard s, if S ⊆ U then 1 else 0) = Nat.choose k s := by
        intro U hU
        have hU' := Finset.mem_powersetCard.mp hU
        rw [← Finset.card_filter]
        have hflt : (V.powersetCard s).filter (fun S => S ⊆ U) = U.powersetCard s := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hU'.1, h.2⟩, h.1⟩⟩
        rw [hflt, Finset.card_powersetCard, hU'.2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    omega
  exact_mod_cast hnat

/-! ## Section 2: Lemma 6 (Johnson Down-Up Contraction & Expander Mixing) -/

/-- Uniform inner product on `V.powersetCard r`. -/
noncomputable def innerJ {α : Type*}
    (V : Finset α) (r : ℕ) (f g : Finset α → ℝ) : ℝ :=
  (∑ R ∈ V.powersetCard r, f R * g R) / (Nat.choose V.card r : ℝ)

/-- Uniform `L^2` squared norm on `V.powersetCard r`. -/
noncomputable def normSqJ {α : Type*}
    (V : Finset α) (r : ℕ) (f : Finset α → ℝ) : ℝ :=
  innerJ V r f f

/-- Johnson down-averaging operator `D_{k → s}` on `V`. -/
noncomputable def downOp {α : Type*} [DecidableEq α]
    (V : Finset α) (k s : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  (∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U) /
    (Nat.choose (V.card - s) (k - s) : ℝ)

/-- Johnson up-averaging operator `U_{s → k}`. -/
noncomputable def upOp {α : Type*}
    (s k : ℕ) (h : Finset α → ℝ) (U : Finset α) : ℝ :=
  (∑ S ∈ U.powersetCard s, h S) / (Nat.choose k s : ℝ)

lemma normSqJ_nonneg {α : Type*} (V : Finset α) (r : ℕ) (f : Finset α → ℝ) :
    0 ≤ normSqJ V r f := by
  unfold normSqJ innerJ
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (Nat.cast_nonneg _)

/-- **Lemma 6(1a) (Adjointness):** `⟨D_{k → s} f, h⟩_s = ⟨f, U_{s → k} h⟩_k`. -/
lemma downOp_upOp_adjoint {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (hkm : k ≤ V.card)
    (f h : Finset α → ℝ) :
    innerJ V s (downOp V k s f) h = innerJ V k f (upOp s k h) := by
  unfold innerJ downOp upOp
  have h1 : (0 : ℝ) < (Nat.choose V.card k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have h2 : (0 : ℝ) < (Nat.choose k s : ℝ) := by exact_mod_cast Nat.choose_pos hsk
  have h3 : (0 : ℝ) < (Nat.choose V.card s : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans hsk hkm)
  have h4 : (0 : ℝ) < (Nat.choose (V.card - s) (k - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - s ≤ V.card - s)
  have hbin := choose_mul_choose_eq V hsk hkm
  have hL : (∑ S ∈ V.powersetCard s,
      ((∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U) /
        (Nat.choose (V.card - s) (k - s) : ℝ)) * h S) / (Nat.choose V.card s : ℝ) =
      (∑ S ∈ V.powersetCard s, ∑ U ∈ V.powersetCard k, if S ⊆ U then f U * h S else 0) /
        ((Nat.choose V.card s : ℝ) * (Nat.choose (V.card - s) (k - s) : ℝ)) := by
    have hpt : ∀ S ∈ V.powersetCard s,
        ((∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U) /
          (Nat.choose (V.card - s) (k - s) : ℝ)) * h S =
        (∑ U ∈ V.powersetCard k, if S ⊆ U then f U * h S else 0) /
          (Nat.choose (V.card - s) (k - s) : ℝ) := by
      intro S _
      rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_congr rfl hpt, ← sum_div_const, div_div, mul_comm]
  have hR : (∑ U ∈ V.powersetCard k,
      f U * ((∑ S ∈ U.powersetCard s, h S) / (Nat.choose k s : ℝ))) /
      (Nat.choose V.card k : ℝ) =
      (∑ U ∈ V.powersetCard k, ∑ S ∈ V.powersetCard s, if S ⊆ U then f U * h S else 0) /
        ((Nat.choose V.card k : ℝ) * (Nat.choose k s : ℝ)) := by
    have hpt : ∀ U ∈ V.powersetCard k,
        f U * ((∑ S ∈ U.powersetCard s, h S) / (Nat.choose k s : ℝ)) =
        (∑ S ∈ V.powersetCard s, if S ⊆ U then f U * h S else 0) / (Nat.choose k s : ℝ) := by
      intro U hU
      have hUV : U ⊆ V := (Finset.mem_powersetCard.mp hU).1
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      have hflt : (V.powersetCard s).filter (fun S => S ⊆ U) = U.powersetCard s := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hUV, h.2⟩, h.1⟩⟩
      rw [hflt]
    rw [Finset.sum_congr rfl hpt, ← sum_div_const, div_div, mul_comm]
  rw [hL, hR, Finset.sum_comm, hbin]

/-- **Lemma 6(1b):** `D_{k → s}` preserves constants on `V.powersetCard s`. -/
lemma downOp_const {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (hkm : k ≤ V.card)
    (c : ℝ) {S : Finset α} (hS : S ∈ V.powersetCard s) :
    downOp V k s (fun _ => c) S = c := by
  have hS' := Finset.mem_powersetCard.mp hS
  unfold downOp
  rw [Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_subset hS'.1 k, hS'.2]
  simp only [hsk, ↓reduceIte]
  have hpos : (0 : ℝ) < (Nat.choose (V.card - s) (k - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - s ≤ V.card - s)
  field_simp [ne_of_gt hpos]

/-- **Lemma 6(1c):** `D_{k → s}` preserves the mean-zero condition. -/
lemma downOp_mean_zero {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (hkm : k ≤ V.card)
    (f : Finset α → ℝ) (hf : ∑ U ∈ V.powersetCard k, f U = 0) :
    ∑ S ∈ V.powersetCard s, downOp V k s f S = 0 := by
  have hadj := downOp_upOp_adjoint V hsk hkm f (fun _ => (1 : ℝ))
  unfold innerJ upOp at hadj
  have hup1 : ∀ U ∈ V.powersetCard k,
      (∑ _S ∈ U.powersetCard s, (1 : ℝ)) / (Nat.choose k s : ℝ) = 1 := by
    intro U hU
    have hUc : U.card = k := (Finset.mem_powersetCard.mp hU).2
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard, hUc]
    have hpos : (0 : ℝ) < (Nat.choose k s : ℝ) := by exact_mod_cast Nat.choose_pos hsk
    exact div_self (ne_of_gt hpos)
  have hR :
      ∑ U ∈ V.powersetCard k, f U * ((∑ _S ∈ U.powersetCard s, (1 : ℝ)) / (Nat.choose k s : ℝ)) =
        0 := by
    rw [Finset.sum_congr rfl (fun U hU => by rw [hup1 U hU, mul_one])]
    exact hf
  rw [hR, zero_div] at hadj
  simp only [mul_one] at hadj
  have hCs : (0 : ℝ) < (Nat.choose V.card s : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans hsk hkm)
  exact (div_eq_zero_iff.mp hadj).resolve_right (ne_of_gt hCs)

/-- Counting intermediate `(k - 1)`-subsets `S ⊆ R ⊆ U` via `a ↦ U.erase a` on `U \ S`. -/
private lemma card_mid_subsets {α : Type*} [DecidableEq α]
    {V S U : Finset α} {k s : ℕ} (hsk : s + 1 ≤ k)
    (hS : S ∈ V.powersetCard s) (hU : U ∈ V.powersetCard k) (hSU : S ⊆ U) :
    (((V.powersetCard (k - 1)).filter (fun R => S ⊆ R)).filter (fun R => R ⊆ U)).card = k - s := by
  have hS' := Finset.mem_powersetCard.mp hS
  have hU' := Finset.mem_powersetCard.mp hU
  have hUS : (U \ S).card = k - s := by
    rw [Finset.card_sdiff_of_subset hSU, hU'.2, hS'.2]
  rw [← hUS]
  symm
  refine Finset.card_bij (fun a _ => U.erase a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_sdiff] at ha
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨(Finset.erase_subset a U).trans hU'.1, ?_⟩, ?_⟩, Finset.erase_subset a U⟩
    · rw [Finset.card_erase_of_mem ha.1, hU'.2]
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxa => ha.2 (hxa ▸ hx), hSU hx⟩
  · intro a₁ ha₁ a₂ ha₂ hEq
    have h1 := (Finset.mem_sdiff.mp ha₁).1
    have h2 := (Finset.mem_sdiff.mp ha₂).1
    by_contra hne
    have hmem : a₁ ∈ U.erase a₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
    rw [← hEq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hR
    rcases hR with ⟨⟨⟨_, hRcard⟩, hSR⟩, hRU⟩
    have hcard_diff : (U \ R).card = 1 := by
      rw [Finset.card_sdiff_of_subset hRU, hU'.2, hRcard]; omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_diff
    have ha_mem : a ∈ U \ R := by rw [ha_eq]; exact Finset.mem_singleton_self a
    have haU : a ∈ U := (Finset.mem_sdiff.mp ha_mem).1
    have haR : a ∉ R := (Finset.mem_sdiff.mp ha_mem).2
    refine ⟨a, Finset.mem_sdiff.mpr ⟨haU, fun haS => haR (hSR haS)⟩, ?_⟩
    ext x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hxa, hxU⟩
      by_contra hxR
      have hx_diff : x ∈ U \ R := Finset.mem_sdiff.mpr ⟨hxU, hxR⟩
      rw [ha_eq, Finset.mem_singleton] at hx_diff
      exact hxa hx_diff
    · intro hxR
      exact ⟨fun hxa => haR (hxa ▸ hxR), hRU hxR⟩

private lemma up_down_unnorm_identity {α : Type*} [DecidableEq α]
    (V : Finset α) {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ V.card) (h : Finset α → ℝ) :
    (∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) -
      (∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2) =
      ((V.card : ℝ) - 2 * r + 2) * ∑ S ∈ V.powersetCard (r - 1), (h S) ^ 2 := by
  let m := V.card
  -- Expand unnormalized up sum
  have hUp_sum : ∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2 =
      ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
        (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) * (h S₁ * h S₂) := by
    have h1 : ∀ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2 =
        ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
          if S₁ ⊆ U ∧ S₂ ⊆ U then h S₁ * h S₂ else 0 := by
      intro U hU
      have hUV : U ⊆ V := (Finset.mem_powersetCard.mp hU).1
      have hsubU : U.powersetCard (r - 1) ⊆ V.powersetCard (r - 1) := Finset.powersetCard_mono hUV
      rw [sq, Finset.sum_mul_sum]
      rw [← Finset.sum_subset hsubU (fun S₁ hS₁ hnot => Finset.sum_eq_zero (fun S₂ _ => by
        have hnot_sub : ¬ S₁ ⊆ U := fun hS1U =>
          hnot (Finset.mem_powersetCard.mpr ⟨hS1U, (Finset.mem_powersetCard.mp hS₁).2⟩)
        simp [hnot_sub]))]
      refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
      have hS1U : S₁ ⊆ U := (Finset.mem_powersetCard.mp hS₁).1
      rw [← Finset.sum_subset hsubU (fun S₂ hS₂ hnot => by
        have hnot_sub : ¬ S₂ ⊆ U := fun hS2U =>
          hnot (Finset.mem_powersetCard.mpr ⟨hS2U, (Finset.mem_powersetCard.mp hS₂).2⟩)
        simp [hnot_sub])]
      refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
      have hS2U : S₂ ⊆ U := (Finset.mem_powersetCard.mp hS₂).1
      simp [hS1U, hS2U]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₂ _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  -- Expand unnormalized down sum
  have hDown_sum : ∑ W ∈ V.powersetCard (r - 2),
      (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2 =
      ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
        (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) *
          (h S₁ * h S₂) := by
    have h1 : ∀ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2 =
        ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
          if W ⊆ S₁ ∧ W ⊆ S₂ then h S₁ * h S₂ else 0 := by
      intro W _
      rw [sq, Finset.sum_mul_sum]
      have hsubW : (V.powersetCard (r - 1)).filter (fun S => W ⊆ S) ⊆ V.powersetCard (r - 1) :=
        Finset.filter_subset _ _
      rw [← Finset.sum_subset hsubW (fun S₁ hS₁ hnot => Finset.sum_eq_zero (fun S₂ _ => by
        have : ¬ W ⊆ S₁ := fun hw => hnot (Finset.mem_filter.mpr ⟨hS₁, hw⟩)
        simp [this]))]
      refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
      have hWS1 : W ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
      rw [← Finset.sum_subset hsubW (fun S₂ hS₂ hnot => by
        have : ¬ W ⊆ S₂ := fun hw => hnot (Finset.mem_filter.mpr ⟨hS₂, hw⟩)
        simp [this])]
      refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
      have hWS2 : W ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
      simp [hWS1, hWS2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₂ _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  -- Pointwise off-diagonal cancellation!
  have hpt_diff : ∀ S₁ ∈ V.powersetCard (r - 1), ∀ S₂ ∈ V.powersetCard (r - 1),
      (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) -
      (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) =
      if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) else 0 := by
    intro S₁ hS₁ S₂ hS₂
    have h1 := Finset.mem_powersetCard.mp hS₁
    have h2 := Finset.mem_powersetCard.mp hS₂
    by_cases heq : S₁ = S₂
    · subst heq
      simp only [and_self, ↓reduceIte]
      have hU_c : ((V.powersetCard r).filter (fun U => S₁ ⊆ U)).card = m - r + 1 := by
        rw [card_powersetCard_filter_subset h1.1 r, h1.2]
        have hle : r - 1 ≤ r := by omega
        have hsub : r - (r - 1) = 1 := by omega
        have hsub2 : V.card - (r - 1) = m - r + 1 := by omega
        simp only [hle, ↓reduceIte, hsub, Nat.choose_one_right, hsub2]
      have hW_c : ((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁)).card = r - 1 := by
        have hflt :
            (V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁) = S₁.powersetCard (r - 2) := by
          ext W
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans h1.1, h.2⟩, h.1⟩⟩
        rw [hflt, Finset.card_powersetCard, h1.2]
        have hsub : r - 1 = (r - 2) + 1 := by omega
        rw [hsub, Nat.choose_succ_self_right]
      rw [hU_c, hW_c]
      have hm1 : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) - r + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrm, Nat.cast_one]
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [hm1, hr1]; ring
    · simp only [heq, ↓reduceIte]
      have hU_eq : (V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U) =
          (V.powersetCard r).filter (fun U => S₁ ∪ S₂ ⊆ U) :=
        Finset.filter_congr (fun _ _ => Finset.union_subset_iff.symm)
      have hW_eq : (V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂) =
          (S₁ ∩ S₂).powersetCard (r - 2) := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨Finset.subset_inter h.2.1 h.2.2, h.1.2⟩,
          fun h => ⟨⟨h.1.trans (Finset.inter_subset_left.trans h1.1), h.2⟩,
            h.1.trans Finset.inter_subset_left, h.1.trans Finset.inter_subset_right⟩⟩
      rw [hU_eq, hW_eq, card_powersetCard_filter_subset (Finset.union_subset h1.1 h2.1) r,
        Finset.card_powersetCard]
      have huni_gt : r - 1 < (S₁ ∪ S₂).card := by
        have hge : r - 1 ≤ (S₁ ∪ S₂).card := h1.2 ▸ Finset.card_le_card Finset.subset_union_left
        by_contra hle
        have hcard_eq : (S₁ ∪ S₂).card = S₁.card := by omega
        have hS1_eq : S₁ = S₁ ∪ S₂ :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have hS2_sub : S₂ ⊆ S₁ := hS1_eq ▸ Finset.subset_union_right
        exact heq (Finset.eq_of_subset_of_card_le hS2_sub (by omega)).symm
      have hcard_id := Finset.card_union_add_card_inter S₁ S₂
      by_cases huni_r : (S₁ ∪ S₂).card = r
      · have hinter : (S₁ ∩ S₂).card = r - 2 := by omega
        rw [huni_r, hinter]
        simp
      · have hgt : r < (S₁ ∪ S₂).card := by omega
        have hinter_lt : (S₁ ∩ S₂).card < r - 2 := by omega
        have hnotle : ¬ (S₁ ∪ S₂).card ≤ r := by omega
        simp only [hnotle, ↓reduceIte, Nat.choose_eq_zero_of_lt hinter_lt, Nat.cast_zero, sub_self]
  rw [hUp_sum, hDown_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ S₁ ∈ V.powersetCard (r - 1),
      (∑ S₂ ∈ V.powersetCard (r - 1),
        (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) * (h S₁ * h S₂)) -
      (∑ S₂ ∈ V.powersetCard (r - 1),
        (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) *
          (h S₁ * h S₂)) =
      ((m : ℝ) - 2 * r + 2) * (h S₁) ^ 2 := by
    intro S₁ hS₁
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ S₂ ∈ V.powersetCard (r - 1),
        (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) * (h S₁ * h S₂) -
        (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) *
          (h S₁ * h S₂) =
        if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) * (h S₁) ^ 2 else 0 := by
      intro S₂ hS₂
      have hsub : _ = _ := hpt_diff S₁ hS₁ S₂ hS₂
      calc _ = ((((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) -
                (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ)) *
                (h S₁ * h S₂) := by ring
        _ = (if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) else 0) * (h S₁ * h S₂) := by rw [hsub]
        _ = if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) * (h S₁) ^ 2 else 0 := by
              split_ifs with h <;> [subst h; skip] <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq, ite_eq_left hS₁]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- **Lemma 6(2a) (Exact 1-step Up-Down norm identity):**
For `2 ≤ r ≤ |V|` and any `h : Finset α → ℝ`,
`r (m - r + 1) ‖U_{r-1 → r} h‖_r^2 =
(r - 1) (m - r + 2) ‖D_{r-1 → r-2} h‖_{r-2}^2 + (m - 2r + 2) ‖h‖_{r-1}^2`. -/
lemma up_down_normSq_identity {α : Type*} [DecidableEq α]
    (V : Finset α) {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ V.card) (h : Finset α → ℝ) :
    (r : ℝ) * ((V.card : ℝ) - r + 1) * normSqJ V r (upOp (r - 1) r h) =
      ((r : ℝ) - 1) * ((V.card : ℝ) - r + 2) * normSqJ V (r - 2) (downOp V (r - 1) (r - 2) h) +
      ((V.card : ℝ) - 2 * r + 2) * normSqJ V (r - 1) h := by
  let m := V.card
  have hunnorm := up_down_unnorm_identity V hr2 hrm h
  -- Normalize by C(m, r - 1)
  unfold normSqJ innerJ upOp downOp
  have hm_eq : V.card = m := rfl
  have hrm' : r ≤ m := hrm
  have hCr : (0 : ℝ) < (Nat.choose m r : ℝ) := by exact_mod_cast Nat.choose_pos hrm'
  have hCr1 : (0 : ℝ) < (Nat.choose m (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ m)
  have hCr2 : (0 : ℝ) < (Nat.choose m (r - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 2 ≤ m)
  have hch_r : Nat.choose r (r - 1) = r := by
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hr', Nat.add_sub_cancel]
    exact Nat.choose_succ_self_right r'
  have hch_d : Nat.choose (m - (r - 2)) (r - 1 - (r - 2)) = m - r + 2 := by
    have h1 : r - 1 - (r - 2) = 1 := by omega
    have h2 : m - (r - 2) = m - r + 2 := by omega
    rw [h1, Nat.choose_one_right, h2]
  have hstep1 :
      ((m : ℝ) - r + 1) * (Nat.choose m (r - 1) : ℝ) = (r : ℝ) * (Nat.choose m r : ℝ) := by
    have h1 := choose_mul_choose_eq V (k := r) (s := r - 1) (by omega) hrm
    rw [hm_eq] at h1
    have hsub1 : m - (r - 1) = m - r + 1 := by omega
    have hsub2 : r - (r - 1) = 1 := by omega
    rw [hch_r, hsub1, hsub2, Nat.choose_one_right] at h1
    have hcast : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) - r + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hrm', Nat.cast_one]
    rw [hcast] at h1
    linarith
  have hstep2 : ((m : ℝ) - r + 2) * (Nat.choose m (r - 2) : ℝ) =
      ((r : ℝ) - 1) * (Nat.choose m (r - 1) : ℝ) := by
    have h1 := choose_mul_choose_eq V (k := r - 1) (s := r - 2) (by omega) (by omega)
    rw [hm_eq] at h1
    have hch1 : Nat.choose (r - 1) (r - 2) = r - 1 := by
      obtain ⟨r', hr'⟩ : ∃ r', r - 1 = r' + 1 := ⟨r - 2, by omega⟩
      rw [hr', show r - 2 = r' by omega]
      exact Nat.choose_succ_self_right r'
    rw [hch1, hch_d] at h1
    have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hcast2 : ((m - r + 2 : ℕ) : ℝ) = (m : ℝ) - r + 2 := by
      rw [Nat.cast_add, Nat.cast_sub hrm']; norm_num
    rw [hcast1, hcast2] at h1
    linarith
  have hsq1 : ∀ U ∈ V.powersetCard r,
      ((∑ S ∈ U.powersetCard (r - 1), h S) / (Nat.choose r (r - 1) : ℝ)) *
      ((∑ S ∈ U.powersetCard (r - 1), h S) / (Nat.choose r (r - 1) : ℝ)) =
      (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2 / (r : ℝ) ^ 2 := by
    intro U _; rw [hch_r, div_mul_div_comm, ← sq, ← sq]
  have hsq2 : ∀ W ∈ V.powersetCard (r - 2),
      ((∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) /
        (Nat.choose (m - (r - 2)) (r - 1 - (r - 2)) : ℝ)) *
      ((∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) /
        (Nat.choose (m - (r - 2)) (r - 1 - (r - 2)) : ℝ)) =
      (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2 /
        ((m : ℝ) - r + 2) ^ 2 := by
    intro W _
    rw [hch_d]
    have hcast : ((m - r + 2 : ℕ) : ℝ) = (m : ℝ) - r + 2 := by
      rw [Nat.cast_add, Nat.cast_sub hrm']; norm_num
    rw [hcast, div_mul_div_comm, ← sq, ← sq]
  have hsq3 : ∑ S ∈ V.powersetCard (r - 1), h S * h S = ∑ S ∈ V.powersetCard (r - 1), (h S) ^ 2 :=
    Finset.sum_congr rfl (fun _ _ => (sq _).symm)
  simp only [hm_eq]
  rw [Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2, hsq3, ← sum_div_const, ← sum_div_const]
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hmr2_ne : (m : ℝ) - r + 2 ≠ 0 := by
    have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
    linarith
  have hCr_ne : (Nat.choose m r : ℝ) ≠ 0 := ne_of_gt hCr
  have hCr1_ne : (Nat.choose m (r - 1) : ℝ) ≠ 0 := ne_of_gt hCr1
  have hCr2_ne : (Nat.choose m (r - 2) : ℝ) ≠ 0 := ne_of_gt hCr2
  have hLHS : (r : ℝ) * ((m : ℝ) - r + 1) *
      ((∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) / (r : ℝ) ^ 2 /
        (Nat.choose m r : ℝ)) =
      (∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) /
        (Nat.choose m (r - 1) : ℝ) := by
    field_simp [hr_ne, hCr_ne, hCr1_ne]
    calc (((m : ℝ) - r + 1) * ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2) *
          (Nat.choose m (r - 1) : ℝ)
        = (((m : ℝ) - r + 1) * (Nat.choose m (r - 1) : ℝ)) *
          ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2 := by ring
      _ = ((r : ℝ) * (Nat.choose m r : ℝ)) *
          ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2 := by rw [hstep1]
      _ = ((r : ℝ) * ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2) *
          (Nat.choose m r : ℝ) := by ring
  have hRHS1 : ((r : ℝ) - 1) * ((m : ℝ) - r + 2) *
      ((∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2) /
          ((m : ℝ) - r + 2) ^ 2 / (Nat.choose m (r - 2) : ℝ)) =
      (∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2) /
          (Nat.choose m (r - 1) : ℝ) := by
    field_simp [hmr2_ne, hCr2_ne, hCr1_ne]
    calc (((r : ℝ) - 1) * ∑ x ∈ V.powersetCard (r - 2),
          (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2) *
          (Nat.choose m (r - 1) : ℝ)
        = (((r : ℝ) - 1) * (Nat.choose m (r - 1) : ℝ)) *
          ∑ x ∈ V.powersetCard (r - 2),
            (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2 := by ring
      _ = (((m : ℝ) - r + 2) * (Nat.choose m (r - 2) : ℝ)) *
          ∑ x ∈ V.powersetCard (r - 2),
            (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2 := by rw [← hstep2]
      _ = (((m : ℝ) - r + 2) * ∑ x ∈ V.powersetCard (r - 2),
          (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2) *
          (Nat.choose m (r - 2) : ℝ) := by ring
  rw [hLHS, hRHS1]
  have hdiv : ((∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) -
      (∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2)) /
      (Nat.choose m (r - 1) : ℝ) =
      ((m : ℝ) - 2 * r + 2) *
        ((∑ S ∈ V.powersetCard (r - 1), (h S) ^ 2) / (Nat.choose m (r - 1) : ℝ)) := by
    rw [hunnorm, mul_div_assoc]
  rw [sub_div] at hdiv
  linarith

/-- **Lemma 6(2b) (1-step contraction by induction on `r`):**
For `1 ≤ r ≤ |V|` and mean-zero `g` on `V.powersetCard r`,
`‖D_{r → r-1} g‖_{r-1}^2 ≤ ((r - 1)(m - r)) / (r (m - r + 1)) · ‖g‖_r^2`. -/
theorem downOp_contraction_one_step {α : Type*} [DecidableEq α]
    (V : Finset α) :
    ∀ r : ℕ, 1 ≤ r → r ≤ V.card →
      ∀ g : Finset α → ℝ, ∑ U ∈ V.powersetCard r, g U = 0 →
        normSqJ V (r - 1) (downOp V r (r - 1) g) ≤
          (((r : ℝ) - 1) * ((V.card : ℝ) - r)) / ((r : ℝ) * ((V.card : ℝ) - r + 1)) *
            normSqJ V r g := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r' ih =>
    intro _ hrm g hg0
    by_cases hr0 : r' = 0
    · subst hr0
      simp only [Nat.zero_add, Nat.sub_self, Nat.cast_one, sub_self, zero_mul, zero_div]
      have h0 : normSqJ V 0 (downOp V 1 0 g) = 0 := by
        unfold normSqJ innerJ downOp
        simp [Finset.powersetCard_zero, hg0]
      linarith
    · have hr'1 : 1 ≤ r' := by omega
      have hrm' : r' ≤ V.card := by omega
      let h : Finset α → ℝ := downOp V (r' + 1) r' g
      have hh0 : ∑ S ∈ V.powersetCard r', h S = 0 :=
        downOp_mean_zero V (k := r' + 1) (s := r') (by omega) hrm g hg0
      have hIH := ih hr'1 hrm' h hh0
      have hid := up_down_normSq_identity V (r := r' + 1) (by omega) hrm h
      simp only [Nat.add_sub_cancel] at hid
      have hsub2 : r' + 1 - 2 = r' - 1 := by omega
      rw [hsub2] at hid
      have hmR : ((r' + 1 : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hrm
      have hr'R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
      have hcoeff_nn : 0 ≤ (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 2) := by
        push_cast at hmR ⊢; nlinarith
      have hden_pos : 0 < ((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1) := by
        push_cast at hmR ⊢; nlinarith
      have hU_bd : normSqJ V (r' + 1) (upOp r' (r' + 1) h) ≤
          ((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ))) /
            (((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1)) * normSqJ V r' h := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
        have hstep := mul_le_mul_of_nonneg_left hIH hcoeff_nn
        have hr'ne : (r' : ℝ) ≠ 0 := by linarith
        have hmr'ne : (V.card : ℝ) - (r' : ℝ) + 1 ≠ 0 := by push_cast at hmR; linarith
        have halg : (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 2) *
            ((((r' : ℝ) - 1) * ((V.card : ℝ) - (r' : ℝ))) /
              ((r' : ℝ) * ((V.card : ℝ) - (r' : ℝ) + 1))) +
            ((V.card : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 2) =
            (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hr'ne, hmr'ne]
          ring
        have hcomb : ((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1) *
            normSqJ V (r' + 1) (upOp r' (r' + 1) h) ≤
            ((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 2) *
              ((((r' : ℝ) - 1) * ((V.card : ℝ) - (r' : ℝ))) /
                ((r' : ℝ) * ((V.card : ℝ) - (r' : ℝ) + 1))) +
              ((V.card : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 2)) * normSqJ V r' h := by
          linarith
        rw [halg] at hcomb
        linarith
      -- Adjointness + Cauchy–Schwarz: ‖h‖^4 = ⟨h, D g⟩^2 = ⟨U h, g⟩^2 ≤ ‖U h‖^2 ‖g‖^2
      have hcs : (normSqJ V r' h) ^ 2 ≤
          normSqJ V (r' + 1) (upOp r' (r' + 1) h) * normSqJ V (r' + 1) g := by
        have hadj : normSqJ V r' h = innerJ V (r' + 1) g (upOp r' (r' + 1) h) := by
          change innerJ V r' (downOp V (r' + 1) r' g) h = _
          exact downOp_upOp_adjoint V (by omega) hrm g h
        rw [hadj]
        unfold normSqJ innerJ
        have hcs_sum := finset_sum_mul_sq_le (V.powersetCard (r' + 1)) g (upOp r' (r' + 1) h)
        have hsq1 : ∑ R ∈ V.powersetCard (r' + 1), g R * g R =
            ∑ R ∈ V.powersetCard (r' + 1), (g R) ^ 2 :=
          Finset.sum_congr rfl (fun _ _ => (sq _).symm)
        have hsq2 : ∑ R ∈ V.powersetCard (r' + 1), upOp r' (r' + 1) h R * upOp r' (r' + 1) h R =
            ∑ R ∈ V.powersetCard (r' + 1), (upOp r' (r' + 1) h R) ^ 2 :=
          Finset.sum_congr rfl (fun _ _ => (sq _).symm)
        rw [hsq1, hsq2, div_pow, div_mul_div_comm, ← sq]
        have hcomm : (∑ R ∈ V.powersetCard (r' + 1), (upOp r' (r' + 1) h R) ^ 2) *
            (∑ R ∈ V.powersetCard (r' + 1), (g R) ^ 2) =
            (∑ R ∈ V.powersetCard (r' + 1), (g R) ^ 2) *
            (∑ R ∈ V.powersetCard (r' + 1), (upOp r' (r' + 1) h R) ^ 2) := mul_comm _ _
        rw [hcomm]
        exact div_le_div_of_nonneg_right hcs_sum (sq_nonneg _)
      have hcomb : (normSqJ V r' h) ^ 2 ≤
          ((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ))) /
            (((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1)) *
            normSqJ V r' h * normSqJ V (r' + 1) g :=
        le_trans hcs (mul_le_mul_of_nonneg_right hU_bd (normSqJ_nonneg V (r' + 1) g))
      change normSqJ V r' h ≤ _
      by_cases hh_zero : normSqJ V r' h = 0
      · rw [hh_zero]
        have hnum_nn : 0 ≤ (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ)) := by
          push_cast at hmR ⊢; nlinarith
        exact mul_nonneg (div_nonneg hnum_nn (le_of_lt hden_pos)) (normSqJ_nonneg V (r' + 1) g)
      · have hh_pos : 0 < normSqJ V r' h :=
          lt_of_le_of_ne (normSqJ_nonneg V r' h) (Ne.symm hh_zero)
        have hrew : (normSqJ V r' h) * (normSqJ V r' h) ≤
            (((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ))) /
              (((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1)) *
              normSqJ V (r' + 1) g) * (normSqJ V r' h) := by
          nlinarith
        exact le_of_mul_le_mul_right hrew hh_pos

/-- **Lemma 6(2) (Multi-step Johnson Down-Up Contraction):**
For `1 ≤ s ≤ k ≤ |V|` and mean-zero `f` on `V.powersetCard k`,
`‖D_{k → s} f‖_s^2 ≤ (s (m - k)) / (k (m - s)) · ‖f‖_k^2`. -/
theorem downOp_contraction {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hkm : k ≤ V.card)
    (f : Finset α → ℝ) (hf0 : ∑ U ∈ V.powersetCard k, f U = 0) :
    normSqJ V s (downOp V k s f) ≤
      ((s : ℝ) * ((V.card : ℝ) - k)) / ((k : ℝ) * ((V.card : ℝ) - s)) * normSqJ V k f := by
  induction k generalizing f with
  | zero => omega
  | succ k' ih =>
    by_cases heq : s = k' + 1
    · rw [← heq] at hkm hf0 ⊢
      have hself : ∀ S ∈ V.powersetCard s, downOp V s s f S = f S := by
        intro S hS
        unfold downOp
        have hflt : (V.powersetCard s).filter (fun U => S ⊆ U) = {S} := by
          ext U
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_powersetCard]
          have hS' := Finset.mem_powersetCard.mp hS
          constructor
          · rintro ⟨⟨_, hUc⟩, hSU⟩
            exact (Finset.eq_of_subset_of_card_le hSU (by omega)).symm
          · rintro rfl
            exact ⟨hS', Finset.Subset.refl _⟩
        rw [hflt, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one]
      have hnorm_eq : normSqJ V s (downOp V s s f) = normSqJ V s f := by
        unfold normSqJ innerJ
        congr 1
        refine Finset.sum_congr rfl (fun S hS => by rw [hself S hS])
      rw [hnorm_eq]
      by_cases hsm : s = V.card
      · subst hsm
        have h0 : normSqJ V V.card f = 0 := by
          unfold normSqJ innerJ
          have hpc : V.powersetCard V.card = {V} := Finset.powersetCard_self V
          rw [hpc] at hf0 ⊢
          simp only [Finset.sum_singleton] at hf0 ⊢
          simp [hf0]
        rw [h0, mul_zero]
      · have hden_ne : (s : ℝ) * ((V.card : ℝ) - s) ≠ 0 := by
          have : (s : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : s < V.card)
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          nlinarith
        rw [div_self hden_ne, one_mul]
    · have hsk' : s ≤ k' := by omega
      let g : Finset α → ℝ := downOp V (k' + 1) k' f
      have hg0 : ∑ R ∈ V.powersetCard k', g R = 0 :=
        downOp_mean_zero V (by omega) hkm f hf0
      have hstep1 := downOp_contraction_one_step V (k' + 1) (by omega) hkm f hf0
      simp only [Nat.add_sub_cancel] at hstep1
      have hIH := ih hsk' (by omega) g hg0
      -- Show downOp V k' s g agrees with downOp V (k' + 1) s f on V.powersetCard s
      have hcomp_eq : normSqJ V s (downOp V (k' + 1) s f) = normSqJ V s (downOp V k' s g) := by
        unfold normSqJ innerJ
        congr 1
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hS' := Finset.mem_powersetCard.mp hS
        have hpt : downOp V k' s g S = downOp V (k' + 1) s f S := by
          unfold g downOp
          have hswap : ∑ R ∈ (V.powersetCard k').filter (fun R => S ⊆ R),
              (∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => R ⊆ U), f U) =
              ∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => S ⊆ U),
                ((k' + 1 - s : ℕ) : ℝ) * f U := by
            have h1 : ∀ R ∈ (V.powersetCard k').filter (fun R => S ⊆ R),
                ∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => R ⊆ U), f U =
                ∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => S ⊆ U),
                  if R ⊆ U then f U else 0 := by
              intro R hR
              have hSR : S ⊆ R := (Finset.mem_filter.mp hR).2
              rw [← Finset.sum_filter]
              congr 1; ext U; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hU, hRU⟩ => ⟨⟨hU, hSR.trans hRU⟩, hRU⟩,
                fun ⟨⟨hU, _⟩, hRU⟩ => ⟨hU, hRU⟩⟩
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun U hU => ?_)
            have hU' := Finset.mem_filter.mp hU
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hcm := card_mid_subsets (k := k' + 1) (s := s) (by omega) hS hU'.1 hU'.2
            simp only [Nat.add_sub_cancel] at hcm
            rw [hcm]
          rw [← sum_div_const, hswap, ← Finset.mul_sum, div_div]
          have hch1 : Nat.choose (V.card - k') (k' + 1 - k') = V.card - k' := by
            simp
          rw [hch1]
          have hbin_step : (Nat.choose (V.card - s) (k' - s) : ℝ) * ((V.card - k' : ℕ) : ℝ) =
              ((k' + 1 - s : ℕ) : ℝ) * (Nat.choose (V.card - s) (k' + 1 - s) : ℝ) := by
            have h1 := choose_mul_choose_eq (V \ S) (k := k' + 1 - s) (s := k' - s) (by omega)
              (by rw [Finset.card_sdiff_of_subset hS'.1, hS'.2]; omega)
            rw [Finset.card_sdiff_of_subset hS'.1, hS'.2] at h1
            have hchA : Nat.choose (k' + 1 - s) (k' - s) = k' + 1 - s := by
              have : k' + 1 - s = (k' - s) + 1 := by omega
              rw [this]
              exact Nat.choose_succ_self_right (k' - s)
            have hchB :
                Nat.choose (V.card - s - (k' - s)) (k' + 1 - s - (k' - s)) = V.card - k' := by
              have ha : k' + 1 - s - (k' - s) = 1 := by omega
              have hb : V.card - s - (k' - s) = V.card - k' := by omega
              rw [ha, hb, Nat.choose_one_right]
            rw [hchA, hchB] at h1
            linarith
          have hks_pos : (0 : ℝ) < ((k' + 1 - s : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < k' + 1 - s)
          rw [mul_comm ((V.card - k' : ℕ) : ℝ), hbin_step, mul_div_mul_left _ _ (ne_of_gt hks_pos)]
        rw [hpt]
      rw [hcomp_eq]
      have hfac_nn : 0 ≤ ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) := by
        have : (k' : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (by omega : k' ≤ V.card)
        have : (s : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : s < V.card)
        have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : 1 ≤ k')
        have : (0 : ℝ) ≤ (V.card : ℝ) - k' := by linarith
        have : (0 : ℝ) < (V.card : ℝ) - s := by linarith
        positivity
      have htele : ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) *
          ((((k' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ)) /
            (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ) + 1))) =
          ((s : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ))) /
            (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - s)) := by
        have hk'ne : (k' : ℝ) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
        have hk'1ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k' + 1 ≠ 0)
        have hms_ne : (V.card : ℝ) - s ≠ 0 := by
          have : (s : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : s < V.card)
          linarith
        have hmk'_pos : (0 : ℝ) < (V.card : ℝ) - k' := by
          have : (k' : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : k' < V.card)
          linarith
        have hmk'_ne : (V.card : ℝ) - k' ≠ 0 := ne_of_gt hmk'_pos
        push_cast
        have hmk'_ne' : (V.card : ℝ) - ((k' : ℝ) + 1) + 1 ≠ 0 := by linarith
        field_simp [hk'ne, hk'1ne, hms_ne, hmk'_ne, hmk'_ne']
        ring
      calc normSqJ V s (downOp V k' s g)
          ≤ ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) *
            normSqJ V k' g := hIH
        _ ≤ ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) *
              ((((k' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ)) /
                (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ) + 1)) *
                normSqJ V (k' + 1) f) := mul_le_mul_of_nonneg_left hstep1 hfac_nn
        _ = ((s : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ))) /
              (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - s)) * normSqJ V (k' + 1) f := by
            rw [← mul_assoc, htele]

/-- Indicator function `1_A` on `Finset α`. -/
def indSet {α : Type*} [DecidableEq α] (A : Finset (Finset α)) (U : Finset α) : ℝ :=
  if U ∈ A then 1 else 0

/-- **Lemma 6(3) (Centered Expander Mixing on Johnson spaces):**
For any `A, B ⊆ V.powersetCard k` and `1 ≤ s ≤ k ≤ |V|`,
`⟨1_A, U_{s → k} D_{k → s} 1_B⟩_k ≤ μ(A) μ(B) + (s (m - k)) / (k (m - s)) · √(μ(A) μ(B))`. -/
theorem expander_mixing_downUp {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hkm : k ≤ V.card)
    {A B : Finset (Finset α)} (hA : A ⊆ V.powersetCard k) (hB : B ⊆ V.powersetCard k) :
    let μA : ℝ := (A.card : ℝ) / (Nat.choose V.card k : ℝ)
    let μB : ℝ := (B.card : ℝ) / (Nat.choose V.card k : ℝ)
    innerJ V k (indSet A) (upOp s k (downOp V k s (indSet B))) ≤
      μA * μB + ((s : ℝ) * ((V.card : ℝ) - k)) / ((k : ℝ) * ((V.card : ℝ) - s)) *
        Real.sqrt (μA * μB) := by
  intro μA μB
  have hCk_pos : (0 : ℝ) < (Nat.choose V.card k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hCs_pos : (0 : ℝ) < (Nat.choose V.card s : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans hsk hkm)
  have hCk_ne : (Nat.choose V.card k : ℝ) ≠ 0 := ne_of_gt hCk_pos
  have hCs_ne : (Nat.choose V.card s : ℝ) ≠ 0 := ne_of_gt hCs_pos
  -- Rewrite via adjointness: ⟨1_A, U D 1_B⟩_k = ⟨D 1_A, D 1_B⟩_s
  rw [← downOp_upOp_adjoint V hsk hkm (indSet A) (downOp V k s (indSet B))]
  -- Center indicators: f = 1_A - μA, g = 1_B - μB
  let f : Finset α → ℝ := fun U => indSet A U - μA
  let g : Finset α → ℝ := fun U => indSet B U - μB
  have hsum_ind : ∀ (X : Finset (Finset α)), X ⊆ V.powersetCard k →
      ∑ U ∈ V.powersetCard k, indSet X U = (X.card : ℝ) := fun X hX => by
    unfold indSet
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (V.powersetCard k).filter (fun U => U ∈ X) = X := by
      ext U; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
    rw [hflt]
  have hf0 : ∑ U ∈ V.powersetCard k, f U = 0 := by
    simp only [f, Finset.sum_sub_distrib, hsum_ind A hA, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, μA]
    field_simp [hCk_ne]; ring
  have hg0 : ∑ U ∈ V.powersetCard k, g U = 0 := by
    simp only [g, Finset.sum_sub_distrib, hsum_ind B hB, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, μB]
    field_simp [hCk_ne]; ring
  have hDf0 : ∑ S ∈ V.powersetCard s, downOp V k s f S = 0 := downOp_mean_zero V hsk hkm f hf0
  have hDg0 : ∑ S ∈ V.powersetCard s, downOp V k s g S = 0 := downOp_mean_zero V hsk hkm g hg0
  have hDA : ∀ S ∈ V.powersetCard s, downOp V k s (indSet A) S = downOp V k s f S + μA := by
    intro S hS
    have hconst := downOp_const V hsk hkm μA hS
    unfold downOp at hconst ⊢
    have hsub : ∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U =
        (∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), indSet A U) -
        (∑ _U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), μA) := by
      simp only [f, Finset.sum_sub_distrib]
    rw [hsub, sub_div, hconst]; ring
  have hDB : ∀ S ∈ V.powersetCard s, downOp V k s (indSet B) S = downOp V k s g S + μB := by
    intro S hS
    have hconst := downOp_const V hsk hkm μB hS
    unfold downOp at hconst ⊢
    have hsub : ∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), g U =
        (∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), indSet B U) -
        (∑ _U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), μB) := by
      simp only [g, Finset.sum_sub_distrib]
    rw [hsub, sub_div, hconst]; ring
  -- Expand ⟨D 1_A, D 1_B⟩_s = μA μB + ⟨D f, D g⟩_s
  have hsplit : innerJ V s (downOp V k s (indSet A)) (downOp V k s (indSet B)) =
      μA * μB + innerJ V s (downOp V k s f) (downOp V k s g) := by
    unfold innerJ
    have hpt : ∀ S ∈ V.powersetCard s,
        downOp V k s (indSet A) S * downOp V k s (indSet B) S =
        downOp V k s f S * downOp V k s g S + μB * downOp V k s f S +
        μA * downOp V k s g S + μA * μB := fun S hS => by
      rw [hDA S hS, hDB S hS]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hDf0, hDg0,
      mul_zero, mul_zero, add_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, add_div, mul_div_cancel_left₀ _ hCs_ne]
    ring
  rw [hsplit]
  -- Bound ‖f‖^2 ≤ μA and ‖g‖^2 ≤ μB
  have hnorm_le : ∀ (X : Finset (Finset α)), X ⊆ V.powersetCard k →
      normSqJ V k (fun U => indSet X U - (X.card : ℝ) / (Nat.choose V.card k : ℝ)) ≤
      (X.card : ℝ) / (Nat.choose V.card k : ℝ) := by
    intro X hX
    let μX : ℝ := (X.card : ℝ) / (Nat.choose V.card k : ℝ)
    unfold normSqJ innerJ
    have hpt : ∀ U ∈ V.powersetCard k,
        (indSet X U - μX) * (indSet X U - μX) = indSet X U - 2 * μX * indSet X U + μX ^ 2 := by
      intro U _
      unfold indSet; split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_ind X hX, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    have hval : ((X.card : ℝ) - 2 * μX * (X.card : ℝ) + (Nat.choose V.card k : ℝ) * μX ^ 2) /
        (Nat.choose V.card k : ℝ) = μX - μX ^ 2 := by
      simp only [μX]; field_simp [hCk_ne]; ring
    rw [hval]
    linarith [sq_nonneg μX]
  have hf_norm : normSqJ V k f ≤ μA := hnorm_le A hA
  have hg_norm : normSqJ V k g ≤ μB := hnorm_le B hB
  -- Cauchy–Schwarz on ⟨D f, D g⟩_s + contraction
  have hDf_bd := downOp_contraction V hs hsk hkm f hf0
  have hDg_bd := downOp_contraction V hs hsk hkm g hg0
  let lam1 : ℝ := ((s : ℝ) * ((V.card : ℝ) - k)) / ((k : ℝ) * ((V.card : ℝ) - s))
  have hlam1_nn : 0 ≤ lam1 := by
    unfold lam1
    have : (k : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hkm
    have : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
    have : (0 : ℝ) ≤ (V.card : ℝ) - k := by linarith
    have : (0 : ℝ) ≤ (V.card : ℝ) - s := by linarith
    positivity
  have hDf_le : normSqJ V s (downOp V k s f) ≤ lam1 * μA :=
    le_trans hDf_bd (mul_le_mul_of_nonneg_left hf_norm hlam1_nn)
  have hDg_le : normSqJ V s (downOp V k s g) ≤ lam1 * μB :=
    le_trans hDg_bd (mul_le_mul_of_nonneg_left hg_norm hlam1_nn)
  have hcs_s : (innerJ V s (downOp V k s f) (downOp V k s g)) ^ 2 ≤
      normSqJ V s (downOp V k s f) * normSqJ V s (downOp V k s g) := by
    unfold normSqJ innerJ
    have h1 := finset_sum_mul_sq_le (V.powersetCard s) (downOp V k s f) (downOp V k s g)
    have hsq1 : ∑ R ∈ V.powersetCard s, downOp V k s f R * downOp V k s f R =
        ∑ R ∈ V.powersetCard s, (downOp V k s f R) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hsq2 : ∑ R ∈ V.powersetCard s, downOp V k s g R * downOp V k s g R =
        ∑ R ∈ V.powersetCard s, (downOp V k s g R) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    rw [hsq1, hsq2, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hprod_le : normSqJ V s (downOp V k s f) * normSqJ V s (downOp V k s g) ≤
      (lam1 * Real.sqrt (μA * μB)) ^ 2 := by
    have hμAB_nn : 0 ≤ μA * μB := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hCk_pos))
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hCk_pos))
    have hsq_rt : (lam1 * Real.sqrt (μA * μB)) ^ 2 = (lam1 * μA) * (lam1 * μB) := by
      rw [mul_pow, Real.sq_sqrt hμAB_nn]; ring
    rw [hsq_rt]
    exact mul_le_mul hDf_le hDg_le (normSqJ_nonneg V s _)
      (mul_nonneg hlam1_nn (div_nonneg (Nat.cast_nonneg _) (le_of_lt hCk_pos)))
  have hinner_le : innerJ V s (downOp V k s f) (downOp V k s g) ≤ lam1 * Real.sqrt (μA * μB) := by
    have hrhs_nn : 0 ≤ lam1 * Real.sqrt (μA * μB) := mul_nonneg hlam1_nn (Real.sqrt_nonneg _)
    nlinarith [le_trans hcs_s hprod_le,
      sq_nonneg (innerJ V s (downOp V k s f) (downOp V k s g) - lam1 * Real.sqrt (μA * μB))]
  linarith

end MMS10k

end

end Papers.mms_linear_10k
