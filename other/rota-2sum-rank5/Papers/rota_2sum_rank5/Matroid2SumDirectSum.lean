module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Rota's Basis Conjecture for Two-Sums of Rank at Most Four Matroids and
All Rank-Five Matroids Without Three-Connected Simplification",
Hexagon 2612.01721v1 (2026), https://hexagonmath.org/2612.01721v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/rota-2sum-rank5-lean/tree/7da42aa3642cb3119ff633caa0c3a49606685cbc
-/

public import Papers.rota_2sum_rank5.Matroid2SumTheoremB1

/-!
# Direct-Sum and Sigma-Gluing Lifting Theorems

Section 4 of `Matroid2SumCore`: arbitrary `Matroid.sigma`, `disjointSum`,
and two-sum direct-sum lifting.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 4: Direct-Sum Lifting Theorems
(Arbitrary `Matroid.sigma`, `disjointSum`, `sum`, & Venn-4 Two-Sum Direct Sums) -/

section DirectSumLifting

/-- Rank additivity for disjoint sums of two matroids. -/
theorem eRank_disjointSum {α : Type*} (M₁ M₂ : Matroid α) (hdisj : Disjoint M₁.E M₂.E) :
    (M₁.disjointSum M₂ hdisj).eRank = M₁.eRank + M₂.eRank := by
  obtain ⟨B, hB⟩ := (M₁.disjointSum M₂ hdisj).exists_isBase
  obtain ⟨B₁, B₂, hB₁, hB₂, hd, rfl⟩ := hB.eq_union_image_of_disjointSum
  rw [← hB.encard_eq_eRank, ← hB₁.encard_eq_eRank, ← hB₂.encard_eq_eRank,
    Set.encard_union_eq hd]

/-- Rank additivity for `Matroid.sum`. -/
theorem eRank_sum {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β) :
    (M₁.sum M₂).eRank = M₁.eRank + M₂.eRank := by
  obtain ⟨B₁, hB₁⟩ := M₁.exists_isBase
  obtain ⟨B₂, hB₂⟩ := M₂.exists_isBase
  let B : Set (α ⊕ β) := (Sum.inl '' B₁) ∪ (Sum.inr '' B₂)
  have hB : (M₁.sum M₂).IsBase B := by
    rw [Matroid.sum_isBase_iff]
    constructor
    · have : Sum.inl ⁻¹' B = B₁ := by ext x; simp [B]
      rwa [this]
    · have : Sum.inr ⁻¹' B = B₂ := by ext y; simp [B]
      rwa [this]
  have hd : Disjoint (Sum.inl '' B₁) (Sum.inr '' B₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [← hB.encard_eq_eRank, Set.encard_union_eq hd,
    Sum.inl_injective.encard_image, Sum.inr_injective.encard_image,
    hB₁.encard_eq_eRank, hB₂.encard_eq_eRank]

/-- Rank additivity for finite indexed direct sums (`Matroid.sigma`). -/
theorem eRank_sigma {t : ℕ} {α : Fin t → Type*} (M : (s : Fin t) → Matroid (α s)) :
    (Matroid.sigma M).eRank = ∑ s : Fin t, (M s).eRank := by
  obtain ⟨B, hB⟩ := (Matroid.sigma M).exists_isBase
  have hBs : ∀ s, (M s).IsBase (Sigma.mk s ⁻¹' B) := (Matroid.sigma_isBase_iff).mp hB
  have hB_eq : B = ⋃ s : Fin t, Sigma.mk s '' (Sigma.mk s ⁻¹' B) := by
    ext ⟨s, a⟩
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · intro h; exact ⟨s, a, h, rfl⟩
    · rintro ⟨s', a', h, heq⟩
      rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, ha⟩
      simpa [eq_of_heq ha] using h
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin t))
      (fun s => Sigma.mk s '' (Sigma.mk s ⁻¹' B)) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨s, a⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩
    have e1 := (Sigma.mk.inj_iff.mp h1).1
    have e2 := (Sigma.mk.inj_iff.mp h2).1
    exact hne (e1.trans e2.symm)
  have hsum : ∀ (S : Finset (Fin t)),
      (⋃ s ∈ S, Sigma.mk s '' (Sigma.mk s ⁻¹' B)).encard = ∑ s ∈ S, (M s).eRank := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.encard_union_eq, ih,
        Function.Injective.encard_image (fun x y h => eq_of_heq (Sigma.mk.inj_iff.mp h).2),
        (hBs a).encard_eq_eRank]
      rw [Set.disjoint_iUnion₂_right]
      intro s hs
      exact hdisj (Set.mem_univ a) (Set.mem_univ s) (fun h => ha (h ▸ hs))
  have hB_bi : B = ⋃ s ∈ (Finset.univ : Finset (Fin t)), Sigma.mk s '' (Sigma.mk s ⁻¹' B) := by
    simpa using hB_eq
  rw [← hB.encard_eq_eRank, hB_bi]
  exact hsum Finset.univ

-- Prefix-sum block decoder on `Fin (∑ s, r s)`
private def prefixSum : ∀ {t : ℕ}, (Fin t → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, r => r 0 + prefixSum (fun s => r s.succ)

private def prefixOff : ∀ {t : ℕ}, (Fin t → ℕ) → Fin t → ℕ
  | 0, _, s => Fin.elim0 s
  | _ + 1, r, s => Fin.cases 0 (fun s' => r 0 + prefixOff (fun u => r u.succ) s') s

private lemma prefixOff_add_lt : ∀ {t : ℕ} (r : Fin t → ℕ) (s : Fin t) (d : Fin (r s)),
    prefixOff r s + d.val < prefixSum r
  | 0, _, s, _ => Fin.elim0 s
  | _ + 1, r, s, d => by
    refine Fin.cases ?_ ?_ s d
    · intro d; simp only [prefixOff, prefixSum, Fin.cases_zero, Nat.zero_add]
      exact Nat.lt_of_lt_of_le d.isLt (Nat.le_add_right _ _)
    · intro s' d; simp only [prefixOff, prefixSum, Fin.cases_succ, Nat.add_assoc]
      exact Nat.add_lt_add_left (prefixOff_add_lt (fun u => r u.succ) s' d) _

private lemma prefixSum_eq_finset_sum : ∀ {t : ℕ} (r : Fin t → ℕ), prefixSum r = ∑ s, r s
  | 0, _ => by simp [prefixSum]
  | _ + 1, r => by
    simp only [prefixSum, Fin.sum_univ_succ]
    rw [prefixSum_eq_finset_sum (fun u => r u.succ)]

private def decodeBlock : ∀ {t : ℕ} (r : Fin t → ℕ), Fin (prefixSum r) →
    (s : Fin t) × Fin (r s)
  | 0, _, k => Fin.elim0 k
  | _ + 1, r, k =>
    if h : k.val < r 0 then ⟨0, ⟨k.val, h⟩⟩
    else
      let res := decodeBlock (fun u => r u.succ) ⟨k.val - r 0, by
        have hk := k.isLt; simp only [prefixSum] at hk; omega⟩
      ⟨res.1.succ, res.2⟩

private lemma encode_decode : ∀ {t : ℕ} (r : Fin t → ℕ) (k : Fin (prefixSum r)),
    prefixOff r (decodeBlock r k).1 + (decodeBlock r k).2.val = k.val
  | 0, _, k => Fin.elim0 k
  | _ + 1, r, k => by
    by_cases h : k.val < r 0
    · have hd : decodeBlock r k = ⟨0, ⟨k.val, h⟩⟩ := by simp only [decodeBlock, dite_eq_left h]
      rw [hd]; simp [prefixOff]
    · set k' : Fin (prefixSum (fun u => r u.succ)) :=
        ⟨k.val - r 0, by have hk := k.isLt; simp only [prefixSum] at hk; omega⟩
      have hd : decodeBlock r k =
          ⟨(decodeBlock (fun u => r u.succ) k').1.succ,
           (decodeBlock (fun u => r u.succ) k').2⟩ := by
        simp only [decodeBlock, dite_eq_right h]; rfl
      rw [hd]; simp only [prefixOff, Fin.cases_succ, Nat.add_assoc]
      have ih := encode_decode (fun u => r u.succ) k'
      rw [ih]; dsimp only [k']; omega

private lemma decode_encode : ∀ {t : ℕ} (r : Fin t → ℕ) (s : Fin t) (d : Fin (r s)),
    decodeBlock r ⟨prefixOff r s + d.val, prefixOff_add_lt r s d⟩ = ⟨s, d⟩
  | 0, _, s, _ => Fin.elim0 s
  | _ + 1, r, s, d => by
    refine Fin.cases ?_ ?_ s d
    · intro d
      have hlt : prefixOff r 0 + d.val < r 0 := by simp [prefixOff, d.isLt]
      dsimp only [decodeBlock]; rw [dite_eq_left hlt]
      simp [prefixOff]
    · intro s' d
      have hnot : ¬ (prefixOff r s'.succ + d.val < r 0) := by
        simp only [prefixOff, Fin.cases_succ]; omega
      dsimp only [decodeBlock]; rw [dite_eq_right hnot]
      have hsub : prefixOff r s'.succ + d.val - r 0 = prefixOff (fun u => r u.succ) s' + d.val := by
        simp only [prefixOff, Fin.cases_succ]; omega
      have ih := decode_encode (fun u => r u.succ) s' d
      have hfin : (⟨prefixOff r s'.succ + d.val - r 0, by
          have hk := prefixOff_add_lt r s'.succ d; simp only [prefixSum] at hk; omega⟩ :
          Fin (prefixSum (fun u => r u.succ))) =
          ⟨prefixOff (fun u => r u.succ) s' + d.val,
            prefixOff_add_lt (fun u => r u.succ) s' d⟩ := Fin.ext hsub
      rw [hfin, ih]

/-- **Direct-Sum Cyclic-Band Lifting Theorem (`Matroid.sigma`):**
If every component `M s` has an order-preserving cyclic `(r s)`-band of length `k ≥ ∑ s, r s`,
then `Matroid.sigma M` has an order-preserving cyclic `(∑ s, r s)`-band of length `k`! -/
theorem sigma_hasCyclicBand_of_components {t : ℕ} {α : Fin t → Type*}
    (M : (s : Fin t) → Matroid (α s)) (r : Fin t → ℕ) {k : ℕ}
    (hMr : ∀ s, (M s).eRank = r s)
    (hcomp : ∀ s, HasCyclicBand (M s) (r s) k) :
    HasCyclicBand (Matroid.sigma M) (∑ s, r s) k := by
  rw [← prefixSum_eq_finset_sum r]
  have hMr_tot : (Matroid.sigma M).eRank = (prefixSum r : ℕ) := by
    rw [eRank_sigma, prefixSum_eq_finset_sum]; simp_rw [hMr]; rw [Nat.cast_sum]
  apply hasCyclicBand_of_range hMr_tot
  intro B hB
  have hex : ∀ s : Fin t, ∃ f : Fin k → Fin (r s) → α s,
      (∀ i, Function.Injective (f i) ∧ Set.range (f i) = Sigma.mk s ⁻¹' B i) ∧
      (∀ j : Fin k, (M s).IsBase (Set.range fun d : Fin (r s) =>
        f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)) :=
    fun s => hcomp s (fun i => Sigma.mk s ⁻¹' B i) (fun i => hB i s)
  choose f hf_row hf_col using hex
  let F : Fin k → Fin (prefixSum r) → (s : Fin t) × α s := fun i D =>
    let sd := decodeBlock r D
    ⟨sd.1, f sd.1 i sd.2⟩
  refine ⟨F, fun i => ?_, fun j s => ?_⟩
  · ext ⟨s, a⟩
    simp only [mem_range]
    constructor
    · rintro ⟨D, hD⟩
      dsimp only [F] at hD
      rcases Sigma.mk.inj_iff.mp hD with ⟨hs, ha⟩
      subst hs
      have hmem : a ∈ Set.range (f (decodeBlock r D).1 i) := ⟨_, eq_of_heq ha⟩
      rw [(hf_row _ i).2] at hmem; exact hmem
    · intro hmem
      have hmem' : a ∈ Set.range (f s i) := by rw [(hf_row s i).2]; exact hmem
      obtain ⟨d, hd⟩ := hmem'
      refine ⟨⟨prefixOff r s + d.val, prefixOff_add_lt r s d⟩, ?_⟩
      dsimp only [F]
      rw [decode_encode r s d, hd]
  · have hk_pos : 0 < k := Nat.zero_lt_of_lt j.isLt
    let js : Fin k := ⟨(j.val + prefixOff r s) % k, Nat.mod_lt _ hk_pos⟩
    have heq : Sigma.mk s ⁻¹' Set.range (fun D : Fin (prefixSum r) =>
        F ⟨(j.val + D.val) % k, Nat.mod_lt _ hk_pos⟩ D) =
        Set.range (fun d : Fin (r s) =>
          f s ⟨(js.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
      ext a; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨D, hD⟩
        dsimp only [F] at hD
        obtain ⟨hs, ha⟩ := Sigma.mk.inj_iff.mp hD
        set sd := decodeBlock r D with hsd_def
        have henc : prefixOff r sd.1 + sd.2.val = D.val := encode_decode r D
        rcases sd with ⟨s', d'⟩
        dsimp only at hs ha henc
        subst hs
        refine ⟨d', ?_⟩
        have hival : (js.val + d'.val) % k = (j.val + D.val) % k := by
          dsimp only [js]
          rw [Nat.mod_add_mod, Nat.add_assoc, henc]
        have hfin : (⟨(js.val + d'.val) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(j.val + D.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]; exact eq_of_heq ha
      · rintro ⟨d, rfl⟩
        let D : Fin (prefixSum r) := ⟨prefixOff r s + d.val, prefixOff_add_lt r s d⟩
        refine ⟨D, ?_⟩
        dsimp only [F]
        rw [decode_encode r s d]
        have hival : (j.val + D.val) % k = (js.val + d.val) % k := by
          dsimp only [js, D]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hfin : (⟨(j.val + D.val) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(js.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]
    rw [heq]; exact hf_col s js

/-- **Direct-Sum Rota Lifting Theorem (`Matroid.sigma`):** -/
theorem sigma_satisfiesRota_of_components {t : ℕ} {α : Fin t → Type*}
    (M : (s : Fin t) → Matroid (α s)) (r : Fin t → ℕ)
    (hMr : ∀ s, (M s).eRank = r s)
    (hcomp : ∀ s, HasCyclicBand (M s) (r s) (∑ u, r u)) :
    SatisfiesRota (Matroid.sigma M) (∑ s, r s) :=
  satisfiesRota_of_hasCyclicBand (sigma_hasCyclicBand_of_components M r hMr hcomp)

/-- Binary `Matroid.sum` cyclic-band lifting. -/
theorem sum_hasCyclicBand_of_components {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β)
    {r₁ r₂ k : ℕ} (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (hc₁ : HasCyclicBand M₁ r₁ k) (hc₂ : HasCyclicBand M₂ r₂ k) :
    HasCyclicBand (M₁.sum M₂) (r₁ + r₂) k := by
  have hMr : (M₁.sum M₂).eRank = (r₁ + r₂ : ℕ) := by
    rw [eRank_sum, h1, h2]; norm_cast
  apply hasCyclicBand_of_range hMr
  intro B hB
  obtain ⟨f₁, hrow₁, hcol₁⟩ :=
    hc₁ (fun i => Sum.inl ⁻¹' B i) (fun i => (Matroid.sum_isBase_iff.mp (hB i)).1)
  obtain ⟨f₂, hrow₂, hcol₂⟩ :=
    hc₂ (fun i => Sum.inr ⁻¹' B i) (fun i => (Matroid.sum_isBase_iff.mp (hB i)).2)
  let F : Fin k → Fin (r₁ + r₂) → α ⊕ β := fun i d =>
    if hlt : d.val < r₁ then Sum.inl (f₁ i ⟨d.val, hlt⟩)
    else Sum.inr (f₂ i ⟨d.val - r₁, by omega⟩)
  refine ⟨F, fun i => ?_, fun j => ?_⟩
  · ext z; cases z with
    | inl x =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < r₁
        · rw [dite_eq_left hlt] at hd; cases hd
          have : f₁ i ⟨d.val, hlt⟩ ∈ Set.range (f₁ i) := ⟨_, rfl⟩
          rw [(hrow₁ i).2] at this; exact this
        · rw [dite_eq_right hlt] at hd; cases hd
      · intro hx
        have hmem : x ∈ Set.range (f₁ i) := by rw [(hrow₁ i).2]; exact hx
        obtain ⟨d, rfl⟩ := hmem
        exact ⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩
    | inr y =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < r₁
        · rw [dite_eq_left hlt] at hd; cases hd
        · rw [dite_eq_right hlt] at hd; cases hd
          have : f₂ i ⟨d.val - r₁, by omega⟩ ∈ Set.range (f₂ i) := ⟨_, rfl⟩
          rw [(hrow₂ i).2] at this; exact this
      · intro hy
        have hmem : y ∈ Set.range (f₂ i) := by rw [(hrow₂ i).2]; exact hy
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨r₁ + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (r₁ + d.val < r₁) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]
        congr 2; exact Fin.ext (by dsimp; omega)
  · have hk_pos : 0 < k := Nat.zero_lt_of_lt j.isLt
    rw [Matroid.sum_isBase_iff]
    constructor
    · have heq : Sum.inl ⁻¹' Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
          Set.range (fun d : Fin r₁ =>
            f₁ ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
        ext x; simp only [mem_preimage, mem_range]
        constructor
        · rintro ⟨d, hd⟩; dsimp only [F] at hd
          by_cases hlt : d.val < r₁
          · rw [dite_eq_left hlt] at hd; cases hd; exact ⟨⟨d.val, hlt⟩, rfl⟩
          · rw [dite_eq_right hlt] at hd; cases hd
        · rintro ⟨d, rfl⟩; exact ⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩
      rw [heq]; exact hcol₁ j
    · let jr : Fin k := ⟨(j.val + r₁) % k, Nat.mod_lt _ hk_pos⟩
      have heq : Sum.inr ⁻¹' Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
          Set.range (fun d : Fin r₂ =>
            f₂ ⟨(jr.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
        ext y; simp only [mem_preimage, mem_range]
        constructor
        · rintro ⟨d, hd⟩; dsimp only [F] at hd
          by_cases hlt : d.val < r₁
          · rw [dite_eq_left hlt] at hd; cases hd
          · rw [dite_eq_right hlt] at hd; cases hd
            refine ⟨⟨d.val - r₁, by omega⟩, ?_⟩
            have hival : (jr.val + (d.val - r₁)) % k = (j.val + d.val) % k := by
              dsimp only [jr]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin : (⟨(jr.val + (d.val - r₁)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
            rw [hfin]
        · rintro ⟨d, rfl⟩
          refine ⟨⟨r₁ + d.val, by omega⟩, ?_⟩
          have hnot : ¬ (r₁ + d.val < r₁) := by omega
          dsimp only [F]; rw [dite_eq_right hnot]
          have hival : (j.val + (r₁ + d.val)) % k = (jr.val + d.val) % k := by
            dsimp only [jr]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hfin : (⟨(j.val + (r₁ + d.val)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
              ⟨(jr.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
          rw [hfin]; congr 2; exact Fin.ext (by dsimp; omega)
      rw [heq]; exact hcol₂ jr

/-- Binary `Matroid.disjointSum` Rota lifting from cyclic bands. -/
theorem disjointSum_satisfiesRota_of_components {α : Type*} (M₁ M₂ : Matroid α)
    (hdisj : Disjoint M₁.E M₂.E) {r₁ r₂ : ℕ}
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (hc₁ : HasCyclicBand M₁ r₁ (r₁ + r₂)) (hc₂ : HasCyclicBand M₂ r₂ (r₁ + r₂)) :
    SatisfiesRota (M₁.disjointSum M₂ hdisj) (r₁ + r₂) := by
  apply satisfiesRota_of_hasCyclicBand
  have hMr : (M₁.disjointSum M₂ hdisj).eRank = (r₁ + r₂ : ℕ) := by
    rw [eRank_disjointSum, h1, h2]; norm_cast
  apply hasCyclicBand_of_range hMr
  intro B hB
  have hB1 : ∀ i, M₁.IsBase (B i ∩ M₁.E) := fun i => ((Matroid.disjointSum_isBase_iff).mp (hB i)).1
  have hB2 : ∀ i, M₂.IsBase (B i ∩ M₂.E) :=
    fun i => ((Matroid.disjointSum_isBase_iff).mp (hB i)).2.1
  have hBsub : ∀ i, B i ⊆ M₁.E ∪ M₂.E := fun i => ((Matroid.disjointSum_isBase_iff).mp (hB i)).2.2
  obtain ⟨f₁, hrow₁, hcol₁⟩ := hc₁ _ hB1
  obtain ⟨f₂, hrow₂, hcol₂⟩ := hc₂ _ hB2
  have hf₁E : ∀ i d, f₁ i d ∈ M₁.E := fun i d => by
    have : f₁ i d ∈ Set.range (f₁ i) := ⟨d, rfl⟩
    rw [(hrow₁ i).2] at this; exact this.2
  have hf₂E : ∀ i d, f₂ i d ∈ M₂.E := fun i d => by
    have : f₂ i d ∈ Set.range (f₂ i) := ⟨d, rfl⟩
    rw [(hrow₂ i).2] at this; exact this.2
  let F : Fin (r₁ + r₂) → Fin (r₁ + r₂) → α := fun i d =>
    if hlt : d.val < r₁ then f₁ i ⟨d.val, hlt⟩
    else f₂ i ⟨d.val - r₁, by omega⟩
  refine ⟨F, fun i => ?_, fun j => ?_⟩
  · have hBi : B i = (B i ∩ M₁.E) ∪ (B i ∩ M₂.E) := by
      ext a; constructor
      · intro ha; rcases hBsub i ha with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    rw [hBi, ← (hrow₁ i).2, ← (hrow₂ i).2]
    ext a; simp only [mem_range, mem_union]
    constructor
    · rintro ⟨d, rfl⟩; dsimp only [F]; split_ifs with hlt
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rintro (⟨d, rfl⟩ | ⟨d, rfl⟩)
      · exact ⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩
      · refine ⟨⟨r₁ + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (r₁ + d.val < r₁) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]; congr 1; exact Fin.ext (by dsimp; omega)
  · have hn_pos : 0 < r₁ + r₂ := Nat.zero_lt_of_lt j.isLt
    rw [Matroid.disjointSum_isBase_iff]
    refine ⟨?_, ?_, ?_⟩
    · have heq : Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) ∩ M₁.E =
          Set.range (fun d : Fin r₁ =>
            f₁ ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) := by
        ext a; simp only [mem_inter_iff, mem_range]
        constructor
        · rintro ⟨⟨d, rfl⟩, ha⟩; dsimp only [F] at ha ⊢; split_ifs at ha ⊢ with hlt
          · exact ⟨⟨d.val, hlt⟩, rfl⟩
          · exact absurd ha (Disjoint.notMem_of_mem_right hdisj (hf₂E _ _))
        · rintro ⟨d, rfl⟩
          exact ⟨⟨⟨d.val, by omega⟩, by simp [F, d.isLt]⟩, hf₁E _ _⟩
      rw [heq]; exact hcol₁ j
    · let jr : Fin (r₁ + r₂) := ⟨(j.val + r₁) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩
      have heq : Set.range (fun d : Fin (r₁ + r₂) =>
          F ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) ∩ M₂.E =
          Set.range (fun d : Fin r₂ =>
            f₂ ⟨(jr.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ d) := by
        ext a; simp only [mem_inter_iff, mem_range]
        constructor
        · rintro ⟨⟨d, rfl⟩, ha⟩; dsimp only [F] at ha ⊢; split_ifs at ha ⊢ with hlt
          · exact absurd ha (Disjoint.notMem_of_mem_left hdisj (hf₁E _ _))
          · refine ⟨⟨d.val - r₁, by omega⟩, ?_⟩
            have hival : (jr.val + (d.val - r₁)) % (r₁ + r₂) = (j.val + d.val) % (r₁ + r₂) := by
              dsimp only [jr]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin :
                (⟨(jr.val + (d.val - r₁)) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ : Fin (r₁ + r₂)) =
                ⟨(j.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
            rw [hfin]
        · rintro ⟨d, rfl⟩
          refine ⟨⟨⟨r₁ + d.val, by omega⟩, ?_⟩, hf₂E _ _⟩
          have hnot : ¬ (r₁ + d.val < r₁) := by omega
          dsimp only [F]; rw [dite_eq_right hnot]
          have hival : (j.val + (r₁ + d.val)) % (r₁ + r₂) = (jr.val + d.val) % (r₁ + r₂) := by
            dsimp only [jr]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hfin :
              (⟨(j.val + (r₁ + d.val)) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ : Fin (r₁ + r₂)) =
              ⟨(jr.val + d.val) % (r₁ + r₂), Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
          rw [hfin]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [heq]; exact hcol₂ jr
    · rintro _ ⟨d, rfl⟩; dsimp only [F]; split_ifs with hlt
      · exact Or.inl (hf₁E _ _)
      · exact Or.inr (hf₂E _ _)

/-- **Direct Sum with 1 Two-Sum Summand + Arbitrarily Many Cyclic-Band Summands:**
If `T = twoSum M₁ p₁ M₂ p₂` (with contiguous pinned cyclic bands on `M₁, M₂`) and
`N : (s : Fin t) → Matroid (γ s)` have order-preserving cyclic bands at total rank
`n = (r₁ + r₂ - 1) + ∑ s, r s`, then `T.sum (Matroid.sigma N)` satisfies Rota's Basis Conjecture! -/
theorem rota_directSum_one_twoSum
    {α₁ α₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s)
    (hpin₁ : ∀ m ≤ (r₁ + r₂ - 1) + ∑ s, r s,
      HasContiguousPinnedCyclicBand M₁ r₁ p₁ ((r₁ + r₂ - 1) + ∑ s, r s) m)
    (hpin₂ : ∀ m ≤ (r₁ + r₂ - 1) + ∑ s, r s,
      HasContiguousPinnedCyclicBand M₂ r₂ p₂ ((r₁ + r₂ - 1) + ∑ s, r s) m)
    (hNcb : ∀ s, HasCyclicBand (N s) (r s) ((r₁ + r₂ - 1) + ∑ u, r u)) :
    SatisfiesRota ((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + ∑ s, r s) := by
  classical
  set rT := r₁ + r₂ - 1
  set rS := ∑ s, r s
  set n := rT + rS
  let T := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
  let S := Matroid.sigma N
  have hT_rk : T.eRank = (rT : ℕ) := eRank_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ h1 h2 hr₂
  have hS_rk : S.eRank = (rS : ℕ) := by
    rw [eRank_sigma]; simp_rw [hNr]; rw [Nat.cast_sum]
  have hS_cb : HasCyclicBand S rS n := sigma_hasCyclicBand_of_components N r hNr hNcb
  apply satisfiesRota_of_hasCyclicBandUpToPerm
  intro B hB
  let BT : Fin n → Set (α₁ ⊕ α₂) := fun i => Sum.inl ⁻¹' B i
  let BS : Fin n → Set ((s : Fin t) × γ s) := fun i => Sum.inr ⁻¹' B i
  have hBT : ∀ i, T.IsBase (BT i) := fun i => (Matroid.sum_isBase_iff.mp (hB i)).1
  have hBS : ∀ i, S.IsBase (BS i) := fun i => (Matroid.sum_isBase_iff.mp (hB i)).2
  let P : Fin n → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ BT i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT i})
  obtain ⟨σ, k₁, hk₁, hσ⟩ := exists_perm_contiguous_one P
  have harc : ∀ i : Fin n,
      ((i.val + n - 0 % n) % n < k₁ →
        M₁.IsBase {x | Sum.inl x ∈ BT (σ i)} ∧
        M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT (σ i)})) ∧
      (k₁ ≤ (i.val + n - 0 % n) % n →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ BT (σ i)}) ∧
        M₂.IsBase {y | Sum.inr y ∈ BT (σ i)}) := by
    intro i
    have hm : (i.val + n - 0 % n) % n = i.val := by
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hm]
    refine ⟨fun hlt => (hσ i).mpr hlt, fun hge => ?_⟩
    exact (hBT (σ i)).2.resolve_left (fun hp => Nat.not_lt.mpr hge ((hσ i).mp hp))
  obtain ⟨fT, hfT_row, hfT_col⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ (by omega)
      hpin₁ hpin₂ (fun i => BT (σ i)) (fun i => hBT (σ i)) 0 k₁ hk₁ harc
  obtain ⟨fS, hfS_row, hfS_col⟩ := hS_cb (fun i => BS (σ i)) (fun i => hBS (σ i))
  let F : Fin n → Fin n → (α₁ ⊕ α₂) ⊕ ((s : Fin t) × γ s) := fun i d =>
    if hlt : d.val < rT then Sum.inl (fT i ⟨d.val, hlt⟩)
    else Sum.inr (fS i ⟨d.val - rT, by omega⟩)
  have hFrow : ∀ i, Set.range (F i) = B (σ i) := by
    intro i; ext z; cases z with
    | inl x =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd
          have : fT i ⟨d.val, hlt⟩ ∈ Set.range (fT i) := ⟨_, rfl⟩
          rw [(hfT_row i).2] at this; exact this
        · rw [dite_eq_right hlt] at hd; cases hd
      · intro hx; have hmem : x ∈ Set.range (fT i) := by rw [(hfT_row i).2]; exact hx
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨d.val, by omega⟩, ?_⟩
        dsimp only [F]; rw [dite_eq_left d.isLt]
    | inr y =>
      simp only [mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd
        · rw [dite_eq_right hlt] at hd; cases hd
          have : fS i ⟨d.val - rT, by omega⟩ ∈ Set.range (fS i) := ⟨_, rfl⟩
          rw [(hfS_row i).2] at this; exact this
      · intro hy; have hmem : y ∈ Set.range (fS i) := by rw [(hfS_row i).2]; exact hy
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨rT + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (rT + d.val < rT) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]; congr 2; exact Fin.ext (by dsimp; omega)
  have hMr : (T.sum S).eRank = (n : ℕ) := by rw [eRank_sum, hT_rk, hS_rk]; norm_cast
  refine ⟨σ, F,
    fun i => ⟨injective_of_range_encard (hFrow i) ((hB (σ i)).encard_eq_eRank.trans hMr), hFrow i⟩,
    fun j => ?_⟩
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [Matroid.sum_isBase_iff]
  constructor
  · have heq : Sum.inl ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) =
        Set.range (fun d : Fin rT => fT ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext x; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd; exact ⟨⟨d.val, hlt⟩, rfl⟩
        · rw [dite_eq_right hlt] at hd; cases hd
      · rintro ⟨d, rfl⟩
        refine ⟨⟨d.val, by omega⟩, ?_⟩
        dsimp only [F]; rw [dite_eq_left d.isLt]
    rw [heq]; exact hfT_col j
  · let jr : Fin n := ⟨(j.val + rT) % n, Nat.mod_lt _ hn_pos⟩
    have heq : Sum.inr ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) =
        Set.range (fun d : Fin rS => fS ⟨(jr.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext y; simp only [mem_preimage, mem_range]
      constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases hlt : d.val < rT
        · rw [dite_eq_left hlt] at hd; cases hd
        · rw [dite_eq_right hlt] at hd; cases hd
          refine ⟨⟨d.val - rT, by omega⟩, ?_⟩
          have hival : (jr.val + (d.val - rT)) % n = (j.val + d.val) % n := by
            dsimp only [jr]; rw [Nat.mod_add_mod]; congr 1; omega
          have hfin : (⟨(jr.val + (d.val - rT)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
              ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
          rw [hfin]
      · rintro ⟨d, rfl⟩
        refine ⟨⟨rT + d.val, by omega⟩, ?_⟩
        have hnot : ¬ (rT + d.val < rT) := by omega
        dsimp only [F]; rw [dite_eq_right hnot]
        have hival : (j.val + (rT + d.val)) % n = (jr.val + d.val) % n := by
          dsimp only [jr]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hfin : (⟨(j.val + (rT + d.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
            ⟨(jr.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
        rw [hfin]; congr 2; exact Fin.ext (by dsimp; omega)
    rw [heq]; exact hfS_col jr

private lemma sum_sum_band_glue {α β γ : Type*}
    (T₁ : Matroid α) (T₂ : Matroid β) (S : Matroid γ)
    {rT₁ rT₂ rS : ℕ}
    (hT₁_rk : T₁.eRank = (rT₁ : ℕ)) (hT₂_rk : T₂.eRank = (rT₂ : ℕ))
    (hS_rk : S.eRank = (rS : ℕ))
    (B : Fin (rT₁ + rT₂ + rS) → Set ((α ⊕ β) ⊕ γ))
    (hB : ∀ i, ((T₁.sum T₂).sum S).IsBase (B i))
    (fT₁ : Fin (rT₁ + rT₂ + rS) → Fin rT₁ → α)
    (hfT₁_row : ∀ i, Set.range (fT₁ i) = Sum.inl ⁻¹' (Sum.inl ⁻¹' B i))
    (hfT₁_col : ∀ j : Fin (rT₁ + rT₂ + rS), T₁.IsBase (Set.range fun d : Fin rT₁ =>
      fT₁ ⟨(j.val + d.val) % (rT₁ + rT₂ + rS), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))
    (fT₂ : Fin (rT₁ + rT₂ + rS) → Fin rT₂ → β)
    (hfT₂_row : ∀ i, Set.range (fT₂ i) = Sum.inr ⁻¹' (Sum.inl ⁻¹' B i))
    (hfT₂_col : ∀ j : Fin (rT₁ + rT₂ + rS), T₂.IsBase (Set.range fun d : Fin rT₂ =>
      fT₂ ⟨(j.val + d.val) % (rT₁ + rT₂ + rS), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))
    (fS : Fin (rT₁ + rT₂ + rS) → Fin rS → γ)
    (hfS_row : ∀ i, Set.range (fS i) = Sum.inr ⁻¹' B i)
    (hfS_col : ∀ j : Fin (rT₁ + rT₂ + rS), S.IsBase (Set.range fun d : Fin rS =>
      fS ⟨(j.val + d.val) % (rT₁ + rT₂ + rS), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)) :
    ∃ F : Fin (rT₁ + rT₂ + rS) → Fin (rT₁ + rT₂ + rS) → (α ⊕ β) ⊕ γ,
      (∀ i, Function.Injective (F i) ∧ Set.range (F i) = B i) ∧
      (∀ j : Fin (rT₁ + rT₂ + rS), ((T₁.sum T₂).sum S).IsBase
        (Set.range fun d : Fin (rT₁ + rT₂ + rS) =>
          F ⟨(j.val + d.val) % (rT₁ + rT₂ + rS), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)) := by
  let n := rT₁ + rT₂ + rS
  let F : Fin n → Fin n → (α ⊕ β) ⊕ γ := fun i d =>
    if h1d : d.val < rT₁ then Sum.inl (Sum.inl (fT₁ i ⟨d.val, h1d⟩))
    else if h2d : d.val < rT₁ + rT₂ then Sum.inl (Sum.inr (fT₂ i ⟨d.val - rT₁, by omega⟩))
    else Sum.inr (fS i ⟨d.val - (rT₁ + rT₂), by omega⟩)
  have hFrow : ∀ i, Set.range (F i) = B i := by
    intro i; ext z; rcases z with (x | y) | w
    · simp only [mem_range]; constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
          have : fT₁ i ⟨d.val, h1d⟩ ∈ Set.range (fT₁ i) := ⟨_, rfl⟩
          rw [hfT₁_row i] at this; exact this
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · intro hx; have hmem : x ∈ Set.range (fT₁ i) := by rw [hfT₁_row i]; exact hx
        obtain ⟨d, rfl⟩ := hmem
        exact ⟨⟨d.val, by omega⟩, by dsimp only [F]; rw [dite_eq_left d.isLt]⟩
    · simp only [mem_range]; constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
            have : fT₂ i ⟨d.val - rT₁, by omega⟩ ∈ Set.range (fT₂ i) := ⟨_, rfl⟩
            rw [hfT₂_row i] at this; exact this
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · intro hy; have hmem : y ∈ Set.range (fT₂ i) := by rw [hfT₂_row i]; exact hy
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨rT₁ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + d.val < rT₁) := by omega
        have h2t : rT₁ + d.val < rT₁ + rT₂ := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_left h2t]
        congr 3; exact Fin.ext (by dsimp; omega)
    · simp only [mem_range]; constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
            have : fS i ⟨d.val - (rT₁ + rT₂), by omega⟩ ∈ Set.range (fS i) := ⟨_, rfl⟩
            rw [hfS_row i] at this; exact this
      · intro hw; have hmem : w ∈ Set.range (fS i) := by rw [hfS_row i]; exact hw
        obtain ⟨d, rfl⟩ := hmem
        refine ⟨⟨rT₁ + rT₂ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + rT₂ + d.val < rT₁) := by omega
        have h2f : ¬ (rT₁ + rT₂ + d.val < rT₁ + rT₂) := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_right h2f]
        congr 2; exact Fin.ext (by dsimp; omega)
  have hMr : ((T₁.sum T₂).sum S).eRank = (n : ℕ) := by
    rw [eRank_sum, eRank_sum, hT₁_rk, hT₂_rk, hS_rk]; norm_cast
  refine ⟨F,
    fun i => ⟨injective_of_range_encard (hFrow i) ((hB i).encard_eq_eRank.trans hMr), hFrow i⟩,
    fun j => ?_⟩
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [Matroid.sum_isBase_iff, Matroid.sum_isBase_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have heq : Sum.inl ⁻¹' (Sum.inl ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d)) =
        Set.range (fun d : Fin rT₁ => fT₁ ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext x; simp only [mem_preimage, mem_range]; constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd; exact ⟨⟨d.val, h1d⟩, rfl⟩
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · rintro ⟨d, rfl⟩; exact ⟨⟨d.val, by omega⟩, by dsimp only [F]; rw [dite_eq_left d.isLt]⟩
    rw [heq]; exact hfT₁_col j
  · let j₁ : Fin n := ⟨(j.val + rT₁) % n, Nat.mod_lt _ hn_pos⟩
    have heq : Sum.inr ⁻¹' (Sum.inl ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d)) =
        Set.range (fun d : Fin rT₂ => fT₂ ⟨(j₁.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext y; simp only [mem_preimage, mem_range]; constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
            refine ⟨⟨d.val - rT₁, by omega⟩, ?_⟩
            have hival : (j₁.val + (d.val - rT₁)) % n = (j.val + d.val) % n := by
              dsimp only [j₁]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin : (⟨(j₁.val + (d.val - rT₁)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
            rw [hfin]
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
      · rintro ⟨d, rfl⟩
        refine ⟨⟨rT₁ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + d.val < rT₁) := by omega
        have h2t : rT₁ + d.val < rT₁ + rT₂ := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_left h2t]
        have hival : (j.val + (rT₁ + d.val)) % n = (j₁.val + d.val) % n := by
          dsimp only [j₁]; rw [Nat.mod_add_mod]; congr 1; omega
        have hfin : (⟨(j.val + (rT₁ + d.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
            ⟨(j₁.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
        rw [hfin]; congr 3; exact Fin.ext (by dsimp; omega)
    rw [heq]; exact hfT₂_col j₁
  · let j₂ : Fin n := ⟨(j.val + (rT₁ + rT₂)) % n, Nat.mod_lt _ hn_pos⟩
    have heq : Sum.inr ⁻¹' Set.range (fun d : Fin n =>
        F ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) =
        Set.range (fun d : Fin rS => fS ⟨(j₂.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ d) := by
      ext w; simp only [mem_preimage, mem_range]; constructor
      · rintro ⟨d, hd⟩; dsimp only [F] at hd
        by_cases h1d : d.val < rT₁
        · rw [dite_eq_left h1d] at hd; cases hd
        · by_cases h2d : d.val < rT₁ + rT₂
          · rw [dite_eq_right h1d, dite_eq_left h2d] at hd; cases hd
          · rw [dite_eq_right h1d, dite_eq_right h2d] at hd; cases hd
            refine ⟨⟨d.val - (rT₁ + rT₂), by omega⟩, ?_⟩
            have hival : (j₂.val + (d.val - (rT₁ + rT₂))) % n = (j.val + d.val) % n := by
              dsimp only [j₂]; rw [Nat.mod_add_mod]; congr 1; omega
            have hfin : (⟨(j₂.val + (d.val - (rT₁ + rT₂))) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨(j.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
            rw [hfin]
      · rintro ⟨d, rfl⟩
        refine ⟨⟨rT₁ + rT₂ + d.val, by omega⟩, ?_⟩
        have h1f : ¬ (rT₁ + rT₂ + d.val < rT₁) := by omega
        have h2f : ¬ (rT₁ + rT₂ + d.val < rT₁ + rT₂) := by omega
        dsimp only [F]; rw [dite_eq_right h1f, dite_eq_right h2f]
        have hival : (j.val + (rT₁ + rT₂ + d.val)) % n = (j₂.val + d.val) % n := by
          dsimp only [j₂]; rw [Nat.mod_add_mod]; congr 1; omega
        have hfin : (⟨(j.val + (rT₁ + rT₂ + d.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
            ⟨(j₂.val + d.val) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hival
        rw [hfin]; congr 2; exact Fin.ext (by dsimp; omega)
    rw [heq]; exact hfS_col j₂

/-- **Direct Sum with 2 Two-Sum Summands + Arbitrarily Many Cyclic-Band Summands (Venn-4 Lifting):**
Using `exists_perm_contiguous_two`, a single row permutation simultaneously makes the Type-I
bases of BOTH 2-sum summands `T₁` and `T₂` cyclically contiguous arcs, proving Rota's Basis
Conjecture for `(T₁ ⊕ T₂) ⊕ (⨁_s N s)` using ONLY contiguous pinned cyclic bands! -/
theorem rota_directSum_two_twoSums
    {α₁ α₂ β₁ β₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    (K₁ : Matroid β₁) (q₁ : β₁) (K₂ : Matroid β₂) (q₂ : β₂)
    [K₁.RankFinite] [K₂.RankFinite]
    (hq₁ : K₁.IsNonloop q₁) (hncq₁ : ¬ K₁.IsColoop q₁)
    (hq₂ : K₂.IsNonloop q₂) (hncq₂ : ¬ K₂.IsColoop q₂)
    {r₁ r₂ s₁ s₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk1 : K₁.eRank = s₁) (hk2 : K₂.eRank = s₂)
    (N : (u : Fin t) → Matroid (γ u)) (r : Fin t → ℕ)
    (hNr : ∀ u, (N u).eRank = r u)
    (hpinM₁ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand M₁ r₁ p₁ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hpinM₂ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand M₂ r₂ p₂ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hpinK₁ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand K₁ s₁ q₁ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hpinK₂ : ∀ m ≤ (r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u,
      HasContiguousPinnedCyclicBand K₂ s₂ q₂ ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) m)
    (hNcb : ∀ u, HasCyclicBand (N u) (r u) ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ v, r v)) :
    SatisfiesRota
      (((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum
        (twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂)).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) := by
  classical
  set rT₁ := r₁ + r₂ - 1
  set rT₂ := s₁ + s₂ - 1
  set rS := ∑ u, r u
  set n := rT₁ + rT₂ + rS
  let T₁ := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
  let T₂ := twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂
  let S := Matroid.sigma N
  have hT₁_rk : T₁.eRank = (rT₁ : ℕ) := eRank_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ h1 h2 hr₂
  have hT₂_rk : T₂.eRank = (rT₂ : ℕ) := eRank_twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂ hk1 hk2 hs₂
  have hS_rk : S.eRank = (rS : ℕ) := by rw [eRank_sigma]; simp_rw [hNr]; rw [Nat.cast_sum]
  have hS_cb : HasCyclicBand S rS n := sigma_hasCyclicBand_of_components N r hNr hNcb
  apply satisfiesRota_of_hasCyclicBandUpToPerm
  intro B hB
  let BT₁ : Fin n → Set (α₁ ⊕ α₂) := fun i => Sum.inl ⁻¹' (Sum.inl ⁻¹' B i)
  let BT₂ : Fin n → Set (β₁ ⊕ β₂) := fun i => Sum.inr ⁻¹' (Sum.inl ⁻¹' B i)
  let BS : Fin n → Set ((u : Fin t) × γ u) := fun i => Sum.inr ⁻¹' B i
  have hBT₁ : ∀ i, T₁.IsBase (BT₁ i) := fun i =>
    (Matroid.sum_isBase_iff.mp (Matroid.sum_isBase_iff.mp (hB i)).1).1
  have hBT₂ : ∀ i, T₂.IsBase (BT₂ i) := fun i =>
    (Matroid.sum_isBase_iff.mp (Matroid.sum_isBase_iff.mp (hB i)).1).2
  have hBS : ∀ i, S.IsBase (BS i) := fun i => (Matroid.sum_isBase_iff.mp (hB i)).2
  let P₁ : Fin n → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ BT₁ i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT₁ i})
  let P₂ : Fin n → Prop := fun i =>
    K₁.IsBase {x | Sum.inl x ∈ BT₂ i} ∧ K₂.IsBase (insert q₂ {y | Sum.inr y ∈ BT₂ i})
  obtain ⟨σ, c₁, off₂, c₂, hc₁, hoff₂, hσ₁, hσ₂⟩ := exists_perm_contiguous_two P₁ P₂
  have harc₁ : ∀ i : Fin n,
      ((i.val + n - 0 % n) % n < c₁ →
        M₁.IsBase {x | Sum.inl x ∈ BT₁ (σ i)} ∧
        M₂.IsBase (insert p₂ {y | Sum.inr y ∈ BT₁ (σ i)})) ∧
      (c₁ ≤ (i.val + n - 0 % n) % n →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ BT₁ (σ i)}) ∧
        M₂.IsBase {y | Sum.inr y ∈ BT₁ (σ i)}) := by
    intro i
    have hm : (i.val + n - 0 % n) % n = i.val := by
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hm]
    exact ⟨fun hlt => (hσ₁ i).mpr hlt, fun hge =>
      (hBT₁ (σ i)).2.resolve_left (fun hp => Nat.not_lt.mpr hge ((hσ₁ i).mp hp))⟩
  have harc₂ : ∀ i : Fin n,
      ((i.val + n - off₂ % n) % n < c₂ →
        K₁.IsBase {x | Sum.inl x ∈ BT₂ (σ i)} ∧
        K₂.IsBase (insert q₂ {y | Sum.inr y ∈ BT₂ (σ i)})) ∧
      (c₂ ≤ (i.val + n - off₂ % n) % n →
        K₁.IsBase (insert q₁ {x | Sum.inl x ∈ BT₂ (σ i)}) ∧
        K₂.IsBase {y | Sum.inr y ∈ BT₂ (σ i)}) := by
    intro i
    exact ⟨fun hlt => (hσ₂ i).mpr hlt, fun hge =>
      (hBT₂ (σ i)).2.resolve_left (fun hp => Nat.not_lt.mpr hge ((hσ₂ i).mp hp))⟩
  obtain ⟨fT₁, hfT₁_row, hfT₁_col⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ (by omega)
      hpinM₁ hpinM₂ (fun i => BT₁ (σ i)) (fun i => hBT₁ (σ i)) 0 c₁ hc₁ harc₁
  obtain ⟨fT₂, hfT₂_row, hfT₂_col⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂ hs₁ hs₂ (by omega)
      hpinK₁ hpinK₂ (fun i => BT₂ (σ i)) (fun i => hBT₂ (σ i)) off₂ c₂ (by omega) harc₂
  obtain ⟨fS, hfS_row, hfS_col⟩ := hS_cb (fun i => BS (σ i)) (fun i => hBS (σ i))
  obtain ⟨F, hFrow, hFcol⟩ := sum_sum_band_glue T₁ T₂ S hT₁_rk hT₂_rk hS_rk
    (fun i => B (σ i)) (fun i => hB (σ i))
    fT₁ (fun i => (hfT₁_row i).2) hfT₁_col
    fT₂ (fun i => (hfT₂_row i).2) hfT₂_col
    fS (fun i => (hfS_row i).2) hfS_col
  exact ⟨σ, F, hFrow, hFcol⟩

end DirectSumLifting

end Rota2Sum

end

end Papers.rota_2sum_rank5
