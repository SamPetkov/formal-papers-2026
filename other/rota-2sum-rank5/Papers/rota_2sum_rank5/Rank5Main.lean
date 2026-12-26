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

public import Papers.rota_2sum_rank5.Rank4TheoremB3

/-!
# Corollaries B3a and B3b: Rank <= 4 Two-Sums and Non-3-Connected Rank-5 Matroids

Sections 3-4 of `Rank4PinnedAndRank5`: Rota's basis conjecture for two-sums of rank <= 4 matroids
(given `Rank4LratBundle`) and rank-5 matroids whose simplification is not 3-connected (given
`Rank4LratBundle` and `OxleyThm831Finite`).
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 3: Corollary B3a — All 2-Sums of Rank ≤ 4 Matroids (Ranks 5, 6, 7) & Direct Sums -/

section CorollaryB3a

private lemma single_le_fin_sum' {t : ℕ} (r : Fin t → ℕ) (s : Fin t) : r s ≤ ∑ u, r u := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  exact Nat.le_add_right _ _

/-- **Corollary B3a (Cyclic-Band Form — All 2-Sums of Rank ≤ 4 Matroids, Ranks 1..7):** -/
theorem corollary_B3a_twoSum_rank_le_four_cyclicBandUpToPerm
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hcert : Rank4LratBundle) :
    HasCyclicBandUpToPerm (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k :=
  twoSum_hasCyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h1 hr₁ hr₁4 (by omega) hm p₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h2 hr₂ hr₂4 (by omega) hm p₂)

/-- **Corollary B3a (Rota's Basis Conjecture for ALL 2-Sums of Rank ≤ 4 Matroids — Ranks 5, 6, 7):**
Covers all non-regular and non-representable 2-sums such as `V₈ ⊕₂ U_{2,4}` (rank 5),
`V₈ ⊕₂ F₇` (rank 6), `V₈ ⊕₂ V₈` (rank 7), `PG(3,2) ⊕₂ U_{2,4}` (rank 5), `PG(3,2) ⊕₂ PG(3,2)`
(rank 7), and all parallel-to-`p` extensions! -/
theorem corollary_B3a_twoSum_rank_le_four_rota
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (hcert : Rank4LratBundle) :
    SatisfiesRota (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) :=
  satisfiesRota_of_hasCyclicBandUpToPerm
    (corollary_B3a_twoSum_rank_le_four_cyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
      hr₁ hr₁4 hr₂ hr₂4 h1 h2 le_rfl hcert)

/-- **Corollary B3a (Arbitrary Finite Direct Sums of Rank ≤ 4 Matroids):** -/
theorem corollary_B3a_sigma_rank_le_four_rota {t : ℕ} {γ : Fin t → Type*}
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hr1 : ∀ s, 1 ≤ r s) (hr4 : ∀ s, r s ≤ 4)
    (hcert : Rank4LratBundle) :
    SatisfiesRota (Matroid.sigma N) (∑ s, r s) :=
  sigma_satisfiesRota_of_components N r hNr (fun s =>
    rank_le_four_cyclic_band hcert (hNr s) (hr1 s) (hr4 s) (single_le_fin_sum' r s))

/-- **Corollary B3a (Direct Sum of 1 Rank ≤ 4 Two-Sum + Arbitrarily Many Rank ≤ 4 Matroids):** -/
theorem corollary_B3a_directSum_one_twoSum_rank_le_four_rota
    {α₁ α₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hNr1 : ∀ s, 1 ≤ r s) (hNr4 : ∀ s, r s ≤ 4)
    (hcert : Rank4LratBundle) :
    SatisfiesRota ((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + ∑ s, r s) :=
  rota_directSum_one_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ h1 h2 N r hNr
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h1 hr₁ hr₁4 (by omega) hm p₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h2 hr₂ hr₂4 (by omega) hm p₂)
    (fun s => rank_le_four_cyclic_band hcert (hNr s) (hNr1 s) (hNr4 s)
      (le_trans (single_le_fin_sum' r s) (Nat.le_add_left _ _)))

/-- **Corollary B3a (Venn-4 Direct Sum of 2 Rank ≤ 4 Two-Sums + Arbitrarily Many Rank ≤ 4
Matroids):** -/
theorem corollary_B3a_directSum_two_twoSums_rank_le_four_rota
    {α₁ α₂ β₁ β₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    (K₁ : Matroid β₁) (q₁ : β₁) (K₂ : Matroid β₂) (q₂ : β₂)
    [K₁.RankFinite] [K₂.RankFinite]
    (hq₁ : K₁.IsNonloop q₁) (hncq₁ : ¬ K₁.IsColoop q₁)
    (hq₂ : K₂.IsNonloop q₂) (hncq₂ : ¬ K₂.IsColoop q₂)
    {r₁ r₂ s₁ s₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₁4 : r₁ ≤ 4) (hr₂ : 1 ≤ r₂) (hr₂4 : r₂ ≤ 4)
    (hs₁ : 1 ≤ s₁) (hs₁4 : s₁ ≤ 4) (hs₂ : 1 ≤ s₂) (hs₂4 : s₂ ≤ 4)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk1 : K₁.eRank = s₁) (hk2 : K₂.eRank = s₂)
    (N : (u : Fin t) → Matroid (γ u)) (r : Fin t → ℕ)
    (hNr : ∀ u, (N u).eRank = r u) (hNr1 : ∀ u, 1 ≤ r u) (hNr4 : ∀ u, r u ≤ 4)
    (hcert : Rank4LratBundle) :
    SatisfiesRota
      (((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum
        (twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂)).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) :=
  rota_directSum_two_twoSums M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂
    hr₁ hr₂ hs₁ hs₂ h1 h2 hk1 hk2 N r hNr
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h1 hr₁ hr₁4 (by omega) hm p₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert h2 hr₂ hr₂4 (by omega) hm p₂)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert hk1 hs₁ hs₁4 (by omega) hm q₁)
    (fun m hm => rank_le_four_pinned_cyclic_band hcert hk2 hs₂ hs₂4 (by omega) hm q₂)
    (fun u => rank_le_four_cyclic_band hcert (hNr u) (hNr1 u) (hNr4 u)
      (le_trans (single_le_fin_sum' r u) (Nat.le_add_left _ _)))

end CorollaryB3a

/-! ### Section 4: Corollary B3b — All Rank-5 Matroids Whose Simplification Is Not 3-Connected
    (Infinite-to-Finite Restriction Preserving Non-3-Connectivity) -/

section CorollaryB3b

/-- A simplification (or isomorphism) map `π : α → β` from `M` to `N`:
every basis of `M` maps injectively to a basis of `N`, and conversely any `A ⊆ M.E` on which
`π` is injective and whose image is a basis of `N` is a basis of `M`. -/
structure IsSimplificationMap {α β : Type*} (M : Matroid α) (N : Matroid β) (π : α → β) : Prop where
  map_base : ∀ B, M.IsBase B → Set.InjOn π B ∧ N.IsBase (π '' B)
  of_map_base : ∀ A, A ⊆ M.E → Set.InjOn π A → N.IsBase (π '' A) → M.IsBase A

lemma eRank_eq_of_simplification {α β : Type*} {M : Matroid α} {N : Matroid β} {π : α → β}
    (hπ : IsSimplificationMap M N π) : M.eRank = N.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨hinj, hNB⟩ := hπ.map_base B hB
  rw [← hB.encard_eq_eRank, ← hNB.encard_eq_eRank, hinj.encard_image]

/-- Rota's Basis Conjecture transfers backwards along any simplification (or isomorphism) map! -/
theorem satisfiesRota_of_simplification {α β : Type*} {M : Matroid α} {N : Matroid β} {π : α → β}
    {n : ℕ} (hπ : IsSimplificationMap M N π) (hN : SatisfiesRota N n) :
    SatisfiesRota M n := by
  classical
  apply satisfiesRota_of_range
  intro hM B hB
  have hNrk : N.eRank = n := (eRank_eq_of_simplification hπ).symm.trans hM
  have hNB : ∀ i, N.IsBase (π '' B i) := fun i => (hπ.map_base (B i) (hB i)).2
  obtain ⟨A', hA'row, hA'col⟩ := hN hNrk (fun i => π '' B i) hNB
  have hlift : ∀ i j, ∃ a ∈ B i, π a = A' i j := fun i j => by
    have hm : A' i j ∈ Set.range (A' i) := ⟨j, rfl⟩
    rw [(hA'row i).2] at hm
    exact hm
  choose A hA_mem hA_eq using hlift
  refine ⟨A, fun i => ?_, fun j => ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩; exact hA_mem i j
    · intro a ha
      have hpa : π a ∈ Set.range (A' i) := by rw [(hA'row i).2]; exact ⟨a, ha, rfl⟩
      obtain ⟨j, hj⟩ := hpa
      have heq : A i j = a := (hπ.map_base (B i) (hB i)).1 (hA_mem i j) ha ((hA_eq i j).trans hj)
      exact ⟨j, heq⟩
  · apply hπ.of_map_base
    · rintro _ ⟨i, rfl⟩; exact (hB i).subset_ground (hA_mem i j)
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ heq
      have h12 : A' i₁ j = A' i₂ j := by rw [← hA_eq i₁ j, ← hA_eq i₂ j, heq]
      have : i₁ = i₂ := (hA'col j).1 h12
      subst this; rfl
    · have himg : π '' Set.range (fun i => A i j) = Set.range (fun i => A' i j) := by
        ext b; simp only [mem_image, mem_range]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hA_eq i j).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨A i j, ⟨i, rfl⟩, hA_eq i j⟩
      rw [himg]; exact (hA'col j).2

/-- A simple matroid has no loops and no parallel pairs. -/
def IsSimpleMatroid {β : Type*} (N : Matroid β) : Prop :=
  (∀ e ∈ N.E, N.Indep {e}) ∧ (∀ a ∈ N.E, ∀ b ∈ N.E, a ≠ b → N.Indep {a, b})

/-- Disconnected (reducible / 1-separated) matroid: nontrivial disjoint sum
`N = (N ↾ X) ⊕ (N ↾ Y)`. -/
def IsDisconnectedMatroid {β : Type*} (N : Matroid β) : Prop :=
  ∃ (X Y : Set β) (hdisj : Disjoint X Y),
    X.Nonempty ∧ Y.Nonempty ∧
    N = (N ↾ X).disjointSum (N ↾ Y)
      (Eq.mpr (congrArg₂ Disjoint (Matroid.restrict_ground_eq (M := N) (R := X))
        (Matroid.restrict_ground_eq (M := N) (R := Y))) hdisj)

/-- Standard Tutte/Oxley 2-separation: partition `(X, Y)` of `N.E` with `|X|, |Y| ≥ 2` and
`r(X) + r(Y) ≤ r(N) + 1`. -/
def HasTwoSeparation {β : Type*} (N : Matroid β) : Prop :=
  ∃ X Y : Set β,
    Disjoint X Y ∧ X ∪ Y = N.E ∧
    2 ≤ X.encard ∧ 2 ≤ Y.encard ∧
    N.eRk X + N.eRk Y ≤ N.eRank + 1

/-- A simple matroid is not 3-connected iff it is disconnected or admits a 2-separation. -/
def IsNot3Connected {β : Type*} (N : Matroid β) : Prop :=
  IsDisconnectedMatroid N ∨ HasTwoSeparation N

/-- Matroid isomorphism `φ : N ≃i T` preserving ground set and bases. -/
structure IsMatroidIso {β γ : Type*} (N : Matroid β) (T : Matroid γ) (φ : β → γ) : Prop where
  injOn : Set.InjOn φ N.E
  image_ground : φ '' N.E = T.E
  base_iff : ∀ B, B ⊆ N.E → (N.IsBase B ↔ T.IsBase (φ '' B))

lemma IsMatroidIso.toSimplification {β γ : Type*} {N : Matroid β} {T : Matroid γ} {φ : β → γ}
    (hφ : IsMatroidIso N T φ) : IsSimplificationMap N T φ where
  map_base := fun B hB => ⟨hφ.injOn.mono hB.subset_ground, (hφ.base_iff B hB.subset_ground).mp hB⟩
  of_map_base := fun A hAE _ hTB => (hφ.base_iff A hAE).mpr hTB

lemma IsMatroidIso.indep_iff {β γ : Type*} {N : Matroid β} {T : Matroid γ} {φ : β → γ}
    (hφ : IsMatroidIso N T φ) {I : Set β} (hIE : I ⊆ N.E) :
    N.Indep I ↔ T.Indep (φ '' I) := by
  constructor
  · intro hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    exact ((hφ.base_iff B hB.subset_ground).mp hB).indep.subset (Set.image_mono hIB)
  · intro hTI
    obtain ⟨B', hB', hIB'⟩ := hTI.exists_isBase_superset
    have hB'sub : B' ⊆ φ '' N.E := hφ.image_ground ▸ hB'.subset_ground
    let B : Set β := N.E ∩ φ ⁻¹' B'
    have hBsub : B ⊆ N.E := inter_subset_left
    have himg : φ '' B = B' := by
      ext y; simp only [B, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy; obtain ⟨x, hxE, rfl⟩ := hB'sub hy; exact ⟨x, ⟨hxE, hy⟩, rfl⟩
    have hNB : N.IsBase B := (hφ.base_iff B hBsub).mpr (himg.symm ▸ hB')
    exact hNB.indep.subset (fun x hx => ⟨hIE hx, hIB' ⟨x, hx, rfl⟩⟩)

lemma IsMatroidIso.isSimple {β γ : Type*} {N : Matroid β} {T : Matroid γ} {φ : β → γ}
    (hφ : IsMatroidIso N T φ) (hN : IsSimpleMatroid N) : IsSimpleMatroid T := by
  constructor
  · intro y hy
    obtain ⟨x, hxE, rfl⟩ := hφ.image_ground ▸ hy
    have := (hφ.indep_iff (singleton_subset_iff.mpr hxE)).mp (hN.1 x hxE)
    simpa only [Set.image_singleton] using this
  · intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := hφ.image_ground ▸ hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := hφ.image_ground ▸ hy₂
    have hxne : x₁ ≠ x₂ := fun h => hne (h ▸ rfl)
    have := (hφ.indep_iff (pair_subset hx₁ hx₂)).mp (hN.2 x₁ hx₁ x₂ hx₂ hxne)
    simpa only [Set.image_insert_eq, Set.image_singleton] using this

/-- **Finite Oxley Theorem 8.3.1 Interface (Explicitly Restricted to Finite Matroids!):**
Every *finite* connected matroid `N` admitting a 2-separation decomposes as a 2-sum
`twoSum M₁ p₁ M₂ p₂` of two finite matroids `M₁, M₂` each having at least 3 elements. -/
def OxleyThm831Finite.{u} : Prop :=
  ∀ {β : Type u} (N : Matroid β),
    N.Finite → ¬ IsDisconnectedMatroid N → HasTwoSeparation N →
    ∃ (n₁ n₂ : ℕ) (M₁ : Matroid (Fin n₁)) (p₁ : Fin n₁) (M₂ : Matroid (Fin n₂)) (p₂ : Fin n₂)
      (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
      (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
      (φ : β → Fin n₁ ⊕ Fin n₂),
      3 ≤ M₁.E.encard ∧ 3 ≤ M₂.E.encard ∧
      IsMatroidIso N (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) φ

/-- In a simple matroid `N`, any subset `X ⊆ N.E` with `2 ≤ X.encard` has `2 ≤ N.eRk X`. -/
lemma simple_two_le_eRk {β : Type*} {N : Matroid β} (hs : IsSimpleMatroid N)
    {X : Set β} (hXE : X ⊆ N.E) (hc : 2 ≤ X.encard) : 2 ≤ N.eRk X := by
  have h1 : 1 < X.encard := lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hc
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp h1
  have hind : N.Indep {a, b} := hs.2 a (hXE ha) b (hXE hb) hab
  calc (2 : ℕ∞) = ({a, b} : Set β).encard := (Set.encard_pair hab).symm
    _ = N.eRk {a, b} := hind.eRk_eq_encard.symm
    _ ≤ N.eRk X := N.eRk_mono (pair_subset ha hb)

/-- In a finite-rank matroid `K`, if `(A, B)` partitions `K.E` and `K.eRk A + K.eRk B = K.eRank`,
then `K = (K ↾ A) ⊕ (K ↾ B)`. -/
lemma eq_disjointSum_of_eRk_add_eq {β : Type*} (K : Matroid β) {r : ℕ} (hK : K.eRank = r)
    {A B : Set β} (hdisj : Disjoint A B) (hU : A ∪ B = K.E)
    (hsum : K.eRk A + K.eRk B = K.eRank) :
    K = (K ↾ A).disjointSum (K ↾ B) (by simpa using hdisj) := by
  have hAE : A ⊆ K.E := hU ▸ subset_union_left
  have hBE : B ⊆ K.E := hU ▸ subset_union_right
  apply Matroid.ext_indep
  · simp [hU]
  · intro I hIE
    simp only [Matroid.disjointSum_indep_iff, Matroid.restrict_indep_iff,
      Matroid.restrict_ground_eq]
    constructor
    · intro hI
      exact ⟨⟨hI.subset inter_subset_left, inter_subset_right⟩,
             ⟨hI.subset inter_subset_left, inter_subset_right⟩, hU ▸ hI.subset_ground⟩
    · rintro ⟨⟨hIA, _⟩, ⟨hIB, _⟩, hIsub⟩
      -- Extend I ∩ A to a basis B₁ of A, and I ∩ B to a basis B₂ of B!
      have hIA_r : (K ↾ A).Indep (I ∩ A) := Matroid.restrict_indep_iff.mpr ⟨hIA, inter_subset_right⟩
      have hIB_r : (K ↾ B).Indep (I ∩ B) := Matroid.restrict_indep_iff.mpr ⟨hIB, inter_subset_right⟩
      obtain ⟨B₁, hB₁r, hIA_sub⟩ := hIA_r.exists_isBase_superset
      obtain ⟨B₂, hB₂r, hIB_sub⟩ := hIB_r.exists_isBase_superset
      have hB₁ : K.IsBasis B₁ A := (Matroid.isBase_restrict_iff hAE).mp hB₁r
      have hB₂ : K.IsBasis B₂ B := (Matroid.isBase_restrict_iff hBE).mp hB₂r
      have hB₁₂_disj : Disjoint B₁ B₂ := hdisj.mono hB₁.subset hB₂.subset
      have hB₁_fin : B₁.Finite := Set.encard_lt_top_iff.mp (by
        rw [← hB₁.indep.eRk_eq_encard, hB₁.eRk_eq_eRk]
        exact lt_of_le_of_lt (K.eRk_le_eRank A) (by rw [hK]; exact ENat.natCast_lt_top r))
      have hB₂_fin : B₂.Finite := Set.encard_lt_top_iff.mp (by
        rw [← hB₂.indep.eRk_eq_encard, hB₂.eRk_eq_eRk]
        exact lt_of_le_of_lt (K.eRk_le_eRank B) (by rw [hK]; exact ENat.natCast_lt_top r))
      have hcard_union : (B₁ ∪ B₂).encard = K.eRank := by
        rw [Set.encard_union_eq hB₁₂_disj, ← hB₁.indep.eRk_eq_encard, ← hB₂.indep.eRk_eq_encard,
          hB₁.eRk_eq_eRk, hB₂.eRk_eq_eRk, hsum]
      have hrk_union : K.eRk (B₁ ∪ B₂) = K.eRank := by
        rw [← K.eRk_closure_eq, ← K.closure_union_closure_left_eq, hB₁.closure_eq_closure,
          K.closure_union_closure_left_eq, ← K.closure_union_closure_right_eq,
          hB₂.closure_eq_closure, K.closure_union_closure_right_eq, K.eRk_closure_eq, hU,
          K.eRk_ground]
      -- A finite set with `eRk = encard = eRank` is independent!
      obtain ⟨J, hJ⟩ := K.exists_isBasis' (B₁ ∪ B₂)
      have hJcard : J.encard = (B₁ ∪ B₂).encard := by
        rw [← hJ.indep.eRk_eq_encard, hJ.eRk_eq_eRk, hrk_union, hcard_union]
      have hJeq : J = B₁ ∪ B₂ :=
        Set.Finite.eq_of_subset_of_encard_le ((hB₁_fin.union hB₂_fin).subset hJ.subset)
          hJ.subset (le_of_eq hJcard.symm)
      have hB₁₂_ind : K.Indep (B₁ ∪ B₂) := hJeq ▸ hJ.indep
      have hI_eq : I = (I ∩ A) ∪ (I ∩ B) := by
        ext x; constructor
        · intro hx
          rcases hIsub hx with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rw [hI_eq]
      exact hB₁₂_ind.subset (union_subset_union hIA_sub hIB_sub)

private lemma restrict_preserves_disconnected {β : Type*} {N : Matroid β} {S : Set β}
    (hN5 : N.eRank = 5) (hNs : IsSimpleMatroid N) (hS_sub : S ⊆ N.E) (hNS_rk : (N ↾ S).eRank = 5)
    {B0 : Set β} (hB0 : N.IsBase B0) (hB0S : B0 ⊆ S) (hdisc : IsDisconnectedMatroid N) :
    IsDisconnectedMatroid (N ↾ S) := by
  obtain ⟨X, Y, hdisj, hXne, hYne, hNeq⟩ := hdisc
  have hNE : N.E = X ∪ Y := by rw [hNeq]; simp
  have hXE : X ⊆ N.E := hNE ▸ subset_union_left
  have hYE : Y ⊆ N.E := hNE ▸ subset_union_right
  have hB0_disj : (N ↾ X).IsBase (B0 ∩ X) ∧ (N ↾ Y).IsBase (B0 ∩ Y) := by
    have h0 : ((N ↾ X).disjointSum (N ↾ Y) (by simpa using hdisj)).IsBase B0 := hNeq ▸ hB0
    have hiff := (Matroid.disjointSum_isBase_iff).mp h0
    exact ⟨by simpa using hiff.1, by simpa using hiff.2.1⟩
  have hXS_ne : (X ∩ S).Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    have h1 : (1 : ℕ∞) ≤ (N ↾ X).eRank := by
      rw [Matroid.eRank_restrict]
      calc (1 : ℕ∞) = N.eRk {x} := by rw [(hNs.1 x (hXE hx)).eRk_eq_encard, Set.encard_singleton]
        _ ≤ N.eRk X := N.eRk_mono (singleton_subset_iff.mpr hx)
    have hne0 : (B0 ∩ X).Nonempty := Set.encard_pos.mp (by
      rw [hB0_disj.1.encard_eq_eRank]; exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) h1)
    obtain ⟨a, ha0, haX⟩ := hne0
    exact ⟨a, haX, hB0S ha0⟩
  have hYS_ne : (Y ∩ S).Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    have h1 : (1 : ℕ∞) ≤ (N ↾ Y).eRank := by
      rw [Matroid.eRank_restrict]
      calc (1 : ℕ∞) = N.eRk {y} := by rw [(hNs.1 y (hYE hy)).eRk_eq_encard, Set.encard_singleton]
        _ ≤ N.eRk Y := N.eRk_mono (singleton_subset_iff.mpr hy)
    have hne0 : (B0 ∩ Y).Nonempty := Set.encard_pos.mp (by
      rw [hB0_disj.2.encard_eq_eRank]; exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) h1)
    obtain ⟨a, ha0, haY⟩ := hne0
    exact ⟨a, haY, hB0S ha0⟩
  have hdisjS : Disjoint (X ∩ S) (Y ∩ S) := hdisj.mono inter_subset_left inter_subset_left
  have hUS : (X ∩ S) ∪ (Y ∩ S) = (N ↾ S).E := by
    rw [Matroid.restrict_ground_eq, ← union_inter_distrib_right, ← hNE,
      inter_eq_self_of_subset_right hS_sub]
  have hsumS : (N ↾ S).eRk (X ∩ S) + (N ↾ S).eRk (Y ∩ S) = (N ↾ S).eRank := by
    have hle_tot : (N ↾ S).eRank ≤ (N ↾ S).eRk (X ∩ S) + (N ↾ S).eRk (Y ∩ S) := by
      rw [← (N ↾ S).eRk_ground, ← hUS]; exact (N ↾ S).eRk_union_le_eRk_add_eRk _ _
    have hge_tot : (N ↾ S).eRk (X ∩ S) + (N ↾ S).eRk (Y ∩ S) ≤ (N ↾ S).eRank := by
      rw [Matroid.restrict_eRk_eq N inter_subset_right,
        Matroid.restrict_eRk_eq N inter_subset_right, hNS_rk, ← hN5]
      have heq_rk : N.eRank = N.eRk X + N.eRk Y := by
        conv_lhs => rw [hNeq]
        rw [eRank_disjointSum, Matroid.eRank_restrict, Matroid.eRank_restrict]
      rw [heq_rk]
      exact add_le_add (N.eRk_mono inter_subset_left) (N.eRk_mono inter_subset_left)
    exact le_antisymm hge_tot hle_tot
  exact ⟨X ∩ S, Y ∩ S, hdisjS, hXS_ne, hYS_ne,
    eq_disjointSum_of_eRk_add_eq (N ↾ S) hNS_rk hdisjS hUS hsumS⟩

/-- **Infinite-to-Finite Restriction Preservation Theorem
(`finite_restriction_preserves_not_3connected`):**
For ANY (finite OR **infinite**!) simple rank-5 matroid `N` that is not 3-connected, and ANY 5
bases `B : Fin 5 → Set β` of `N`, restricting `N` to the finite set `S := ⋃ i, B i` (`|S| ≤ 25`)
yields a **finite** simple rank-5 matroid `N ↾ S` having the same 5 bases `B i` that is STILL
not 3-connected!
In particular, for a 2-separation `(X, Y)` of infinite `N`:
- `|X ∩ S| = 0` is impossible (`r(X) ≥ 2` by simplicity, `r(Y) ≥ r(S) = 5`, contradicting
  `r(X) + r(Y) ≤ 6`);
- `|X ∩ S| = 1` forces `r(Y ∩ S) = 4`, making the unique element a **coloop** of `N ↾ S`
  (disconnected!);
- symmetric for `|Y ∩ S| ≤ 1`; otherwise `|X ∩ S|, |Y ∩ S| ≥ 2` is a genuine finite 2-separation! -/
theorem finite_restriction_preserves_not_3connected {β : Type*} (N : Matroid β)
    (hN5 : N.eRank = 5) (hNs : IsSimpleMatroid N) (hNot3 : IsNot3Connected N)
    (B : Fin 5 → Set β) (hB : ∀ i, N.IsBase (B i)) :
    let S : Set β := ⋃ i : Fin 5, B i
    (N ↾ S).Finite ∧ S.encard ≤ 25 ∧ IsSimpleMatroid (N ↾ S) ∧
    (N ↾ S).eRank = 5 ∧ (∀ i, (N ↾ S).IsBase (B i)) ∧ IsNot3Connected (N ↾ S) := by
  intro S
  have hS_sub : S ⊆ N.E := iUnion_subset (fun i => (hB i).subset_ground)
  have hB_fin : ∀ i : Fin 5, (B i).Finite := fun i =>
    Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hN5)
  have hS_fin : S.Finite := Set.finite_iUnion hB_fin
  have hS_card : S.encard ≤ 25 := by
    have hU : S = ⋃ i ∈ (Finset.univ : Finset (Fin 5)), B i := by ext x; simp [S]
    rw [hU]
    have hle : ∀ (T : Finset (Fin 5)), (⋃ i ∈ T, B i).encard ≤ ∑ i ∈ T, (B i).encard := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)
    calc (⋃ i ∈ (Finset.univ : Finset (Fin 5)), B i).encard
        ≤ ∑ i : Fin 5, (B i).encard := hle Finset.univ
      _ = ∑ _i : Fin 5, (5 : ℕ∞) := by
          congr 1; funext i; exact (hB i).encard_eq_eRank.trans hN5
      _ = 25 := by decide
  have hNS_simple : IsSimpleMatroid (N ↾ S) := by
    refine ⟨fun e he => ?_, fun a ha b hb hab => ?_⟩
    · rw [Matroid.restrict_indep_iff]
      exact ⟨hNs.1 e (hS_sub he), singleton_subset_iff.mpr he⟩
    · rw [Matroid.restrict_indep_iff]
      exact ⟨hNs.2 a (hS_sub ha) b (hS_sub hb) hab, pair_subset ha hb⟩
  have hNS_base : ∀ i, (N ↾ S).IsBase (B i) := fun i => by
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨⟨(hB i).indep, subset_iUnion B i⟩, fun J hJ hBJ => ?_⟩
    exact ((hB i).eq_of_subset_indep hJ.1 hBJ).symm.subset
  have hNS_rk : (N ↾ S).eRank = 5 := by
    rw [← (hNS_base 0).encard_eq_eRank, (hB 0).encard_eq_eRank, hN5]
  refine ⟨N.restrict_finite hS_fin, hS_card, hNS_simple, hNS_rk, hNS_base, ?_⟩
  rcases hNot3 with hdisc | ⟨X, Y, hdisj, hU, hXc, hYc, hsep⟩
  · exact Or.inl
      (restrict_preserves_disconnected hN5 hNs hS_sub hNS_rk (hB 0) (subset_iUnion B 0) hdisc)
  · -- Case B: N has a 2-separation (X, Y)
    have hXE : X ⊆ N.E := hU ▸ subset_union_left
    have hYE : Y ⊆ N.E := hU ▸ subset_union_right
    have hXr2 : 2 ≤ N.eRk X := simple_two_le_eRk hNs hXE hXc
    have hYr2 : 2 ≤ N.eRk Y := simple_two_le_eRk hNs hYE hYc
    have hsep6 : N.eRk X + N.eRk Y ≤ 6 := by rw [hN5] at hsep; exact hsep
    have hXr4 : N.eRk X ≤ 4 := by
      have hsum : N.eRk X + 2 ≤ 6 := (add_le_add le_rfl hYr2).trans hsep6
      cases hx : N.eRk X with
      | top => rw [hx] at hsum; simp at hsum
      | coe a =>
        rw [hx] at hsum
        have : a + 2 ≤ 6 := by exact_mod_cast hsum
        have : a ≤ 4 := by omega
        exact_mod_cast this
    have hYr4 : N.eRk Y ≤ 4 := by
      have hsum : 2 + N.eRk Y ≤ 6 := (add_le_add hXr2 le_rfl).trans hsep6
      cases hy : N.eRk Y with
      | top => rw [hy] at hsum; simp at hsum
      | coe b =>
        rw [hy] at hsum
        have : 2 + b ≤ 6 := by exact_mod_cast hsum
        have : b ≤ 4 := by omega
        exact_mod_cast this
    let XS := X ∩ S
    let YS := Y ∩ S
    have hdisjS : Disjoint XS YS := hdisj.mono inter_subset_left inter_subset_left
    have hUS : XS ∪ YS = (N ↾ S).E := by
      rw [Matroid.restrict_ground_eq]; dsimp only [XS, YS]
      rw [← union_inter_distrib_right, hU, inter_eq_self_of_subset_right hS_sub]
    have hrk_XS : (N ↾ S).eRk XS = N.eRk XS := Matroid.restrict_eRk_eq N inter_subset_right
    have hrk_YS : (N ↾ S).eRk YS = N.eRk YS := Matroid.restrict_eRk_eq N inter_subset_right
    have hXS_not0 : XS ≠ ∅ := by
      intro hemp
      have hSY : S ⊆ Y := by
        intro s hs
        rcases hU ▸ hS_sub hs with h | h
        · exact False.elim (by have : s ∈ XS := ⟨h, hs⟩; rw [hemp] at this; exact this)
        · exact h
      have h5Y : (5 : ℕ∞) ≤ N.eRk Y := by
        calc (5 : ℕ∞) = (N ↾ S).eRank := hNS_rk.symm
          _ = N.eRk S := rfl
          _ ≤ N.eRk Y := N.eRk_mono hSY
      have := h5Y.trans hYr4
      exact absurd this (by decide)
    have hYS_not0 : YS ≠ ∅ := by
      intro hemp
      have hSX : S ⊆ X := by
        intro s hs
        rcases hU ▸ hS_sub hs with h | h
        · exact h
        · exact False.elim (by have : s ∈ YS := ⟨h, hs⟩; rw [hemp] at this; exact this)
      have h5X : (5 : ℕ∞) ≤ N.eRk X := by
        calc (5 : ℕ∞) = (N ↾ S).eRank := hNS_rk.symm
          _ = N.eRk S := rfl
          _ ≤ N.eRk X := N.eRk_mono hSX
      have := h5X.trans hXr4
      exact absurd this (by decide)
    have hXS_ne : XS.Nonempty := Set.ne_empty_iff_nonempty.mp hXS_not0
    have hYS_ne : YS.Nonempty := Set.ne_empty_iff_nonempty.mp hYS_not0
    by_cases hXS2 : 2 ≤ XS.encard
    · by_cases hYS2 : 2 ≤ YS.encard
      · -- Both |XS| ≥ 2 and |YS| ≥ 2 -> genuine finite 2-separation of N ↾ S!
        right
        refine ⟨XS, YS, hdisjS, hUS, hXS2, hYS2, ?_⟩
        rw [hrk_XS, hrk_YS, hNS_rk]
        exact (add_le_add (N.eRk_mono inter_subset_left) (N.eRk_mono inter_subset_left)).trans hsep6
      · -- |YS| = 1 -> YS is a single coloop, so N ↾ S is DISCONNECTED!
        left
        have hYS_le1 : YS.encard ≤ 1 := by
          cases hc : YS.encard with
          | top => rw [hc] at hYS2; exact absurd (le_top) hYS2
          | coe k =>
            rw [hc] at hYS2
            have hk : ¬ 2 ≤ k := fun h => hYS2 (by exact_mod_cast h)
            have : k ≤ 1 := by omega
            exact_mod_cast this
        have hrk_YS1 : (N ↾ S).eRk YS ≤ 1 := ((N ↾ S).eRk_le_encard YS).trans hYS_le1
        have hrk_XS4 : (N ↾ S).eRk XS ≤ 4 := by
          rw [hrk_XS]; exact (N.eRk_mono inter_subset_left).trans hXr4
        have hle5 : (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ (N ↾ S).eRank := by
          rw [hNS_rk]; calc (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ 4 + 1 := add_le_add hrk_XS4 hrk_YS1
            _ = 5 := by norm_num
        have hge5 : (N ↾ S).eRank ≤ (N ↾ S).eRk XS + (N ↾ S).eRk YS := by
          rw [← (N ↾ S).eRk_ground, ← hUS]; exact (N ↾ S).eRk_union_le_eRk_add_eRk _ _
        exact ⟨XS, YS, hdisjS, hXS_ne, hYS_ne,
          eq_disjointSum_of_eRk_add_eq (N ↾ S) hNS_rk hdisjS hUS (le_antisymm hle5 hge5)⟩
    · -- |XS| = 1 -> XS is a single coloop, so N ↾ S is DISCONNECTED!
      left
      have hXS_le1 : XS.encard ≤ 1 := by
        cases hc : XS.encard with
        | top => rw [hc] at hXS2; exact absurd (le_top) hXS2
        | coe k =>
          rw [hc] at hXS2
          have hk : ¬ 2 ≤ k := fun h => hXS2 (by exact_mod_cast h)
          have : k ≤ 1 := by omega
          exact_mod_cast this
      have hrk_XS1 : (N ↾ S).eRk XS ≤ 1 := ((N ↾ S).eRk_le_encard XS).trans hXS_le1
      have hrk_YS4 : (N ↾ S).eRk YS ≤ 4 := by
        rw [hrk_YS]; exact (N.eRk_mono inter_subset_left).trans hYr4
      have hle5 : (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ (N ↾ S).eRank := by
        rw [hNS_rk]; calc (N ↾ S).eRk XS + (N ↾ S).eRk YS ≤ 1 + 4 := add_le_add hrk_XS1 hrk_YS4
          _ = 5 := by norm_num
      have hge5 : (N ↾ S).eRank ≤ (N ↾ S).eRk XS + (N ↾ S).eRk YS := by
        rw [← (N ↾ S).eRk_ground, ← hUS]; exact (N ↾ S).eRk_union_le_eRk_add_eRk _ _
      exact ⟨XS, YS, hdisjS, hXS_ne, hYS_ne,
        eq_disjointSum_of_eRk_add_eq (N ↾ S) hNS_rk hdisjS hUS (le_antisymm hle5 hge5)⟩

/-- **Simplicity Rules Out Rank-1 2-Sum Components (`simple_twoSum_eRank_ge_two`):**
If `twoSum M₁ p₁ M₂ p₂` is simple and `|E(M₁)| ≥ 3`, `|E(M₂)| ≥ 3`, then BOTH `M₁` and `M₂`
have rank `≥ 2` (so at total rank 5, the component ranks MUST be `{3, 3}` or `{4, 2}`)! -/
theorem simple_twoSum_eRank_ge_two
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    (hE₁ : 3 ≤ M₁.E.encard) (hE₂ : 3 ≤ M₂.E.encard)
    (hsimp : IsSimpleMatroid (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂)) :
    2 ≤ M₁.eRank ∧ 2 ≤ M₂.eRank := by
  let T := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
  have h1 : 2 ≤ M₁.eRank := by
    have hdiff : 2 ≤ (M₁.E \ {p₁}).encard := by
      have hins := Set.encard_insert_of_notMem (a := p₁) (s := M₁.E \ {p₁}) (by simp)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₁.mem_ground] at hins
      cases hc : (M₁.E \ {p₁}).encard with
      | top => simp
      | coe k =>
        rw [hc] at hins
        have h3 : (3 : ℕ∞) ≤ (k : ℕ∞) + 1 := by rw [← hins]; exact hE₁
        have hk : 3 ≤ k + 1 := by exact_mod_cast h3
        have : 2 ≤ k := by omega
        exact_mod_cast this
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      Set.one_lt_encard_iff.mp (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hdiff)
    have hxT : Sum.inl x ∈ T.E := Or.inl ⟨x, hx, rfl⟩
    have hyT : Sum.inl y ∈ T.E := Or.inl ⟨y, hy, rfl⟩
    have hind : T.Indep {Sum.inl x, Sum.inl y} :=
      hsimp.2 _ hxT _ hyT (fun h => hxy (Sum.inl.inj h))
    obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
    have hxy_sub : ({x, y} : Set α₁) ⊆ {u | Sum.inl u ∈ B} :=
      pair_subset (hsub (by simp)) (hsub (by simp))
    have hM₁_ind : M₁.Indep {x, y} := by
      rcases (twoSum_isBase_iff M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ B).mp hB with ⟨_, ⟨hB₁, _⟩ | ⟨hB₁, _⟩⟩
      · exact hB₁.indep.subset hxy_sub
      · exact hB₁.indep.subset (hxy_sub.trans (subset_insert p₁ _))
    calc (2 : ℕ∞) = ({x, y} : Set α₁).encard := (Set.encard_pair hxy).symm
      _ = M₁.eRk {x, y} := hM₁_ind.eRk_eq_encard.symm
      _ ≤ M₁.eRank := M₁.eRk_le_eRank _
  have h2 : 2 ≤ M₂.eRank := by
    have hdiff : 2 ≤ (M₂.E \ {p₂}).encard := by
      have hins := Set.encard_insert_of_notMem (a := p₂) (s := M₂.E \ {p₂}) (by simp)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₂.mem_ground] at hins
      cases hc : (M₂.E \ {p₂}).encard with
      | top => simp
      | coe k =>
        rw [hc] at hins
        have h3 : (3 : ℕ∞) ≤ (k : ℕ∞) + 1 := by rw [← hins]; exact hE₂
        have hk : 3 ≤ k + 1 := by exact_mod_cast h3
        have : 2 ≤ k := by omega
        exact_mod_cast this
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      Set.one_lt_encard_iff.mp (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hdiff)
    have hxT : Sum.inr x ∈ T.E := Or.inr ⟨x, hx, rfl⟩
    have hyT : Sum.inr y ∈ T.E := Or.inr ⟨y, hy, rfl⟩
    have hind : T.Indep {Sum.inr x, Sum.inr y} :=
      hsimp.2 _ hxT _ hyT (fun h => hxy (Sum.inr.inj h))
    obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
    have hxy_sub : ({x, y} : Set α₂) ⊆ {v | Sum.inr v ∈ B} :=
      pair_subset (hsub (by simp)) (hsub (by simp))
    have hM₂_ind : M₂.Indep {x, y} := by
      rcases (twoSum_isBase_iff M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ B).mp hB with ⟨_, ⟨_, hB₂⟩ | ⟨_, hB₂⟩⟩
      · exact hB₂.indep.subset (hxy_sub.trans (subset_insert p₂ _))
      · exact hB₂.indep.subset hxy_sub
    calc (2 : ℕ∞) = ({x, y} : Set α₂).encard := (Set.encard_pair hxy).symm
      _ = M₂.eRk {x, y} := hM₂_ind.eRk_eq_encard.symm
      _ ≤ M₂.eRank := M₂.eRk_le_eRank _
  exact ⟨h1, h2⟩

/-- Helper: any finite simple rank-5 matroid that is not 3-connected satisfies
`SatisfiesRota _ 5`. -/
theorem finite_simple_rank5_non3connected_rota.{u} {β : Type u} (N : Matroid β)
    (hfin : N.Finite) (hN5 : N.eRank = 5) (hNs : IsSimpleMatroid N) (hNot3 : IsNot3Connected N)
    (hcert : Rank4LratBundle) (hOxley : OxleyThm831Finite.{u}) :
    SatisfiesRota N 5 := by
  by_cases hdisc : IsDisconnectedMatroid N
  · -- Disconnected simple rank-5 matroid -> disjoint sum of ranks r₁ + r₂ = 5, 1 ≤ r₁, r₂ ≤ 4!
    obtain ⟨X, Y, hdisj, hXne, hYne, hNeq⟩ := hdisc
    have hNE : N.E = X ∪ Y := by rw [hNeq]; simp
    have hXE : X ⊆ N.E := hNE ▸ subset_union_left
    have hYE : Y ⊆ N.E := hNE ▸ subset_union_right
    have hsum : (N ↾ X).eRank + (N ↾ Y).eRank = 5 := by
      have := eRank_disjointSum (N ↾ X) (N ↾ Y) (by simpa using hdisj)
      rw [← hNeq, hN5] at this; exact this.symm
    have h1X : 1 ≤ (N ↾ X).eRank := by
      obtain ⟨x, hx⟩ := hXne
      rw [Matroid.eRank_restrict]
      calc (1 : ℕ∞) = N.eRk {x} := by rw [(hNs.1 x (hXE hx)).eRk_eq_encard, Set.encard_singleton]
        _ ≤ N.eRk X := N.eRk_mono (singleton_subset_iff.mpr hx)
    have h1Y : 1 ≤ (N ↾ Y).eRank := by
      obtain ⟨y, hy⟩ := hYne
      rw [Matroid.eRank_restrict]
      calc (1 : ℕ∞) = N.eRk {y} := by rw [(hNs.1 y (hYE hy)).eRk_eq_encard, Set.encard_singleton]
        _ ≤ N.eRk Y := N.eRk_mono (singleton_subset_iff.mpr hy)
    cases hr1 : (N ↾ X).eRank with
    | top => rw [hr1] at hsum; simp at hsum
    | coe r₁ =>
      cases hr2 : (N ↾ Y).eRank with
      | top => rw [hr2] at hsum; simp at hsum
      | coe r₂ =>
        rw [hr1] at hsum h1X
        rw [hr2] at hsum h1Y
        have hadd : r₁ + r₂ = 5 := by exact_mod_cast hsum
        have hr1_pos : 1 ≤ r₁ := by exact_mod_cast h1X
        have hr2_pos : 1 ≤ r₂ := by exact_mod_cast h1Y
        have hrota : SatisfiesRota ((N ↾ X).disjointSum (N ↾ Y) (by simpa using hdisj)) (r₁ + r₂) :=
          disjointSum_satisfiesRota_of_components (N ↾ X) (N ↾ Y) (by simpa using hdisj) hr1 hr2
            (rank_le_four_cyclic_band hcert hr1 hr1_pos (by omega) (by omega))
            (rank_le_four_cyclic_band hcert hr2 hr2_pos (by omega) (by omega))
        rw [hadd] at hrota
        rwa [← hNeq] at hrota
  · -- Connected finite simple rank-5 matroid with a 2-separation -> Oxley 8.3.1 2-sum!
    have h2sep : HasTwoSeparation N := hNot3.resolve_left hdisc
    obtain ⟨n₁, n₂, M₁, p₁, M₂, p₂, hp₁, hnc₁, hp₂, hnc₂, φ, hE₁, hE₂, hiso⟩ :=
      hOxley N hfin hdisc h2sep
    let T := twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
    have hT_simp : IsSimpleMatroid T := hiso.isSimple hNs
    have hT_rk : T.eRank = 5 := (eRank_eq_of_simplification hiso.toSimplification).symm.trans hN5
    have ⟨hge1, hge2⟩ := simple_twoSum_eRank_ge_two M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hE₁ hE₂ hT_simp
    -- Extract finite Nat ranks r₁, r₂ of M₁, M₂ (finite ground sets `Fin n₁`, `Fin n₂`!)
    have hM₁_ne : M₁.eRank ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
      (M₁.eRk_ground ▸ M₁.eRk_le_encard M₁.E) (Set.encard_lt_top_iff.mpr (Set.toFinite M₁.E)))
    have hM₂_ne : M₂.eRank ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
      (M₂.eRk_ground ▸ M₂.eRk_le_encard M₂.E) (Set.encard_lt_top_iff.mpr (Set.toFinite M₂.E)))
    obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℕ, M₁.eRank = r₁ := ⟨M₁.eRank.toNat, (ENat.natCast_toNat hM₁_ne).symm⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℕ, M₂.eRank = r₂ := ⟨M₂.eRank.toNat, (ENat.natCast_toNat hM₂_ne).symm⟩
    have hr₁_ge2 : 2 ≤ r₁ := by rw [hr₁] at hge1; exact_mod_cast hge1
    have hr₂_ge2 : 2 ≤ r₂ := by rw [hr₂] at hge2; exact_mod_cast hge2
    have hTrk_eq : T.eRank = (r₁ + r₂ - 1 : ℕ) :=
      eRank_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ (by omega)
    have hr_sum : r₁ + r₂ - 1 = 5 := by
      have : ((r₁ + r₂ - 1 : ℕ) : ℕ∞) = (5 : ℕ∞) := hTrk_eq.symm.trans hT_rk
      exact_mod_cast this
    have hT_rota : SatisfiesRota T 5 := by
      rw [← hr_sum]
      exact corollary_B3a_twoSum_rank_le_four_rota M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
        (by omega) (by omega) (by omega) (by omega) hr₁ hr₂ hcert
    exact satisfiesRota_of_simplification hiso.toSimplification hT_rota

/-- **Corollary B3b (Main Structural Theorem — ALL Rank-5 Matroids Whose Simplification Is Not
3-Connected):**
For EVERY rank-5 matroid `M : Matroid α` (**finite or infinite, simple or non-simple, representable
or non-representable**!) whose simplification `N : Matroid β` (`IsSimplificationMap M N π`,
`IsSimpleMatroid N`) is not 3-connected (`IsNot3Connected N`), `M` satisfies Rota's Basis
Conjecture (`SatisfiesRota M 5`), modulo `Rank4LratBundle` and finite `OxleyThm831Finite`! -/
theorem corollary_B3b_rank5_non3connected_rota.{u, v} {α : Type u} {β : Type v}
    (M : Matroid α) (N : Matroid β) (π : α → β)
    (hπ : IsSimplificationMap M N π) (hNs : IsSimpleMatroid N) (hNot3 : IsNot3Connected N)
    (hcert : Rank4LratBundle) (hOxley : OxleyThm831Finite.{v}) :
    SatisfiesRota M 5 := by
  apply satisfiesRota_of_simplification hπ
  intro hN5 B hB
  -- Restrict (possibly infinite) N to the finite set S = ⋃ i, B i (|S| ≤ 25)!
  obtain ⟨hfinS, _, hsimpS, hrkS, hBS, hNot3S⟩ :=
    finite_restriction_preserves_not_3connected N hN5 hNs hNot3 B hB
  have hS_sub : (⋃ i : Fin 5, B i) ⊆ N.E := iUnion_subset (fun i => (hB i).subset_ground)
  have hrotaS : SatisfiesRota (N ↾ ⋃ i : Fin 5, B i) 5 :=
    finite_simple_rank5_non3connected_rota (N ↾ ⋃ i : Fin 5, B i)
      hfinS hrkS hsimpS hNot3S hcert hOxley
  obtain ⟨A, hArow, hAcol⟩ := hrotaS hrkS B hBS
  refine ⟨A, hArow, fun j => ⟨(hAcol j).1, ?_⟩⟩
  -- Every basis of `N ↾ S` has rank 5 = N.eRank and is N-independent, hence is a basis of N!
  have hBj := (hAcol j).2
  have hI : N.Indep (Set.range fun i => A i j) := (Matroid.restrict_indep_iff.mp hBj.indep).1
  have hc : (Set.range fun i => A i j).encard = 5 := hBj.encard_eq_eRank.trans hrkS
  exact (isBase_iff_indep_encard_eq hN5).mpr ⟨hI, hc⟩

end CorollaryB3b

end Rota2Sum

end

end Papers.rota_2sum_rank5
