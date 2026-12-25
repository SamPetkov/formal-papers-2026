module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Purely Analytic All-q Resolution of the Wide Partition and Latin Tableau
Conjectures Under the Half-Bounded Aspect Condition lambda_1 <= 2 lambda_ell",
Hexagon 2612.01620v1 (2026), https://hexagonmath.org/2612.01620v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/wide-partition-all-q-half-bounded-lean/tree/c14a02711b030abaffffe286fa503c0ce4554f2d
-/

public import Papers.wide_partition_half_bounded.Spec
public import Papers.wide_partition_half_bounded.DeWerraGalvin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# Young Diagram Double-Counting, Transpose Symmetry, and Latin-to-Wide Bridges

Sections 1-3 of `HalfBoundedWidePartition`.
-/

namespace Papers.wide_partition_half_bounded

@[expose] public section

open Finset BigOperators

namespace HalfBoundedWPC

lemma rowLen_le_of_le (μ : YoungDiagram) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    μ.rowLen i₂ ≤ μ.rowLen i₁ :=
  μ.rowLen_anti i₁ i₂ h

lemma colLen_le_of_le (μ : YoungDiagram) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    μ.colLen j₂ ≤ μ.colLen j₁ :=
  μ.colLen_anti j₁ j₂ h

lemma rowLen_ofRowLens_eq_getD {w : List ℕ} (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · rw [YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩]
    simp [List.getD_eq_getElem?_getD, hi]
  · have h0 : (YoungDiagram.ofRowLens w hw).rowLen i = 0 := by
      by_contra hne
      have hmem : (i, 0) ∈ YoungDiagram.ofRowLens w hw :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      exact hi (YoungDiagram.mem_ofRowLens.mp hmem).1
    rw [h0]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem IsWide.isSuffixWide {μ : YoungDiagram} (h : IsWide μ) : IsSuffixWide μ :=
  fun M => h (μ.rowLens.filter (· ≤ M)) List.filter_sublist

theorem IsSuffixWide.dominates_transpose {μ : YoungDiagram} (h : IsSuffixWide μ) :
    Dominates μ μ.transpose := by
  have hfilt : μ.rowLens.filter (· ≤ μ.rowLen 0) = μ.rowLens := by
    rw [List.filter_eq_self]
    intro x hx
    rw [decide_eq_true_eq]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [μ.get_rowLens (h := hi)]
    exact rowLen_le_of_le μ (Nat.zero_le i)
  have hdom := h (μ.rowLen 0)
  have heq : YoungDiagram.ofRowLens (μ.rowLens.filter (· ≤ μ.rowLen 0))
      (List.sortedGE_iff_pairwise.mpr
        ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist List.filter_sublist)) = μ := by
    have h1 : YoungDiagram.ofRowLens (μ.rowLens.filter (· ≤ μ.rowLen 0))
        (List.sortedGE_iff_pairwise.mpr
          ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist List.filter_sublist)) =
        YoungDiagram.ofRowLens μ.rowLens μ.rowLens_sorted := by
      congr 1
    rw [h1]
    exact YoungDiagram.ofRowLens_to_rowLens_eq_self
  simpa [heq] using hdom

theorem isHalfBounded_iff_last (μ : YoungDiagram) (hpos : 0 < μ.colLen 0) :
    IsHalfBounded μ ↔ μ.rowLen 0 ≤ 2 * μ.rowLen (μ.colLen 0 - 1) := by
  constructor
  · intro h; exact h (μ.colLen 0 - 1) (by omega)
  · intro h i hi
    have hanti : μ.rowLen (μ.colLen 0 - 1) ≤ μ.rowLen i := rowLen_le_of_le μ (by omega)
    omega

/-! ### Basic `YoungDiagram` Double-Counting Identities -/

lemma cell_fst_lt_colLen (μ : YoungDiagram) (c : YoungDiagram.Cell μ) :
    c.val.1 < μ.colLen 0 := by
  rw [← YoungDiagram.mem_iff_lt_colLen]
  exact μ.up_left_mem le_rfl (Nat.zero_le c.val.2) c.property

lemma cell_snd_lt_rowLen (μ : YoungDiagram) (c : YoungDiagram.Cell μ) :
    c.val.2 < μ.rowLen 0 := by
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  exact μ.up_left_mem (Nat.zero_le c.val.1) le_rfl c.property

lemma rowLen_eq_zero_of_ge_colLen (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have hlt : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

/-- Conjugate prefix sum identity: `∑_{j < a} μ.colLen j = ∑_{i < μ.colLen 0} min (μ.rowLen i) a`.
-/
lemma sum_colLen_eq_sum_min_rowLen (μ : YoungDiagram) (a : ℕ) :
    ∑ j ∈ Finset.range a, μ.colLen j =
      ∑ i ∈ Finset.range (μ.colLen 0), min (μ.rowLen i) a := by
  let S : Finset (ℕ × ℕ) := μ.cells.filter fun p => p.2 < a
  have hcol : S.card = ∑ j ∈ Finset.range a, μ.colLen j := by
    have hpart : S = (Finset.range a).biUnion fun j => μ.cells.filter fun p => p.2 = j := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨hp, hlt⟩ => ⟨p.2, hlt, hp, rfl⟩, fun ⟨_, hlt, hp, heq⟩ => ⟨hp, heq ▸ hlt⟩⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [μ.colLen_eq_card]
      rfl
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hrow : S.card = ∑ i ∈ Finset.range (μ.colLen 0), min (μ.rowLen i) a := by
    have hpart : S = (Finset.range (μ.colLen 0)).biUnion fun i => S.filter fun p => p.1 = i := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hp
        have hmem : p ∈ μ := (YoungDiagram.mem_cells p).mp (Finset.mem_filter.mp hp).1
        exact ⟨p.1, cell_fst_lt_colLen μ ⟨p, hmem⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hbij : (S.filter fun p => p.1 = i).card = (Finset.range (min (μ.rowLen i) a)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpS, hpi⟩
          rcases Finset.mem_filter.mp hpS with ⟨hpμ, hpa⟩
          have hmem : (p.1, p.2) ∈ μ := (YoungDiagram.mem_cells p).mp hpμ
          have hlt_r : p.2 < μ.rowLen i := hpi ▸ YoungDiagram.mem_iff_lt_rowLen.mp hmem
          exact Finset.mem_range.mpr (lt_min hlt_r hpa)
        · intro p₁ h1 p₂ h2 heq
          have hr1 := (Finset.mem_filter.mp h1).2
          have hr2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext (hr1.trans hr2.symm) heq
        · intro j hj
          rw [Finset.mem_range, lt_min_iff] at hj
          refine ⟨(i, j), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(YoungDiagram.mem_cells (i, j)).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj.1),
                hj.2⟩, rfl⟩
      rw [hbij, Finset.card_range]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← hcol, hrow]

lemma sum_rowLen_eq_sum_min_colLen (μ : YoungDiagram) (a : ℕ) :
    ∑ i ∈ Finset.range a, μ.rowLen i =
      ∑ j ∈ Finset.range (μ.rowLen 0), min (μ.colLen j) a := by
  have h := sum_colLen_eq_sum_min_rowLen μ.transpose a
  simpa [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose] using h

/-! ### Transpose Symmetry, `IsLatin → CDSColorable`, and `IsLatin → IsWide` -/

/-- Graph isomorphism `μ.toSimpleGraph ≃g μ.transpose.toSimpleGraph` via `(i, j) ↦ (j, i)`. -/
def transposeGraphIso (μ : YoungDiagram) :
    YoungDiagram.toSimpleGraph μ ≃g YoungDiagram.toSimpleGraph μ.transpose where
  toFun c := ⟨c.val.swap, by simp [YoungDiagram.mem_transpose]⟩
  invFun c := ⟨c.val.swap, by
    have h := c.property
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at h
    exact h⟩
  left_inv c := Subtype.ext (Prod.swap_swap c.val)
  right_inv c := Subtype.ext (Prod.swap_swap c.val)
  map_rel_iff' := by
    intro a b
    change (¬ (⟨a.val.swap, by simp [YoungDiagram.mem_transpose]⟩ : YoungDiagram.Cell μ.transpose) =
      ⟨b.val.swap, by simp [YoungDiagram.mem_transpose]⟩ ∧
      ((a.val.swap.1 = b.val.swap.1 ∨ a.val.swap.2 = b.val.swap.2) ∨
       (b.val.swap.1 = a.val.swap.1 ∨ b.val.swap.2 = a.val.swap.2))) ↔
      (¬ a = b ∧ ((a.val.1 = b.val.1 ∨ a.val.2 = b.val.2) ∨ (b.val.1 = a.val.1 ∨ b.val.2 =
          a.val.2)))
    have hswap : (⟨a.val.swap,
        by simp [YoungDiagram.mem_transpose]⟩ : YoungDiagram.Cell μ.transpose) =
        ⟨b.val.swap, by simp [YoungDiagram.mem_transpose]⟩ ↔ a = b := by
      constructor
      · intro h; exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val h))
      · intro h; subst h; rfl
    rw [hswap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    tauto

theorem indepNumK_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    SimpleGraph.indepNumK G k = SimpleGraph.indepNumK H k := by
  unfold SimpleGraph.indepNumK
  congr 1
  ext n
  constructor
  · rintro ⟨f, hf, hcard⟩
    refine ⟨fun i => e '' (f i), ?_, ?_⟩
    · intro i x hx y hy hxy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      intro hadj
      exact hf i hx' hy' (fun h => hxy (congrArg e h)) (e.map_rel_iff.mp hadj)
    · rw [← Set.image_iUnion, Set.ncard_image_of_injective _ e.injective, hcard]
  · rintro ⟨f, hf, hcard⟩
    refine ⟨fun i => e.symm '' (f i), ?_, ?_⟩
    · intro i x hx y hy hxy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      intro hadj
      exact hf i hx' hy' (fun h => hxy (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)
    · rw [← Set.image_iUnion, Set.ncard_image_of_injective _ e.symm.injective, hcard]

theorem CDSColorable_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    SimpleGraph.CDSColorable G ↔ SimpleGraph.CDSColorable H := by
  constructor
  · rintro ⟨C, hC⟩
    let C' : H.Coloring Nat := SimpleGraph.Coloring.mk (fun w => C (e.symm w))
      (fun hadj => C.valid (e.symm.map_rel_iff.mpr hadj))
    refine ⟨C', fun k => ?_⟩
    rw [← indepNumK_congr e k, ← hC k]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : C'.colorClass i = e '' (C.colorClass i) := by
      ext w
      change C (e.symm w) = i ↔ w ∈ e '' {v | C v = i}
      constructor
      · intro hw; exact ⟨e.symm w, hw, e.apply_symm_apply w⟩
      · rintro ⟨v, hv, rfl⟩; simpa using hv
    rw [hset, Set.ncard_image_of_injective _ e.injective]
  · rintro ⟨C, hC⟩
    let C' : G.Coloring Nat := SimpleGraph.Coloring.mk (fun v => C (e v))
      (fun hadj => C.valid (e.map_rel_iff.mpr hadj))
    refine ⟨C', fun k => ?_⟩
    rw [indepNumK_congr e k, ← hC k]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : C'.colorClass i = e.symm '' (C.colorClass i) := by
      ext v
      change C (e v) = i ↔ v ∈ e.symm '' {w | C w = i}
      constructor
      · intro hv; exact ⟨e v, hv, e.symm_apply_apply v⟩
      · rintro ⟨w, hw, rfl⟩; simpa using hw
    rw [hset, Set.ncard_image_of_injective _ e.symm.injective]

/-- Every Latin Young diagram `μ` has a CDS-colorable rook graph `μ.toSimpleGraph`. -/
theorem IsLatin.to_CDSColorable {μ : YoungDiagram} (hL : IsLatin μ) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) := by
  classical
  rcases hL with ⟨f, hlt, hrow_inj, hcol_inj⟩
  let G := YoungDiagram.toSimpleGraph μ
  let C : G.Coloring ℕ := SimpleGraph.Coloring.mk f (by
    intro a b hadj heq
    simp only [G, YoungDiagram.toSimpleGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, (hr | hc) | (hr | hc)⟩
    · exact hne (hrow_inj a b hr heq)
    · exact hne (hcol_inj a b hc heq)
    · exact hne (hrow_inj a b hr.symm heq)
    · exact hne (hcol_inj a b hc.symm heq))
  refine ⟨C, fun k => ?_⟩
  have hrow_bij : ∀ r < μ.colLen 0,
      (Finset.univ.filter fun c : YoungDiagram.Cell μ => c.val.1 = r ∧ f c < k).card =
        min k (μ.rowLen r) := by
    intro r _
    let rowCells : Finset (YoungDiagram.Cell μ) := Finset.univ.filter fun c => c.val.1 = r
    have hrowCard : rowCells.card = μ.rowLen r := by
      rw [μ.rowLen_eq_card]
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc
        simp only [rowCells, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [YoungDiagram.mem_row_iff]; exact ⟨c.property, hc⟩
      · intro c₁ _ c₂ _ h; exact Subtype.ext h
      · intro x hx
        rw [YoungDiagram.mem_row_iff] at hx
        exact ⟨⟨x, hx.1⟩, by simp [rowCells, hx.2], rfl⟩
    have himg : rowCells.image f = Finset.range (μ.rowLen r) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        simp only [rowCells, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [Finset.mem_range, ← hc]; exact hlt c
      · rw [Finset.card_range, Finset.card_image_of_injOn]
        · exact hrowCard.ge
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_coe, rowCells, Finset.mem_filter, Finset.mem_univ,
              true_and] at hc₁ hc₂
          exact hrow_inj c₁ c₂ (hc₁.trans hc₂.symm) heq
    have hfilt_eq :
        (Finset.univ.filter fun c : YoungDiagram.Cell μ => c.val.1 = r ∧ f c < k) =
          rowCells.filter (fun c => f c < k) := by
      ext c; simp [rowCells]
    rw [hfilt_eq]
    have hinj : Set.InjOn f (rowCells.filter (fun c => f c < k)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, rowCells, Finset.mem_univ, true_and] at hc₁ hc₂
      exact hrow_inj c₁ c₂ (hc₁.1.trans hc₂.1.symm) heq
    rw [← Finset.card_image_of_injOn hinj]
    have himg2 : (rowCells.filter (fun c => f c < k)).image f =
        Finset.range (min k (μ.rowLen r)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨c, ⟨hc, hfk⟩, rfl⟩
        refine ⟨hfk, ?_⟩
        have hy : f c ∈ rowCells.image f := Finset.mem_image_of_mem f hc
        rw [himg, Finset.mem_range] at hy; exact hy
      · rintro ⟨hyk, hyr⟩
        have hy : y ∈ rowCells.image f := by rw [himg, Finset.mem_range]; exact hyr
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        exact ⟨c, ⟨hc, hyk⟩, rfl⟩
    rw [himg2, Finset.card_range]
  have hsum_color :
      ∑ i ∈ Finset.range k, (C.colorClass i).ncard =
        ∑ r ∈ Finset.range (μ.colLen 0), min k (μ.rowLen r) := by
    have h1 : ∀ i, (C.colorClass i).ncard =
        (Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i).card := by
      intro i
      have : C.colorClass i = ↑(Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i) := by
        ext c; change f c = i ↔ c ∈ (Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i)
        simp
      rw [this, Set.ncard_coe_finset]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.range k).biUnion (fun i => Finset.univ.filter fun c :
          YoungDiagram.Cell μ => f c = i) =
          Finset.univ.filter fun c : YoungDiagram.Cell μ => f c < k := by
        ext c; simp
      rw [hunion]
      have hpart : (Finset.univ.filter fun c : YoungDiagram.Cell μ => f c < k) =
          (Finset.range (μ.colLen 0)).biUnion
            (fun r => Finset.univ.filter fun c : YoungDiagram.Cell μ => c.val.1 = r ∧ f c < k) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range]
        exact ⟨fun h => ⟨c.val.1, cell_fst_lt_colLen μ c, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
      rw [hpart, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun r hr => hrow_bij r (Finset.mem_range.mp hr)
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        exact hne (hc₁.1.symm.trans hc₂.1)
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact hne (hc₁.symm.trans hc₂)
  have hsup : SimpleGraph.indepNumK G k = ∑ r ∈ Finset.range (μ.colLen 0), min k (μ.rowLen r) := by
    unfold SimpleGraph.indepNumK
    apply le_antisymm
    · apply csSup_le
      · refine ⟨0, fun _ => ∅, fun _ => by simp [SimpleGraph.IsIndepSet], by simp⟩
      · rintro n ⟨S, hS, rfl⟩
        let U : Finset (YoungDiagram.Cell μ) := (⋃ i, S i).toFinset
        have hncard : (⋃ i, S i).ncard = U.card := by rw [Set.ncard_eq_toFinset_card']
        rw [hncard]
        have hpart : U =
            (Finset.range (μ.colLen 0)).biUnion (fun r => U.filter fun c => c.val.1 = r) := by
          ext c
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun hc => ⟨c.val.1, cell_fst_lt_colLen μ c, hc, rfl⟩, fun ⟨_, _, hc, _⟩ => hc⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_le_sum fun r _ => ?_
          rw [le_min_iff]
          constructor
          · have hsub : U.filter (fun c => c.val.1 = r) ⊆
                Finset.univ.biUnion (fun i : Fin k => (S i).toFinset.filter fun c => c.val.1 =
                    r) := by
              intro c hc
              simp only [Finset.mem_filter, U, Set.mem_toFinset, Set.mem_iUnion] at hc
              rcases hc.1 with ⟨i, hi⟩
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hi, hc.2⟩⟩
            calc (U.filter (fun c => c.val.1 = r)).card
                ≤ (Finset.univ.biUnion (fun i : Fin k => (S i).toFinset.filter fun c => c.val.1 =
                    r)).card :=
                  Finset.card_le_card hsub
              _ ≤ ∑ i : Fin k, ((S i).toFinset.filter fun c => c.val.1 = r).card :=
                    Finset.card_biUnion_le
              _ ≤ ∑ _i : Fin k, 1 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [Finset.card_le_one]
                  intro c₁ hc₁ c₂ hc₂
                  simp only [Finset.mem_filter, Set.mem_toFinset] at hc₁ hc₂
                  by_contra hne
                  have hadj : G.Adj c₁ c₂ := by
                    simp only [G, YoungDiagram.toSimpleGraph, SimpleGraph.fromRel_adj]
                    exact ⟨hne, Or.inl (Or.inl (hc₁.2.trans hc₂.2.symm))⟩
                  exact hS i hc₁.1 hc₂.1 hne hadj
              _ = k := by simp
          · rw [μ.rowLen_eq_card]
            refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
            · intro c hc
              simp only [Finset.mem_coe, Finset.mem_filter] at hc
              rw [Finset.mem_coe, YoungDiagram.mem_row_iff]
              exact ⟨c.property, hc.2⟩
            · intro c₁ _ c₂ _ h; exact Subtype.ext h
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro c hc₁ hc₂
          simp only [Finset.mem_filter] at hc₁ hc₂
          exact hne (hc₁.2.symm.trans hc₂.2)
    · rw [← hsum_color]
      apply le_csSup
      · refine ⟨Fintype.card (YoungDiagram.Cell μ), ?_⟩
        rintro n ⟨S, _, rfl⟩
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_le_univ _
      · refine ⟨fun i : Fin k => C.colorClass i.val, ?_, ?_⟩
        · intro i x hx y hy _ hadj
          have hx' : f x = i.val := hx
          have hy' : f y = i.val := hy
          exact C.valid hadj (hx'.trans hy'.symm)
        · have hunion : (⋃ i : Fin k, C.colorClass i.val) =
              ↑((Finset.range k).biUnion fun i => Finset.univ.filter fun c : YoungDiagram.Cell μ
                  => f c = i) := by
            ext c
            simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨i, hik, hi⟩ => ⟨⟨i, hik⟩, hi⟩⟩
          rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ => ?_
            have : C.colorClass i = ↑(Finset.univ.filter fun c : YoungDiagram.Cell μ => f c =
                i) := by
              ext c
              change f c = i ↔ c ∈ (Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i); simp
            rw [this, Set.ncard_coe_finset]
          · intro i₁ _ i₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro c hc₁ hc₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
            exact hne (hc₁.symm.trans hc₂)
  rw [hsum_color, hsup]

theorem IsLatin.transpose_to_CDSColorable {μ : YoungDiagram} (hL : IsLatin μ.transpose) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  (CDSColorable_congr (transposeGraphIso μ)).mpr hL.to_CDSColorable

/-- Every Latin Young diagram dominates its conjugate (`IsLatin μ → Dominates μ μ.transpose`). -/
theorem IsLatin.dominates_transpose {μ : YoungDiagram} (hL : IsLatin μ) :
    Dominates μ μ.transpose := by
  classical
  rcases hL with ⟨f, hlt, hrow_inj, hcol_inj⟩
  intro a
  let S : Finset (YoungDiagram.Cell μ) := Finset.univ.filter fun c => c.val.2 < a
  have hS_lhs : ∑ j ∈ Finset.range a, μ.transpose.rowLen j = S.card := by
    have hpart : S =
        (Finset.range a).biUnion fun j => Finset.univ.filter fun c : YoungDiagram.Cell μ =>
            c.val.2 = j := by
      ext c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
      exact ⟨fun h => ⟨c.val.2, h, rfl⟩, fun ⟨_, hlt', heq⟩ => heq ▸ hlt'⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [YoungDiagram.rowLen_transpose, μ.colLen_eq_card]
      refine Finset.card_bij (fun x hx => ⟨x, (YoungDiagram.mem_col_iff.mp hx).1⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (YoungDiagram.mem_col_iff.mp hx).2
      · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact ⟨c.val, YoungDiagram.mem_col_iff.mpr ⟨c.property, hc⟩, Subtype.ext rfl⟩
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hS_part : S.card = ∑ col ∈ Finset.range (μ.rowLen 0), (S.filter fun c => f c =
      col).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext c
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hc => ⟨f c, lt_of_lt_of_le (hlt c) (rowLen_le_of_le μ (Nat.zero_le _)), hc, rfl⟩,
        fun ⟨_, _, hc, _⟩ => hc⟩
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbound : ∀ col ∈ Finset.range (μ.rowLen 0),
      (S.filter fun c => f c = col).card ≤ min (μ.colLen col) a := by
    intro col _
    rw [le_min_iff]
    constructor
    · have hinj : Set.InjOn (fun c : YoungDiagram.Cell μ => c.val.1) (S.filter fun c => f c =
          col) := by
        intro c₁ h1 c₂ h2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
        exact hrow_inj c₁ c₂ heq (h1.2.trans h2.2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      have hsub : (S.filter fun c => f c =
          col).image (fun c => c.val.1) ⊆ Finset.range (μ.colLen col) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
        have hfc : col < μ.rowLen c.val.1 := (Finset.mem_filter.mp hc).2 ▸ hlt c
        rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
        exact hfc
      exact le_trans (Finset.card_le_card hsub) (Finset.card_range _).le
    · have hinj : Set.InjOn (fun c : YoungDiagram.Cell μ => c.val.2) (S.filter fun c => f c =
          col) := by
        intro c₁ h1 c₂ h2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
        exact hcol_inj c₁ c₂ heq (h1.2.trans h2.2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      have hsub : (S.filter fun c => f c = col).image (fun c => c.val.2) ⊆ Finset.range a := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      exact le_trans (Finset.card_le_card hsub) (Finset.card_range _).le
  calc ∑ j ∈ Finset.range a, μ.transpose.rowLen j
      = S.card := hS_lhs
    _ = ∑ col ∈ Finset.range (μ.rowLen 0), (S.filter fun c => f c = col).card := hS_part
    _ ≤ ∑ col ∈ Finset.range (μ.rowLen 0), min (μ.colLen col) a := Finset.sum_le_sum hbound
    _ = ∑ i ∈ Finset.range a, μ.rowLen i := (sum_rowLen_eq_sum_min_colLen μ a).symm

private lemma sublist_exists_strictMono_getElem {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ →
      ∃ σ : Fin l₁.length → Fin l₂.length, StrictMono σ ∧ ∀ i : Fin l₁.length, l₂[(σ i).val] =
          l₁[i.val]
  | _, _, .slnil => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | _, _ :: _, .cons _ h => by
    obtain ⟨σ, hmono, hget⟩ := sublist_exists_strictMono_getElem h
    refine ⟨fun i => (σ i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (hmono hij), fun i => ?_⟩
    simpa using hget i
  | _ :: _, _ :: _, .cons_cons _ h => by
    obtain ⟨σ, hmono, hget⟩ := sublist_exists_strictMono_getElem h
    refine ⟨Fin.cases ⟨0, Nat.succ_pos _⟩ (fun i => (σ i).succ), ?_, ?_⟩
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]; exact Fin.succ_pos _
      · exact absurd hij (not_lt.mpr (Fin.zero_le _))
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.mpr (hmono (Fin.succ_lt_succ_iff.mp hij))
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rfl
      · simpa using hget i'

/-- Every Latin Young diagram is wide (`IsLatin μ → IsWide μ`). -/
theorem IsLatin.isWide {μ : YoungDiagram} (hL : IsLatin μ) : IsWide μ := by
  rcases hL with ⟨f, hlt, hrow_inj, hcol_inj⟩
  intro w hw
  have hsort : w.SortedGE :=
    List.sortedGE_iff_pairwise.mpr ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist hw)
  let ν := YoungDiagram.ofRowLens w hsort
  obtain ⟨σ, hσ_mono, hσ_get⟩ := sublist_exists_strictMono_getElem hw
  have hmem_map : ∀ c : YoungDiagram.Cell ν,
      ∃ h1 : c.val.1 < w.length, ((σ ⟨c.val.1, h1⟩).val, c.val.2) ∈ μ := by
    intro c
    have hmem_of := YoungDiagram.mem_ofRowLens.mp c.property
    rcases hmem_of with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [YoungDiagram.mem_iff_lt_rowLen]
    have hget_μ : μ.rowLens[(σ ⟨c.val.1, h1⟩).val] = μ.rowLen (σ ⟨c.val.1, h1⟩).val :=
      μ.get_rowLens (h := (σ ⟨c.val.1, h1⟩).isLt)
    have heq : μ.rowLens[(σ ⟨c.val.1, h1⟩).val] = w[c.val.1]'h1 := hσ_get ⟨c.val.1, h1⟩
    omega
  let embed : YoungDiagram.Cell ν → YoungDiagram.Cell μ := fun c =>
    ⟨((σ ⟨c.val.1, (hmem_map c).1⟩).val, c.val.2), (hmem_map c).2⟩
  have hν_latin : IsLatin ν := by
    refine ⟨fun c => f (embed c), ?_, ?_, ?_⟩
    · intro c
      have h1 := (hmem_map c).1
      have hltc := hlt (embed c)
      dsimp only [embed] at hltc ⊢
      have hget_μ : μ.rowLens[(σ ⟨c.val.1, h1⟩).val] = μ.rowLen (σ ⟨c.val.1, h1⟩).val :=
        μ.get_rowLens (h := (σ ⟨c.val.1, h1⟩).isLt)
      have heq : μ.rowLens[(σ ⟨c.val.1, h1⟩).val] = w[c.val.1]'h1 := hσ_get ⟨c.val.1, h1⟩
      have hrow_eq : ν.rowLen c.val.1 = w[c.val.1]'h1 := YoungDiagram.rowLen_ofRowLens ⟨c.val.1, h1⟩
      rw [hrow_eq]; omega
    · intro c₁ c₂ hr hfeq
      have h1 := (hmem_map c₁).1
      have h2 := (hmem_map c₂).1
      have hsame : (embed c₁).val.1 = (embed c₂).val.1 := by
        dsimp only [embed]
        have : (⟨c₁.val.1, h1⟩ : Fin w.length) = ⟨c₂.val.1, h2⟩ := Fin.ext hr
        rw [this]
      have hemb := hrow_inj (embed c₁) (embed c₂) hsame hfeq
      have hsnd : c₁.val.2 = c₂.val.2 := congrArg (fun x : YoungDiagram.Cell μ => x.val.2) hemb
      exact Subtype.ext (Prod.ext hr hsnd)
    · intro c₁ c₂ hc hfeq
      have hemb := hcol_inj (embed c₁) (embed c₂) hc hfeq
      have hfst : (σ ⟨c₁.val.1, (hmem_map c₁).1⟩).val = (σ ⟨c₂.val.1, (hmem_map c₂).1⟩).val :=
        congrArg (fun x : YoungDiagram.Cell μ => x.val.1) hemb
      have hfin : (⟨c₁.val.1, (hmem_map c₁).1⟩ : Fin w.length) = ⟨c₂.val.1, (hmem_map c₂).1⟩ :=
        hσ_mono.injective (Fin.ext hfst)
      exact Subtype.ext (Prod.ext (congrArg Fin.val hfin) hc)
  exact hν_latin.dominates_transpose

-- ============================================================================
-- SECTION 2: CORE ALGEBRAIC LEMMAS FOR THEOREM A1
-- ============================================================================

/-- Exact algebraic reduction for Step 1 / Step 4 budget. -/
theorem budget_cap_sub_ge (p q1 s1 s2 : ℤ)
    (hs1 : s1 ≤ p) (hs2 : s2 ≤ p) (hq1 : q1 ≤ p) :
    let s1' := max s1 q1
    let s2' := max s2 q1
    s1' * s2' ≤ (s1' - s1) * p + (s2' - s2) * p + s1 * s2 := by
  intro s1' s2'
  have h1 : 0 ≤ s1' - s1 := sub_nonneg.mpr (le_max_left s1 q1)
  have h2 : 0 ≤ s2' - s2 := sub_nonneg.mpr (le_max_left s2 q1)
  have h3 : 0 ≤ p - s2' := sub_nonneg.mpr (max_le hs2 hq1)
  have h4 : 0 ≤ p - s1 := sub_nonneg.mpr hs1
  have hid :
      (s1' - s1) * p + (s2' - s2) * p + s1 * s2 - s1' * s2' =
      (s1' - s1) * (p - s2') + (s2' - s2) * (p - s1) := by ring
  nlinarith

/-- Universal 3-line dominance two-prefix inequality. -/
theorem dominance_two_prefix_bound {ell : ℕ} (lam : Fin ell → ℕ) (a b : ℕ)
    (hdom : (∑ i : Fin ell, min (lam i) a) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin ell => i.val < a), lam i) :
    (∑ i : Fin ell, min (lam i) a) + (∑ i : Fin ell, min (lam i) b) ≤
    (∑ i : Fin ell, lam i) + a * b := by
  classical
  set S : Finset (Fin ell) := Finset.univ.filter (fun i : Fin ell => i.val < a)
  set T : Finset (Fin ell) := Finset.univ.filter (fun i : Fin ell => ¬ i.val < a)
  have hsplit_lam : (∑ i : Fin ell, lam i) = (∑ i ∈ S, lam i) + (∑ i ∈ T, lam i) := by
    simpa [S,
        T] using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ell => i.val <
            a) lam).symm
  have hsplit_b : (∑ i : Fin ell, min (lam i) b) =
      (∑ i ∈ S, min (lam i) b) + (∑ i ∈ T, min (lam i) b) := by
    simpa [S,
        T] using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ell => i.val <
            a) (fun i => min (lam i) b)).symm
  have hT : (∑ i ∈ T, min (lam i) b) ≤ ∑ i ∈ T, lam i :=
    Finset.sum_le_sum (fun i _ => Nat.min_le_left (lam i) b)
  have hS_le : (∑ i ∈ S, min (lam i) b) ≤ S.card * b := by
    calc (∑ i ∈ S, min (lam i) b)
        ≤ ∑ _i ∈ S, b := Finset.sum_le_sum (fun i _ => Nat.min_le_right (lam i) b)
      _ = S.card * b := by simp
  have hcard : S.card ≤ a := by
    have hinj : S.card = (S.image Fin.val).card :=
      (Finset.card_image_of_injective S Fin.val_injective).symm
    have hsub : S.image Fin.val ⊆ Finset.range a := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc S.card = (S.image Fin.val).card := hinj
      _ ≤ (Finset.range a).card := Finset.card_le_card hsub
      _ = a := Finset.card_range a
  have hS_ab : S.card * b ≤ a * b := Nat.mul_le_mul_right b hcard
  omega

/-- Exact Step-4 algebraic cancellation. -/
theorem budget_cancellation_step4 (k ell s1' s2' Pa Pb tot : ℤ)
    (hdom : Pa + Pb ≤ tot + (k + s1') * (k + s2')) :
    (Pa - k * ell - k * s1') + (Pb - k * ell - k * s2') - s1' * s2' ≤
    tot - 2 * k * ell + k * k := by
  nlinarith

/-- Exact 6-line algebraic core of Step 2 (Claim 2.1 strict slack `> k`). -/
theorem overflow_alpha_q1_e1_core (k n p q1 e1 a b S_rem : ℤ)
    (h_half : n ≤ 2 * k)
    (hp : 1 ≤ p)
    (hq1_le : q1 ≤ p)
    (hr1 : p + e1 ≤ n - k - 1)
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a + b < e1)
    (hS : k * (k + p + e1 + 1) - a * n - (k - a) * (k + p + b) ≤ S_rem) :
    q1 * e1 + k < q1 * (a + b) + S_rem := by
  have hkq1 : 0 < k - q1 := by omega
  have heb : a + 1 ≤ e1 - b := by omega
  have hcoef : n - k - p - b - q1 ≤ k - q1 - 1 := by omega
  have hprod : a * (n - k - p - b - q1) ≤ a * (k - q1 - 1) :=
    mul_le_mul_of_nonneg_left hcoef ha
  have hprod2 : (k - q1) * (a + 1) ≤ (k - q1) * (e1 - b) :=
    mul_le_mul_of_nonneg_left heb (le_of_lt hkq1)
  nlinarith

/-- Exact 4-case list-size lower bound for Step 3 (`|L_A(t, u)| ≥ p + 1 > p ≥ Δ(A)`). -/
theorem galvin_list_size_gt_p (k p rt ru : ℤ)
    (h_p_le_k : p ≤ k)
    (hrt_pos : 1 ≤ rt) (hru_pos : 1 ≤ ru)
    (hrt_lt_k : rt ≤ k - 1) (hru_lt_k : ru ≤ k - 1) :
    let et := max 0 (rt - p)
    let eu := max 0 (ru - p)
    (p < rt ∧ p < ru → p + 1 ≤ min rt ru) ∧
    (p < rt ∧ ru ≤ p → p + 1 ≤ k + ru - et) ∧
    (rt ≤ p ∧ p < ru → p + 1 ≤ k + rt - eu) ∧
    (rt ≤ p ∧ ru ≤ p → p + 1 ≤ k + min rt ru) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> omega

-- ============================================================================
-- SECTION 3: STEP 6 — LEFT-BLOCK KŐNIG COMPLETION (SHARED BY CASE 0 & MAIN CASE)
-- ============================================================================

private lemma leftBlockEL_row_card (μ : YoungDiagram) (ell n k m : ℕ)
    (hn_eq : n = μ.rowLen 0) (hk_eq : k = μ.rowLen (ell - 1)) (hm_eq : m = n - k)
    (fR : Fin ell × Fin m → ℕ)
    (hfR_lt : ∀ e ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val),
      fR e < μ.rowLen e.1.val)
    (hfR_row : ∀ e₁ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val <
        μ.rowLen e.1.val),
      ∀ e₂ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val),
      e₁.1 = e₂.1 → fR e₁ = fR e₂ → e₁ = e₂)
    (i : Fin ell) :
    let R_edges : Finset (Fin ell × Fin m) :=
      Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
    let E_L : Finset (Fin ell × Fin n) :=
      Finset.univ.filter fun p =>
        p.2.val < μ.rowLen p.1.val ∧ ¬ ∃ u : Fin m, (p.1, u) ∈ R_edges ∧ fR (p.1, u) = p.2.val
    (E_L.filter fun p => p.1 = i).card = k := by
  classical
  intro R_edges E_L
  have hk_le_row : k ≤ μ.rowLen i.val := hk_eq ▸ rowLen_le_of_le μ (by omega)
  have hrow_le_n : μ.rowLen i.val ≤ n := hn_eq ▸ rowLen_le_of_le μ (Nat.zero_le _)
  let allS : Finset (Fin n) := Finset.univ.filter fun s : Fin n => s.val < μ.rowLen i.val
  let usedR : Finset (Fin ell × Fin m) := R_edges.filter fun e => e.1 = i
  let usedS : Finset (Fin n) :=
      allS.filter fun s => ∃ u : Fin m, (i, u) ∈ R_edges ∧ fR (i, u) = s.val
  have hallS_card : allS.card = μ.rowLen i.val := by
    have hbij : allS.card = (Finset.range (μ.rowLen i.val)).card := by
      refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
      · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro x hx
        have hxn : x < n := lt_of_lt_of_le (Finset.mem_range.mp hx) hrow_le_n
        exact ⟨⟨x, hxn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have husedR_card : usedR.card = μ.rowLen i.val - k := by
    have hbij : usedR.card = (Finset.range (μ.rowLen i.val - k)).card := by
      refine Finset.card_bij (fun e _ => e.2.val) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heR, hei⟩
        have hlt : k + e.2.val < μ.rowLen e.1.val := (Finset.mem_filter.mp heR).2
        rw [hei] at hlt
        rw [Finset.mem_range]; omega
      · intro e₁ h1 e₂ h2 heq
        have hi1 := (Finset.mem_filter.mp h1).2
        have hi2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext (hi1.trans hi2.symm) (Fin.ext heq)
      · intro x hx
        rw [Finset.mem_range] at hx
        have hxm : x < m := by omega
        refine ⟨(i, ⟨x, hxm⟩), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have husedS_card : usedS.card = usedR.card := by
    symm
    refine Finset.card_bij (fun e he => ⟨fR e,
        lt_of_lt_of_le (hfR_lt e (Finset.mem_filter.mp he).1)
          (hn_eq ▸ rowLen_le_of_le μ (Nat.zero_le _))⟩) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heR, hei⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; rw [← hei]; exact hfR_lt e heR
      · refine ⟨e.2, ?_, ?_⟩
        · rw [← hei]; exact heR
        · cases e; dsimp only at hei ⊢; subst hei; rfl
    · intro e₁ h1 e₂ h2 hEq
      have heq_val : fR e₁ = fR e₂ := congrArg Fin.val hEq
      exact hfR_row e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq_val
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, u, huR, hfu⟩
      exact ⟨(i, u), Finset.mem_filter.mpr ⟨huR, rfl⟩, Fin.ext hfu⟩
  have hEL_bij : (E_L.filter fun p => p.1 = i).card = (allS \ usedS).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpL, hpi⟩
      rcases Finset.mem_filter.mp hpL with ⟨_, hlt_r, hnot⟩
      rw [hpi] at hlt_r hnot
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r⟩,
        fun h => hnot (Finset.mem_filter.mp h).2⟩
    · intro p₁ h1 p₂ h2 h2eq
      exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h2eq
    · intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hsA, hsNot⟩
      have hlt_r := (Finset.mem_filter.mp hsA).2
      have hnot : ¬ ∃ u : Fin m, (i, u) ∈ R_edges ∧ fR (i, u) = s.val :=
        fun h => hsNot (Finset.mem_filter.mpr ⟨hsA, h⟩)
      exact ⟨(i, s), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r,
          hnot⟩, rfl⟩, rfl⟩
  have hsub : usedS ⊆ allS := Finset.filter_subset _ allS
  rw [hEL_bij, Finset.card_sdiff_of_subset hsub, hallS_card, husedS_card, husedR_card]
  omega

private lemma leftBlockEL_col_le (μ : YoungDiagram) (ell n k m : ℕ)
    (hell_eq : ell = μ.colLen 0)
    (fR : Fin ell × Fin m → ℕ)
    (hfR_lt : ∀ e ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val),
      fR e < μ.rowLen e.1.val)
    (hfR_row : ∀ e₁ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val <
        μ.rowLen e.1.val),
      ∀ e₂ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val),
      e₁.1 = e₂.1 → fR e₁ = fR e₂ → e₁ = e₂)
    (hsym_cap : ∀ s : Fin n,
      μ.colLen s.val - ((Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val <
          μ.rowLen e.1.val).filter fun e => fR e = s.val).card ≤ k)
    (s : Fin n) :
    let R_edges : Finset (Fin ell × Fin m) :=
      Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
    let E_L : Finset (Fin ell × Fin n) :=
      Finset.univ.filter fun p =>
        p.2.val < μ.rowLen p.1.val ∧ ¬ ∃ u : Fin m, (p.1, u) ∈ R_edges ∧ fR (p.1, u) = p.2.val
    (E_L.filter fun p => p.2 = s).card ≤ k := by
  classical
  intro R_edges E_L
  let allI : Finset (Fin ell) := Finset.univ.filter fun i : Fin ell => s.val < μ.rowLen i.val
  let usedI : Finset (Fin ell) :=
      allI.filter fun i => ∃ u : Fin m, (i, u) ∈ R_edges ∧ fR (i, u) = s.val
  have hallI_card : allI.card = μ.colLen s.val := by
    have hcol_le : μ.colLen s.val ≤ ell := hell_eq ▸ colLen_le_of_le μ (Nat.zero_le _)
    have hbij : allI.card = (Finset.range (μ.colLen s.val)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro r hr
        rw [Finset.mem_range] at hr
        have hrl : r < ell := lt_of_lt_of_le hr hcol_le
        have hsr : s.val < μ.rowLen r := by
          rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; exact hr
        exact ⟨⟨r, hrl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have husedI_card : usedI.card = (R_edges.filter fun e => fR e = s.val).card := by
    symm
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heR, hfe⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨e.2, heR,
          hfe⟩⟩
      rw [← hfe]; exact hfR_lt e heR
    · intro e₁ h1 e₂ h2 h1eq
      exact hfR_row e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 h1eq
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, u, huR, hfu⟩
      exact ⟨(i, u), Finset.mem_filter.mpr ⟨huR, hfu⟩, rfl⟩
  have hEL_bij : (E_L.filter fun p => p.2 = s).card = (allI \ usedI).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpL, hps⟩
      rcases Finset.mem_filter.mp hpL with ⟨_, hlt_r, hnot⟩
      rw [hps] at hlt_r hnot
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r⟩,
        fun h => hnot (Finset.mem_filter.mp h).2⟩
    · intro p₁ h1 p₂ h2 h1eq
      exact Prod.ext h1eq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    · intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiNot⟩
      have hlt_r := (Finset.mem_filter.mp hiA).2
      have hnot : ¬ ∃ u : Fin m, (i, u) ∈ R_edges ∧ fR (i, u) = s.val :=
        fun h => hiNot (Finset.mem_filter.mpr ⟨hiA, h⟩)
      exact ⟨(i, s), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r,
          hnot⟩, rfl⟩, rfl⟩
  rw [hEL_bij, Finset.card_sdiff_of_subset (Finset.filter_subset _ allI), hallI_card, husedI_card]
  exact hsym_cap s

lemma left_block_completion (μ : YoungDiagram) (ell n k m : ℕ)
    (hell_eq : ell = μ.colLen 0) (hn_eq : n = μ.rowLen 0)
    (hk_eq : k = μ.rowLen (ell - 1)) (hm_eq : m = n - k)
    (fR : Fin ell × Fin m → ℕ)
    (hfR_lt : ∀ e ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val),
      fR e < μ.rowLen e.1.val)
    (hfR_row : ∀ e₁ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val <
        μ.rowLen e.1.val),
      ∀ e₂ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val),
      e₁.1 = e₂.1 → fR e₁ = fR e₂ → e₁ = e₂)
    (hfR_col : ∀ e₁ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val <
        μ.rowLen e.1.val),
      ∀ e₂ ∈ (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val),
      e₁.2 = e₂.2 → fR e₁ = fR e₂ → e₁ = e₂)
    (hsym_cap : ∀ s : Fin n,
      μ.colLen s.val - ((Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val <
          μ.rowLen e.1.val).filter fun e => fR e = s.val).card ≤ k) :
    IsLatin μ := by
  classical
  let R_edges : Finset (Fin ell × Fin m) :=
    Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
  let E_L : Finset (Fin ell × Fin n) :=
    Finset.univ.filter fun p =>
      p.2.val < μ.rowLen p.1.val ∧ ¬ ∃ u : Fin m, (p.1, u) ∈ R_edges ∧ fR (p.1, u) = p.2.val
  have hEL_row_card : ∀ i : Fin ell, (E_L.filter fun p => p.1 = i).card = k := fun i =>
    leftBlockEL_row_card μ ell n k m hn_eq hk_eq hm_eq fR hfR_lt hfR_row i
  have hEL_col_le : ∀ s : Fin n, (E_L.filter fun p => p.2 = s).card ≤ k := fun s =>
    leftBlockEL_col_le μ ell n k m hell_eq fR hfR_lt hfR_row hsym_cap s
  obtain ⟨c_L, hcL_lt, hcL_row, hcL_col⟩ :=
    konig_edge_coloring E_L k (fun i => (hEL_row_card i).le) hEL_col_le
  have hL_surj : ∀ (i : Fin ell) (j : ℕ), j < k →
      ∃ s : Fin n, (i, s) ∈ E_L ∧ c_L (i, s) = j := by
    intro i j hj
    let rowL := E_L.filter fun p => p.1 = i
    have himg : rowL.image c_L = Finset.range k := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_range.mpr (hcL_lt p (Finset.mem_filter.mp hp).1)
      · rw [Finset.card_range, Finset.card_image_of_injOn]
        · exact (hEL_row_card i).ge
        · intro p₁ h1 p₂ h2 heq
          exact hcL_row p₁ (Finset.mem_filter.mp h1).1 p₂ (Finset.mem_filter.mp h2).1
            ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
    have hj_mem : j ∈ rowL.image c_L := by rw [himg]; exact Finset.mem_range.mpr hj
    rcases Finset.mem_image.mp hj_mem with ⟨⟨i', s⟩, hp, hcp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpL, hpi⟩
    dsimp only at hpi; subst hpi
    exact ⟨s, hpL, hcp⟩
  let leftSym : Fin ell → (j : ℕ) → j < k → Fin n := fun i j hj => Classical.choose (hL_surj i j hj)
  have hleft_mem : ∀ i j hj, (i, leftSym i j hj) ∈ E_L :=
    fun i j hj => (Classical.choose_spec (hL_surj i j hj)).1
  have hleft_col : ∀ i j hj, c_L (i, leftSym i j hj) = j :=
    fun i j hj => (Classical.choose_spec (hL_surj i j hj)).2
  have hcell_ell : ∀ c : YoungDiagram.Cell μ, c.val.1 < ell :=
      fun c => hell_eq ▸ cell_fst_lt_colLen μ c
  have hcell_n : ∀ c : YoungDiagram.Cell μ, c.val.2 < n := fun c => hn_eq ▸ cell_snd_lt_rowLen μ c
  let f : YoungDiagram.Cell μ → ℕ := fun c =>
    let i : Fin ell := ⟨c.val.1, hcell_ell c⟩
    if hj : c.val.2 < k then
      (leftSym i c.val.2 hj).val
    else
      have hlt_n : c.val.2 < n := hcell_n c
      fR (i, ⟨c.val.2 - k, by omega⟩)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro c
    dsimp only [f]
    split_ifs with hj
    · exact (Finset.mem_filter.mp (hleft_mem ⟨c.val.1, hcell_ell c⟩ c.val.2 hj)).2.1
    · have hlt_r : c.val.2 < μ.rowLen c.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c.property
      have hlt_n : c.val.2 < n := hcell_n c
      have hmemR : (⟨c.val.1, hcell_ell c⟩, ⟨c.val.2 - k, by omega⟩) ∈ R_edges :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      exact hfR_lt _ hmemR
  · intro c₁ c₂ hr hfeq
    dsimp only [f] at hfeq
    set i₁ : Fin ell := ⟨c₁.val.1, hcell_ell c₁⟩
    set i₂ : Fin ell := ⟨c₂.val.1, hcell_ell c₂⟩
    have hi_eq : i₁ = i₂ := Fin.ext hr
    by_cases h1 : c₁.val.2 < k <;> by_cases h2 : c₂.val.2 < k
    · simp only [h1, h2, ↓reduceDIte] at hfeq
      have hs_eq : leftSym i₁ c₁.val.2 h1 = leftSym i₂ c₂.val.2 h2 := Fin.ext hfeq
      have hj_eq : c₁.val.2 = c₂.val.2 := by
        have hc1 := hleft_col i₁ c₁.val.2 h1
        have hc2 := hleft_col i₂ c₂.val.2 h2
        rw [← hc1, ← hc2, hs_eq, hi_eq]
      exact Subtype.ext (Prod.ext hr hj_eq)
    · simp only [h1, h2, ↓reduceDIte] at hfeq
      exfalso
      have hnot := (Finset.mem_filter.mp (hleft_mem i₁ c₁.val.2 h1)).2.2
      have hlt_r2 : c₂.val.2 < μ.rowLen c₂.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c₂.property
      have hlt_n2 : c₂.val.2 < n := hcell_n c₂
      refine hnot ⟨⟨c₂.val.2 - k, by omega⟩, ?_, ?_⟩
      · change (i₁, ⟨c₂.val.2 - k, by omega⟩) ∈ R_edges
        rw [hi_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₂]; omega⟩
      · change fR (i₁, ⟨c₂.val.2 - k, by omega⟩) = (leftSym i₁ c₁.val.2 h1).val
        exact (congrArg (fun r => fR (r, ⟨c₂.val.2 - k, by omega⟩)) hi_eq).trans hfeq.symm
    · simp only [h1, h2, ↓reduceDIte] at hfeq
      exfalso
      have hnot := (Finset.mem_filter.mp (hleft_mem i₂ c₂.val.2 h2)).2.2
      have hlt_r1 : c₁.val.2 < μ.rowLen c₁.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c₁.property
      have hlt_n1 : c₁.val.2 < n := hcell_n c₁
      refine hnot ⟨⟨c₁.val.2 - k, by omega⟩, ?_, ?_⟩
      · change (i₂, ⟨c₁.val.2 - k, by omega⟩) ∈ R_edges
        rw [← hi_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₁]; omega⟩
      · change fR (i₂, ⟨c₁.val.2 - k, by omega⟩) = (leftSym i₂ c₂.val.2 h2).val
        exact (congrArg (fun r => fR (r, ⟨c₁.val.2 - k, by omega⟩)) hi_eq.symm).trans hfeq
    · simp only [h1, h2, ↓reduceDIte] at hfeq
      have hlt_r1 : c₁.val.2 < μ.rowLen c₁.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c₁.property
      have hlt_r2 : c₂.val.2 < μ.rowLen c₂.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c₂.property
      have hlt_n1 : c₁.val.2 < n := hcell_n c₁
      have hlt_n2 : c₂.val.2 < n := hcell_n c₂
      have hm1 : (i₁, ⟨c₁.val.2 - k, by omega⟩) ∈ R_edges :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₁]; omega⟩
      have hm2 : (i₂, ⟨c₂.val.2 - k, by omega⟩) ∈ R_edges :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₂]; omega⟩
      have heq := hfR_row _ hm1 _ hm2 hi_eq hfeq
      have hu : c₁.val.2 - k = c₂.val.2 - k := congrArg (fun x : Fin ell × Fin m => x.2.val) heq
      exact Subtype.ext (Prod.ext hr (by omega))
  · intro c₁ c₂ hc hfeq
    dsimp only [f] at hfeq
    set i₁ : Fin ell := ⟨c₁.val.1, hcell_ell c₁⟩
    set i₂ : Fin ell := ⟨c₂.val.1, hcell_ell c₂⟩
    by_cases h1 : c₁.val.2 < k
    · have h2 : c₂.val.2 < k := hc ▸ h1
      simp only [h1, h2, ↓reduceDIte] at hfeq
      have hs_eq : leftSym i₁ c₁.val.2 h1 = leftSym i₂ c₂.val.2 h2 := Fin.ext hfeq
      have hceq : c_L (i₁, leftSym i₁ c₁.val.2 h1) = c_L (i₂, leftSym i₂ c₂.val.2 h2) := by
        rw [hleft_col i₁ c₁.val.2 h1, hleft_col i₂ c₂.val.2 h2, hc]
      have hpeq := hcL_col _ (hleft_mem i₁ c₁.val.2 h1) _ (hleft_mem i₂ c₂.val.2 h2) hs_eq hceq
      have h1eq : c₁.val.1 = c₂.val.1 := congrArg (fun p : Fin ell × Fin n => p.1.val) hpeq
      exact Subtype.ext (Prod.ext h1eq hc)
    · have h2 : ¬ c₂.val.2 < k := hc ▸ h1
      simp only [h1, h2, ↓reduceDIte] at hfeq
      have hlt_r1 : c₁.val.2 < μ.rowLen c₁.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c₁.property
      have hlt_r2 : c₂.val.2 < μ.rowLen c₂.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c₂.property
      have hlt_n1 : c₁.val.2 < n := hcell_n c₁
      have hlt_n2 : c₂.val.2 < n := hcell_n c₂
      have hm1 : (i₁, ⟨c₁.val.2 - k, by omega⟩) ∈ R_edges :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₁]; omega⟩
      have hm2 : (i₂, ⟨c₂.val.2 - k, by omega⟩) ∈ R_edges :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₂]; omega⟩
      have hu_eq : (⟨c₁.val.2 - k, by omega⟩ : Fin m) = ⟨c₂.val.2 - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have heq := hfR_col _ hm1 _ hm2 hu_eq hfeq
      have h1eq : c₁.val.1 = c₂.val.1 := congrArg (fun x : Fin ell × Fin m => x.1.val) heq
      exact Subtype.ext (Prod.ext h1eq hc)

end HalfBoundedWPC

end

end Papers.wide_partition_half_bounded
