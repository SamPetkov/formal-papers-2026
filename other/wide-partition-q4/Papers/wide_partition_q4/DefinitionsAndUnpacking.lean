module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4
Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four
Distinct Part Sizes",
Hexagon 2612.01997v1 (2026), https://hexagonmath.org/2612.01997v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Module 1: Latin Tableau Definitions, CDSColorable, Kőnig Line-Coloring, and Theorem 1

Contains:
1. Local versions of `YoungDiagram.Cell`, `YoungDiagram.toSimpleGraph`,
   `SimpleGraph.indepNumK`, and `SimpleGraph.CDSColorable` from `FormalConjecturesForMathlib`
   (see `FormalConjecturesCompat.VerifyLatinTableauCompat` for the comparison).
2. Canonical definitions of `Dominates`, `IsWide`, `IsSuffixWide`, `IsLatin`,
   `distinctRowLengths`, and `blockYoungDiagram`.
3. Transpose graph isomorphism `μ.toSimpleGraph ≃g μ.transpose.toSimpleGraph` and
   Corollary 6A (`IsLatin μ → CDSColorable μ.toSimpleGraph`).
4. Kőnig's Line-Coloring Theorem for bipartite multigraphs (proved via Mathlib's
   Hall's Marriage Theorem `Finset.all_card_le_biUnion_card_iff_existsInjective'`).
5. Theorem 1 (Hilton 3-step Kőnig unpacking: integer block allocation → `IsLatin`).
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4

/- Graph definitions adapted from The Formal Conjectures Authors,
Copyright 2025–2026. Licensed under Apache-2.0. See THIRD_PARTY.md. -/
section VerbatimDefinitions

/-- Type of cells belonging to a Young diagram `μ`. -/
abbrev YoungDiagram.Cell (μ : YoungDiagram) : Type := μ.cells

instance (μ : YoungDiagram) : Fintype (YoungDiagram.Cell μ) :=
  inferInstanceAs (Fintype μ.cells)

instance (μ : YoungDiagram) : DecidableEq (YoungDiagram.Cell μ) :=
  inferInstanceAs (DecidableEq μ.cells)

/-- The simple graph of a Young diagram: two distinct cells are adjacent iff they
lie in the same row or in the same column. Adapted from `FormalConjecturesForMathlib`. -/
def YoungDiagram.toSimpleGraph (μ : YoungDiagram) : SimpleGraph (YoungDiagram.Cell μ) :=
  .fromRel fun a b => a.val.fst = b.val.fst ∨ a.val.snd = b.val.snd

/-- The maximum size of the union of `k` independent sets.
Adapted from `FormalConjecturesForMathlib`. -/
noncomputable def SimpleGraph.indepNumK {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}

/-- A finite graph is CDS-colorable if it has a proper coloring by `ℕ` whose first `k`
color classes achieve `indepNumK G k` for every `k : ℕ`.
Adapted from `FormalConjecturesForMathlib`. -/
def SimpleGraph.CDSColorable {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ (C : G.Coloring Nat), ∀ k : Nat,
    ∑ i ∈ Finset.range k, (C.colorClass i).ncard = SimpleGraph.indepNumK G k

end VerbatimDefinitions

/-! ### Dominance, Wide, Suffix-Wide, and Latin Young Diagrams -/

/-- Partition dominance `μ ▷eq ν`: prefix sums of row lengths of `μ` dominate those of `ν`. -/
def Dominates (μ ν : YoungDiagram) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i

/-- Canonical Chow–Fan–Goemans–Vondrák definition: a Young diagram `μ` is **wide** if every
subpartition obtained by selecting any subset (sublist) of its rows dominates its conjugate. -/
def IsWide (μ : YoungDiagram) : Prop :=
  ∀ (w : List ℕ) (hw : w.Sublist μ.rowLens),
    have hsort : w.SortedGE :=
      List.sortedGE_iff_pairwise.mpr ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist hw)
    Dominates (YoungDiagram.ofRowLens w hsort) (YoungDiagram.ofRowLens w hsort).transpose

/-- A Young diagram `μ` is **suffix-wide** if for every threshold `M : ℕ`, the suffix
subdiagram consisting of all rows of length `≤ M` dominates its conjugate. -/
def IsSuffixWide (μ : YoungDiagram) : Prop :=
  ∀ M : ℕ,
    have hsort : (μ.rowLens.filter (· ≤ M)).SortedGE :=
      List.sortedGE_iff_pairwise.mpr
        ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist List.filter_sublist)
    Dominates (YoungDiagram.ofRowLens _ hsort) (YoungDiagram.ofRowLens _ hsort).transpose

theorem IsWide.isSuffixWide {μ : YoungDiagram} (h : IsWide μ) : IsSuffixWide μ :=
  fun M => h (μ.rowLens.filter (· ≤ M)) List.filter_sublist

/-- Number of distinct positive row lengths of a Young diagram `μ`. -/
def distinctRowLengths (μ : YoungDiagram) : ℕ :=
  μ.rowLens.toFinset.card

/-- Number of distinct positive column lengths of a Young diagram `μ`. -/
def distinctColLengths (μ : YoungDiagram) : ℕ :=
  distinctRowLengths μ.transpose

/-- A Young diagram `μ` is **Latin** if its cells can be filled with `0`-indexed colors
so that row `i` uses distinct values in `{0, ..., rowLen i - 1}` and columns have distinct
entries. -/
def IsLatin (μ : YoungDiagram) : Prop :=
  ∃ f : YoungDiagram.Cell μ → ℕ,
    (∀ c : YoungDiagram.Cell μ, f c < μ.rowLen c.val.1) ∧
    (∀ c₁ c₂ : YoungDiagram.Cell μ, c₁.val.1 = c₂.val.1 → f c₁ = f c₂ → c₁ = c₂) ∧
    (∀ c₁ c₂ : YoungDiagram.Cell μ, c₁.val.2 = c₂.val.2 → f c₁ = f c₂ → c₁ = c₂)

/-! ### Transpose Symmetry and Corollary 6A (`IsLatin → CDSColorable`) -/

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
      (¬ a = b ∧
        ((a.val.1 = b.val.1 ∨ a.val.2 = b.val.2) ∨ (b.val.1 = a.val.1 ∨ b.val.2 = a.val.2)))
    have hswap :
        (⟨a.val.swap, by simp [YoungDiagram.mem_transpose]⟩ : YoungDiagram.Cell μ.transpose) =
        ⟨b.val.swap, by simp [YoungDiagram.mem_transpose]⟩ ↔ a = b := by
      constructor
      · intro h
        have h1 : a.val.swap = b.val.swap := congrArg Subtype.val h
        exact Subtype.ext (Prod.swap_injective h1)
      · intro h; subst h; rfl
    rw [hswap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    tauto

/-- Graph isomorphisms preserve `indepNumK`. -/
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

/-- Graph isomorphisms preserve `CDSColorable`. -/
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

/-- Every cell of `μ` has row index `< μ.colLen 0`. -/
lemma cell_fst_lt_colLen (μ : YoungDiagram) (c : YoungDiagram.Cell μ) :
    c.val.1 < μ.colLen 0 := by
  rw [← YoungDiagram.mem_iff_lt_colLen]
  exact μ.up_left_mem le_rfl (Nat.zero_le c.val.2) c.property

/-- Corollary 6A: Every Latin Young diagram `μ` has a CDS-colorable rook graph `μ.toSimpleGraph`. -/
theorem IsLatin.to_CDSColorable {μ : YoungDiagram} (hL : IsLatin μ) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) := by
  classical
  rcases hL with ⟨f, hlt, hrow_inj, hcol_inj⟩
  let G := YoungDiagram.toSimpleGraph μ
  -- Build proper coloring `C : G.Coloring ℕ`
  let C : G.Coloring ℕ := SimpleGraph.Coloring.mk f (by
    intro a b hadj heq
    simp only [G, YoungDiagram.toSimpleGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, (hr | hc) | (hr | hc)⟩
    · exact hne (hrow_inj a b hr heq)
    · exact hne (hcol_inj a b hc heq)
    · exact hne (hrow_inj a b hr.symm heq)
    · exact hne (hcol_inj a b hc.symm heq))
  refine ⟨C, fun k => ?_⟩
  -- Key count: `∑ i < k, (C.colorClass i).ncard = ∑ r < μ.colLen 0, min k (μ.rowLen r)`
  have hrow_bij : ∀ r < μ.colLen 0,
      (Finset.univ.filter fun c : YoungDiagram.Cell μ => c.val.1 = r ∧ f c < k).card =
        min k (μ.rowLen r) := by
    intro r hr
    -- Row `r` cells with `f c < k` biject with `range (min k (μ.rowLen r))`
    let rowCells : Finset (YoungDiagram.Cell μ) :=
      Finset.univ.filter fun c => c.val.1 = r
    have hrowCard : rowCells.card = μ.rowLen r := by
      rw [μ.rowLen_eq_card]
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc
        simp only [rowCells, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [YoungDiagram.mem_row_iff]
        exact ⟨c.property, hc⟩
      · intro c₁ _ c₂ _ h; exact Subtype.ext h
      · intro x hx
        rw [YoungDiagram.mem_row_iff] at hx
        exact ⟨⟨x, hx.1⟩, by simp [rowCells, hx.2], rfl⟩
    have himg : rowCells.image f = Finset.range (μ.rowLen r) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        simp only [rowCells, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [Finset.mem_range, ← hc]
        exact hlt c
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
    have himg2 :
        (rowCells.filter (fun c => f c < k)).image f = Finset.range (min k (μ.rowLen r)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨c, ⟨hc, hfk⟩, rfl⟩
        refine ⟨hfk, ?_⟩
        have hy : f c ∈ rowCells.image f := Finset.mem_image_of_mem f hc
        rw [himg, Finset.mem_range] at hy
        exact hy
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
        ext c
        change f c = i ↔ c ∈ (Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i)
        simp
      rw [this, Set.ncard_coe_finset]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.range k).biUnion
          (fun i => Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i) =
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
        rw [Function.onFun, Finset.disjoint_left]
        intro c hc₁ hc₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        exact hne (hc₁.1.symm.trans hc₂.1)
    · intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact hne (hc₁.symm.trans hc₂)
  -- Now prove `SimpleGraph.indepNumK G k = ∑ r < μ.colLen 0, min k (μ.rowLen r)`
  have hsup : SimpleGraph.indepNumK G k = ∑ r ∈ Finset.range (μ.colLen 0), min k (μ.rowLen r) := by
    unfold SimpleGraph.indepNumK
    apply le_antisymm
    · apply csSup_le
      · refine ⟨0, fun _ => ∅, fun _ => by simp [SimpleGraph.IsIndepSet], by simp⟩
      · rintro n ⟨S, hS, rfl⟩
        -- Bound `(⋃ i, S i).ncard` row by row
        let U : Finset (YoungDiagram.Cell μ) := (⋃ i, S i).toFinset
        rw [Set.ncard_eq_toFinset_card']
        change U.card ≤ _
        have hpart : U =
            (Finset.range (μ.colLen 0)).biUnion (fun r => U.filter fun c => c.val.1 = r) := by
          ext c
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun hc => ⟨c.val.1, cell_fst_lt_colLen μ c, hc, rfl⟩, fun ⟨_, _, hc, _⟩ => hc⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_le_sum fun r _ => ?_
          rw [le_min_iff]
          constructor
          · -- At most `k` cells in row `r`: each `S i` hits row `r` in at most 1 cell
            have hsub : U.filter (fun c => c.val.1 = r) ⊆
                Finset.univ.biUnion
                  (fun i : Fin k => (S i).toFinset.filter fun c => c.val.1 = r) := by
              intro c hc
              simp only [Finset.mem_filter, U, Set.mem_toFinset, Set.mem_iUnion] at hc
              rcases hc.1 with ⟨i, hi⟩
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hi, hc.2⟩⟩
            calc (U.filter (fun c => c.val.1 = r)).card
                ≤ (Finset.univ.biUnion
                    (fun i : Fin k => (S i).toFinset.filter fun c => c.val.1 = r)).card :=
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
          · -- At most `μ.rowLen r` cells in row `r`
            rw [μ.rowLen_eq_card]
            refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
            · intro c hc
              simp only [Finset.mem_coe, Finset.mem_filter] at hc
              rw [Finset.mem_coe, YoungDiagram.mem_row_iff]
              exact ⟨c.property, hc.2⟩
            · intro c₁ _ c₂ _ h; exact Subtype.ext h
        · intro r₁ _ r₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro c hc₁ hc₂
          simp only [Finset.mem_filter] at hc₁ hc₂
          exact hne (hc₁.2.symm.trans hc₂.2)
    · -- Lower bound: achieved by the first `k` color classes of `C`
      rw [← hsum_color]
      apply le_csSup
      · refine ⟨Fintype.card (YoungDiagram.Cell μ), ?_⟩
        rintro n ⟨S, _, rfl⟩
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_le_univ _
      · refine ⟨fun i : Fin k => C.colorClass i.val, ?_, ?_⟩
        · intro i x hx y hy hne hadj
          exact C.valid hadj ((hx : f x = i.val).trans (hy : f y = i.val).symm)
        · have hunion : (⋃ i : Fin k, C.colorClass i.val) =
              ↑((Finset.range k).biUnion
                fun i => Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i) := by
            ext c
            simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨i, hik, hi⟩ => ⟨⟨i, hik⟩, hi⟩⟩
          rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ => ?_
            have : C.colorClass i =
                ↑(Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i) := by
              ext c
              change f c = i ↔ c ∈ (Finset.univ.filter fun c : YoungDiagram.Cell μ => f c = i)
              simp
            rw [this, Set.ncard_coe_finset]
          · intro i₁ _ i₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro c hc₁ hc₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
            exact hne (hc₁.symm.trans hc₂)
  rw [hsum_color, hsup]

theorem IsLatin.transpose_to_CDSColorable {μ : YoungDiagram} (hL : IsLatin μ.transpose) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  (CDSColorable_congr (transposeGraphIso μ)).mpr hL.to_CDSColorable

/-! ### Kőnig's Line-Coloring Theorem for Bipartite Multigraphs (via Hall's Marriage Theorem) -/

/-- A `Δ`-regular bipartite multigraph `R : γ → δ → ℕ` decomposes into `Δ` perfect matchings. -/
theorem konig_regular {γ δ : Type*} [Fintype γ] [Fintype δ] :
    ∀ (Δ : ℕ) (R : γ → δ → ℕ),
      (∀ x, ∑ y, R x y = Δ) →
      (∀ y, ∑ x, R x y = Δ) →
      ∃ P : Fin Δ → γ → δ → ℕ,
        (∀ x y, ∑ c, P c x y = R x y) ∧
        (∀ c x, ∑ y, P c x y = 1) ∧
        (∀ c y, ∑ x, P c x y = 1) := by
  classical
  intro Δ
  induction Δ with
  | zero =>
    intro R hrow _
    refine ⟨fun c => Fin.elim0 c, ?_, fun c => Fin.elim0 c, fun c => Fin.elim0 c⟩
    intro x y
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 := hrow x
    have := Finset.sum_eq_zero_iff.mp h0 y (Finset.mem_univ y)
    exact this.symm
  | succ Δ ih =>
    intro R hrow hcol
    -- Apply Hall's Marriage Theorem to `t x := {y | 0 < R x y}`
    let t : γ → Finset δ := fun x => Finset.univ.filter fun y => 0 < R x y
    have hHall : ∀ s : Finset γ, s.card ≤ (s.biUnion t).card := by
      intro s
      have h1 : (Δ + 1) * s.card ≤ (Δ + 1) * (s.biUnion t).card := by
        calc (Δ + 1) * s.card
            = ∑ x ∈ s, (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ x ∈ s, ∑ y, R x y := Finset.sum_congr rfl fun x _ => (hrow x).symm
          _ = ∑ x ∈ s, ∑ y ∈ s.biUnion t, R x y := by
              refine Finset.sum_congr rfl fun x hx => ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
              by_contra hne
              exact hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr
                ⟨Finset.mem_univ y, Nat.pos_of_ne_zero hne⟩⟩)
          _ = ∑ y ∈ s.biUnion t, ∑ x ∈ s, R x y := Finset.sum_comm
          _ ≤ ∑ y ∈ s.biUnion t, ∑ x, R x y :=
              Finset.sum_le_sum fun y _ => Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = ∑ y ∈ s.biUnion t, (Δ + 1) := Finset.sum_congr rfl fun y _ => hcol y
          _ = (Δ + 1) * (s.biUnion t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos Δ)
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hfpos : ∀ x, 0 < R x (f x) := fun x => (Finset.mem_filter.mp (hfmem x)).2
    -- Show `f` is bijective since `(Δ + 1) * |γ| = ∑ R = (Δ + 1) * |δ|`
    have hcard_eq : Fintype.card γ = Fintype.card δ := by
      have htot : (Δ + 1) * Fintype.card γ = (Δ + 1) * Fintype.card δ := by
        calc (Δ + 1) * Fintype.card γ
            = ∑ x : γ, (Δ + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ = ∑ x : γ, ∑ y : δ, R x y := Finset.sum_congr rfl fun x _ => (hrow x).symm
          _ = ∑ y : δ, ∑ x : γ, R x y := Finset.sum_comm
          _ = ∑ y : δ, (Δ + 1) := Finset.sum_congr rfl fun y _ => hcol y
          _ = (Δ + 1) * Fintype.card δ := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos Δ) htot
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
    let e : γ ≃ δ := Equiv.ofBijective f hfbij
    -- Peel off matching `M₀ x y := if y = f x then 1 else 0`
    let M₀ : γ → δ → ℕ := fun x y => if y = f x then 1 else 0
    let R' : γ → δ → ℕ := fun x y => R x y - M₀ x y
    have hM₀_le : ∀ x y, M₀ x y ≤ R x y := by
      intro x y
      dsimp [M₀]
      split_ifs with h
      · subst h; exact hfpos x
      · exact Nat.zero_le _
    have hM₀_row : ∀ x, ∑ y, M₀ x y = 1 := by
      intro x; simp [M₀]
    have hM₀_col : ∀ y, ∑ x, M₀ x y = 1 := by
      intro y
      have : ∀ x, M₀ x y = if x = e.symm y then 1 else 0 := by
        intro x
        dsimp [M₀]
        have hiff : y = f x ↔ x = e.symm y := by
          constructor
          · intro h; apply e.injective; simpa [e] using h.symm
          · intro h; subst h; symm; exact e.apply_symm_apply y
        simp [hiff]
      simp_rw [this]
      simp
    have hR'_row : ∀ x, ∑ y, R' x y = Δ := by
      intro x
      have hadd : ∑ y, R' x y + ∑ y, M₀ x y = ∑ y, R x y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hM₀_le x y)
      rw [hM₀_row x, hrow x] at hadd
      omega
    have hR'_col : ∀ y, ∑ x, R' x y = Δ := by
      intro y
      have hadd : ∑ x, R' x y + ∑ x, M₀ x y = ∑ x, R x y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hM₀_le x y)
      rw [hM₀_col y, hcol y] at hadd
      omega
    obtain ⟨P', hP'_sum, hP'_row, hP'_col⟩ := ih R' hR'_row hR'_col
    refine ⟨Fin.cons M₀ P', ?_, ?_, ?_⟩
    · intro x y
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hP'_sum x y]
      exact Nat.add_sub_cancel' (hM₀_le x y)
    · intro c x
      refine Fin.cases ?_ ?_ c
      · exact hM₀_row x
      · intro i; exact hP'_row i x
    · intro c y
      refine Fin.cases ?_ ?_ c
      · exact hM₀_col y
      · intro i; exact hP'_col i y

/-- Kőnig's Line-Coloring Theorem for arbitrary bipartite multigraphs of maximum degree `≤ Δ`
(via the Mendelsohn–Dulmage double-copy `Δ`-regularization onto `(α ⊕ β) × (β ⊕ α)`). -/
theorem konig_multigraph {α β : Type*} [Fintype α] [Fintype β]
    (Δ : ℕ) (M : α → β → ℕ)
    (hrow : ∀ u, ∑ v, M u v ≤ Δ)
    (hcol : ∀ v, ∑ u, M u v ≤ Δ) :
    ∃ P : Fin Δ → α → β → ℕ,
      (∀ u v, ∑ c, P c u v = M u v) ∧
      (∀ c u, ∑ v, P c u v ≤ 1) ∧
      (∀ c v, ∑ u, P c u v ≤ 1) := by
  classical
  let R : (α ⊕ β) → (β ⊕ α) → ℕ := fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => M u v
    | Sum.inl u, Sum.inr u' => if u = u' then Δ - ∑ v, M u v else 0
    | Sum.inr v, Sum.inl v' => if v = v' then Δ - ∑ u, M u v else 0
    | Sum.inr v, Sum.inr u => M u v
  have hR_row : ∀ x, ∑ y, R x y = Δ := by
    rintro (u | v)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Nat.add_sub_of_le (hrow u)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Nat.sub_add_cancel (hcol v)
  have hR_col : ∀ y, ∑ x, R x y = Δ := by
    rintro (v | u)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Nat.add_sub_of_le (hcol v)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Nat.sub_add_cancel (hrow u)
  obtain ⟨Q, hQ_sum, hQ_row, hQ_col⟩ := konig_regular Δ R hR_row hR_col
  refine ⟨fun c u v => Q c (Sum.inl u) (Sum.inl v), ?_, ?_, ?_⟩
  · intro u v; exact hQ_sum (Sum.inl u) (Sum.inl v)
  · intro c u
    have h := hQ_row c (Sum.inl u)
    rw [Fintype.sum_sum_type] at h
    exact le_trans (Nat.le_add_right _ _) h.le
  · intro c v
    have h := hQ_col c (Sum.inl v)
    rw [Fintype.sum_sum_type] at h
    exact le_trans (Nat.le_add_right _ _) h.le

/-- Helper: peel off a sub-vector `h ≤ f` with sum `min Δ (∑ i, f i)`. -/
lemma peel_vec {ι : Type*} [Fintype ι] (f : ι → ℕ) (Δ : ℕ) :
    ∃ h : ι → ℕ, (∀ i, h i ≤ f i) ∧ ∑ i, h i = min Δ (∑ i, f i) := by
  classical
  have key : ∀ (s : Finset ι) (d : ℕ),
      ∃ h : ι → ℕ, (∀ i, h i ≤ f i) ∧ (∀ i, i ∉ s → h i = 0) ∧
        ∑ i ∈ s, h i = min d (∑ i ∈ s, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro d
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp⟩
    | @insert a s ha ih =>
      intro d
      let take := min d (f a)
      obtain ⟨h', hh'le, hh'out, hh'sum⟩ := ih (d - take)
      refine ⟨fun i => if i = a then take else h' i, ?_, ?_, ?_⟩
      · intro i
        dsimp
        split_ifs with hi
        · subst hi; exact min_le_right _ _
        · exact hh'le i
      · intro i hi
        dsimp
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simp [hia, hh'out i his]
      · dsimp
        rw [Finset.sum_insert ha, ite_eq_left rfl]
        have hsum_s : ∑ i ∈ s, (if i = a then take else h' i) = ∑ i ∈ s, h' i :=
          Finset.sum_congr rfl fun i hi => ite_eq_right (fun (h : i = a) => ha (h ▸ hi))
        rw [hsum_s, hh'sum, Finset.sum_insert ha]
        dsimp [take]
        omega
  obtain ⟨h, hle, _, hsum⟩ := key Finset.univ Δ
  exact ⟨h, hle, hsum⟩

/-- Vector splitting lemma: if `∑ i, f i ≤ Δ * k`, then `f` splits into `k` vectors
each of total sum `≤ Δ`. -/
theorem split_vec {ι : Type*} [Fintype ι] (f : ι → ℕ) (Δ k : ℕ)
    (hsum : ∑ i, f i ≤ Δ * k) :
    ∃ g : ι → Fin k → ℕ, (∀ i, ∑ j, g i j = f i) ∧ (∀ j, ∑ i, g i j ≤ Δ) := by
  induction k generalizing f with
  | zero =>
    have hf0 : ∀ i, f i = 0 := by
      intro i
      have h0 : ∑ x, f x = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
    exact ⟨fun _ j => Fin.elim0 j, fun i => by simp [hf0 i], fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨h, hle, hpeel⟩ := peel_vec f Δ
    let f' : ι → ℕ := fun i => f i - h i
    have hf'_sum : ∑ i, f' i + ∑ i, h i = ∑ i, f i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
    have hf'_le : ∑ i, f' i ≤ Δ * k := by
      rw [hpeel] at hf'_sum
      have : Δ * (k + 1) = Δ * k + Δ := by ring
      omega
    obtain ⟨g', hg'_sum, hg'_le⟩ := ih f' hf'_le
    refine ⟨fun i => Fin.cons (h i) (g' i), ?_, ?_⟩
    · intro i
      dsimp
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hg'_sum i]
      exact Nat.add_sub_cancel' (hle i)
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero, hpeel]; exact min_le_left _ _
      · intro j'; simp only [Fin.cons_succ]; exact hg'_le j'

/-- Scaled bipartite multigraph decomposition: if `∑_v M u v ≤ Δ * a u` and `∑_u M u v ≤ Δ * b v`,
then `M` decomposes into `Δ` matrices `x c` with row sums `≤ a u` and column sums `≤ b v`
(and exact equality whenever the corresponding total sum attains `Δ * a u` or `Δ * b v`). -/
theorem bipartite_scale_decomp {α β : Type*} [Fintype α] [Fintype β]
    (Δ : ℕ) (a : α → ℕ) (b : β → ℕ) (M : α → β → ℕ)
    (hrow : ∀ u, ∑ v, M u v ≤ Δ * a u)
    (hcol : ∀ v, ∑ u, M u v ≤ Δ * b v) :
    ∃ x : Fin Δ → α → β → ℕ,
      (∀ u v, ∑ c, x c u v = M u v) ∧
      (∀ c u, ∑ v, x c u v ≤ a u) ∧
      (∀ c v, ∑ u, x c u v ≤ b v) := by
  -- Step A: split each row `u` across `Fin (a u)` copies
  have hsplit_u : ∀ u : α, ∃ g : β → Fin (a u) → ℕ,
      (∀ v, ∑ i, g v i = M u v) ∧ (∀ i, ∑ v, g v i ≤ Δ) :=
    fun u => split_vec (M u) Δ (a u) (hrow u)
  choose gu hgu_sum hgu_le using hsplit_u
  let M1 : (Σ u : α, Fin (a u)) → β → ℕ := fun ui v => gu ui.1 v ui.2
  have hM1_row : ∀ ui, ∑ v, M1 ui v ≤ Δ := fun ⟨u, i⟩ => hgu_le u i
  have hM1_col : ∀ v, ∑ ui, M1 ui v ≤ Δ * b v := by
    intro v
    calc ∑ ui : Σ u : α, Fin (a u), M1 ui v
        = ∑ u : α, ∑ i : Fin (a u), gu u v i := Fintype.sum_sigma _
      _ = ∑ u : α, M u v := Finset.sum_congr rfl fun u _ => hgu_sum u v
      _ ≤ Δ * b v := hcol v
  -- Step B: split each column `v` across `Fin (b v)` copies
  have hsplit_v : ∀ v : β, ∃ g : (Σ u : α, Fin (a u)) → Fin (b v) → ℕ,
      (∀ ui, ∑ j, g ui j = M1 ui v) ∧ (∀ j, ∑ ui, g ui j ≤ Δ) :=
    fun v => split_vec (fun ui => M1 ui v) Δ (b v) (hM1_col v)
  choose gv hgv_sum hgv_le using hsplit_v
  let M2 : (Σ u : α, Fin (a u)) → (Σ v : β, Fin (b v)) → ℕ := fun ui vj => gv vj.1 ui vj.2
  have hM2_row : ∀ ui, ∑ vj, M2 ui vj ≤ Δ := by
    intro ui
    calc ∑ vj : Σ v : β, Fin (b v), M2 ui vj
        = ∑ v : β, ∑ j : Fin (b v), gv v ui j := Fintype.sum_sigma _
      _ = ∑ v : β, M1 ui v := Finset.sum_congr rfl fun v _ => hgv_sum v ui
      _ ≤ Δ := hM1_row ui
  have hM2_col : ∀ vj, ∑ ui, M2 ui vj ≤ Δ := fun ⟨v, j⟩ => hgv_le v j
  -- Step C: apply Kőnig's Line-Coloring Theorem to `M2`
  obtain ⟨P, hP_sum, hP_row, hP_col⟩ := konig_multigraph Δ M2 hM2_row hM2_col
  -- Re-aggregate over `Fin (a u)` and `Fin (b v)`
  refine ⟨fun c u v => ∑ i : Fin (a u), ∑ j : Fin (b v), P c ⟨u, i⟩ ⟨v, j⟩, ?_, ?_, ?_⟩
  · intro u v
    calc ∑ c : Fin Δ, ∑ i : Fin (a u), ∑ j : Fin (b v), P c ⟨u, i⟩ ⟨v, j⟩
        = ∑ i : Fin (a u), ∑ c : Fin Δ, ∑ j : Fin (b v), P c ⟨u, i⟩ ⟨v, j⟩ := Finset.sum_comm
      _ = ∑ i : Fin (a u), ∑ j : Fin (b v), ∑ c : Fin Δ, P c ⟨u, i⟩ ⟨v, j⟩ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin (a u), ∑ j : Fin (b v), M2 ⟨u, i⟩ ⟨v, j⟩ :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hP_sum ⟨u, i⟩ ⟨v, j⟩
      _ = ∑ i : Fin (a u), M1 ⟨u, i⟩ v := Finset.sum_congr rfl fun i _ => hgv_sum v ⟨u, i⟩
      _ = M u v := hgu_sum u v
  · intro c u
    calc ∑ v : β, ∑ i : Fin (a u), ∑ j : Fin (b v), P c ⟨u, i⟩ ⟨v, j⟩
        = ∑ i : Fin (a u), ∑ v : β, ∑ j : Fin (b v), P c ⟨u, i⟩ ⟨v, j⟩ := Finset.sum_comm
      _ = ∑ i : Fin (a u), ∑ vj : Σ v : β, Fin (b v), P c ⟨u, i⟩ vj :=
          Finset.sum_congr rfl fun _ _ => (Fintype.sum_sigma _).symm
      _ ≤ ∑ _i : Fin (a u), 1 := Finset.sum_le_sum fun i _ => hP_row c ⟨u, i⟩
      _ = a u := by simp
  · intro c v
    calc ∑ u : α, ∑ i : Fin (a u), ∑ j : Fin (b v), P c ⟨u, i⟩ ⟨v, j⟩
        = ∑ j : Fin (b v), ∑ u : α, ∑ i : Fin (a u), P c ⟨u, i⟩ ⟨v, j⟩ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ j : Fin (b v), ∑ ui : Σ u : α, Fin (a u), P c ui ⟨v, j⟩ :=
          Finset.sum_congr rfl fun j _ =>
            (Fintype.sum_sigma (fun ui : Σ u : α, Fin (a u) => P c ui ⟨v, j⟩)).symm
      _ ≤ ∑ _j : Fin (b v), 1 := Finset.sum_le_sum fun j _ => hP_col c ⟨v, j⟩
      _ = b v := by simp

/-- Helper: if `∀ c : Fin Δ, f c ≤ bound` and `∑ c, f c = Δ * bound`, then `∀ c, f c = bound`. -/
lemma eq_of_sum_eq_mul_of_le {Δ bound : ℕ} {f : Fin Δ → ℕ}
    (hle : ∀ c, f c ≤ bound) (hsum : ∑ c, f c = Δ * bound) :
    ∀ c, f c = bound := by
  intro c
  by_contra hne
  have hlt : f c < bound := lt_of_le_of_ne (hle c) hne
  have hstrict : ∑ i : Fin Δ, f i < ∑ _i : Fin Δ, bound :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨c, Finset.mem_univ c, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
  omega

/-! ### Block Young Diagrams and Theorem 1 (Hilton 3-Step Kőnig Unpacking) -/

/-- Suffix part size `s_t = ∑_{u ≥ t} d_u`. -/
def blockSize {q : ℕ} (d : Fin q → ℕ) (t : Fin q) : ℕ :=
  ∑ u : Fin q, if t ≤ u then d u else 0

lemma blockSize_anti {q : ℕ} (d : Fin q → ℕ) {t₁ t₂ : Fin q} (h : t₁ ≤ t₂) :
    blockSize d t₂ ≤ blockSize d t₁ := by
  unfold blockSize
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (le_trans h h2) h1
  · exact Nat.zero_le _
  · exact le_rfl

lemma blockSize_pos {q : ℕ} (d : Fin q → ℕ) (hd : ∀ u, 0 < d u) (t : Fin q) :
    0 < blockSize d t := by
  unfold blockSize
  calc 0 < d t := hd t
    _ = if t ≤ t then d t else 0 := by simp
    _ ≤ ∑ u : Fin q, if t ≤ u then d u else 0 :=
        Finset.single_le_sum (f := fun u : Fin q => if t ≤ u then d u else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)

/-- Row lengths list corresponding to block widths `d` and multiplicities `m`. -/
def blockRowLens {q : ℕ} (d m : Fin q → ℕ) : List ℕ :=
  (List.ofFn fun t : Fin q => List.replicate (m t) (blockSize d t)).flatten

lemma blockRowLens_sorted {q : ℕ} (d m : Fin q → ℕ) : (blockRowLens d m).SortedGE := by
  unfold blockRowLens
  rw [List.sortedGE_iff_pairwise]
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    rcases List.mem_ofFn.mp hl with ⟨t, rfl⟩
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · rw [List.pairwise_ofFn]
    intro t₁ t₂ ht x hx y hy
    rw [List.mem_replicate] at hx hy
    rw [hx.2, hy.2]
    exact blockSize_anti d ht.le

lemma blockRowLens_pos {q : ℕ} (d m : Fin q → ℕ) (hd : ∀ u, 0 < d u) :
    ∀ x ∈ blockRowLens d m, 0 < x := by
  intro x hx
  unfold blockRowLens at hx
  rw [List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rcases List.mem_ofFn.mp hl with ⟨t, rfl⟩
  rw [List.mem_replicate] at hxl
  rw [hxl.2]
  exact blockSize_pos d hd t

/-- The Young diagram built from block widths `d` and multiplicities `m`. -/
def blockYoungDiagram {q : ℕ} (d m : Fin q → ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (blockRowLens d m) (blockRowLens_sorted d m)

/-- Column offset of block `u` in `{0, ..., s_0 - 1}`: blocks are packed from right to left,
so block `u` occupies `[colOffset d u, colOffset d u + d u)` and `⋃_{u ≥ t} I_u = [0, s_t)`. -/
def colOffset {q : ℕ} (d : Fin q → ℕ) (u : Fin q) : ℕ :=
  ∑ w : Fin q, if u < w then d w else 0

lemma colOffset_add_d_eq {q : ℕ} (d : Fin q → ℕ) (u : Fin q) :
    colOffset d u + d u = blockSize d u := by
  unfold colOffset blockSize
  have : ∀ w : Fin q, (if u ≤ w then d w else 0) =
      (if u < w then d w else 0) + (if w = u then d w else 0) := by
    intro w
    by_cases hlt : u < w
    · have hle : u ≤ w := hlt.le
      have hne : w ≠ u := hlt.ne'
      simp [hlt, hle, hne]
    · by_cases heq : w = u
      · subst heq; simp
      · have hle : ¬ (u ≤ w) := fun h => hlt (lt_of_le_of_ne h (Ne.symm heq))
        simp [hlt, hle, heq]
  simp_rw [this]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Row offset of block `t` in `{0, ..., ∑_s m s - 1}`. -/
def rowOffset {q : ℕ} (m : Fin q → ℕ) (t : Fin q) : ℕ :=
  ∑ s : Fin q, if s < t then m s else 0

/-- Helper: map `(t, r)` to row index `rowOffset m t + r`. -/
def rowIdxOf {q : ℕ} (m : Fin q → ℕ) (p : Σ t : Fin q, Fin (m t)) : ℕ :=
  rowOffset m p.1 + p.2.val

/-- Helper: map `(u, c)` to column / symbol index `colOffset d u + c`. -/
def colIdxOf {q : ℕ} (d : Fin q → ℕ) (p : Σ u : Fin q, Fin (d u)) : ℕ :=
  colOffset d p.1 + p.2.val

lemma rowIdxOf_injective {q : ℕ} (m : Fin q → ℕ) : Function.Injective (rowIdxOf m) := by
  rintro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h
  dsimp [rowIdxOf] at h
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have hbound : rowOffset m t₁ + m t₁ ≤ rowOffset m t₂ := by
      unfold rowOffset
      have hadd : (∑ s : Fin q, if s < t₁ then m s else 0) + m t₁ =
          ∑ s : Fin q, if s ≤ t₁ then m s else 0 := by
        have : ∀ s : Fin q, (if s ≤ t₁ then m s else 0) =
            (if s < t₁ then m s else 0) + (if s = t₁ then m s else 0) := by
          intro s
          by_cases h1 : s < t₁
          · simp [h1, h1.le, h1.ne]
          · by_cases h2 : s = t₁
            · subst h2; simp
            · have h3 : ¬ (s ≤ t₁) := fun hs => h1 (lt_of_le_of_ne hs h2)
              simp [h1, h2, h3]
        simp_rw [this]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hadd]
      refine Finset.sum_le_sum fun s _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt h1 hlt) h2
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  · subst heq
    have : r₁.val = r₂.val := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext this))
  · have hbound : rowOffset m t₂ + m t₂ ≤ rowOffset m t₁ := by
      unfold rowOffset
      have hadd : (∑ s : Fin q, if s < t₂ then m s else 0) + m t₂ =
          ∑ s : Fin q, if s ≤ t₂ then m s else 0 := by
        have : ∀ s : Fin q, (if s ≤ t₂ then m s else 0) =
            (if s < t₂ then m s else 0) + (if s = t₂ then m s else 0) := by
          intro s
          by_cases h1 : s < t₂
          · simp [h1, h1.le, h1.ne]
          · by_cases h2 : s = t₂
            · subst h2; simp
            · have h3 : ¬ (s ≤ t₂) := fun hs => h1 (lt_of_le_of_ne hs h2)
              simp [h1, h2, h3]
        simp_rw [this]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hadd]
      refine Finset.sum_le_sum fun s _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt h1 hgt) h2
      · exact Nat.zero_le _
      · exact le_rfl
    omega

lemma colIdxOf_injective {q : ℕ} (d : Fin q → ℕ) : Function.Injective (colIdxOf d) := by
  rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
  dsimp [colIdxOf] at h
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
  · have hbound : colOffset d u₂ + d u₂ ≤ colOffset d u₁ := by
      rw [colOffset_add_d_eq]
      unfold blockSize colOffset
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le hlt h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  · subst heq
    have : c₁.val = c₂.val := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext this))
  · have hbound : colOffset d u₁ + d u₁ ≤ colOffset d u₂ := by
      rw [colOffset_add_d_eq]
      unfold blockSize colOffset
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le hgt h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    omega

lemma colIdxOf_lt_blockSize {q : ℕ} (d : Fin q → ℕ) {t u : Fin q} (htu : t ≤ u) (c : Fin (d u)) :
    colIdxOf d ⟨u, c⟩ < blockSize d t := by
  dsimp [colIdxOf]
  have h1 : colOffset d u + c.val < colOffset d u + d u := Nat.add_lt_add_left c.isLt _
  rw [colOffset_add_d_eq] at h1
  exact lt_of_lt_of_le h1 (blockSize_anti d htu)

lemma colIdxOf_surj_lt {q : ℕ} (d : Fin q → ℕ) (t : Fin q) (j : ℕ) (hj : j < blockSize d t) :
    ∃ (u : Fin q) (_ : t ≤ u) (c : Fin (d u)), colIdxOf d ⟨u, c⟩ = j := by
  -- Strong induction / find largest `u ≥ t` with `colOffset d u ≤ j`
  let S : Finset (Fin q) := Finset.univ.filter fun u => t ≤ u ∧ colOffset d u ≤ j
  have hne : S.Nonempty := by
    -- Take the largest index `u_max` in `Fin q` (which exists since `t : Fin q`)
    have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 t)
    let umax : Fin q := ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩
    refine ⟨umax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · exact Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt t.isLt)
    · have h0 : colOffset d umax = 0 := by
        unfold colOffset
        refine Finset.sum_eq_zero fun w _ => ite_eq_right ?_
        intro hw
        have : q - 1 < w.val := hw
        omega
      omega
  let u₀ := S.min' hne
  have hu₀_mem : t ≤ u₀ ∧ colOffset d u₀ ≤ j :=
    (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hlt_du : j < colOffset d u₀ + d u₀ := by
    by_contra hge
    push Not at hge
    rw [colOffset_add_d_eq] at hge
    by_cases htu : t = u₀
    · rw [← htu] at hge; omega
    · have htlt : t < u₀ := lt_of_le_of_ne hu₀_mem.1 htu
      have hu₀_pos : 0 < u₀.val := by
        have : t.val < u₀.val := htlt; omega
      let u_prev : Fin q := ⟨u₀.val - 1, Nat.lt_trans (Nat.sub_lt hu₀_pos Nat.one_pos) u₀.isLt⟩
      have hup_lt : u_prev < u₀ := Fin.mk_lt_mk.mpr (Nat.sub_lt hu₀_pos Nat.one_pos)
      have ht_le_up : t ≤ u_prev := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt htlt)
      have hcol_up : colOffset d u_prev = blockSize d u₀ := by
        unfold colOffset blockSize
        refine Finset.sum_congr rfl fun w _ => ?_
        have hiff : u_prev < w ↔ u₀ ≤ w := by
          simp only [Fin.lt_def, Fin.le_def, u_prev]; omega
        simp [hiff]
      have hmem_up : u_prev ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_le_up, hcol_up.symm ▸ hge⟩
      exact not_lt_of_ge (Finset.min'_le S u_prev hmem_up) hup_lt
  have hle_u : colOffset d u₀ ≤ j := hu₀_mem.2
  refine ⟨u₀, hu₀_mem.1, ⟨j - colOffset d u₀, by omega⟩, ?_⟩
  dsimp [colIdxOf]
  omega

lemma blockRowLens_length {q : ℕ} (d m : Fin q → ℕ) :
    (blockRowLens d m).length = ∑ t : Fin q, m t := by
  unfold blockRowLens
  rw [List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.length_replicate, List.sum_ofFn]

lemma blockRowLens_getElem {q : ℕ} (d m : Fin q → ℕ) (t : Fin q) (r : Fin (m t))
    (h : rowIdxOf m ⟨t, r⟩ < (blockRowLens d m).length) :
    (blockRowLens d m)[rowIdxOf m ⟨t, r⟩] = blockSize d t := by
  -- Prove by induction on `q`
  induction q with
  | zero => exact Fin.elim0 t
  | succ q ih =>
    have hbs_all : ∀ i : Fin q, blockSize d i.succ = blockSize (fun j => d j.succ) i := by
      intro i
      unfold blockSize
      rw [Fin.sum_univ_succ, ite_eq_right (not_le.mpr (Fin.succ_pos i)), zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.succ_le_succ_iff]
    have hflat : blockRowLens d m =
        List.replicate (m 0) (blockSize d 0) ++
        blockRowLens (fun j => d j.succ) (fun j => m j.succ) := by
      unfold blockRowLens
      rw [List.ofFn_succ, List.flatten_cons]
      congr 1
      congr 1
      exact congrArg List.ofFn (funext fun i => by rw [hbs_all i])
    refine Fin.cases (motive := fun x => ∀ (rx : Fin (m x))
        (hx : rowIdxOf m ⟨x, rx⟩ < (blockRowLens d m).length),
        (blockRowLens d m)[rowIdxOf m ⟨x, rx⟩]'hx = blockSize d x) ?_ ?_ t r h
    · -- t = 0
      intro r0 h0len
      have h0 : rowOffset m 0 = 0 := by
        unfold rowOffset
        refine Finset.sum_eq_zero fun s _ => ite_eq_right (Fin.not_lt_zero s)
      have hidx : rowIdxOf m ⟨0, r0⟩ = r0.val := by simp [rowIdxOf, h0]
      have hget_eq : (blockRowLens d m)[rowIdxOf m ⟨0, r0⟩]'h0len =
          (List.replicate (m 0) (blockSize d 0) ++
            blockRowLens (fun j => d j.succ) (fun j => m j.succ))[r0.val]'(by
              rw [List.length_append, List.length_replicate]
              exact Nat.lt_add_right _ r0.isLt) := by
        congr 1
      rw [hget_eq, List.getElem_append_left (by simp [r0.isLt])]
      simp
    · -- t = t'.succ
      intro t' r' h'len
      have hshift : rowOffset m t'.succ = m 0 + rowOffset (fun i => m i.succ) t' := by
        unfold rowOffset
        rw [Fin.sum_univ_succ, ite_eq_left (Fin.succ_pos t')]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [Fin.succ_lt_succ_iff]
      have hidx : rowIdxOf m ⟨t'.succ, r'⟩ = m 0 + rowIdxOf (fun i => m i.succ) ⟨t', r'⟩ := by
        dsimp [rowIdxOf]; rw [hshift, add_assoc]
      have hlen0 : (List.replicate (m 0) (blockSize d 0)).length = m 0 := List.length_replicate
      have hlt_sub : rowIdxOf (fun i => m i.succ) ⟨t', r'⟩ <
          (blockRowLens (fun j => d j.succ) (fun j => m j.succ)).length := by
        rw [hflat, List.length_append, hlen0, hidx] at h'len; omega
      have hget_eq : (blockRowLens d m)[rowIdxOf m ⟨t'.succ, r'⟩]'h'len =
          (List.replicate (m 0) (blockSize d 0) ++
            blockRowLens (fun j => d j.succ) (fun j => m j.succ))[rowIdxOf m ⟨t'.succ, r'⟩]'(by
              rwa [← hflat]) := by
        congr 1
      rw [hget_eq, List.getElem_append_right (by rw [hlen0, hidx]; exact Nat.le_add_right _ _)]
      have hsub : rowIdxOf m ⟨t'.succ, r'⟩ - (List.replicate (m 0) (blockSize d 0)).length =
          rowIdxOf (fun i => m i.succ) ⟨t', r'⟩ := by
        rw [hlen0, hidx]; exact Nat.add_sub_cancel_left _ _
      simp_rw [hsub]
      rw [hbs_all t']
      exact ih (fun j => d j.succ) (fun j => m j.succ) t' r' hlt_sub

lemma rowIdxOf_surj {q : ℕ} (m : Fin q → ℕ) (i : ℕ) (hi : i < ∑ t : Fin q, m t) :
    ∃ (t : Fin q) (r : Fin (m t)), rowIdxOf m ⟨t, r⟩ = i := by
  -- Find the unique `t` with `rowOffset m t ≤ i < rowOffset m t + m t`
  let S : Finset (Fin q) := Finset.univ.filter fun t => rowOffset m t ≤ i
  have hne : S.Nonempty := by
    have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    refine ⟨⟨0, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    unfold rowOffset
    have : (∑ s : Fin q, if s < ⟨0, hq⟩ then m s else 0) = 0 :=
      Finset.sum_eq_zero fun s _ => ite_eq_right (by simp [Fin.lt_def])
    omega
  let t₀ := S.max' hne
  have ht₀_mem : rowOffset m t₀ ≤ i := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hlt : i < rowOffset m t₀ + m t₀ := by
    by_contra hge
    push Not at hge
    have hadd : rowOffset m t₀ + m t₀ = ∑ s : Fin q, if s ≤ t₀ then m s else 0 := by
      unfold rowOffset
      have : ∀ s : Fin q, (if s ≤ t₀ then m s else 0) =
          (if s < t₀ then m s else 0) + (if s = t₀ then m s else 0) := by
        intro s
        by_cases h1 : s < t₀
        · simp [h1, h1.le, h1.ne]
        · by_cases h2 : s = t₀
          · subst h2; simp
          · have h3 : ¬ (s ≤ t₀) := fun hs => h1 (lt_of_le_of_ne hs h2)
            simp [h1, h2, h3]
      simp_rw [this]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hlast : t₀.val + 1 < q
    · let t_next : Fin q := ⟨t₀.val + 1, hlast⟩
      have hro_next : rowOffset m t_next = ∑ s : Fin q, if s ≤ t₀ then m s else 0 := by
        unfold rowOffset
        refine Finset.sum_congr rfl fun s _ => ?_
        have hiff : s < t_next ↔ s ≤ t₀ := by simp only [Fin.lt_def, Fin.le_def, t_next]; omega
        simp [hiff]
      have hmem : t_next ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hro_next, ← hadd]; exact hge⟩
      have hle := Finset.le_max' S t_next hmem
      have : t₀.val + 1 ≤ t₀.val := hle
      omega
    · have hall : ∑ s : Fin q, (if s ≤ t₀ then m s else 0) = ∑ s : Fin q, m s :=
        Finset.sum_congr rfl fun s _ => ite_eq_left (by simp only [Fin.le_def]; omega)
      omega
  refine ⟨t₀, ⟨i - rowOffset m t₀, by omega⟩, ?_⟩
  dsimp [rowIdxOf]; omega

private lemma allocation_unpack_step1 {q : ℕ} (d m : Fin q → ℕ)
    (X : Fin q → Fin q → Fin q → ℕ)
    (hzero : ∀ t u v, u < t ∨ v < t → X t u v = 0)
    (hrow : ∀ t u, t ≤ u → ∑ v, X t u v = m t * d u)
    (hcol : ∀ t v, t ≤ v → ∑ u, X t u v = m t * d v) (t : Fin q) :
    ∃ x : Fin (m t) → Fin q → Fin q → ℕ,
      (∀ u v, ∑ r, x r u v = X t u v) ∧
      (∀ r u, t ≤ u → ∑ v, x r u v = d u) ∧
      (∀ r v, t ≤ v → ∑ u, x r u v = d v) ∧
      (∀ r u v, u < t ∨ v < t → x r u v = 0) := by
  have hMrow : ∀ u : Fin q, ∑ v : Fin q, X t u v ≤ m t * (if t ≤ u then d u else 0) := by
    intro u
    split_ifs with htu
    · exact (hrow t u htu).le
    · have : ∀ v, X t u v = 0 := fun v => hzero t u v (Or.inl (lt_of_not_ge htu))
      simp [this]
  have hMcol : ∀ v : Fin q, ∑ u : Fin q, X t u v ≤ m t * (if t ≤ v then d v else 0) := by
    intro v
    split_ifs with htv
    · exact (hcol t v htv).le
    · have : ∀ u, X t u v = 0 := fun u => hzero t u v (Or.inr (lt_of_not_ge htv))
      simp [this]
  obtain ⟨x, hx_sum, hx_row, hx_col⟩ :=
    bipartite_scale_decomp (m t) (fun u => if t ≤ u then d u else 0)
      (fun v => if t ≤ v then d v else 0) (X t) hMrow hMcol
  refine ⟨x, hx_sum, ?_, ?_, ?_⟩
  · intro r u htu
    have hsum_eq : ∑ r' : Fin (m t), ∑ v : Fin q, x r' u v = m t * d u := by
      rw [Finset.sum_comm]
      simp_rw [hx_sum]
      exact hrow t u htu
    have hle_eq : ∀ r', ∑ v, x r' u v ≤ d u := fun r' => by simpa [htu] using hx_row r' u
    exact eq_of_sum_eq_mul_of_le hle_eq hsum_eq r
  · intro r v htv
    have hsum_eq : ∑ r' : Fin (m t), ∑ u : Fin q, x r' u v = m t * d v := by
      rw [Finset.sum_comm]
      simp_rw [hx_sum]
      exact hcol t v htv
    have hle_eq : ∀ r', ∑ u, x r' u v ≤ d v := fun r' => by simpa [htv] using hx_col r' v
    exact eq_of_sum_eq_mul_of_le hle_eq hsum_eq r
  · intro r u v huv
    have h0 : ∑ r' : Fin (m t), x r' u v = 0 := by rw [hx_sum, hzero t u v huv]
    exact Finset.sum_eq_zero_iff.mp h0 r (Finset.mem_univ r)

/-- **Theorem 1 (Hilton 3-Step Kőnig Unpacking, all `q ≥ 1`).**
Any non-negative integer block allocation `X(t, u, v)` satisfying row/column marginal
equations and block-capacity bounds unpacks via three applications of `bipartite_scale_decomp`
into a valid Latin filling of `blockYoungDiagram d m`. -/
theorem allocation_implies_latin {q : ℕ} (d m : Fin q → ℕ) (_hd : ∀ u, 0 < d u)
    (X : Fin q → Fin q → Fin q → ℕ)
    (hzero : ∀ t u v, u < t ∨ v < t → X t u v = 0)
    (hrow : ∀ t u, t ≤ u → ∑ v, X t u v = m t * d u)
    (hcol : ∀ t v, t ≤ v → ∑ u, X t u v = m t * d v)
    (hcap : ∀ u v, ∑ t, X t u v ≤ d u * d v) :
    IsLatin (blockYoungDiagram d m) := by
  -- Step 1: Unpack rows within each block `t : Fin q`
  choose x hx_sum hx_row hx_col hx_zero using allocation_unpack_step1 d m X hzero hrow hcol
  -- Step 2: Unpack columns within each column block `u : Fin q`
  -- Rows type `Row := Σ t : Fin q, Fin (m t)`
  let Row := Σ t : Fin q, Fin (m t)
  have hstep2 : ∀ u : Fin q,
      ∃ y : Fin (d u) → Row → Fin q → ℕ,
        (∀ p v, ∑ c, y c p v = x p.1 p.2 u v) ∧
        (∀ c p, p.1 ≤ u → ∑ v, y c p v = 1) ∧
        (∀ c p v, u < p.1 ∨ v < p.1 → y c p v = 0) ∧
        (∀ c v, ∑ p : Row, y c p v ≤ d v) := by
    intro u
    let M : Row → Fin q → ℕ := fun p v => x p.1 p.2 u v
    have hMrow : ∀ p : Row, ∑ v, M p v ≤ d u * (if p.1 ≤ u then 1 else 0) := by
      intro ⟨t, r⟩
      dsimp [M]
      split_ifs with htu
      · rw [mul_one]; exact (hx_row t r u htu).le
      · rw [mul_zero]
        have : ∀ v, x t r u v = 0 := fun v => hx_zero t r u v (Or.inl (lt_of_not_ge htu))
        simp [this]
    have hMcol : ∀ v : Fin q, ∑ p : Row, M p v ≤ d u * d v := by
      intro v
      dsimp [M]
      calc ∑ p : Row, x p.1 p.2 u v
          = ∑ t : Fin q, ∑ r : Fin (m t), x t r u v := Fintype.sum_sigma _
        _ = ∑ t : Fin q, X t u v := Finset.sum_congr rfl fun t _ => hx_sum t u v
        _ ≤ d u * d v := hcap u v
    obtain ⟨y, hy_sum, hy_row, hy_col⟩ :=
      bipartite_scale_decomp (d u) (fun p : Row => if p.1 ≤ u then 1 else 0) d M hMrow hMcol
    refine ⟨y, hy_sum, ?_, ?_, hy_col⟩
    · intro c p htu
      have hsum_eq : ∑ c' : Fin (d u), ∑ v : Fin q, y c' p v = d u * 1 := by
        rw [Finset.sum_comm, mul_one]
        simp_rw [hy_sum]
        exact hx_row p.1 p.2 u htu
      have hle_eq : ∀ c', ∑ v, y c' p v ≤ 1 := fun c' => by simpa [htu] using hy_row c' p
      exact eq_of_sum_eq_mul_of_le hle_eq hsum_eq c
    · intro c p v hpv
      have h0 : ∑ c' : Fin (d u), y c' p v = 0 := by
        rw [hy_sum]; dsimp [M]; exact hx_zero p.1 p.2 u v hpv
      exact Finset.sum_eq_zero_iff.mp h0 c (Finset.mem_univ c)
  choose y hy_sum hy_row hy_zero hy_col using hstep2
  -- Step 3: Unpack symbols within each symbol block `v : Fin q`
  let Col := Σ u : Fin q, Fin (d u)
  have hstep3 : ∀ v : Fin q,
      ∃ z : Fin (d v) → Row → Col → ℕ,
        (∀ p qcol, ∑ k, z k p qcol = y qcol.1 qcol.2 p v) ∧
        (∀ k p, ∑ qcol : Col, z k p qcol ≤ 1) ∧
        (∀ k qcol, ∑ p : Row, z k p qcol ≤ 1) := by
    intro v
    let M : Row → Col → ℕ := fun p qcol => y qcol.1 qcol.2 p v
    have hMrow : ∀ p : Row, ∑ qcol : Col, M p qcol ≤ d v := by
      intro ⟨t, r⟩
      dsimp [M]
      calc ∑ qcol : Col, y qcol.1 qcol.2 ⟨t, r⟩ v
          = ∑ u : Fin q, ∑ c : Fin (d u), y u c ⟨t, r⟩ v := Fintype.sum_sigma _
        _ = ∑ u : Fin q, x t r u v := Finset.sum_congr rfl fun u _ => hy_sum u ⟨t, r⟩ v
        _ ≤ d v := by
            by_cases htv : t ≤ v
            · exact (hx_col t r v htv).le
            · have : ∀ u, x t r u v = 0 := fun u => hx_zero t r u v (Or.inr (lt_of_not_ge htv))
              simp [this]
    have hMcol : ∀ qcol : Col, ∑ p : Row, M p qcol ≤ d v :=
      fun ⟨u, c⟩ => hy_col u c v
    exact konig_multigraph (d v) M hMrow hMcol
  choose z hz_sum hz_row hz_col using hstep3
  -- Now build the Latin filling on `μ := blockYoungDiagram d m`!
  let μ := blockYoungDiagram d m
  -- For every cell `(i, j) ∈ μ`, find its unique `(t, r)` and `(u, c)` with `t ≤ u`,
  -- then find the unique `(v, k)` with `z v k ⟨t, r⟩ ⟨u, c⟩ = 1` and assign `colIdxOf d ⟨v, k⟩`.
  have hcell_decode : ∀ cell : YoungDiagram.Cell μ,
      ∃ (p : Row) (qcol : Col),
        rowIdxOf m p = cell.val.1 ∧ colIdxOf d qcol = cell.val.2 ∧ p.1 ≤ qcol.1 := by
    intro ⟨⟨i, j⟩, hmem⟩
    simp only [μ, blockYoungDiagram, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens] at hmem
    rcases hmem with ⟨hi_len, hj_lt⟩
    rw [blockRowLens_length] at hi_len
    obtain ⟨t, r, htr⟩ := rowIdxOf_surj m i hi_len
    have hrow_eq :
        (blockRowLens d m)[i]'(by rw [blockRowLens_length]; exact hi_len) = blockSize d t := by
      have hlen' : rowIdxOf m ⟨t, r⟩ < (blockRowLens d m).length := by
        rw [htr, blockRowLens_length]; exact hi_len
      have hget := blockRowLens_getElem d m t r hlen'
      convert hget using 2
      exact htr.symm
    rw [hrow_eq] at hj_lt
    obtain ⟨u, htu, c, huc⟩ := colIdxOf_surj_lt d t j hj_lt
    exact ⟨⟨t, r⟩, ⟨u, c⟩, htr, huc, htu⟩
  -- For every `(p, qcol)` with `p.1 ≤ qcol.1`, `∑_{vk : Col} z vk.1 vk.2 p qcol = 1`,
  -- so there is a unique `vk : Col` with `z vk.1 vk.2 p qcol = 1`, and it satisfies `p.1 ≤ vk.1`.
  have hunique_sym : ∀ (p : Row) (qcol : Col), p.1 ≤ qcol.1 →
      ∃ vk : Col, z vk.1 vk.2 p qcol = 1 ∧ p.1 ≤ vk.1 := by
    intro p qcol hpu
    have hsum1 : ∑ vk : Col, z vk.1 vk.2 p qcol = 1 := by
      calc ∑ vk : Col, z vk.1 vk.2 p qcol
          = ∑ v : Fin q, ∑ k : Fin (d v), z v k p qcol := Fintype.sum_sigma _
        _ = ∑ v : Fin q, y qcol.1 qcol.2 p v := Finset.sum_congr rfl fun v _ => hz_sum v p qcol
        _ = 1 := hy_row qcol.1 qcol.2 p hpu
    have hex : ∃ vk : Col, z vk.1 vk.2 p qcol ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ vk : Col, z vk.1 vk.2 p qcol = 0 := Finset.sum_eq_zero fun vk _ => hall vk
      omega
    obtain ⟨vk, hvk_ne⟩ := hex
    have hvk_le : z vk.1 vk.2 p qcol ≤ 1 := by
      calc z vk.1 vk.2 p qcol
          ≤ ∑ vk' : Col, z vk'.1 vk'.2 p qcol :=
            Finset.single_le_sum (f := fun vk' : Col => z vk'.1 vk'.2 p qcol)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ vk)
        _ = 1 := hsum1
    have hvk_eq1 : z vk.1 vk.2 p qcol = 1 := by omega
    have hle_pv : p.1 ≤ vk.1 := by
      by_contra hlt
      have h0 : ∑ k : Fin (d vk.1), z vk.1 k p qcol = 0 := by
        rw [hz_sum, hy_zero qcol.1 qcol.2 p vk.1 (Or.inr (lt_of_not_ge hlt))]
      have := Finset.sum_eq_zero_iff.mp h0 vk.2 (Finset.mem_univ vk.2)
      omega
    exact ⟨vk, hvk_eq1, hle_pv⟩
  choose pOf qOf hpOf hqOf hpq_le using hcell_decode
  choose vkOf hvk_one hvk_le using fun cell : YoungDiagram.Cell μ =>
    hunique_sym (pOf cell) (qOf cell) (hpq_le cell)
  refine ⟨fun cell => colIdxOf d (vkOf cell), ?_, ?_, ?_⟩
  · -- Range bound: `colIdxOf d (vkOf cell) < μ.rowLen cell.val.1`
    intro cell
    have hlen : cell.val.1 < (blockRowLens d m).length := by
      have hmem := cell.property
      simp only [blockYoungDiagram, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens] at hmem
      exact hmem.1
    have hrowlen : μ.rowLen cell.val.1 = blockSize d (pOf cell).1 := by
      dsimp [μ, blockYoungDiagram]
      rw [YoungDiagram.rowLen_ofRowLens ⟨cell.val.1, hlen⟩]
      have hlen' : rowIdxOf m (pOf cell) < (blockRowLens d m).length := by rwa [hpOf cell]
      have hget := blockRowLens_getElem d m (pOf cell).1 (pOf cell).2 hlen'
      have hidx : cell.val.1 = rowIdxOf m (pOf cell) := (hpOf cell).symm
      simpa [hidx] using hget
    rw [hrowlen]
    exact colIdxOf_lt_blockSize d (hvk_le cell) (vkOf cell).2
  · -- Row injectivity
    intro c₁ c₂ hrow_eq hval_eq
    have hp_eq : pOf c₁ = pOf c₂ :=
      rowIdxOf_injective m ((hpOf c₁).trans (hrow_eq.trans (hpOf c₂).symm))
    have hvk_eq : vkOf c₁ = vkOf c₂ := colIdxOf_injective d hval_eq
    have hq_eq : qOf c₁ = qOf c₂ := by
      by_contra hne
      have hsum := hz_row (vkOf c₁).1 (vkOf c₁).2 (pOf c₁)
      have htwo : z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) (qOf c₁) +
          z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) (qOf c₂) ≤
          ∑ qcol : Col, z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) qcol := by
        calc z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) (qOf c₁) +
              z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) (qOf c₂)
            = ∑ qcol ∈ ({qOf c₁, qOf c₂} : Finset Col),
                z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) qcol :=
              (Finset.sum_pair (f := fun qcol => z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) qcol) hne).symm
          _ ≤ ∑ qcol : Col, z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) qcol :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have h1 := hvk_one c₁
      have h2 := hvk_one c₂
      rw [← hvk_eq, ← hp_eq] at h2
      omega
    apply Subtype.ext
    apply Prod.ext
    · exact hrow_eq
    · exact (hqOf c₁).symm.trans (congrArg (colIdxOf d) hq_eq |>.trans (hqOf c₂))
  · -- Column injectivity
    intro c₁ c₂ hcol_eq hval_eq
    have hq_eq : qOf c₁ = qOf c₂ :=
      colIdxOf_injective d ((hqOf c₁).trans (hcol_eq.trans (hqOf c₂).symm))
    have hvk_eq : vkOf c₁ = vkOf c₂ := colIdxOf_injective d hval_eq
    have hp_eq : pOf c₁ = pOf c₂ := by
      by_contra hne
      have hsum := hz_col (vkOf c₁).1 (vkOf c₁).2 (qOf c₁)
      have htwo : z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) (qOf c₁) +
          z (vkOf c₁).1 (vkOf c₁).2 (pOf c₂) (qOf c₁) ≤
          ∑ p : Row, z (vkOf c₁).1 (vkOf c₁).2 p (qOf c₁) := by
        calc z (vkOf c₁).1 (vkOf c₁).2 (pOf c₁) (qOf c₁) +
              z (vkOf c₁).1 (vkOf c₁).2 (pOf c₂) (qOf c₁)
            = ∑ p ∈ ({pOf c₁, pOf c₂} : Finset Row),
                z (vkOf c₁).1 (vkOf c₁).2 p (qOf c₁) :=
              (Finset.sum_pair (f := fun p => z (vkOf c₁).1 (vkOf c₁).2 p (qOf c₁)) hne).symm
          _ ≤ ∑ p : Row, z (vkOf c₁).1 (vkOf c₁).2 p (qOf c₁) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have h1 := hvk_one c₁
      have h2 := hvk_one c₂
      rw [← hvk_eq, ← hq_eq] at h2
      omega
    apply Subtype.ext
    apply Prod.ext
    · exact (hpOf c₁).symm.trans (congrArg (rowIdxOf m) hp_eq |>.trans (hpOf c₂))
    · exact hcol_eq

end WidePartitionQ4

end

end Papers.wide_partition_q4
