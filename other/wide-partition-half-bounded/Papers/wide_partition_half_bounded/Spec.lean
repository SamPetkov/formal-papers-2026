module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Purely Analytic All-q Resolution of the Wide Partition and Latin Tableau Conjectures Under the Half-Bounded Aspect Condition lambda_1 <= 2 lambda_ell",
Hexagon 2612.01620v1 (2026), https://hexagonmath.org/2612.01620v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-all-q-half-bounded-lean/tree/c14a02711b030abaffffe286fa503c0ce4554f2d
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic

/-!
# Canonical Statement Definitions (`WidePartitionHalfBounded.Spec`)

Exact canonical mathematical definitions shared between the public theorem and the proof library
`WidePartitionHalfBounded`, importing **only Mathlib**:

- Young diagram rook graph (`YoungDiagram.Cell`, `YoungDiagram.toSimpleGraph`), `k`-independence
  number (`SimpleGraph.indepNumK`), and CDS-colorability (`SimpleGraph.CDSColorable`), matching
  `FormalConjectures/Paper/LatinTableau.lean` (`google-deepmind/formal-conjectures`).
- Partition dominance (`Dominates`), Chow–Fan–Goemans–Vondrák wideness (`IsWide`), suffix-wideness
  (`IsSuffixWide`), the half-bounded aspect condition `λ₁ ≤ 2 λ_ℓ` (`IsHalfBounded`), distinct
  part counts (`distinctRowLengths`, `distinctColLengths`), and Latin tableaux (`IsLatin`).
- The exact factor-of-2 sharpness family `sharpnessDiagram k = ((2k+1)^k, k^{k+1})`.
- Continuous rectangle-wideness (`gPlus`, `rectWidePhi`, `IsContinuousRectWide`) and the
  case-split-free closed-form `C(q+1, 2)` characterization (`IsQuadraticClosedFormWide`).
- Concrete beyond-Vlach (`q ≥ 6`) shapes `shape_q6_beyond_vlach` and `shape_q7_beyond_vlach`.
-/

namespace Papers.wide_partition_half_bounded

@[expose] public section

open Finset BigOperators

namespace HalfBoundedWPC

section VerbatimDefinitions

/-- The type of cells of a Young diagram `μ`. -/
abbrev YoungDiagram.Cell (μ : YoungDiagram) : Type := μ.cells

instance (μ : YoungDiagram) : Fintype (YoungDiagram.Cell μ) :=
  inferInstanceAs (Fintype μ.cells)

instance (μ : YoungDiagram) : DecidableEq (YoungDiagram.Cell μ) :=
  inferInstanceAs (DecidableEq μ.cells)

/-- The rook graph of a Young diagram: two distinct cells are adjacent iff they
lie in the same row or in the same column. -/
def YoungDiagram.toSimpleGraph (μ : YoungDiagram) : SimpleGraph (YoungDiagram.Cell μ) :=
  .fromRel fun a b => a.val.fst = b.val.fst ∨ a.val.snd = b.val.snd

/-- The maximum cardinality of the union of `k` independent sets in a simple graph `G`. -/
noncomputable def SimpleGraph.indepNumK {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}

/-- A finite graph is CDS-colorable if it admits a proper `ℕ`-coloring whose first `k`
color classes achieve `indepNumK G k` for every `k : ℕ`. -/
def SimpleGraph.CDSColorable {α : Type*} [Fintype α] (G : SimpleGraph α) : Prop :=
  ∃ (C : G.Coloring Nat), ∀ k : Nat,
    ∑ i ∈ Finset.range k, (C.colorClass i).ncard = SimpleGraph.indepNumK G k

end VerbatimDefinitions

/-- Partition dominance `μ ▷eq ν`: prefix sums of row lengths of `μ` dominate those of `ν`. -/
def Dominates (μ ν : YoungDiagram) : Prop :=
  ∀ a : ℕ, ∑ i ∈ Finset.range a, ν.rowLen i ≤ ∑ i ∈ Finset.range a, μ.rowLen i

/-- Canonical Chow–Fan–Goemans–Vondrák definition: `μ` is **wide** if every row-subpartition
(sublist of `μ.rowLens`) dominates its conjugate. -/
def IsWide (μ : YoungDiagram) : Prop :=
  ∀ (w : List ℕ) (hw : w.Sublist μ.rowLens),
    have hsort : w.SortedGE :=
      List.sortedGE_iff_pairwise.mpr ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist hw)
    Dominates (YoungDiagram.ofRowLens w hsort) (YoungDiagram.ofRowLens w hsort).transpose

/-- `μ` is **suffix-wide** if for every threshold `M : ℕ`, the suffix of rows of length `≤ M`
dominates its conjugate. -/
def IsSuffixWide (μ : YoungDiagram) : Prop :=
  ∀ M : ℕ,
    have hsort : (μ.rowLens.filter (· ≤ M)).SortedGE :=
      List.sortedGE_iff_pairwise.mpr
        ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist List.filter_sublist)
    Dominates (YoungDiagram.ofRowLens _ hsort) (YoungDiagram.ofRowLens _ hsort).transpose

/-- A Young diagram `μ` is **half-bounded** (`λ₁ ≤ 2 λ_ℓ`) if every nonempty row `i < μ.colLen 0`
satisfies `μ.rowLen 0 ≤ 2 * μ.rowLen i`. -/
def IsHalfBounded (μ : YoungDiagram) : Prop :=
  ∀ i < μ.colLen 0, μ.rowLen 0 ≤ 2 * μ.rowLen i

/-- Number of distinct positive row lengths of `μ`. -/
def distinctRowLengths (μ : YoungDiagram) : ℕ :=
  μ.rowLens.toFinset.card

/-- Number of distinct positive column lengths of `μ`. -/
def distinctColLengths (μ : YoungDiagram) : ℕ :=
  distinctRowLengths μ.transpose

/-- A Young diagram `μ` is **Latin** if its cells can be filled with `0`-indexed colors so that
each row `i` uses distinct values in `{0, ..., rowLen i - 1}` and columns have distinct entries. -/
def IsLatin (μ : YoungDiagram) : Prop :=
  ∃ f : YoungDiagram.Cell μ → ℕ,
    (∀ c : YoungDiagram.Cell μ, f c < μ.rowLen c.val.1) ∧
    (∀ c₁ c₂ : YoungDiagram.Cell μ, c₁.val.1 = c₂.val.1 → f c₁ = f c₂ → c₁ = c₂) ∧
    (∀ c₁ c₂ : YoungDiagram.Cell μ, c₁.val.2 = c₂.val.2 → f c₁ = f c₂ → c₁ = c₂)

/-- The explicit self-conjugate sharpness row-length list `((2k+1)^k, k^{k+1})`. -/
def sharpnessRowLens (k : ℕ) : List ℕ :=
  List.replicate k (2 * k + 1) ++ List.replicate (k + 1) k

lemma sharpnessRowLens_sorted (k : ℕ) : (sharpnessRowLens k).SortedGE := by
  rw [List.sortedGE_iff_pairwise, sharpnessRowLens, List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  intro a ha b hb
  rw [List.mem_replicate] at ha hb
  omega

/-- Concrete `YoungDiagram` for `((2k+1)^k, k^{k+1})`. -/
def sharpnessDiagram (k : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (sharpnessRowLens k) (sharpnessRowLens_sorted k)

/-- Nonnegative layer-cake kernel `g^+_s(a, b) = max(0, min(s, a) + min(s, b) - s)`. -/
def gPlus (s a b : ℝ) : ℝ :=
  max 0 (min s a + min s b - s)

/-- Continuous rectangle-wide excess functional `Φ_μ(a, b) = ∑_i g^+_{μ_i}(a, b) - a b`. -/
def rectWidePhi (μ : YoungDiagram) (a b : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) a b) - a * b

/-- Continuous rectangle-wideness over all real `a, b ≥ 0`. -/
def IsContinuousRectWide (μ : YoungDiagram) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → rectWidePhi μ a b ≤ 0

/-- Case-split-free closed-form `C(q+1, 2)` inequality check over distinct row lengths. -/
def IsQuadraticClosedFormWide (μ : YoungDiagram) : Prop :=
  ∀ s₁ ∈ μ.rowLens, ∀ s₂ ∈ μ.rowLens, s₂ ≤ s₁ → rectWidePhi μ (s₁ : ℝ) (s₂ : ℝ) ≤ 0

/-- Concrete `q = 6` half-bounded partition `(10, 9, 8, 7, 6, 5, 5)` (`|λ| = 50`, `λ₁ = 10 = 2 λ₇`),
strictly beyond Wu–Peng's December 2026 `q ≤ 5` / Vlach lifting barrier (`10.5281/zenodo.24833809`). -/
def shape_q6_beyond_vlach : YoungDiagram :=
  YoungDiagram.ofRowLens [10, 9, 8, 7, 6, 5, 5] (by decide)

/-- Concrete `q = 7` half-bounded partition `(12, 11, 10, 9, 8, 7, 6, 6, 6)` (`|λ| = 75`,
`λ₁ = 12 = 2 λ₉`), strictly beyond Wu–Peng's `q ≤ 5` / Vlach barrier. -/
def shape_q7_beyond_vlach : YoungDiagram :=
  YoungDiagram.ofRowLens [12, 11, 10, 9, 8, 7, 6, 6, 6] (by decide)

end HalfBoundedWPC

end Papers.wide_partition_half_bounded
