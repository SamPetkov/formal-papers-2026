module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Full-Sequence Quantitative Gap Between the Chromatic and
Cochromatic Numbers of a Random Graph", Hexagon 2611.00562v1 (2026),
https://hexagonmath.org/2611.00562v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos625-formalization
(commit e9035271c5ccffa3ee351412b0864ed7017e1904).
-/

public import Papers.erdos_625.Section9ActualResidualFamily
public import Papers.erdos_625.Section9CycleRankResidual
public import Papers.erdos_625.Section9CycleSpaceCardinality
public import Mathlib.Tactic

/-!
# Section IX: exact actual-residual cell/edge and cycle-space equivalence

This finite module identifies supported row--column cell sets with graph edges
of the corresponding bipartite support graph.  It then identifies the literal
`ActualResidualEvenEdgeFamily` with its binary even-edge cycle space.

It contains no probability, cap/no-return, reward, or asymptotic assertion.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section

/-- Supported row--column cells are exactly the edges of their bipartite
support graph.  The inverse identifies the two cross-edge orientations and
rejects same-side edges using the edge proof. -/
@[nolint unusedArguments]
noncomputable def supportedCellEquivBipartiteGraphEdge
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : A -> B -> Prop) :
    {e : A × B // P e.1 e.2} ≃ (bipartiteGraph P).edgeSet := by
  classical
  let encode : {e : A × B // P e.1 e.2} →
      (bipartiteGraph P).edgeSet := fun e =>
    ⟨s(Sum.inl e.val.1, Sum.inr e.val.2), by
      simpa [bipartiteGraph, SimpleGraph.fromRel_adj] using e.property⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro e f hef
    apply Subtype.ext
    have hsym :
        s(Sum.inl e.val.1, Sum.inr e.val.2) =
          s(Sum.inl f.val.1, Sum.inr f.val.2) := congrArg Subtype.val hef
    have hp : e.val.1 = f.val.1 ∧ e.val.2 = f.val.2 := by
      simpa [Sym2.eq_iff] using hsym
    exact Prod.ext hp.1 hp.2
  · intro edge
    rcases edge with ⟨edge, hedge⟩
    induction edge using Sym2.inductionOn with
    | _ u v =>
      rcases u with (a | b) <;> rcases v with (a' | b')
      · simp [bipartiteGraph, SimpleGraph.fromRel_adj] at hedge
      · refine ⟨⟨(a, b'), ?_⟩, ?_⟩
        · simpa [bipartiteGraph, SimpleGraph.fromRel_adj] using hedge
        · rfl
      · refine ⟨⟨(a', b), ?_⟩, ?_⟩
        · simpa [bipartiteGraph, SimpleGraph.fromRel_adj] using hedge
        · apply Subtype.ext
          exact Sym2.eq_swap
      · simp [bipartiteGraph, SimpleGraph.fromRel_adj] at hedge

/-- Map a supported finite cell set to the corresponding graph-edge set. -/
noncomputable def supportedCellFinsetToEdges
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : A → B → Prop) (F : Finset (A × B)) :
    Finset (bipartiteGraph P).edgeSet := by
  classical
  exact (Finset.subtype (fun e => P e.1 e.2) F).map
    (supportedCellEquivBipartiteGraphEdge P).toEmbedding

/-- Decode a finite set of graph edges back to its row--column cells. -/
noncomputable def supportedEdgesToCellFinset
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : A → B → Prop) (E : Finset (bipartiteGraph P).edgeSet) :
    Finset (A × B) := by
  classical
  exact (E.map (supportedCellEquivBipartiteGraphEdge P).symm.toEmbedding).map
    (Function.Embedding.subtype _)

@[simp] lemma supportedEdgesToCellFinset_supportedCellFinsetToEdges
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : A → B → Prop) (F : Finset (A × B))
    (hF : ∀ e ∈ F, P e.1 e.2) :
    supportedEdgesToCellFinset P (supportedCellFinsetToEdges P F) = F := by
  classical
  ext e
  simpa [supportedEdgesToCellFinset, supportedCellFinsetToEdges] using
    fun h => hF e h

@[simp] lemma supportedCellFinsetToEdges_supportedEdgesToCellFinset
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : A → B → Prop) (E : Finset (bipartiteGraph P).edgeSet) :
    supportedCellFinsetToEdges P (supportedEdgesToCellFinset P E) = E := by
  classical
  ext edge
  simpa [supportedEdgesToCellFinset, supportedCellFinsetToEdges] using
    fun _ => ((supportedCellEquivBipartiteGraphEdge P).symm edge).property

/-- Under the cell/edge equivalence, row and column parity is precisely
parity at every vertex of the bipartite graph. -/
lemma supportedCellFinsetToEdges_even_iff
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (P : A → B → Prop) [DecidableRel (bipartiteGraph P).Adj]
    (F : Finset (A × B)) (hF : ∀ e ∈ F, P e.1 e.2) :
    BipartiteEvenEdgeSet F ↔
      ∀ v, Even (graphEdgeSubsetAtVertex
        (supportedCellFinsetToEdges P F) v).card := by
  classical
  have hrow (a : A) :
      (graphEdgeSubsetAtVertex (supportedCellFinsetToEdges P F)
        (Sum.inl a)).card = (bipartiteEdgeRow F a).card := by
    symm
    apply Finset.card_bij
      (fun b _ => (supportedCellEquivBipartiteGraphEdge P)
        ⟨(a, b), hF (a, b) (by simpa [bipartiteEdgeRow] using ‹b ∈ bipartiteEdgeRow F a›)⟩)
    · intro b hb
      simp only [graphEdgeSubsetAtVertex, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · simpa [supportedCellFinsetToEdges, Finset.mem_subtype,
          bipartiteEdgeRow] using hb
      · change Sum.inl a ∈ s(Sum.inl a, Sum.inr b)
        simp
    · intro b₁ hb₁ b₂ hb₂ heq
      have := (supportedCellEquivBipartiteGraphEdge P).injective heq
      simpa using congrArg (fun e => e.val.2) this
    · intro e he
      simp only [graphEdgeSubsetAtVertex, Finset.mem_filter,
        Finset.mem_univ, true_and] at he
      obtain ⟨heF, heVertex⟩ := he
      change e ∈ (Finset.subtype (fun e => P e.1 e.2) F).map
        (supportedCellEquivBipartiteGraphEdge P).toEmbedding at heF
      rw [Finset.mem_map] at heF
      obtain ⟨cell, hcell, rfl⟩ := heF
      have ha : cell.val.1 = a := by
        symm
        change Sum.inl a ∈ s(Sum.inl cell.val.1, Sum.inr cell.val.2) at heVertex
        simpa using heVertex
      subst a
      refine ⟨cell.val.2, ?_, rfl⟩
      simpa [bipartiteEdgeRow, Finset.mem_subtype] using hcell
  have hcolumn (b : B) :
      (graphEdgeSubsetAtVertex (supportedCellFinsetToEdges P F)
        (Sum.inr b)).card = (bipartiteEdgeColumn F b).card := by
    symm
    apply Finset.card_bij
      (fun a _ => (supportedCellEquivBipartiteGraphEdge P)
        ⟨(a, b), hF (a, b) (by simpa [bipartiteEdgeColumn] using ‹a ∈ bipartiteEdgeColumn F b›)⟩)
    · intro a ha
      simp only [graphEdgeSubsetAtVertex, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · simpa [supportedCellFinsetToEdges, Finset.mem_subtype,
          bipartiteEdgeColumn] using ha
      · change Sum.inr b ∈ s(Sum.inl a, Sum.inr b)
        simp
    · intro a₁ ha₁ a₂ ha₂ heq
      have := (supportedCellEquivBipartiteGraphEdge P).injective heq
      simpa using congrArg (fun e => e.val.1) this
    · intro e he
      simp only [graphEdgeSubsetAtVertex, Finset.mem_filter,
        Finset.mem_univ, true_and] at he
      obtain ⟨heF, heVertex⟩ := he
      change e ∈ (Finset.subtype (fun e => P e.1 e.2) F).map
        (supportedCellEquivBipartiteGraphEdge P).toEmbedding at heF
      rw [Finset.mem_map] at heF
      obtain ⟨cell, hcell, rfl⟩ := heF
      have hb : cell.val.2 = b := by
        symm
        change Sum.inr b ∈ s(Sum.inl cell.val.1, Sum.inr cell.val.2) at heVertex
        simpa using heVertex
      subst b
      refine ⟨cell.val.1, ?_, rfl⟩
      simpa [bipartiteEdgeColumn, Finset.mem_subtype] using hcell
  constructor
  · rintro ⟨hrows, hcolumns⟩ (a | b)
    · rw [hrow]
      exact hrows a
    · rw [hcolumn]
      exact hcolumns b
  · intro h
    constructor
    · intro a
      rw [← hrow]
      exact h (Sum.inl a)
    · intro b
      rw [← hcolumn]
      exact h (Sum.inr b)

/-- The literal actual residual even-edge family is exactly the even-edge
subtype of the graph supported on exposed cells or residual multiplicity at
least two. -/
noncomputable def actualResidualEvenEdgeFamilyEquivEvenEdgeSubset
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (cellCount : A -> B -> Nat) (M : A -> B -> Prop)
    [DecidableRel
      (bipartiteGraph
        (fun a b => M a b ∨ 2 ≤ cellCount a b)).Adj] :
    ActualResidualEvenEdgeFamily cellCount M ≃
      EvenEdgeSubset
        (bipartiteGraph
          (fun a b => M a b ∨ 2 ≤ cellCount a b)) := by
  classical
  let P : A → B → Prop := fun a b => M a b ∨ 2 ≤ cellCount a b
  refine
    { toFun := fun F => ⟨supportedCellFinsetToEdges P F.val,
        (supportedCellFinsetToEdges_even_iff P F.val F.property.2).mp F.property.1⟩
      invFun := fun E => ⟨supportedEdgesToCellFinset P E.val, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · refine (supportedCellFinsetToEdges_even_iff P _ ?_).mpr ?_
    · intro e he
      change e ∈ ((E.val.map
        (supportedCellEquivBipartiteGraphEdge P).symm.toEmbedding).map
          (Function.Embedding.subtype _)) at he
      rw [Finset.mem_map] at he
      obtain ⟨cell, _, rfl⟩ := he
      exact cell.property
    · simpa using E.property
  · intro e he
    change e ∈ ((E.val.map
      (supportedCellEquivBipartiteGraphEdge P).symm.toEmbedding).map
        (Function.Embedding.subtype _)) at he
    rw [Finset.mem_map] at he
    obtain ⟨cell, _, rfl⟩ := he
    exact cell.property
  · intro F
    apply Subtype.ext
    exact supportedEdgesToCellFinset_supportedCellFinsetToEdges P F.val F.property.2
  · intro E
    apply Subtype.ext
    exact supportedCellFinsetToEdges_supportedEdgesToCellFinset P E.val

/-- Exact binary cycle-space cardinality for the actual residual family. -/
theorem natCard_actualResidualEvenEdgeFamily_eq_two_pow_cycleRank
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (cellCount : A -> B -> Nat) (M : A -> B -> Prop) :
    Nat.card (ActualResidualEvenEdgeFamily cellCount M) =
      2 ^ cycleRank
        (bipartiteGraph
          (fun a b => M a b ∨ 2 ≤ cellCount a b)) := by
  classical
  rw [Nat.card_congr
    (actualResidualEvenEdgeFamilyEquivEvenEdgeSubset cellCount M)]
  exact natCard_evenEdgeSubset_eq_two_pow_cycleRank _


end

end Erdos625

end

end Papers.erdos_625
