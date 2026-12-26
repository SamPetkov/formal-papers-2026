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

public import Papers.erdos_625.Section9CyclePolymerBound
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic

/-!
# A minimal nonempty even bipartite edge set is one simple cycle

This is the traversal leaf that the mixed-cycle code requires.  The conclusion
produces an actual `SimpleGraph.Walk.IsCycle`, covers every edge of `C` exactly
once, and records the finite length bound.  No cyclic ordering is assumed.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators


noncomputable section

/-- The simple graph represented by a bipartite cell set. -/
def cellGraph {A B : Type*} (C : Finset (A × B)) :
    SimpleGraph (A ⊕ B) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | Sum.inl a, Sum.inr b => (a, b) ∈ C
    | _, _ => False

/-- Auxiliary definition `cellSym2` (cell sym2). -/
def cellSym2 {A B : Type*} (e : A × B) : Sym2 (A ⊕ B) :=
  s(Sum.inl e.1, Sum.inr e.2)

open Classical in
lemma degree_toSimpleGraph_connectedComponent
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) (x : c) :
    c.toSimpleGraph.degree x = G.degree x.val := by
  classical
  refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    exact ⟨⟨v, c.mem_supp_of_adj_mem_supp x.property hv⟩,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hv, rfl⟩

lemma finite_nonempty_acyclic_graph_has_degree_one
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ v, G.degree v = 1 := by
  classical
  obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
    by_contra hall
    push Not at hall
    apply hne
    ext a b
    simpa using hall a b
  let c : G.ConnectedComponent := G.connectedComponentMk u
  have hc : Nontrivial c := by
    refine ⟨⟨u, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,
      ⟨v, Quot.sound huv.reachable.symm⟩, ?_⟩
    intro h
    exact huv.ne (congrArg Subtype.val h)
  have htree : c.toSimpleGraph.IsTree :=
    SimpleGraph.IsAcyclic.isTree_connectedComponent hacyc c
  obtain ⟨w, hw⟩ := htree.exists_vert_degree_one_of_nontrivial
  refine ⟨w.val, ?_⟩
  rw [← degree_toSimpleGraph_connectedComponent G c w]
  convert hw

lemma finite_even_degree_graph_has_cycle
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v, Even (G.degree v))
    (hne : G ≠ ⊥) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := finite_nonempty_acyclic_graph_has_degree_one G h hne
  have hodd : ¬ Even (1 : ℕ) := by decide
  exact hodd (hv ▸ heven v)

private lemma cellGraph_adj_inl_inr {A B : Type*} (C : Finset (A × B))
    (a : A) (b : B) :
    (cellGraph C).Adj (Sum.inl a) (Sum.inr b) ↔ (a, b) ∈ C := by
  simp [cellGraph]

private lemma cellGraph_adj_inr_inl {A B : Type*} (C : Finset (A × B))
    (b : B) (a : A) :
    (cellGraph C).Adj (Sum.inr b) (Sum.inl a) ↔ (a, b) ∈ C := by
  simp [cellGraph]

lemma exists_cycleWalk_of_nonempty_even
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (C : Finset (A × B)) (heven : IsBipartiteEven C) (hne : C.Nonempty) :
    ∃ (v : A ⊕ B) (p : (cellGraph C).Walk v v), p.IsCycle := by
  classical
  obtain ⟨⟨a0, b0⟩, hab0⟩ := hne
  have h_nonbottom : cellGraph C ≠ ⊥ := by
    intro h
    have hadj : (cellGraph C).Adj (Sum.inl a0) (Sum.inr b0) :=
      (cellGraph_adj_inl_inr C a0 b0).mpr hab0
    rw [h] at hadj
    exact hadj
  refine finite_even_degree_graph_has_cycle (cellGraph C) ?_ h_nonbottom
  intro x
  cases x with
  | inl a =>
    have hcard : (cellGraph C).degree (Sum.inl a) =
        (C.filter (fun e => e.1 = a)).card := by
      rw [SimpleGraph.degree]
      refine Finset.card_bij
        (fun y _ => (a, y.elim (fun _ => b0) id)) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases y with a' | b
        · simp [cellGraph] at hy
        · simp only [Finset.mem_filter, Sum.elim_inr, id_eq]
          exact ⟨(cellGraph_adj_inl_inr C a b).mp hy, trivial⟩
      · intro y₁ hy₁ y₂ hy₂ h
        rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        rcases y₁ with a₁ | b₁
        · simp [cellGraph] at hy₁
        · rcases y₂ with a₂ | b₂
          · simp [cellGraph] at hy₂
          · exact congrArg Sum.inr (congrArg Prod.snd h)
      · intro ⟨a', b'⟩ he
        rw [Finset.mem_filter] at he
        rcases he with ⟨heC, rfl⟩
        refine ⟨Sum.inr b', ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact (cellGraph_adj_inl_inr C a' b').mpr heC
    rw [hcard]
    exact heven.1 a
  | inr b =>
    have hcard : (cellGraph C).degree (Sum.inr b) =
        (C.filter (fun e => e.2 = b)).card := by
      rw [SimpleGraph.degree]
      refine Finset.card_bij
        (fun y _ => (y.elim id (fun _ => a0), b)) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases y with a | b'
        · simp only [Finset.mem_filter, Sum.elim_inl, id_eq]
          exact ⟨(cellGraph_adj_inr_inl C b a).mp hy, trivial⟩
        · simp [cellGraph] at hy
      · intro y₁ hy₁ y₂ hy₂ h
        rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        rcases y₁ with a₁ | b₁
        · rcases y₂ with a₂ | b₂
          · exact congrArg Sum.inl (congrArg Prod.fst h)
          · simp [cellGraph] at hy₂
        · simp [cellGraph] at hy₁
      · intro ⟨a', b'⟩ he
        rw [Finset.mem_filter] at he
        rcases he with ⟨heC, rfl⟩
        refine ⟨Sum.inl a', ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact (cellGraph_adj_inr_inl C b' a').mpr heC
    rw [hcard]
    exact heven.2 b

/-
Every intrinsic simple bipartite cycle admits a genuine cyclic traversal
whose edge set is exactly the supplied cell set.
-/
theorem exists_covering_cycleWalk_of_minimal_even
    {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (C : Finset (A × B)) (hC : IsSimpleBipartiteCycle C) :
    ∃ (v : A ⊕ B) (p : (cellGraph C).Walk v v),
      p.IsCycle ∧
      p.edges.toFinset = C.image cellSym2 ∧
      p.length = C.card ∧
      p.length ≤ Fintype.card (A ⊕ B) := by
  obtain ⟨v, p, hp⟩ := exists_cycleWalk_of_nonempty_even C hC.1 hC.2.1
  set D := C.filter (fun e => cellSym2 e ∈ p.edges)
  have hD_even : IsBipartiteEven D := by
    constructor
    · intro a
      have h_card : (D.filter (fun e => e.1 = a)).card =
          (p.toSubgraph.neighborSet (Sum.inl a)).ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun e _ => Sum.inr e.2) ?_ ?_ ?_
        · intro ⟨a', b'⟩ he
          simp only [Finset.mem_coe, Finset.mem_filter, D] at he
          rcases he with ⟨⟨_, hmem⟩, rfl⟩
          exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hmem
        · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          exact Prod.ext (h₁.2.trans h₂.2.symm) (Sum.inr.inj heq)
        · intro y hy
          have hedge : s(Sum.inl a, y) ∈ p.edges :=
            SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy
          have hsub : s(Sum.inl a, y) ∈ (cellGraph C).edgeSet :=
            p.edges_subset_edgeSet hedge
          rcases y with a' | b
          · simp [SimpleGraph.mem_edgeSet, cellGraph] at hsub
          · refine ⟨(a, b), ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, D]
            exact ⟨⟨(cellGraph_adj_inl_inr C a b).mp hsub, hedge⟩, trivial⟩
      rw [h_card]
      by_cases ha : Sum.inl a ∈ p.support
      · rw [hp.ncard_neighborSet_toSubgraph_eq_two ha]
        exact even_two
      · have hempty : p.toSubgraph.neighborSet (Sum.inl a) = ∅ := by
          ext y
          simp only [SimpleGraph.Subgraph.mem_neighborSet,
            Set.mem_empty_iff_false, iff_false]
          intro hadj
          have hedge := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hadj
          exact ha (p.fst_mem_support_of_mem_edges hedge)
        rw [hempty, Set.ncard_empty]
        exact Even.zero
    · intro b
      have h_card : (D.filter (fun e => e.2 = b)).card =
          (p.toSubgraph.neighborSet (Sum.inr b)).ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun e _ => Sum.inl e.1) ?_ ?_ ?_
        · intro ⟨a', b'⟩ he
          simp only [Finset.mem_coe, Finset.mem_filter, D] at he
          rcases he with ⟨⟨_, hmem⟩, rfl⟩
          have hadj : p.toSubgraph.Adj (Sum.inl a') (Sum.inr b') :=
            SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hmem
          exact hadj.symm
        · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          exact Prod.ext (Sum.inl.inj heq) (h₁.2.trans h₂.2.symm)
        · intro y hy
          have hedge : s(y, Sum.inr b) ∈ p.edges :=
            SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy.symm
          have hsub : s(y, Sum.inr b) ∈ (cellGraph C).edgeSet :=
            p.edges_subset_edgeSet hedge
          rcases y with a | b'
          · refine ⟨(a, b), ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, D]
            exact ⟨⟨(cellGraph_adj_inl_inr C a b).mp hsub, hedge⟩, trivial⟩
          · simp [SimpleGraph.mem_edgeSet, cellGraph] at hsub
      rw [h_card]
      by_cases hb : Sum.inr b ∈ p.support
      · rw [hp.ncard_neighborSet_toSubgraph_eq_two hb]
        exact even_two
      · have hempty : p.toSubgraph.neighborSet (Sum.inr b) = ∅ := by
          ext y
          simp only [SimpleGraph.Subgraph.mem_neighborSet,
            Set.mem_empty_iff_false, iff_false]
          intro hadj
          have hedge := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hadj
          exact hb (p.fst_mem_support_of_mem_edges hedge)
        rw [hempty, Set.ncard_empty]
        exact Even.zero
  have hD_nonempty : D.Nonempty := by
    have hne_edges : p.edges ≠ [] := by
      intro hnil
      have hlen : p.length = 0 := by
        rw [← SimpleGraph.Walk.length_edges, hnil, List.length_nil]
      have h3 := hp.three_le_length
      omega
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hne_edges
    have hsub : e ∈ (cellGraph C).edgeSet := p.edges_subset_edgeSet he
    induction e using Sym2.inductionOn with
    | _ u w =>
      rw [SimpleGraph.mem_edgeSet] at hsub
      rcases u with a | b <;> rcases w with a' | b'
      · simp [cellGraph] at hsub
      · refine ⟨(a, b'), Finset.mem_filter.mpr ⟨?_, he⟩⟩
        exact (cellGraph_adj_inl_inr C a b').mp hsub
      · refine ⟨(a', b), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact (cellGraph_adj_inr_inl C b a').mp hsub
        · simpa [cellSym2, Sym2.eq_swap] using he
      · simp [cellGraph] at hsub
  have hD_eq_C : D = C :=
    hC.2.2 D (Finset.filter_subset _ _) hD_even hD_nonempty
  have h_edges_eq : p.edges.toFinset = C.image cellSym2 := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro he
      have hsub : e ∈ (cellGraph C).edgeSet := p.edges_subset_edgeSet he
      induction e using Sym2.inductionOn with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet] at hsub
        rcases u with a | b <;> rcases w with a' | b'
        · simp [cellGraph] at hsub
        · exact ⟨(a, b'), (cellGraph_adj_inl_inr C a b').mp hsub, rfl⟩
        · exact ⟨(a', b), (cellGraph_adj_inr_inl C b a').mp hsub,
            by simp [cellSym2, Sym2.eq_swap]⟩
        · simp [cellGraph] at hsub
    · rintro ⟨x, hxC, rfl⟩
      have hxD : x ∈ D := hD_eq_C.symm ▸ hxC
      exact (Finset.mem_filter.mp hxD).2
  refine ⟨v, p, hp, h_edges_eq, ?_, ?_⟩
  · have h_card_edges : p.edges.toFinset.card = C.card := by
      rw [h_edges_eq, Finset.card_image_of_injective]
      intro x y hxy
      have h' := by simpa [cellSym2] using hxy
      exact Prod.ext h'.1 h'.2
    rw [← h_card_edges, List.toFinset_card_of_nodup hp.edges_nodup,
      SimpleGraph.Walk.length_edges]
  · cases p with
    | nil => exact absurd hp.ne_nil (by simp)
    | cons h p' =>
      have hlt := hp.isPath_tail.length_lt
      have hlen := (SimpleGraph.Walk.cons h p').length_tail_add_one
        SimpleGraph.Walk.not_nil_cons
      omega

end

end Erdos625

end

end Papers.erdos_625
