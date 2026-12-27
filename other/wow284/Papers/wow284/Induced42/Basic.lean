module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

public import Papers.wow284.Basic

/-!
# The explicit 42-vertex WOW-284 counterexample (Induced42)

The graph is an induced subgraph of the 50-vertex Hoffman-Singleton coordinate
graph. Simplicity and exclusion of triangles and 4-cycles are inherited.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced42

open scoped BigOperators
open Wow284.FastEval

/-- Vertex index type for the graph. -/
abbrev Vertex := Fin 42

/-- Balanced tree storing the vertex embedding into `Fin 50`. -/
def embedTree : BTree ℕ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 2 3) (.node 3 (.leaf 5) (.b2 3 6 7)))
      (.node 7 (.b2 5 8 9) (.node 8 (.leaf 10) (.b2 8 11 12))))
    (.node 15
      (.node 12 (.b2 10 13 14) (.node 13 (.leaf 15) (.b2 13 16 17)))
      (.node 18 (.node 16 (.leaf 18) (.b2 16 19 20)) (.node 19 (.leaf 21) (.b2 19 22 23)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 24 26) (.node 24 (.leaf 27) (.b2 24 28 29)))
      (.node 28 (.b2 26 31 32) (.node 29 (.leaf 33) (.b2 29 34 36))))
    (.node 36
      (.node 33 (.b2 31 37 38) (.node 34 (.leaf 39) (.b2 34 41 42)))
      (.node 39 (.node 37 (.leaf 43) (.b2 37 44 46)) (.node 40 (.leaf 47) (.b2 40 48 49)))))

lemma embedTree_lt : ∀ v : Vertex, embedTree.get v.val < 50 := by
  refine forall_fin_of_allRange (fun v => decide (embedTree.get v < 50)) _ ?_ (by decide)
  intro v hv
  exact of_decide_eq_true hv

/-- Graph embedding into the 50-vertex Hoffman-Singleton graph. -/
def embed (v : Vertex) : Wow284.Vertex :=
  ⟨embedTree.get v.val, embedTree_lt v⟩

lemma embed_injective : Function.Injective embed := by
  have hall : ∀ u v : Vertex, embed u = embed v → u = v := by
    refine forall_fin2_of_allRange
      (fun u v => decide (embedTree.get u = embedTree.get v → u = v))
      (fun u v => embed u = embed v → u = v) ?_ (by decide)
    intro u v h heq
    have hval : embedTree.get u.val = embedTree.get v.val := congrArg Fin.val heq
    exact Fin.ext (of_decide_eq_true h hval)
  intro u v h
  exact hall u v h

lemma embed_ne {u v : Vertex} (h : u ≠ v) : embed u ≠ embed v :=
  fun huv => h (embed_injective huv)

/-- Adjacency relation on vertices of the graph. -/
def Adjacent (u v : Vertex) : Prop := Wow284.Adjacent (embed u) (embed v)

instance (u v : Vertex) : Decidable (Adjacent u v) := by
  unfold Adjacent
  infer_instance

lemma adjacent_symm (u v : Vertex) : Adjacent u v ↔ Adjacent v u := by
  simpa [Adjacent] using Wow284.adjacent_symm (embed u) (embed v)

lemma adjacent_irrefl (v : Vertex) : ¬ Adjacent v v := by
  simpa [Adjacent] using Wow284.adjacent_irrefl (embed v)

/-- Finset of neighbors of a vertex. -/
def neighbors (v : Vertex) : Finset Vertex := Finset.univ.filter (Adjacent v)
/-- Degree of a vertex. -/
def degree (v : Vertex) : Nat := (neighbors v).card
/-- Sum of degrees of the neighbors of a vertex. -/
def neighborDegreeSum (v : Vertex) : Nat := ∑ u ∈ neighbors v, degree u
/-- Dual degree (average neighbor degree) of a vertex. -/
def dualDegree (v : Vertex) : ℚ := (neighborDegreeSum v : ℚ) / (degree v : ℚ)

/-- Row-column coordinate map onto `Vertex`. -/
def coordVertex (r : Fin 7) (c : Fin 6) : Vertex :=
  ⟨6 * r.val + c.val, by omega⟩
lemma coordVertex_surj (v : Vertex) :
    coordVertex ⟨v.val / 6, by omega⟩
      ⟨v.val % 6, Nat.mod_lt _ (by omega)⟩ = v := by
  apply Fin.ext; simp [coordVertex]; omega

theorem no_triangle :
    ∀ a b c : Vertex, ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Adjacent a b ∧ Adjacent b c ∧ Adjacent c a) := by
  intro a b c h
  rcases h with ⟨hab, hac, hbc, eab, ebc, eca⟩
  apply Wow284.no_triangle (embed a) (embed b) (embed c)
  exact ⟨embed_ne hab, embed_ne hac, embed_ne hbc, eab, ebc, eca⟩

theorem no_four_cycle :
    ∀ a b c d : Vertex, ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Adjacent a b ∧ Adjacent b c ∧ Adjacent c d ∧ Adjacent d a) := by
  intro a b c d h
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda⟩
  apply Wow284.no_four_cycle (embed a) (embed b) (embed c) (embed d)
  exact ⟨embed_ne hab, embed_ne hac, embed_ne had, embed_ne hbc, embed_ne hbd, embed_ne hcd,
    eab, ebc, ecd, eda⟩

theorem explicit_five_cycle :
    Adjacent (2 : Vertex) 3 ∧ Adjacent (3 : Vertex) 4 ∧
    Adjacent (4 : Vertex) 5 ∧ Adjacent (5 : Vertex) 6 ∧
    Adjacent (6 : Vertex) 2 := by decide

/-- Predicate asserting a walk of length at most two between vertices. -/
def HasPathAtMostTwo (u v : Vertex) : Prop :=
  u = v ∨ Adjacent u v ∨ ∃ w, Adjacent u w ∧ Adjacent w v

/-- Predicate asserting a walk of length at most three between vertices. -/
def HasPathAtMostThree (u v : Vertex) : Prop :=
  HasPathAtMostTwo u v ∨ ∃ w z, Adjacent u w ∧ Adjacent w z ∧ Adjacent z v

instance (u v : Vertex) : Decidable (HasPathAtMostTwo u v) := by
  unfold HasPathAtMostTwo
  infer_instance

instance (u v : Vertex) : Decidable (HasPathAtMostThree u v) := by
  unfold HasPathAtMostThree
  infer_instance

/-- Semantic integer distance matrix of the graph. -/
def D : Matrix Vertex Vertex ℤ := fun u v =>
  if u = v then 0 else if Adjacent u v then 1
  else if ∃ w, Adjacent u w ∧ Adjacent w v then 2 else 3

end Wow284.Induced42

end

end Papers.wow284
