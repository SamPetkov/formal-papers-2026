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

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic

/-!
# A high-degree vertex in a quarter-dense graph

This is the finite deterministic averaging step used by manuscript Lemma 10.1.
The density premise and the conclusion are both denominator-free natural-number
inequalities.
-/

namespace Papers.erdos_625

@[expose] public section

open Finset

namespace Erdos625

/-- If a finite nonempty simple graph has edge density at least one quarter,
then some vertex has degree at least one quarter of `card - 1`.

The premise is `card * (card - 1) ≤ 8 * edges`, which is exactly
`edges / choose(card, 2) ≥ 1/4` after clearing denominators. -/
theorem exists_vertex_quarter_degree
    {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDense : Fintype.card V * (Fintype.card V - 1) ≤
      8 * G.edgeFinset.card) :
    ∃ v : V, Fintype.card V - 1 ≤ 4 * G.degree v := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  refine ⟨v, ?_⟩
  rw [← hv]
  have hDegreeSum :
      2 * G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      ∑ w : V, G.degree w ≤ ∑ _w : V, G.maxDegree := by
        exact Finset.sum_le_sum fun _ _ ↦ G.degree_le_maxDegree _
      _ = Fintype.card V * G.maxDegree := by simp
  have hMultiplied :
      Fintype.card V * (Fintype.card V - 1) ≤
        Fintype.card V * (4 * G.maxDegree) := by
    calc
      Fintype.card V * (Fintype.card V - 1) ≤
          8 * G.edgeFinset.card := hDense
      _ = 4 * (2 * G.edgeFinset.card) := by
        change (4 * 2) * G.edgeFinset.card = _
        rw [Nat.mul_assoc]
      _ ≤ 4 * (Fintype.card V * G.maxDegree) := by
        exact Nat.mul_le_mul_left 4 hDegreeSum
      _ = Fintype.card V * (4 * G.maxDegree) := by
        simp only [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left_iff Fintype.card_pos).mp hMultiplied

/-- A finite vertex set spans at least one quarter of all possible edges,
written as a denominator-free natural-number inequality. -/
@[nolint unusedArguments]
noncomputable def QuarterDenseOn
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) : Prop := by
  classical
  exact S.card * (S.card - 1) ≤
    8 * (H.induce (↑S : Set V)).edgeFinset.card

@[nolint unusedArguments]
private noncomputable def quarterDenseInducedEdgeCount
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (H.induce (↑S : Set V)).edgeFinset.card

private lemma quarterDenseInducedEdgeCount_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) :
    quarterDenseInducedEdgeCount H S = (by
      classical
      exact (H.induce (↑S : Set V)).edgeFinset.card) := by
  rfl

private lemma card_powersetCard_containing_pair
    {V : Type*} [DecidableEq V] (S : Finset V) (u : ℕ) (x y : V)
    (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) (hu : 2 ≤ u) :
    ((S.powersetCard u).filter (fun T => x ∈ T ∧ y ∈ T)).card =
      (S.card - 2).choose (u - 2) := by
  convert Finset.card_powersetCard (u - 2) (S \ {x, y}) using 1
  · refine Finset.card_bij (fun T _ => T \ {x, y}) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ha
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff ha.1.1 Subset.rfl, ?_⟩
      rw [Finset.card_sdiff]
      have hsub : ({x, y} : Finset V) ⊆ a := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact ha.2.1; exact ha.2.2]
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hxy, ha.1.2]
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_filter] at ha₁ ha₂
      ext z
      by_cases hz : z = x
      · subst hz; exact ⟨fun _ => ha₂.2.1, fun _ => ha₁.2.1⟩
      · by_cases hz' : z = y
        · subst hz'; exact ⟨fun _ => ha₂.2.2, fun _ => ha₁.2.2⟩
        · have hmem := Finset.ext_iff.mp h z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hz, hz',
            or_self, not_false_eq_true, and_true] at hmem
          exact hmem
    · intro b hb
      rw [Finset.mem_powersetCard] at hb
      refine ⟨insert x (insert y b), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hxb : x ∉ b := fun h => (Finset.mem_sdiff.mp (hb.1 h)).2 (by simp)
        have hyb : y ∉ b := fun h => (Finset.mem_sdiff.mp (hb.1 h)).2 (by simp)
        refine ⟨⟨?_, ?_⟩, by simp, by simp⟩
        · intro z hz
          simp only [Finset.mem_insert] at hz
          rcases hz with rfl | rfl | hzb
          · exact hx
          · exact hy
          · exact (Finset.mem_sdiff.mp (hb.1 hzb)).1
        · rw [Finset.card_insert_of_notMem (by simp [hxy, hxb]),
            Finset.card_insert_of_notMem hyb, hb.2]
          omega
      · ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hzb, hne⟩
          · exact (hne (Or.inl rfl)).elim
          · exact (hne (Or.inr rfl)).elim
          · exact hzb
        · intro hzb
          exact ⟨Or.inr (Or.inr hzb), by simpa using (Finset.mem_sdiff.mp (hb.1 hzb)).2⟩
  · have hsub : ({x, y} : Finset V) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hxy]

private noncomputable def ambientEdgeCount
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (H.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card

private lemma quarterDenseInducedEdgeCount_eq_filter_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) :
    quarterDenseInducedEdgeCount H S = ambientEdgeCount H S := by
  classical
  refine Finset.card_bij (fun a _ => Sym2.map (fun x => x.val) a) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    have hadj : H.Adj (x : V) (y : V) := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy
      exact hxy
    simp_all +decide [Finset.subset_iff]
  · intro a₁ ha₁ a₂ ha₂ h
    induction a₁ using Sym2.inductionOn
    induction a₂ using Sym2.inductionOn
    aesop
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy
    have hx : x ∈ S := hxy.2 (by simp)
    have hy : y ∈ S := hxy.2 (by simp)
    refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hxy.1

private lemma sum_induced_edges_over_fixed_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) (u : ℕ) (hu : 2 ≤ u) :
    (∑ T ∈ S.powersetCard u, quarterDenseInducedEdgeCount H T) =
      (S.card - 2).choose (u - 2) * quarterDenseInducedEdgeCount H S := by
  classical
  rw [Finset.sum_congr rfl (fun T _ => quarterDenseInducedEdgeCount_eq_filter_card H T)]
  unfold ambientEdgeCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner :
      ∀ y ∈ H.edgeFinset,
        (∑ T ∈ S.powersetCard u, if y.toFinset ⊆ T then 1 else 0) =
          if y.toFinset ⊆ S then (S.card - 2).choose (u - 2) else 0 := by
    intro y hy
    rw [SimpleGraph.mem_edgeFinset] at hy
    split_ifs with hsub
    · rcases y with ⟨x, y⟩
      have hne : x ≠ y := H.ne_of_adj hy
      have hx : x ∈ S := hsub (by simp)
      have hyS : y ∈ S := hsub (by simp)
      rw [← Finset.card_filter]
      convert card_powersetCard_containing_pair S u x y hne hx hyS hu using 2
      ext T
      simp [Finset.subset_iff]
    · rw [Finset.sum_eq_zero]
      intro T hT
      have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      exact ite_eq_right (fun hyT => hsub (hyT.trans hTS))
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, quarterDenseInducedEdgeCount_eq_filter_card,
    ambientEdgeCount, mul_comm]

private lemma choose_two_incidence_identity
    (n u : ℕ) (hu : 2 ≤ u) (hun : u ≤ n) :
    n.choose u * (u * (u - 1)) =
      (n * (n - 1)) * ((n - 2).choose (u - 2)) := by
  rcases n with (_ | _ | n) <;> rcases u with (_ | _ | u) <;>
    simp_all +arith +decide
  nlinarith [Nat.add_one_mul_choose_eq n u,
    Nat.add_one_mul_choose_eq (n + 1) (u + 1)]

/-- If every `u`-set is quarter-dense, then every larger finite set is
quarter-dense. -/
theorem quarterDense_all_larger_of_all_exact
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (u : ℕ) (hu : 2 ≤ u)
    (hExact : ∀ T : Finset V, T.card = u → QuarterDenseOn H T) :
    ∀ S : Finset V, u ≤ S.card → QuarterDenseOn H S := by
  intro S hS
  set c := Nat.choose (S.card - 2) (u - 2) with hc_def
  have h_sum :
      ∑ T ∈ S.powersetCard u, (T.card * (T.card - 1)) ≤
        ∑ T ∈ S.powersetCard u, 8 * quarterDenseInducedEdgeCount H T := by
    exact Finset.sum_le_sum fun T hT =>
      hExact T (Finset.mem_powersetCard.mp hT |>.2)
  have h_sum_identity :
      ∑ T ∈ S.powersetCard u, (T.card * (T.card - 1)) =
        (S.card * (S.card - 1)) * c := by
    convert choose_two_incidence_identity S.card u hu hS using 1
    rw [Finset.sum_congr rfl fun x hx => by
      rw [Finset.mem_powersetCard.mp hx |>.2]]
    simp +decide [mul_left_comm]
  have h_sum_identity :
      ∑ T ∈ S.powersetCard u, 8 * quarterDenseInducedEdgeCount H T =
        8 * c * quarterDenseInducedEdgeCount H S := by
    rw [← Finset.mul_sum _ _ _, sum_induced_edges_over_fixed_card H S u hu]
    ring
  unfold QuarterDenseOn
  simp_all +decide [mul_assoc, mul_comm]
  nlinarith! [Nat.choose_pos
    (show u - 2 ≤ S.card - 2 from Nat.sub_le_sub_right hS 2)]


end Erdos625

end

end Papers.erdos_625
