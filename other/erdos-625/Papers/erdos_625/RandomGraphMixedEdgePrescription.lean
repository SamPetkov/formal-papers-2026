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

public import Papers.erdos_625.ColoringProfileFirstMoment
public import Papers.erdos_625.RandomGraphUniformLaw
public import Mathlib.Tactic

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open MeasureTheory

noncomputable section

/-!
# Simultaneous present/absent edge prescriptions

For a fixed pair of edge-disjoint labelled graphs `Hpresent` and `Habsent`,
the event below asks that every edge of `Hpresent` occur and that every edge
of `Habsent` fail to occur.  The proof is deliberately finite: after the
prescribed edges are fixed, the remaining graph is an arbitrary subgraph of
the complement of their union.
-/

/-- The event that all `Hpresent` edges occur and all `Habsent` edges do not
occur. -/
def mixedEdgePrescriptionEvent {n : ℕ}
    (Hpresent Habsent : LabeledGraph n) : Set (LabeledGraph n) :=
  {G | Hpresent ≤ G ∧ G ≤ Habsentᶜ}

/-- Finite sample spaces make a mixed prescription event measurable. -/
theorem measurableSet_mixedEdgePrescriptionEvent {n : ℕ}
    (Hpresent Habsent : LabeledGraph n) :
    MeasurableSet (mixedEdgePrescriptionEvent Hpresent Habsent) :=
  Set.toFinite (mixedEdgePrescriptionEvent Hpresent Habsent) |>.measurableSet

theorem freeGraph_le_union_compl_of_mem_mixedEdgePrescriptionEvent
    {n : ℕ} {Hpresent Habsent G : LabeledGraph n}
    (h : G ∈ mixedEdgePrescriptionEvent Hpresent Habsent) :
    G \ Hpresent ≤ (Hpresent ⊔ Habsent)ᶜ := by
  rw [mixedEdgePrescriptionEvent, Set.mem_ofPred_eq] at h
  rw [compl_sup]
  apply le_inf
  · exact le_compl_iff_disjoint_right.mpr (by
      simpa using (disjoint_sdiff_self_left : Disjoint (G \ Hpresent) Hpresent))
  · exact sdiff_le.trans h.2

theorem present_sup_free_mem_mixedEdgePrescriptionEvent
    {n : ℕ} {Hpresent Habsent F : LabeledGraph n}
    (hdis : Disjoint Hpresent Habsent)
    (hF : F ≤ (Hpresent ⊔ Habsent)ᶜ) :
    Hpresent ⊔ F ∈ mixedEdgePrescriptionEvent Hpresent Habsent := by
  rw [mixedEdgePrescriptionEvent, Set.mem_ofPred_eq]
  constructor
  · exact le_sup_left
  · apply sup_le
    · exact le_compl_iff_disjoint_right.mpr hdis
    · exact hF.trans (compl_le_compl le_sup_right)

private theorem freeGraph_disjoint_present_of_le_union_compl
    {n : ℕ} {Hpresent Habsent F : LabeledGraph n}
    (hF : F ≤ (Hpresent ⊔ Habsent)ᶜ) :
    Disjoint Hpresent F := by
  apply Disjoint.symm
  apply le_compl_iff_disjoint_right.mp
  exact hF.trans (compl_le_compl le_sup_left)

/-- Remove the prescribed-present edges from a graph satisfying a mixed
prescription; conversely, add them back to an arbitrary graph on the free
edges. -/
noncomputable def mixedEdgePrescriptionEquiv {n : ℕ}
    (Hpresent Habsent : LabeledGraph n) (hdis : Disjoint Hpresent Habsent) :
    {G : LabeledGraph n // G ∈ mixedEdgePrescriptionEvent Hpresent Habsent} ≃
      {F : LabeledGraph n // F ≤ (Hpresent ⊔ Habsent)ᶜ} where
  toFun G := ⟨G.val \ Hpresent,
    freeGraph_le_union_compl_of_mem_mixedEdgePrescriptionEvent G.property⟩
  invFun F := ⟨Hpresent ⊔ F.val,
    present_sup_free_mem_mixedEdgePrescriptionEvent hdis F.property⟩
  left_inv G := by
    apply Subtype.ext
    change Hpresent ⊔ (G.val \ Hpresent) = G.val
    rw [sup_comm]
    exact sdiff_sup_cancel G.property.1
  right_inv F := by
    apply Subtype.ext
    exact (freeGraph_disjoint_present_of_le_union_compl F.property).sup_sdiff_cancel_left

/-- The two prescribed edge sets have additive cardinality when they are
edge-disjoint. -/
private theorem ncard_edgeSet_sup_of_disjoint {n : ℕ}
    {Hpresent Habsent : LabeledGraph n}
    (hdis : Disjoint Hpresent Habsent) :
    (Hpresent ⊔ Habsent).edgeSet.ncard =
      Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_sup]
  exact Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr hdis)

/-- The number of labelled graphs satisfying a fixed edge-disjoint mixed
prescription. -/
theorem ncard_mixedEdgePrescriptionEvent {n : ℕ}
    (Hpresent Habsent : LabeledGraph n)
    (hdis : Disjoint Hpresent Habsent) :
    (mixedEdgePrescriptionEvent Hpresent Habsent).ncard =
      2 ^ (n.choose 2 -
        (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard)) := by
  change Nat.card {G : LabeledGraph n //
    G ∈ mixedEdgePrescriptionEvent Hpresent Habsent} = _
  calc
    Nat.card {G : LabeledGraph n //
        G ∈ mixedEdgePrescriptionEvent Hpresent Habsent} =
        Nat.card {F : LabeledGraph n // F ≤ (Hpresent ⊔ Habsent)ᶜ} :=
      Nat.card_congr (mixedEdgePrescriptionEquiv Hpresent Habsent hdis)
    _ = 2 ^ ((Hpresent ⊔ Habsent)ᶜ).edgeSet.ncard :=
      card_graphBelow ((Hpresent ⊔ Habsent)ᶜ)
    _ = 2 ^ (n.choose 2 -
        (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard)) := by
      rw [ncard_edgeSet_compl,
        ncard_edgeSet_sup_of_disjoint hdis]

/-- Exact `G(n,1/2)` probability of enforcing disjoint present and absent
edge prescriptions simultaneously. -/
theorem randomGraphMeasure_mixedEdgePrescriptionEvent {n : ℕ}
    (Hpresent Habsent : LabeledGraph n)
    (hdis : Disjoint Hpresent Habsent) :
    randomGraphMeasure n (mixedEdgePrescriptionEvent Hpresent Habsent) =
      (1 / 2 : ENNReal) ^
        (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard) := by
  classical
  let T := (Finset.univ : Finset (LabeledGraph n)).filter
    fun G ↦ G ∈ mixedEdgePrescriptionEvent Hpresent Habsent
  have hcard : T.card =
      2 ^ (n.choose 2 -
        (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard)) := by
    calc
      T.card = Fintype.card {G : LabeledGraph n //
          G ∈ mixedEdgePrescriptionEvent Hpresent Habsent} := by
        simp [T]
      _ = Nat.card {G : LabeledGraph n //
          G ∈ mixedEdgePrescriptionEvent Hpresent Habsent} := by
        rw [Nat.card_eq_fintype_card]
      _ = 2 ^ (n.choose 2 -
          (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard)) := by
        change (mixedEdgePrescriptionEvent Hpresent Habsent).ncard = _
        exact ncard_mixedEdgePrescriptionEvent Hpresent Habsent hdis
  have hunion : (Hpresent ⊔ Habsent).edgeSet.ncard ≤ n.choose 2 := by
    calc
      (Hpresent ⊔ Habsent).edgeSet.ncard ≤
          (Sym2.diagSetᶜ : Set (Sym2 (Fin n))).ncard :=
        Set.ncard_le_ncard (Hpresent ⊔ Habsent).edgeSet_subset_compl_diagSet
          (Set.toFinite (Sym2.diagSetᶜ : Set (Sym2 (Fin n))))
      _ = n.choose 2 := by simpa using Sym2.ncard_diagSet_compl (Fin n)
  have hprescribed :
      Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard ≤ n.choose 2 := by
    rw [← ncard_edgeSet_sup_of_disjoint hdis]
    exact hunion
  calc
    randomGraphMeasure n (mixedEdgePrescriptionEvent Hpresent Habsent) =
        randomGraphMeasure n (T : Set (LabeledGraph n)) := by
      congr 1
      ext G
      simp [T]
    _ = ∑ G ∈ T, randomGraphMeasure n {G} := by
      rw [MeasureTheory.sum_measure_singleton]
    _ = ∑ _G ∈ T, (1 / 2 : ENNReal) ^ n.choose 2 := by
      simp_rw [randomGraphMeasure_singleton_uniform]
    _ = (2 : ENNReal) ^
        (n.choose 2 - (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard)) *
        (1 / 2 : ENNReal) ^ n.choose 2 := by
      simp [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (1 / 2 : ENNReal) ^
        (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard) := by
      conv_lhs =>
        rhs
        rw [show n.choose 2 =
          (n.choose 2 -
            (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard)) +
            (Hpresent.edgeSet.ncard + Habsent.edgeSet.ncard) by
              exact (Nat.sub_add_cancel hprescribed).symm,
          pow_add]
      rw [← mul_assoc, ← mul_pow]
      rw [div_eq_mul_inv, one_mul,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

end

end Erdos625

end

end Papers.erdos_625
