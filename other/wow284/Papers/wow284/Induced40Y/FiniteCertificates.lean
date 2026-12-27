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

public import Papers.wow284.Induced40Y.CertificateDefinitions

/-!
# Exact finite structural and distance certificates for Induced40Y

Verifies the degree profile, minimum dual degree `39/7` (attained),
diameter at most three, explicit distance-three witness, and `D = Dcert` via
bitmask and balanced-tree reflection without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40Y

open Wow284.FastEval

private def adjMaskTree : BTree ℕ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 103633387522 140693733381)
        (.node 3 (.leaf 279375249418) (.b2 3 558620475396 555141300512)))
      (.node 7
        (.b2 5 8758231120 86234890400)
        (.node 8 (.leaf 171803935040) (.b2 8 277572747408 309539644416))))
    (.node 15
      (.node 12
        (.b2 10 551970933248 4836037632)
        (.node 13 (.leaf 78392600576) (.b2 13 154771919360 146633162752)))
      (.node 17
        (.b2 15 293136318464 584258322432)
        (.node 18 (.leaf 2434072576) (.b2 18 73050243072 3179553)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 659588 794888)
        (.node 23 (.leaf 50366600) (.b2 23 100733184 71442449)))
      (.node 27
        (.b2 25 12845602 25183300)
        (.node 28 (.leaf 536944676) (.b2 28 1610744392 402671873))))
    (.node 35
      (.node 32
        (.b2 30 268472338 25769936130)
        (.node 33 (.leaf 51539871764) (.b2 33 36507242536 6442491968)))
      (.node 37
        (.b2 35 12884968065 824633987137)
        (.node 38 (.leaf 549755838594) (.b2 38 68719510276 206158496792)))))

private def degTree : BTree ℕ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2 (.b2 0 6 6) (.node 3 (.leaf 7) (.b2 3 6 6)))
      (.node 7 (.b2 5 6 6) (.node 8 (.leaf 6) (.b2 8 7 6))))
    (.node 15
      (.node 12 (.b2 10 6 5) (.node 13 (.leaf 7) (.b2 13 7 6)))
      (.node 17 (.b2 15 7 6) (.node 18 (.leaf 6) (.b2 18 6 6)))))
  (.node 30
    (.node 25
      (.node 22 (.b2 20 5 5) (.node 23 (.leaf 6) (.b2 23 5 6)))
      (.node 27 (.b2 25 6 6) (.node 28 (.leaf 5) (.b2 28 6 6))))
    (.node 35
      (.node 32 (.b2 30 5 6) (.node 33 (.leaf 6) (.b2 33 6 5)))
      (.node 37 (.b2 35 6 6) (.node 38 (.leaf 5) (.b2 38 5 6)))))

private def adj2MaskTree : BTree ℕ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 1082323369975 1099509462975)
        (.node 3 (.leaf 1099511627775) (.b2 3 1082323369982 1099510562303)))
      (.node 7
        (.b2 5 687194634239 1099509463037)
        (.node 8 (.leaf 1098303405055) (.b2 8 1099511627775 1099510562799))))
    (.node 15
      (.node 12
        (.b2 10 1098303405951 687192473501)
        (.node 13 (.leaf 1099511627775) (.b2 13 1099511627775 1099510578671)))
      (.node 17
        (.b2 15 1099511627775 1099509528509)
        (.node 18 (.leaf 687194765279) (.b2 18 1098303667071 957500882943)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 532005502447 1064010971069)
        (.node 23 (.leaf 1028510449663) (.b2 23 940328878070 816043786239)))
      (.node 27
        (.b2 25 532038025215 1064076050431)
        (.node 28 (.leaf 1027566467967) (.b2 28 957768794111 532541341695))))
    (.node 35
      (.node 32
        (.b2 30 1064948202367 1030653739007)
        (.node 33 (.leaf 961795325951) (.b2 33 824616943615 549175951350)))
      (.node 37
        (.b2 35 1098368679935 1097225732095)
        (.node 38 (.leaf 820061272031) (.b2 38 953465829343 1081760284671)))))

private lemma adjMask_lt : ∀ u : Vertex, adjMaskTree.get u.val < 2 ^ 40 := by
  refine forall_fin_of_allRange (fun u => decide (adjMaskTree.get u < 2 ^ 40)) _ ?_ (by decide)
  intro u hu
  exact of_decide_eq_true hu

private lemma embed_hs_val (x : Vertex) :
    (embed x).val = embedTree.get x.val := rfl

private lemma adjacent_iff_bit (u v : Vertex) :
    Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
  have hall : ∀ u v : Vertex, Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
    refine forall_fin2_of_allRange
      (fun u v =>
        let f := fun v => embedTree.get v
        decide (Wow284.adjacentBool (f u) (f v) = (adjMaskTree.get u).testBit v))
      (fun u v => Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true) ?_ (by decide)
    intro u v h
    have heq :
        Wow284.adjacentBool ((fun v => embedTree.get v) u.val)
          ((fun v => embedTree.get v) v.val) =
          (adjMaskTree.get u.val).testBit v.val := of_decide_eq_true h
    rw [Adjacent, Wow284.adjacent_iff_bool, embed_hs_val u, embed_hs_val v, heq]
  exact hall u v

private lemma degree_eq_table (v : Vertex) : degree v = degTree.get v.val := by
  have hall : ∀ v : Vertex, degree v = degTree.get v.val := by
    refine forall_fin_of_allRange
      (fun v => decide (sumRangeNat (fun w => if (adjMaskTree.get v).testBit w then 1 else 0)
        0 40 = degTree.get v))
      (fun v => degree v = degTree.get v.val) ?_ (by decide)
    intro k hk
    rw [degree, neighbors,
      card_filter_fin_eq_sumRangeNat (Adjacent k) (fun w => (adjMaskTree.get k.val).testBit w)
        (adjacent_iff_bit k)]
    exact of_decide_eq_true hk
  exact hall v

private lemma neighborDegreeSum_eq_sum (v : Vertex) :
    neighborDegreeSum v =
      sumRangeNat (fun w => if (adjMaskTree.get v.val).testBit w then degTree.get w else 0)
        0 40 := by
  rw [neighborDegreeSum, neighbors, Finset.sum_filter, ← sum_fin_eq_sumRangeNat]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : Adjacent v w
  · have hb : (adjMaskTree.get v.val).testBit w.val = true := (adjacent_iff_bit v w).mp h
    simp [h, hb, degree_eq_table]
  · have hb : (adjMaskTree.get v.val).testBit w.val = false := by
      cases hc : (adjMaskTree.get v.val).testBit w.val
      · rfl
      · exact False.elim (h ((adjacent_iff_bit v w).mpr hc))
    simp [h, hb]

theorem degree_range (v : Vertex) : degree v = 5 ∨ degree v = 6 ∨ degree v = 7 := by
  have hall : ∀ v : Vertex, degree v = 5 ∨ degree v = 6 ∨ degree v = 7 := by
    refine forall_fin_of_allRange
      (fun v => decide (degTree.get v = 5 ∨ degTree.get v = 6 ∨ degTree.get v = 7)) _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table]
    exact of_decide_eq_true hk
  exact hall v

theorem degree_positive (v : Vertex) : 0 < degree v := by
  rcases degree_range v with h | h | h <;> omega

theorem degree_profile :
    (Finset.univ.filter fun v : Vertex => degree v = 5).card = 9 ∧
    (Finset.univ.filter fun v : Vertex => degree v = 6).card = 26 ∧
    (Finset.univ.filter fun v : Vertex => degree v = 7).card = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 5))
      (fun v => by simp [degree_eq_table])]
    decide
  · rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 6))
      (fun v => by simp [degree_eq_table])]
    decide
  · rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 7))
      (fun v => by simp [degree_eq_table])]
    decide

private lemma dual_cross_bound (v : Vertex) :
    39 * degree v ≤ 7 * neighborDegreeSum v := by
  have hall : ∀ v : Vertex, 39 * degree v ≤ 7 * neighborDegreeSum v := by
    refine forall_fin_of_allRange
      (fun v => decide (39 * degTree.get v ≤
        7 * sumRangeNat (fun w => if (adjMaskTree.get v).testBit w then degTree.get w else 0)
          0 40))
      _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table, neighborDegreeSum_eq_sum]
    exact of_decide_eq_true hk
  exact hall v

theorem dual_degree_lower_bound (v : Vertex) : (39 : ℚ) / 7 ≤ dualDegree v := by
  have hdeg_pos_nat : 0 < degree v := by
    have hdeg := degree_eq_table v
    have hpos : 0 < degTree.get v.val := by
      have hall : ∀ k : Vertex, 0 < degTree.get k.val := by
        refine forall_fin_of_allRange (fun k => decide (0 < degTree.get k)) _
          (fun _ h => of_decide_eq_true h) (by decide)
      exact hall v
    omega
  have hdeg_pos : (0 : ℚ) < (degree v : ℚ) := by exact_mod_cast hdeg_pos_nat
  have hnat : (39 : ℚ) * (degree v : ℚ) ≤ (7 : ℚ) * (neighborDegreeSum v : ℚ) := by
    exact_mod_cast dual_cross_bound v
  rw [dualDegree, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 7) hdeg_pos]
  linarith

theorem dual_degree_attained : ∃ v : Vertex, dualDegree v = (39 : ℚ) / 7 := by
  refine ⟨(2 : Vertex), ?_⟩
  have hdeg : degree (2 : Vertex) = 7 := by
    rw [degree_eq_table]
    decide
  have hsum : neighborDegreeSum (2 : Vertex) = 39 := by
    rw [neighborDegreeSum_eq_sum]
    decide
  norm_num [dualDegree, hdeg, hsum]

private lemma hasPathAtMostTwo_iff_bit (u v : Vertex) :
    HasPathAtMostTwo u v ↔ (adj2MaskTree.get u.val).testBit v.val = true := by
  have hcheck : ∀ u v : Vertex,
      (decide (u.val = v.val) || (adjMaskTree.get u.val).testBit v.val ||
        ((adjMaskTree.get u.val &&& adjMaskTree.get v.val) != 0)) =
        (adj2MaskTree.get u.val).testBit v.val := by
    refine forall_fin2_of_allRange
      (fun u v => decide ((decide (u = v) || (adjMaskTree.get u).testBit v ||
        ((adjMaskTree.get u &&& adjMaskTree.get v) != 0)) =
        (adj2MaskTree.get u).testBit v))
      _ (fun _ _ h => of_decide_eq_true h) (by decide)
  rw [← hcheck u v]
  simp only [HasPathAtMostTwo, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  rw [adjacent_iff_bit u v, bitwise_and_bne_zero_iff (adjMask_lt u)]
  constructor
  · rintro (h | h | ⟨w, huw, hwv⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨w, (adjacent_iff_bit u w).mp huw, ?_⟩
      exact (adjacent_iff_bit v w).mp ((adjacent_symm w v).mp hwv)
  · rintro ((h | h) | ⟨w, huw, hvw⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨w, (adjacent_iff_bit u w).mpr huw, ?_⟩)
      exact (adjacent_symm v w).mp ((adjacent_iff_bit v w).mpr hvw)

private lemma hasPathAtMostThree_iff_bit (u v : Vertex) :
    HasPathAtMostThree u v ↔
      ((adj2MaskTree.get u.val).testBit v.val ||
        ((adjMaskTree.get u.val &&& adj2MaskTree.get v.val) != 0)) = true := by
  simp only [HasPathAtMostThree, Bool.or_eq_true]
  rw [hasPathAtMostTwo_iff_bit u v, bitwise_and_bne_zero_iff (adjMask_lt u)]
  constructor
  · rintro (h | ⟨w, z, huw, hwz, hzv⟩)
    · exact Or.inl h
    · refine Or.inr ⟨w, (adjacent_iff_bit u w).mp huw, ?_⟩
      have hvw : HasPathAtMostTwo v w :=
        Or.inr (Or.inr ⟨z, (adjacent_symm z v).mp hzv, (adjacent_symm w z).mp hwz⟩)
      exact (hasPathAtMostTwo_iff_bit v w).mp hvw
  · rintro (h | ⟨w, huw, hvw⟩)
    · exact Or.inl h
    · have huw' : Adjacent u w := (adjacent_iff_bit u w).mpr huw
      have hv : HasPathAtMostTwo v w := (hasPathAtMostTwo_iff_bit v w).mpr hvw
      rcases hv with rfl | h1 | ⟨z, hvz, hzw⟩
      · exact Or.inl ((hasPathAtMostTwo_iff_bit u v).mp (Or.inr (Or.inl huw')))
      · exact Or.inl ((hasPathAtMostTwo_iff_bit u v).mp
          (Or.inr (Or.inr ⟨w, huw', (adjacent_symm v w).mp h1⟩)))
      · exact Or.inr ⟨w, z, huw', (adjacent_symm z w).mp hzw, (adjacent_symm v z).mp hvz⟩

theorem diameter_at_most_three : ∀ u v : Vertex, HasPathAtMostThree u v := by
  refine forall_fin2_of_allRange
    (fun u v => (adj2MaskTree.get u).testBit v ||
      ((adjMaskTree.get u &&& adj2MaskTree.get v) != 0))
    HasPathAtMostThree ?_ (by decide)
  intro u v h
  exact (hasPathAtMostThree_iff_bit u v).mpr h

theorem explicit_distance_three :
    ¬ HasPathAtMostTwo (0 : Vertex) 3 ∧ HasPathAtMostThree (0 : Vertex) 3 := by
  rw [hasPathAtMostTwo_iff_bit, hasPathAtMostThree_iff_bit]
  decide

theorem semantic_distance_eq_Dcert : D = Dcert := by
  ext u v
  have hall : ∀ u v : Vertex, D u v = Dcert u v := by
    refine forall_fin2_of_allRange
      (fun u v => decide ((if u = v then (0 : ℤ)
        else if (adjMaskTree.get u).testBit v then 1
        else if (adj2MaskTree.get u).testBit v then 2 else 3) = DcertTree.get2 u v))
      (fun u v => D u v = Dcert u v) ?_ (by decide)
    intro u v h
    have heq := of_decide_eq_true h
    rw [D, Dcert, ofNatFun, ← heq]
    by_cases huv : u = v
    · subst huv
      simp
    · have hne : u.val ≠ v.val := fun e => huv (Fin.ext e)
      by_cases hadj : Adjacent u v
      · have hb : (adjMaskTree.get u.val).testBit v.val = true := (adjacent_iff_bit u v).mp hadj
        simp [huv, hne, hadj, hb]
      · have hb : (adjMaskTree.get u.val).testBit v.val = false := by
          cases hc : (adjMaskTree.get u.val).testBit v.val
          · rfl
          · exact False.elim (hadj ((adjacent_iff_bit u v).mpr hc))
        by_cases h2 : ∃ w, Adjacent u w ∧ Adjacent w v
        · have hp2 : HasPathAtMostTwo u v := Or.inr (Or.inr h2)
          have hb2 : (adj2MaskTree.get u.val).testBit v.val = true :=
            (hasPathAtMostTwo_iff_bit u v).mp hp2
          simp [huv, hne, hadj, hb, h2, hb2]
        · have hp2 : ¬ HasPathAtMostTwo u v := by
            rintro (rfl | h1 | h1)
            · exact huv rfl
            · exact hadj h1
            · exact h2 h1
          have hb2 : (adj2MaskTree.get u.val).testBit v.val = false := by
            cases hc : (adj2MaskTree.get u.val).testBit v.val
            · rfl
            · exact False.elim (hp2 ((hasPathAtMostTwo_iff_bit u v).mpr hc))
          simp [huv, hne, hadj, hb, h2, hb2]
  exact hall u v

end Wow284.Induced40Y

end

end Papers.wow284
