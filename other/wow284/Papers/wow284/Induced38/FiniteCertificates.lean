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

public import Papers.wow284.Induced38.CertificateDefinitions

/-!
# Exact finite structural and distance certificates for Induced38

Verifies the degree profile, minimum dual degree `17/3` (attained),
diameter at most three, explicit distance-three witness, and `D = Dcert` via
bitmask and balanced-tree reflection without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced38

open Wow284.FastEval

private def adjMaskTree : BTree ℕ :=
  .node 19
  (.node 9
    (.node 4
      (.b4 0 17584619522 34909192197 69810257922 69391614096)
      (.node 6
        (.b2 4 138523181096 10758389840)
        (.node 7 (.leaf 21508653216) (.b2 7 34695807048 38673584640))))
    (.node 14
      (.node 11
        (.b2 9 69025662208 138043197952)
        (.node 12 (.leaf 9798423552) (.b2 12 19336792320 18325061632)))
      (.node 16
        (.b2 14 36641742848 73023438848)
        (.node 17 (.leaf 137725378560) (.b2 17 9162530816 3163204)))))
  (.node 28
    (.node 23
      (.b4 19 6326400 4526088 917777 1581602)
      (.node 25
        (.b2 23 100700178 201392420)
        (.node 26 (.leaf 142737984) (.b2 26 25175168 50350089))))
    (.node 33
      (.node 30
        (.b2 28 3221291649 6442583050)
        (.node 31 (.leaf 4563413012) (.b2 31 805326880 1610645824)))
      (.node 35
        (.b2 33 103079348256 206158442561)
        (.node 36 (.leaf 146028904834) (.b2 36 25769837068 51539674128)))))

private def degTree : BTree ℕ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 5 6 5 6) (.node 6 (.b2 4 6 6) (.node 7 (.leaf 6) (.b2 7 6 6))))
    (.node 14
      (.node 11 (.b2 9 6 6) (.node 12 (.leaf 6) (.b2 12 6 6)))
      (.node 16 (.b2 14 6 6) (.node 17 (.leaf 6) (.b2 17 6 6)))))
  (.node 28
    (.node 23 (.b4 19 5 5 6 6) (.node 25 (.b2 23 6 6) (.node 26 (.leaf 5) (.b2 26 5 6))))
    (.node 33
      (.node 30 (.b2 28 6 6) (.node 31 (.leaf 6) (.b2 31 5 5)))
      (.node 35 (.b2 33 5 6) (.node 36 (.leaf 6) (.b2 36 6 5)))))

private def adj2MaskTree : BTree ℕ :=
  .node 19
  (.node 9
    (.node 4
      (.b4 0 261924813791 274877839295 135257255807 274877898495)
      (.node 6
        (.b2 4 274877890047 274877873150)
        (.node 7 (.leaf 274877839357) (.b2 7 274877771771 274877898743))))
    (.node 14
      (.node 11
        (.b2 9 274877890543 274877874142)
        (.node 12 (.leaf 274877841341) (.b2 12 274877775739 274877906679)))
      (.node 16
        (.b2 14 274877906415 274877905886)
        (.node 17 (.leaf 274877904829) (.b2 17 274877902715 266011148287)))))
  (.node 28
    (.node 23
      (.b4 19 117524398075 226458861566 203943837695 133009768447)
      (.node 25
        (.b2 23 266019274751 257160642559)
        (.node 26 (.leaf 99856416763) (.b2 26 191122898942 133139791871))))
    (.node 33
      (.node 30
        (.b2 28 266279321599 257680736255)
        (.node 31 (.leaf 240483565567) (.b2 31 68616191995 128642449406)))
      (.node 35
        (.b2 33 270237695998 274323734527)
        (.node 36 (.leaf 273769562111) (.b2 36 272661217279 268262965243)))))

private lemma adjMask_lt : ∀ u : Vertex, adjMaskTree.get u.val < 2 ^ 38 := by
  refine forall_fin_of_allRange (fun u => decide (adjMaskTree.get u < 2 ^ 38)) _ ?_ (by decide)
  intro u hu
  exact of_decide_eq_true hu

private lemma embed_hs_val (x : Vertex) :
    (Wow284.Induced40.embed (embed40 x)).val =
      (if x.val + 2 < 20 then x.val + 2 + 5 else x.val + 2 + 10) := by
  unfold Wow284.Induced40.embed embed40
  dsimp only
  split <;> rfl

private lemma adjacent_iff_bit (u v : Vertex) :
    Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
  have hall : ∀ u v : Vertex, Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
    refine forall_fin2_of_allRange
      (fun u v =>
        let f := fun v => if v + 2 < 20 then v + 2 + 5 else v + 2 + 10
        decide (Wow284.adjacentBool (f u) (f v) = (adjMaskTree.get u).testBit v))
      (fun u v => Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true) ?_ (by decide)
    intro u v h
    have heq :
        Wow284.adjacentBool ((fun v => if v + 2 < 20 then v + 2 + 5 else v + 2 + 10) u.val)
          ((fun v => if v + 2 < 20 then v + 2 + 5 else v + 2 + 10) v.val) =
          (adjMaskTree.get u.val).testBit v.val := of_decide_eq_true h
    rw [Adjacent, Wow284.Induced40.Adjacent, Wow284.adjacent_iff_bool,
      embed_hs_val u, embed_hs_val v, heq]
  exact hall u v

private lemma degree_eq_table (v : Vertex) : degree v = degTree.get v.val := by
  have hall : ∀ v : Vertex, degree v = degTree.get v.val := by
    refine forall_fin_of_allRange
      (fun v => decide (sumRangeNat (fun w => if (adjMaskTree.get v).testBit w then 1 else 0)
        0 38 = degTree.get v))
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
        0 38 := by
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

theorem degree_five_or_six (v : Vertex) : degree v = 5 ∨ degree v = 6 := by
  have hall : ∀ v : Vertex, degree v = 5 ∨ degree v = 6 := by
    refine forall_fin_of_allRange
      (fun v => decide (degTree.get v = 5 ∨ degTree.get v = 6)) _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table]
    exact of_decide_eq_true hk
  exact hall v

theorem degree_profile :
    (Finset.univ.filter fun v : Vertex => degree v = 5).card = 10 ∧
    (Finset.univ.filter fun v : Vertex => degree v = 6).card = 28 := by
  refine ⟨?_, ?_⟩
  · rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 5))
      (fun v => by simp [degree_eq_table])]
    decide
  · rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 6))
      (fun v => by simp [degree_eq_table])]
    decide

private lemma dual_cross_bound (v : Vertex) :
    17 * degree v ≤ 3 * neighborDegreeSum v := by
  have hall : ∀ v : Vertex, 17 * degree v ≤ 3 * neighborDegreeSum v := by
    refine forall_fin_of_allRange
      (fun v => decide (17 * degTree.get v ≤
        3 * sumRangeNat (fun w => if (adjMaskTree.get v).testBit w then degTree.get w else 0)
          0 38))
      _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table, neighborDegreeSum_eq_sum]
    exact of_decide_eq_true hk
  exact hall v

theorem dual_degree_lower_bound (v : Vertex) : (17 : ℚ) / 3 ≤ dualDegree v := by
  have hdeg_pos_nat : 0 < degree v := by
    have hdeg := degree_eq_table v
    have hpos : 0 < degTree.get v.val := by
      have hall : ∀ k : Vertex, 0 < degTree.get k.val := by
        refine forall_fin_of_allRange (fun k => decide (0 < degTree.get k)) _
          (fun _ h => of_decide_eq_true h) (by decide)
      exact hall v
    omega
  have hdeg_pos : (0 : ℚ) < (degree v : ℚ) := by exact_mod_cast hdeg_pos_nat
  have hnat : (17 : ℚ) * (degree v : ℚ) ≤ (3 : ℚ) * (neighborDegreeSum v : ℚ) := by
    exact_mod_cast dual_cross_bound v
  rw [dualDegree, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hdeg_pos]
  linarith

theorem dual_degree_attained : ∃ v : Vertex, dualDegree v = (17 : ℚ) / 3 := by
  refine ⟨(1 : Vertex), ?_⟩
  have hdeg : degree (1 : Vertex) = 6 := by
    rw [degree_eq_table]
    decide
  have hsum : neighborDegreeSum (1 : Vertex) = 34 := by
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
    ¬ HasPathAtMostTwo (0 : Vertex) 5 ∧ HasPathAtMostThree (0 : Vertex) 5 := by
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

end Wow284.Induced38

end

end Papers.wow284
