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

public import Papers.wow284.Induced42.CertificateDefinitions

/-!
# Exact finite structural and distance certificates for Induced42

Verifies the degree profile, minimum dual degree `6/1` (attained),
diameter at most three, explicit distance-three witness, and `D = Dcert` via
bitmask and balanced-tree reflection without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced42

open Wow284.FastEval

private def adjMaskTree : BTree ℕ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 586405642242 1172811284481)
        (.node 3 (.leaf 2269957324872) (.b2 3 141872332820 283744665640)))
      (.node 7
        (.b2 5 567489331280 1134978662436)
        (.node 8 (.leaf 1125415651584) (.b2 8 2233655624320 70338479360))))
    (.node 15
      (.node 12
        (.b2 10 414481123840 554151445632)
        (.node 13 (.leaf 688537018368) (.b2 13 1102200197120 2220506521600)))
      (.node 18
        (.node 16 (.leaf 43033640960) (.b2 16 343765192704 314071842816))
        (.node 19 (.leaf 627070074880) (.b2 19 1237027389440 2200250613760)))))
  (.node 31
    (.node 26
      (.node 23
        (.b2 21 19630522368 50602248)
        (.node 24 (.leaf 34095633) (.b2 24 5276706 14747712)))
      (.node 28
        (.b2 26 805865476 537985161)
        (.node 29 (.leaf 69210386) (.b2 29 201466400 12885955136))))
    (.node 36
      (.node 33
        (.b2 31 8592040965 1073891338)
        (.node 34 (.leaf 3221520528) (.b2 34 206160543904 137439117633)))
      (.node 39
        (.node 37 (.leaf 17180197382) (.b2 37 51540136968 3298535080976))
        (.node 40 (.leaf 2199023523873) (.b2 40 274878439618 824634786052)))))

private def degTree : BTree ℕ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2 (.b2 0 6 6) (.node 3 (.leaf 6) (.b2 3 6 6)))
      (.node 7 (.b2 5 6 6) (.node 8 (.leaf 6) (.b2 8 6 6))))
    (.node 15
      (.node 12 (.b2 10 6 6) (.node 13 (.leaf 6) (.b2 13 6 6)))
      (.node 18 (.node 16 (.leaf 6) (.b2 16 6 6)) (.node 19 (.leaf 6) (.b2 19 6 6)))))
  (.node 31
    (.node 26
      (.node 23 (.b2 21 6 6) (.node 24 (.leaf 6) (.b2 24 6 6)))
      (.node 28 (.b2 26 6 6) (.node 29 (.leaf 6) (.b2 29 6 6))))
    (.node 36
      (.node 33 (.b2 31 6 6) (.node 34 (.leaf 6) (.b2 34 6 6)))
      (.node 39 (.node 37 (.leaf 6) (.b2 37 6 6)) (.node 40 (.leaf 6) (.b2 40 6 6)))))

private def adj2MaskTree : BTree ℕ :=
  .node 21
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 4104843689983 2052423942143)
        (.node 3 (.leaf 4398021209983) (.b2 3 2748776939007 4294966237183)))
      (.node 7
        (.b2 5 4391603470079 4397643578367)
        (.node 8 (.leaf 4398021210107) (.b2 8 4391603470303 2748776939511))))
    (.node 15
      (.node 12
        (.b2 10 4397643579327 4294966239215)
        (.node 13 (.leaf 4398021214075) (.b2 13 4294966245359 4397643594687)))
      (.node 18
        (.node 16 (.leaf 2748776971767) (.b2 16 4391603535583 4398021341051))
        (.node 19 (.leaf 4397643840447) (.b2 19 4391603994335 4294967285743)))))
  (.node 31
    (.node 26
      (.node 23
        (.b2 21 2748779036151 4104847884286)
        (.node 24 (.leaf 4398029598587) (.b2 24 4398037987195 2052457496573)))
      (.node 28
        (.b2 26 4104910798846 4397777796031)
        (.node 29 (.leaf 4397912013759) (.b2 29 2052960813053 4105917431806))))
    (.node 36
      (.node 33
        (.b2 31 4393750953695 4395898437343)
        (.node 34 (.leaf 2061013876733) (.b2 34 4122023559166 4329325975535)))
      (.node 39
        (.node 37 (.leaf 4363685713903) (.b2 37 2189862895613 4379721596926))
        (.node 40 (.leaf 3298532752887) (.b2 40 3848288566775 4251447197693)))))

private lemma adjMask_lt : ∀ u : Vertex, adjMaskTree.get u.val < 2 ^ 42 := by
  refine forall_fin_of_allRange (fun u => decide (adjMaskTree.get u < 2 ^ 42)) _ ?_ (by decide)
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
        0 42 = degTree.get v))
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
        0 42 := by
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

theorem degree_six (v : Vertex) : degree v = 6 := by
  have hall : ∀ v : Vertex, degree v = 6 := by
    refine forall_fin_of_allRange (fun v => decide (degTree.get v = 6)) _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table]
    exact of_decide_eq_true hk
  exact hall v

theorem degree_positive (v : Vertex) : 0 < degree v := by
  have h := degree_six v
  omega

theorem degree_profile :
    (Finset.univ.filter fun v : Vertex => degree v = 6).card = 42 := by
  rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 6))
    (fun v => by simp [degree_eq_table])]
  decide

private lemma dual_cross_bound (v : Vertex) :
    6 * degree v ≤ 1 * neighborDegreeSum v := by
  have hall : ∀ v : Vertex, 6 * degree v ≤ 1 * neighborDegreeSum v := by
    refine forall_fin_of_allRange
      (fun v => decide (6 * degTree.get v ≤
        1 * sumRangeNat (fun w => if (adjMaskTree.get v).testBit w then degTree.get w else 0)
          0 42))
      _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table, neighborDegreeSum_eq_sum]
    exact of_decide_eq_true hk
  exact hall v

theorem dual_degree_lower_bound (v : Vertex) : (6 : ℚ) / 1 ≤ dualDegree v := by
  have hdeg_pos_nat : 0 < degree v := by
    have hdeg := degree_eq_table v
    have hpos : 0 < degTree.get v.val := by
      have hall : ∀ k : Vertex, 0 < degTree.get k.val := by
        refine forall_fin_of_allRange (fun k => decide (0 < degTree.get k)) _
          (fun _ h => of_decide_eq_true h) (by decide)
      exact hall v
    omega
  have hdeg_pos : (0 : ℚ) < (degree v : ℚ) := by exact_mod_cast hdeg_pos_nat
  have hnat : (6 : ℚ) * (degree v : ℚ) ≤ (1 : ℚ) * (neighborDegreeSum v : ℚ) := by
    exact_mod_cast dual_cross_bound v
  rw [dualDegree, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 1) hdeg_pos]
  linarith

theorem dual_degree_attained : ∃ v : Vertex, dualDegree v = (6 : ℚ) / 1 := by
  refine ⟨(0 : Vertex), ?_⟩
  have hdeg : degree (0 : Vertex) = 6 := by
    rw [degree_eq_table]
    decide
  have hsum : neighborDegreeSum (0 : Vertex) = 36 := by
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
    ¬ HasPathAtMostTwo (0 : Vertex) 22 ∧ HasPathAtMostThree (0 : Vertex) 22 := by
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

end Wow284.Induced42

end

end Papers.wow284
