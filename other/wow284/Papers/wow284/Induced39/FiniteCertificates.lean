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

public import Papers.wow284.Induced39.CertificateDefinitions

/-!
# Exact finite structural and distance certificates for Induced39

Verifies the degree profile, minimum dual degree `35/6` (attained),
diameter at most three, explicit distance-three witness, and `D = Dcert` via
bitmask and balanced-tree reflection without any `set_option` overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced39

open Wow284.FastEval

private def adjMaskTree : BTree ℕ :=
  .node 19
  (.node 9
    (.node 4
      (.b4 0 25906118658 35169239045 69818384394 139620515844)
      (.node 6
        (.b2 4 138783228192 277046362192)
        (.node 7 (.leaf 21516779680) (.b2 7 43017306432 69391614096))))
    (.node 14
      (.node 11
        (.b2 9 77347169280 138051324416)
        (.node 12 (.leaf 276086395904) (.b2 12 19596847104 38673584640)))
      (.node 16
        (.b2 14 36650123264 73283485696)
        (.node 17 (.leaf 146046877696) (.b2 17 275450757120 18325061632)))))
  (.node 29
    (.node 24
      (.node 21 (.b2 19 6326408 12652800) (.node 22 (.leaf 9052177) (.b2 22 1835554 3163204)))
      (.node 26
        (.b2 24 201400356 402784840)
        (.node 27 (.leaf 285475968) (.b2 27 50350337 100700178))))
    (.node 34
      (.node 31
        (.b2 29 6442583298 12885166100)
        (.node 32 (.leaf 9126826024) (.b2 32 1610653760 3221291649)))
      (.node 36
        (.b2 34 206158696513 412316885122)
        (.node 37 (.leaf 292057809668) (.b2 37 51539674136 103079348256)))))

private def degTree : BTree ℕ :=
  .node 19
  (.node 9
    (.node 4 (.b4 0 5 6 6 5) (.node 6 (.b2 4 6 6) (.node 7 (.leaf 6) (.b2 7 6 6))))
    (.node 14
      (.node 11 (.b2 9 6 6) (.node 12 (.leaf 6) (.b2 12 6 6)))
      (.node 16 (.b2 14 6 6) (.node 17 (.leaf 6) (.b2 17 6 6)))))
  (.node 29
    (.node 24
      (.node 21 (.b2 19 6 5) (.node 22 (.leaf 6) (.b2 22 6 6)))
      (.node 26 (.b2 24 6 6) (.node 27 (.leaf 5) (.b2 27 6 6))))
    (.node 34
      (.node 31 (.b2 29 6 6) (.node 32 (.leaf 6) (.b2 32 5 6)))
      (.node 36 (.b2 34 6 6) (.node 37 (.leaf 6) (.b2 37 6 5)))))

private def adj2MaskTree : BTree ℕ :=
  .node 19
  (.node 9
    (.node 4
      (.b4 0 270514748375 549755746239 549755678591 270514511614)
      (.node 6
        (.b2 4 549755796991 549755780094)
        (.node 7 (.leaf 549755746301) (.b2 7 549755678715 549755543543))))
    (.node 14
      (.node 11
        (.b2 9 549755797487 549755781086)
        (.node 12 (.leaf 549755748285) (.b2 12 549755682683 549755551479)))
      (.node 16
        (.b2 14 549755813359 549755812830)
        (.node 17 (.leaf 549755811773) (.b2 17 549755809659 549755805431)))))
  (.node 29
    (.node 24
      (.node 21
        (.b2 19 532022296575 235048796150)
        (.node 22 (.leaf 478821744639) (.b2 22 407887675391 266019536895)))
      (.node 26
        (.b2 24 532038549503 514321285119)
        (.node 27 (.leaf 199712833526) (.b2 27 408017698815 266279583743))))
    (.node 34
      (.node 31
        (.b2 29 532558643199 515361472511)
        (.node 32 (.leaf 480967131135) (.b2 32 137232383990 274601082879)))
      (.node 36
        (.b2 34 549201641471 548647469055)
        (.node 37 (.leaf 547539124223) (.b2 37 545322434559 536525930486)))))

private lemma adjMask_lt : ∀ u : Vertex, adjMaskTree.get u.val < 2 ^ 39 := by
  refine forall_fin_of_allRange (fun u => decide (adjMaskTree.get u < 2 ^ 39)) _ ?_ (by decide)
  intro u hu
  exact of_decide_eq_true hu

private lemma embed_hs_val (x : Vertex) :
    (Wow284.Induced40.embed (embed40 x)).val =
      (if x.val + 1 < 20 then x.val + 1 + 5 else x.val + 1 + 10) := by
  unfold Wow284.Induced40.embed embed40
  dsimp only
  split <;> rfl

private lemma adjacent_iff_bit (u v : Vertex) :
    Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
  have hall : ∀ u v : Vertex, Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
    refine forall_fin2_of_allRange
      (fun u v =>
        let f := fun v => if v + 1 < 20 then v + 1 + 5 else v + 1 + 10
        decide (Wow284.adjacentBool (f u) (f v) = (adjMaskTree.get u).testBit v))
      (fun u v => Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true) ?_ (by decide)
    intro u v h
    have heq :
        Wow284.adjacentBool ((fun v => if v + 1 < 20 then v + 1 + 5 else v + 1 + 10) u.val)
          ((fun v => if v + 1 < 20 then v + 1 + 5 else v + 1 + 10) v.val) =
          (adjMaskTree.get u.val).testBit v.val := of_decide_eq_true h
    rw [Adjacent, Wow284.Induced40.Adjacent, Wow284.adjacent_iff_bool,
      embed_hs_val u, embed_hs_val v, heq]
  exact hall u v

private lemma degree_eq_table (v : Vertex) : degree v = degTree.get v.val := by
  have hall : ∀ v : Vertex, degree v = degTree.get v.val := by
    refine forall_fin_of_allRange
      (fun v => decide (sumRangeNat (fun w => if (adjMaskTree.get v).testBit w then 1 else 0)
        0 39 = degTree.get v))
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
        0 39 := by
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

theorem degree_range (v : Vertex) : degree v = 5 ∨ degree v = 6 := by
  have hall : ∀ v : Vertex, degree v = 5 ∨ degree v = 6 := by
    refine forall_fin_of_allRange
      (fun v => decide (degTree.get v = 5 ∨ degTree.get v = 6)) _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table]
    exact of_decide_eq_true hk
  exact hall v

theorem degree_positive (v : Vertex) : 0 < degree v := by
  rcases degree_range v with h | h <;> omega

theorem degree_profile :
    (Finset.univ.filter fun v : Vertex => degree v = 5).card = 6 ∧
    (Finset.univ.filter fun v : Vertex => degree v = 6).card = 33 := by
  refine ⟨?_, ?_⟩
  · rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 5))
      (fun v => by simp [degree_eq_table])]
    decide
  · rw [card_filter_fin_eq_sumRangeNat _ (fun v => decide (degTree.get v = 6))
      (fun v => by simp [degree_eq_table])]
    decide

private lemma dual_cross_bound (v : Vertex) :
    35 * degree v ≤ 6 * neighborDegreeSum v := by
  have hall : ∀ v : Vertex, 35 * degree v ≤ 6 * neighborDegreeSum v := by
    refine forall_fin_of_allRange
      (fun v => decide (35 * degTree.get v ≤
        6 * sumRangeNat (fun w => if (adjMaskTree.get v).testBit w then degTree.get w else 0)
          0 39))
      _ ?_ (by decide)
    intro k hk
    rw [degree_eq_table, neighborDegreeSum_eq_sum]
    exact of_decide_eq_true hk
  exact hall v

theorem dual_degree_lower_bound (v : Vertex) : (35 : ℚ) / 6 ≤ dualDegree v := by
  have hdeg_pos_nat : 0 < degree v := by
    have hdeg := degree_eq_table v
    have hpos : 0 < degTree.get v.val := by
      have hall : ∀ k : Vertex, 0 < degTree.get k.val := by
        refine forall_fin_of_allRange (fun k => decide (0 < degTree.get k)) _
          (fun _ h => of_decide_eq_true h) (by decide)
      exact hall v
    omega
  have hdeg_pos : (0 : ℚ) < (degree v : ℚ) := by exact_mod_cast hdeg_pos_nat
  have hnat : (35 : ℚ) * (degree v : ℚ) ≤ (6 : ℚ) * (neighborDegreeSum v : ℚ) := by
    exact_mod_cast dual_cross_bound v
  rw [dualDegree, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 6) hdeg_pos]
  linarith

theorem dual_degree_attained : ∃ v : Vertex, dualDegree v = (35 : ℚ) / 6 := by
  refine ⟨(1 : Vertex), ?_⟩
  have hdeg : degree (1 : Vertex) = 6 := by
    rw [degree_eq_table]
    decide
  have hsum : neighborDegreeSum (1 : Vertex) = 35 := by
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

end Wow284.Induced39

end

end Papers.wow284
