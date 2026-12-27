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

public import Papers.wow284.Induced40.DiagonalizationDefinitions

/-!
# Structural and distance-matrix certificates for the 40-vertex graph

Verifies 6-regularity, diameter at most three, an explicit distance-three pair,
entrywise equality `D = Dcert`, and the diameter-three distance polynomial
`D = 3J + 3I - 2A - A^2` via bitmask and balanced-tree reflection.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40

open Matrix Wow284.FastEval

private def embedFn (v : ℕ) : ℕ :=
  if v < 20 then v + 5 else v + 10

private def adjMaskTree : BTree ℕ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 558482063378 51812237317)
        (.node 3 (.leaf 70338478090) (.b2 3 139636768788 279241031689)))
      (.node 7
        (.b2 5 277566456384 554092724384)
        (.node 8 (.leaf 43033559360) (.b2 8 86034612864 138783228192))))
    (.node 15
      (.node 12
        (.b2 10 154694338560 276102648832)
        (.node 13 (.leaf 552172791808) (.b2 13 39193694208 77347169280)))
      (.node 17
        (.b2 15 73300246528 146566971392)
        (.node 18 (.leaf 292093755392) (.b2 18 550901514240 36650123264)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 12652816 25305601)
        (.node 23 (.leaf 18104354) (.b2 23 3671108 6326408)))
      (.node 27
        (.b2 25 402800712 805569680)
        (.node 28 (.leaf 570951937) (.b2 28 100700674 201400356))))
    (.node 35
      (.node 32
        (.b2 30 12885166596 25770332200)
        (.node 33 (.leaf 18253652048) (.b2 33 3221307521 6442583298)))
      (.node 37
        (.b2 35 412317393026 824633770244)
        (.node 38 (.leaf 584115619336) (.b2 38 103079348272 206158696513)))))

private def adj2MaskTree : BTree ℕ :=
  .node 20
  (.node 10
    (.node 5
      (.node 2
        (.b2 0 1099511593951 1099511560127)
        (.node 3 (.leaf 1099511492479) (.b2 3 1099511357183 1099511086591)))
      (.node 7
        (.b2 5 1099511593982 1099511560189)
        (.node 8 (.leaf 1099511492603) (.b2 8 1099511357431 1099511087087))))
    (.node 15
      (.node 12
        (.b2 10 1099511594974 1099511562173)
        (.node 13 (.leaf 1099511496571) (.b2 13 1099511365367 1099511102959)))
      (.node 17
        (.b2 15 1099511626718 1099511625661)
        (.node 18 (.leaf 1099511623547) (.b2 18 1099511619319 1099511610863)))))
  (.node 30
    (.node 25
      (.node 22
        (.b2 20 1064044593151 1028577558527)
        (.node 23 (.leaf 957643489279) (.b2 23 815775350783 532039073791)))
      (.node 27
        (.b2 25 1064077099007 1028642570239)
        (.node 28 (.leaf 957773512703) (.b2 28 816035397631 532559167487))))
    (.node 35
      (.node 32
        (.b2 30 1065117286399 1030722945023)
        (.node 33 (.leaf 961934262271) (.b2 33 824356896767 549202165759)))
      (.node 37
        (.b2 35 1098403282943 1097294938111)
        (.node 38 (.leaf 1095078248447) (.b2 38 1090644869119 1081778110463)))))

private lemma adjMask_lt : ∀ u : Vertex, adjMaskTree.get u.val < 2 ^ 40 := by
  refine forall_fin_of_allRange (fun u => decide (adjMaskTree.get u < 2 ^ 40)) _ ?_ (by decide)
  intro u hu
  exact of_decide_eq_true hu

private lemma adjacent_iff_bit (u v : Vertex) :
    Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
  have hall : ∀ u v : Vertex, Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true := by
    refine forall_fin2_of_allRange
      (fun u v => decide (Wow284.adjacentBool (embedFn u) (embedFn v) =
        (adjMaskTree.get u).testBit v))
      (fun u v => Adjacent u v ↔ (adjMaskTree.get u.val).testBit v.val = true) ?_ (by decide)
    intro u v h
    have heq : Wow284.adjacentBool (embedFn u.val) (embedFn v.val) =
        (adjMaskTree.get u.val).testBit v.val := of_decide_eq_true h
    have hem : ∀ x : Vertex, (embed x).val = embedFn x.val := by
      intro x
      unfold embed embedFn
      split <;> rfl
    rw [Adjacent, Wow284.adjacent_iff_bool, hem u, hem v, heq]
  exact hall u v

theorem degree_six : ∀ v : Vertex, degree v = 6 := by
  refine forall_fin_of_allRange
    (fun v => decide (sumRangeNat (fun w =>
      if (adjMaskTree.get v).testBit w then 1 else 0) 0 40 = 6))
    (fun v => degree v = 6) ?_ (by decide)
  intro v hv
  rw [degree, neighbors,
    card_filter_fin_eq_sumRangeNat (Adjacent v) (fun w => (adjMaskTree.get v.val).testBit w)
      (adjacent_iff_bit v)]
  exact of_decide_eq_true hv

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

private def adjIntFn (u v : ℕ) : ℤ :=
  if (adjMaskTree.get u).testBit v then 1 else 0

private lemma A_eq_ofNatFun : A = ofNatFun (n := 40) adjIntFn := by
  ext u v
  simp only [A, ofNatFun, adjIntFn]
  by_cases h : Adjacent u v
  · have hb : (adjMaskTree.get u.val).testBit v.val = true := (adjacent_iff_bit u v).mp h
    simp [h, hb]
  · have hb : (adjMaskTree.get u.val).testBit v.val = false := by
      cases hc : (adjMaskTree.get u.val).testBit v.val
      · rfl
      · exact False.elim (h ((adjacent_iff_bit u v).mpr hc))
    simp [h, hb]

private def polyRhsFn (u v : ℕ) : ℤ :=
  3 + (if u = v then 3 else 0) - 2 * adjIntFn u v -
    sumRangeInt (fun w => adjIntFn u w * adjIntFn w v) 0 40

theorem distance_polynomial :
    D = (3 : ℤ) • J + (3 : ℤ) • (1 : Matrix Vertex Vertex ℤ)
      - (2 : ℤ) • A - A * A := by
  rw [semantic_distance_eq_Dcert]
  have hall : ∀ u v : Vertex, DcertTree.get2 u.val v.val = polyRhsFn u.val v.val := by
    refine forall_fin2_of_allRange
      (fun u v => decide (DcertTree.get2 u v = polyRhsFn u v))
      _ (fun _ _ h => of_decide_eq_true h) (by decide)
  ext u v
  rw [Dcert, ofNatFun, hall u v, A_eq_ofNatFun]
  simp only [polyRhsFn, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    J, Matrix.one_apply, Fin.ext_iff]
  rw [mul_apply_ofNatFun adjIntFn adjIntFn u v]
  simp only [ofNatFun]
  split_ifs <;> ring

end Wow284.Induced40

end

end Papers.wow284
