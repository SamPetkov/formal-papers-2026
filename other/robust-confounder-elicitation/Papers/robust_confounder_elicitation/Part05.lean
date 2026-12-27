module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp
Thresholds and Adaptive Query Complexity",
Hexagon 2612.01047v1 (30 November 2026), https://hexagonmath.org/2612.01047v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/robust-confounder-elicitation-lean/tree/3bfe0a146ccdf52894b899235501ee806be6f5c8
-/

public import Papers.robust_confounder_elicitation.Part04

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 5)

Part 5 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section ImpossibilityFamilies
section ChainFamily
variable {n : ℕ} (X Y : Fin n)

/-- Exact characterization of confounding arcs in `chainDAG S` (L4.1 core). -/
lemma chainDAG_hasConfoundingArc_iff {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    {A B : Fin n} (hAB : A ≠ B) (T : Finset (Fin n)) :
    HasConfoundingArc (chainDAG X Y hXY S hS) A B T ↔
      ChainPairOpen X Y S A B T ∧ ∃ z ∈ S, z ∉ T := by
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  -- Helper: from `inl X`, any forward path avoiding `Obs` has length 0 (target = `X`) OR
  -- first edge is `X → Y` (so `Y ∉ Obs` and continues from `Y`).
  have hfromX : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin 0)},
      DirPathAvoid (chainDAG X Y hXY S hS).edge Obs (Sum.inl X) (Sum.inl t) →
      t = Y ∨ (Sum.inl Y ∉ Obs ∧
        DirPathAvoid (chainDAG X Y hXY S hS).edge Obs (Sum.inl Y) (Sum.inl t)) := by
    intro t Obs ⟨w, hlw, hfw, _, hiw⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr i => exact Fin.elim0 i
      | inl m₁ =>
        have hmY : m₁ = Y := by
          rcases hfw.1 with ⟨_, rfl⟩ | ⟨hXS', _⟩ | ⟨hXY', _⟩ | hnext
          · rfl
          · exact absurd hXS' hXS
          · exact absurd hXY' hXY
          · exact absurd (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1).1 (by simp)
        subst hmY
        cases rest with
        | nil => exact Or.inl rfl
        | cons h' r' => exact Or.inr ⟨hiw.1, .cons h' r', Nat.succ_pos _, hfw.2, hiw.1, hiw.2⟩
  -- Helper: from `inl Y`, any forward path reaches some `t ∈ chainRem X Y S` with `∀ u < t, inl u
  -- ∉ Obs`.
  have hfromY : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin 0)},
      DirPathAvoid (chainDAG X Y hXY S hS).edge Obs (Sum.inl Y) (Sum.inl t) →
      t ∈ chainRem X Y S ∧ (∀ u ∈ chainRem X Y S, u < t → Sum.inl u ∉ Obs) := by
    intro t Obs hdp
    rcases hdp with ⟨w, hlw, hfw, hYav, hiw⟩
    have ht_rem : t ∈ chainRem X Y S := by
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr i => exact Fin.elim0 i
        | inl m₁ =>
          have hm_rem : m₁ ∈ chainRem X Y S := by
            rcases hfw.1 with ⟨hYX, _⟩ | ⟨hYS', _⟩ | ⟨_, hmin⟩ | hnext
            · exact absurd hYX.symm hXY
            · exact absurd hYS' hYS
            · exact hmin.1
            · exact absurd (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1).2 (by simp)
          have htopo_lt : 3 < (chainDAG X Y hXY S hS).topo (Sum.inl t) := by
            have h1 := (chainDAG X Y hXY S hS).acyclic _ _ hfw.1
            have h2 :=
              reaches_topo_le (chainDAG X Y hXY S hS).acyclic (DAGWalk.allFwd_reaches hfw.2)
            have hYt : (chainDAG X Y hXY S hS).topo (Sum.inl Y) = 3 := by
              simp [chainDAG, hYS, hXY.symm]
            omega
          by_cases htS : t ∈ S
          · simp [chainDAG, htS] at htopo_lt
          · by_cases htX : t = X
            · subst htX; simp [chainDAG, hXS] at htopo_lt
            · by_cases htY : t = Y
              · subst htY; simp [chainDAG, hYS, hXY.symm] at htopo_lt
              · exact Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨htX, htY⟩, htS⟩
    refine ⟨ht_rem, fun u hu hut huObs => ?_⟩
    exact chain_no_jump X Y u hu huObs (Or.inl rfl) ht_rem hut ⟨w, hlw, hfw, hYav, hiw⟩
  constructor
  · intro harc
    rcases confoundingArc_exists_branch_peak (chainDAG X Y hXY S hS) hAB harc with
      ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
    cases c with
    | inr i => exact Fin.elim0 i
    | inl z =>
      cases a₁ with
      | inr i => exact Fin.elim0 i
      | inl va =>
        cases b₁ with
        | inr i => exact Fin.elim0 i
        | inl vb =>
          have hne_v : va ≠ vb := fun h => hab₁ (congrArg Sum.inl h)
          have hzS : z ∈ S := by
            by_contra hznot
            rcases hca with ⟨rfl, rfl⟩ | ⟨hz', _⟩ | ⟨rfl, hmin_a⟩ | hnext_a
            · rcases hcb with ⟨_, rfl⟩ | ⟨hz', _⟩ | ⟨hXY', _⟩ | hnext_b
              · exact hne_v rfl
              · exact hznot hz'
              · exact hXY hXY'
              · exact (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext_b.1).1).1 rfl
            · exact hznot hz'
            · rcases hcb with ⟨hYX, _⟩ | ⟨hz', _⟩ | ⟨_, hmin_b⟩ | hnext_b
              · exact hXY hYX.symm
              · exact hznot hz'
              · exact hne_v (le_antisymm (hmin_a.2 vb hmin_b.1) (hmin_b.2 va hmin_a.1))
              · exact (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext_b.1).1).2 rfl
            · have hzO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext_a.1).1
              rcases hcb with ⟨hzX, _⟩ | ⟨hz', _⟩ | ⟨hzY, _⟩ | hnext_b
              · exact hzO.1 hzX
              · exact hznot hz'
              · exact hzO.2 hzY
              · exact hne_v (le_antisymm (hnext_a.2.2.2 vb hnext_b.2.1 hnext_b.2.2.1)
                  (hnext_b.2.2.2 va hnext_a.2.1 hnext_a.2.2.1))
          have hzT : z ∉ T :=
            fun h => hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
          have hva_XY : va = X ∨ va = Y := by
            rcases hca with ⟨hX, _⟩ | ⟨_, h⟩ | ⟨hY, _⟩ | hnext
            · exact absurd (hX ▸ hzS) hXS
            · exact h
            · exact absurd (hY ▸ hzS) hYS
            · exact absurd hzS (Finset.mem_sdiff.mp hnext.1).2
          have hvb_XY : vb = X ∨ vb = Y := by
            rcases hcb with ⟨hX, _⟩ | ⟨_, h⟩ | ⟨hY, _⟩ | hnext
            · exact absurd (hX ▸ hzS) hXS
            · exact h
            · exact absurd (hY ▸ hzS) hYS
            · exact absurd hzS (Finset.mem_sdiff.mp hnext.1).2
          -- Case analysis on `(va, vb) = (X, Y)` vs `(Y, X)`
          have hcheck : ∀ {P Q : Fin n}, P ≠ Q →
              (Sum.inl X = (Sum.inl P : Fin n ⊕ Fin 0) ∨
                DirPathAvoid (chainDAG X Y hXY S hS).edge (obsSet (insert P (insert Q T)))
                  (Sum.inl X) (Sum.inl P)) →
              (Sum.inl Y = (Sum.inl Q : Fin n ⊕ Fin 0) ∨
                DirPathAvoid (chainDAG X Y hXY S hS).edge (obsSet (insert P (insert Q T)))
                  (Sum.inl Y) (Sum.inl Q)) →
              P = X ∧ (Q = Y ∨
                (Q ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < Q → u ∉ T)) := by
            intro P Q hPQ hXP hYQ
            rcases hXP with hPX | hXP_dp
            · have hPX' : P = X := (Sum.inl.inj hPX).symm
              subst P
              refine ⟨rfl, ?_⟩
              rcases hYQ with hQY | hYQ_dp
              · exact Or.inl (Sum.inl.inj hQY).symm
              · have hYnotObs : (Sum.inl Y : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) :=
                  hYQ_dp.choose_spec.2.2.1
                have hYT : Y ∉ T :=
                  fun h => hYnotObs
                  (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
                rcases hfromY hYQ_dp with ⟨hQrem, hQprev⟩
                exact Or.inr ⟨hQrem, hYT, fun u hu huQ huT =>
                  hQprev u hu huQ
                    (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huT)))⟩
            · -- Cannot have both `X → Y ↝ P` and `Y ↝ Q`: would violate `chain_no_jump`!
              exfalso
              rcases hfromX hXP_dp with hPY | ⟨hYav, hYP_dp⟩
              · subst P
                rcases hYQ with hQY | hYQ_dp
                · exact hPQ (Sum.inl.inj hQY)
                · exact hYQ_dp.choose_spec.2.2.1 (mem_obsSet.mpr (Finset.mem_insert_self Y _))
              · rcases hYQ with hQY | hYQ_dp
                · have hQY' : Q = Y := (Sum.inl.inj hQY).symm
                  subst Q
                  exact hYav
                    (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self Y T)))
                · rcases hfromY hYP_dp with ⟨hPrem, hPprev⟩
                  rcases hfromY hYQ_dp with ⟨hQrem, hQprev⟩
                  rcases lt_or_gt_of_ne hPQ with hlt | hgt
                  · exact hQprev P hPrem hlt (mem_obsSet.mpr (Finset.mem_insert_self P _))
                  · exact hPprev Q hQrem hgt
                      (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self Q _)))
          refine ⟨?_, z, hzS, hzT⟩
          rcases hva_XY with rfl | rfl <;> rcases hvb_XY with rfl | rfl
          · exact absurd rfl hne_v
          · exact Or.inl (hcheck hAB ha_path hb_path)
          · have hcomm : insert A (insert B T) = insert B (insert A T) := Finset.insert_comm A B T
            rw [hcomm] at ha_path hb_path
            exact Or.inr (hcheck hAB.symm hb_path ha_path)
          · exact absurd rfl hne_v
  · rintro ⟨hopen, z, hzS, hzT⟩
    -- Helper to construct `HasConfoundingArc G P Q T` when `P = X` and `Q = Y ∨ Q ∈ rem`
    have hbuild : ∀ {P Q : Fin n}, P = X →
        (Q = Y ∨ (Q ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < Q → u ∉ T)) →
        HasConfoundingArc (chainDAG X Y hXY S hS) P Q T := by
      intro P Q hPX hQ
      subst P
      have hz_av : (Sum.inl z : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) := by
        intro hmem
        have h' := mem_obsSet.mp hmem
        simp only [Finset.mem_insert] at h'
        rcases h' with rfl | rfl | hzT'
        · exact hXS hzS
        · rcases hQ with rfl | ⟨hQrem, _, _⟩
          · exact hYS hzS
          · exact (Finset.mem_sdiff.mp hQrem).2 hzS
        · exact hzT hzT'
      have hzX : (chainDAG X Y hXY S hS).edge (Sum.inl z) (Sum.inl X) :=
        Or.inr (Or.inl ⟨hzS, Or.inl rfl⟩)
      have hzY : (chainDAG X Y hXY S hS).edge (Sum.inl z) (Sum.inl Y) :=
        Or.inr (Or.inl ⟨hzS, Or.inr rfl⟩)
      have hX_path :
        DirPathAvoid (chainDAG X Y hXY S hS).edge (obsSet (insert X (insert Q T))) (Sum.inl z)
        (Sum.inl X) :=
        ⟨.cons (Or.inl hzX) .nil, Nat.succ_pos 0, ⟨hzX, trivial⟩, hz_av, trivial⟩
      refine ⟨Sum.inl z, hX_path, ?_⟩
      rcases hQ with hQY | ⟨hQrem, hYT, hQprev⟩
      · subst Q
        exact ⟨.cons (Or.inl hzY) .nil, Nat.succ_pos 0, ⟨hzY, trivial⟩, hz_av, trivial⟩
      · have hQ_neY : Q ≠ Y := (mem_otherVerts.mp (Finset.mem_sdiff.mp hQrem).1).2
        have hY_av : (Sum.inl Y : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) := by
          intro hmem
          have h' := mem_obsSet.mp hmem
          simp only [Finset.mem_insert] at h'
          rcases h' with hYX | hYQ | hYT'
          · exact hXY hYX.symm
          · exact hQ_neY hYQ.symm
          · exact hYT hYT'
        have hprev_av : ∀ u ∈ chainRem X Y S, u < Q →
          (Sum.inl u : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) := by
          intro u hu huQ hmem
          have h' := mem_obsSet.mp hmem
          simp only [Finset.mem_insert] at h'
          rcases h' with rfl | rfl | huT
          · exact (mem_otherVerts.mp (Finset.mem_sdiff.mp hu).1).1 rfl
          · exact lt_irrefl _ huQ
          · exact hQprev u hu huQ huT
        rcases chain_reaches_rem_avoid X Y (hXY := hXY) (hS := hS) hQrem hY_av hprev_av with
          ⟨wp, hlp, hfp, _, hip⟩
        refine ⟨.cons (Or.inl hzY) wp, Nat.succ_pos _, ⟨hzY, hfp⟩, hz_av, ?_⟩
        cases wp with
        | nil => exact absurd hlp (Nat.lt_irrefl 0)
        | cons _ _ => exact ⟨hY_av, hip⟩
    rcases hopen with ⟨hAX, hB⟩ | ⟨hBX, hA⟩
    · exact hbuild hAX hB
    · rw [hasConfoundingArc_symm]; exact hbuild hBX hA

/-- Lemma L4.1(2): `A(X, Y; chainDAG S) = {S}`. -/
lemma chainDAG_valid_iff {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    (S' : Finset (Fin n)) :
    IsValidAdjSet (chainDAG X Y hXY S hS) X Y S' ↔ S' = S := by
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  constructor
  · intro hvalid
    apply Finset.Subset.antisymm
    · -- `S' ⊆ S`: every `v ∈ rem S` lies in `forb(X, Y)` (since `Y ∈ cn` and `Y ↝ v`).
      intro v hv
      have hvO : v ∈ otherVerts X Y := mem_otherVerts.mpr
        ⟨fun h => hvalid.1 (h ▸ hv), fun h => hvalid.2.1 (h ▸ hv)⟩
      by_contra hvnotS
      have hvrem : v ∈ chainRem X Y S := Finset.mem_sdiff.mpr ⟨hvO, hvnotS⟩
      have hYcn : (Sum.inl Y : Fin n ⊕ Fin 0) ∈ cn (chainDAG X Y hXY S hS) X Y :=
        ⟨fun h => hXY (Sum.inl.inj h).symm,
         Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
         Relation.ReflTransGen.refl⟩
      rcases chain_reaches_rem_avoid X Y (hXY := hXY) (hS := hS) (Avoid := ∅) hvrem (by simp) (by
        simp) with
        ⟨wp, _, hfp, _, _⟩
      exact hvalid.2.2.1 v hv ⟨Sum.inl Y, hYcn, DAGWalk.allFwd_reaches hfp⟩
    · -- `S ⊆ S'`: each `z ∈ S` forms `X ← z → Y` in `pbdRel`.
      intro z hz
      by_contra hznot
      have hzX_pbd : pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl z) (Sum.inl X) :=
        ⟨Or.inr (Or.inl ⟨hz, Or.inl rfl⟩), fun h => hXS (Sum.inl.inj h.1 ▸ hz)⟩
      have hzY_pbd : pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl z) (Sum.inl Y) :=
        ⟨Or.inr (Or.inl ⟨hz, Or.inr rfl⟩), fun h => hXS (Sum.inl.inj h.1 ▸ hz)⟩
      let w : DAGWalk (pbdRel (chainDAG X Y hXY S hS) X Y) (Sum.inl X) (Sum.inl Y) :=
        .cons (Or.inr hzX_pbd) (.cons (Or.inl hzY_pbd) .nil)
      have hsimp : w.IsSimple := by
        have hzX : z ≠ X := fun h => hXS (h ▸ hz)
        have hzY : z ≠ Y := fun h => hYS (h ▸ hz)
        simp [w, DAGWalk.IsSimple, DAGWalk.support, hzY, hXY, hzX.symm]
      have hopen : IsAncOpen (pbdRel (chainDAG X Y hXY S hS) X Y) (obsSet S') w := by
        dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
        have hnc : ¬ (pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl X) (Sum.inl z) ∧
            pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl Y) (Sum.inl z)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) hzX_pbd hc.1
        rw [ite_eq_right hnc]
        exact ⟨by simp [obsSet, hznot], trivial⟩
      exact hvalid.2.2.2 w hsimp hopen
  · intro hEq
    subst S'
    have hndesc : ∀ v ∈ S, v ∉ descXY (chainDAG X Y hXY S hS) X Y := by
      intro v hv hdv
      rw [chainDAG_descXY] at hdv
      rcases hdv with rfl | rfl | hvrem
      · exact hXS hv
      · exact hYS hv
      · exact (Finset.mem_sdiff.mp hvrem).2 hv
    rw [district_criterion _ hXY (chainDAG_no_Y_to_X X Y hXY S hS) hndesc]
    intro hreach
    rcases Relation.ReflTransGen.cases_head hreach with hXY' | ⟨v, hde, _⟩
    · exact hXY hXY'
    · rcases (chainDAG_hasConfoundingArc_iff X Y hde.2.2.1 _).mp hde.2.2.2 with ⟨_, z, hzS, hznot⟩
      apply hznot
      have hneX : z ≠ X := fun h => hXS (h ▸ hzS)
      have hneY : z ≠ Y := fun h => hYS (h ▸ hzS)
      -- Wait: `z` could equal `v`! If `z = v`, then `v ∈ S`, which makes `ChainPairOpen X v ...`
      -- FALSE!
      -- Let's use `ChainPairOpen` to get `v = Y ∨ v ∈ rem S`, hence `v ∉ S`!
      rcases (chainDAG_hasConfoundingArc_iff X Y hde.2.2.1 _).mp hde.2.2.2 with ⟨hopen, _⟩
      have hv_notS : v ∉ S := by
        rcases hopen with ⟨_, rfl | ⟨hvrem, _, _⟩⟩ | ⟨hvX, _⟩
        · exact hYS
        · exact (Finset.mem_sdiff.mp hvrem).2
        · exact hvX ▸ hXS
      exact Finset.mem_erase.mpr ⟨fun h => hv_notS (h ▸ hzS),
        Finset.mem_erase.mpr ⟨hneX, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)⟩⟩

/-- Lemma L4.1(3): Every query on `chainDAG S` has `|L*(q)| = 1` with unique set `P* ⊆ S`. -/
lemma chainDAG_minPrimarySets {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    (q : Query n) :
    ∃ P : Finset (Fin n), P ⊆ S ∧ MinPrimarySets (chainDAG X Y hXY S hS) X Y q = {P} := by
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  -- Any admissible `C` is disjoint from `{X, Y} ∪ rem S`, so `ChainPairOpen` is invariant under
  -- `q.cond ∪ C`!
  have hopen_inv : ∀ C : Finset (Fin n),
      Disjoint C
        (insert q.pair.fst (insert q.pair.snd (q.cond ∪ descXY (chainDAG X Y hXY S hS) X Y))) →
      (ChainPairOpen X Y S q.pair.fst q.pair.snd (q.cond ∪ C) ↔
        ChainPairOpen X Y S q.pair.fst q.pair.snd q.cond) := by
    intro C hdisj
    have hC_noDesc : ∀ v : Fin n, v = Y ∨ v ∈ chainRem X Y S → v ∉ C := by
      intro v hv hvC
      have hdv : v ∈ descXY (chainDAG X Y hXY S hS) X Y :=
        (chainDAG_descXY X Y v).mpr (Or.inr hv)
      exact Finset.disjoint_left.mp hdisj hvC
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hdv)))
    have hY_iff : Y ∉ q.cond ∪ C ↔ Y ∉ q.cond := by
      simp [Finset.mem_union, hC_noDesc Y (Or.inl rfl)]
    have hrem_iff : ∀ u ∈ chainRem X Y S, (u ∉ q.cond ∪ C ↔ u ∉ q.cond) := fun u hu => by
      simp [Finset.mem_union, hC_noDesc u (Or.inr hu)]
    unfold ChainPairOpen
    constructor
    · rintro (⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩ | ⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩)
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1,
          Or.inr ⟨hr, hY_iff.mp hYT, fun u hu huB => (hrem_iff u hu).mp (hpr u hu huB)⟩⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1,
          Or.inr ⟨hr, hY_iff.mp hYT, fun u hu huA => (hrem_iff u hu).mp (hpr u hu huA)⟩⟩
    · rintro (⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩ | ⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩)
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1,
          Or.inr ⟨hr, hY_iff.mpr hYT, fun u hu huB => (hrem_iff u hu).mpr (hpr u hu huB)⟩⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1,
          Or.inr ⟨hr, hY_iff.mpr hYT, fun u hu huA => (hrem_iff u hu).mpr (hpr u hu huA)⟩⟩
  by_cases hop : ChainPairOpen X Y S q.pair.fst q.pair.snd q.cond
  · -- Unique minimal blocker is `P := S \ q.cond`
    set P := S \ q.cond
    refine ⟨P, Finset.sdiff_subset, ?_⟩
    have hP_not_ends : q.pair.fst ∉ S ∧ q.pair.snd ∉ S := by
      rcases hop with ⟨rfl, rfl | ⟨hr, _, _⟩⟩ | ⟨rfl, rfl | ⟨hr, _, _⟩⟩
      · exact ⟨hXS, hYS⟩
      · exact ⟨hXS, (Finset.mem_sdiff.mp hr).2⟩
      · exact ⟨hYS, hXS⟩
      · exact ⟨(Finset.mem_sdiff.mp hr).2, hXS⟩
    have hP_adm : IsAdmissibleBlocker (chainDAG X Y hXY S hS) X Y q P := by
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv hbad
        rw [Finset.mem_sdiff] at hv
        simp only [Finset.mem_insert, Finset.mem_union] at hbad
        rcases hbad with rfl | rfl | hvT | hdv
        · exact hP_not_ends.1 hv.1
        · exact hP_not_ends.2 hv.1
        · exact hv.2 hvT
        · rw [chainDAG_descXY] at hdv
          rcases hdv with rfl | rfl | hvrem
          · exact hXS hv.1
          · exact hYS hv.1
          · exact (Finset.mem_sdiff.mp hvrem).2 hv.1
      · rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt)]
        rintro ⟨_, z, hzS, hznot⟩
        apply hznot
        by_cases hzT : z ∈ q.cond
        · exact Finset.mem_union_left _ hzT
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzS, hzT⟩)
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨hC_adm, hC_min⟩
      have hP_sub_C : P ⊆ C := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        by_contra hzC
        apply hC_adm.2
        rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt)]
        exact ⟨(hopen_inv C hC_adm.1).mpr hop, z, hz.1, by simp [hz.2, hzC]⟩
      by_contra hne
      exact hC_min P (Finset.ssubset_iff_subset_ne.mpr ⟨hP_sub_C, Ne.symm hne⟩) hP_adm
    · rintro rfl
      refine ⟨hP_adm, fun C' hss hC' => ?_⟩
      have hP_sub : P ⊆ C' := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        by_contra hzC'
        apply hC'.2
        rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt)]
        exact ⟨(hopen_inv C' hC'.1).mpr hop, z, hz.1, by simp [hz.2, hzC']⟩
      exact hss.2 hP_sub
  · -- `∅` is admissible blocking, so `MinPrimarySets = {∅}`
    refine ⟨∅, Finset.empty_subset S, ?_⟩
    have h0_adm : IsAdmissibleBlocker (chainDAG X Y hXY S hS) X Y q ∅ := by
      refine ⟨Finset.disjoint_empty_left _, ?_⟩
      rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt), Finset.union_empty]
      exact fun h => hop h.1
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmin⟩
      by_contra hne
      exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0_adm
    · rintro rfl
      exact ⟨h0_adm, fun C' hss => absurd hss (Finset.not_ssubset_empty C')⟩

/-- Lemma L4.1(2,4) for `unadjChainDAG`: `A = ∅` and `|L*(q)| ≤ 1` for every query `q`. -/
lemma unadjChainDAG_not_adjustable (hXY : X ≠ Y) :
    ¬ ∃ S : Finset (Fin n), IsValidAdjSet (unadjChainDAG X Y hXY) X Y S := by
  rintro ⟨S, hS⟩
  have h0X : pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inr 0) (Sum.inl X) :=
    ⟨Or.inl rfl, fun h => by cases h.1⟩
  have h0Y : pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inr 0) (Sum.inl Y) :=
    ⟨Or.inr rfl, fun h => by cases h.1⟩
  let w : DAGWalk (pbdRel (unadjChainDAG X Y hXY) X Y) (Sum.inl X) (Sum.inl Y) :=
    .cons (Or.inr h0X) (.cons (Or.inl h0Y) .nil)
  have hsimp : w.IsSimple := by
    simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY]
  have hopen : IsAncOpen (pbdRel (unadjChainDAG X Y hXY) X Y) (obsSet S) w := by
    dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
    have hnc : ¬ (pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inl X) (Sum.inr 0) ∧
        pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inl Y) (Sum.inr 0)) :=
      fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) h0X hc.1
    rw [ite_eq_right hnc]
    exact ⟨inr_not_mem_obsSet, trivial⟩
  exact hS.2.2.2 w hsimp hopen

lemma unadjChainDAG_minPrimarySets_card_le_one (hXY : X ≠ Y) (q : Query n) :
    (MinPrimarySets (unadjChainDAG X Y hXY) X Y q).card ≤ 1 := by
  -- Every observed vertex in `unadjChainDAG` lies in `descXY`!
  -- Wait: `X → Y → w₁ → ... → w_{n-2}`, so EVERY `v : Fin n` is in `descXY (unadjChainDAG X Y
  -- hXY) X Y`!
  -- Therefore the ONLY admissible candidate `C` is `C = ∅`, so `MinPrimarySets ⊆ {∅}`!
  have hall_desc : ∀ v : Fin n, v ∈ descXY (unadjChainDAG X Y hXY) X Y := by
    intro v
    rw [mem_descXY]
    by_cases hvX : v = X
    · subst hvX; exact Or.inl Relation.ReflTransGen.refl
    · by_cases hvY : v = Y
      · subst hvY; exact Or.inr Relation.ReflTransGen.refl
      · have hvrem : v ∈ chainRem X Y ∅ :=
          Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨hvX, hvY⟩, by simp⟩
        rcases chain_reaches_rem_avoid X Y (hXY := hXY) (S := ∅) (hS := Finset.empty_subset _)
          (Avoid := ∅) hvrem (by simp) (by simp) with ⟨wp, _, hfp, _, _⟩
        have hreach0 := DAGWalk.allFwd_reaches hfp
        -- Lift `chainDAG ∅` edges to `unadjChainDAG` observed edges!
        have hlift : ∀ {u w : Fin n},
            Reaches (chainDAG X Y hXY ∅ (Finset.empty_subset _)).edge (Sum.inl u) (Sum.inl w) →
            Reaches (unadjChainDAG X Y hXY).edge (Sum.inl u) (Sum.inl w) := by
          intro u w hr
          suffices ∀ {a b : Fin n ⊕ Fin 0},
              Reaches (chainDAG X Y hXY ∅ (Finset.empty_subset _)).edge a b →
              Reaches (unadjChainDAG X Y hXY).edge (Sum.map id Fin.elim0 a)
                (Sum.map id Fin.elim0 b) from
            this hr
          intro a b hr'
          induction hr' with
          | refl => exact Relation.ReflTransGen.refl
          | @tail x y _ hst ih =>
            apply ih.tail
            cases x with
            | inr i => exact Fin.elim0 i
            | inl ux =>
              cases y with
              | inr j => exact Fin.elim0 j
              | inl uy =>
                rcases hst with h1 | ⟨hmem, _⟩ | h3 | h4
                · exact Or.inl h1
                · simp at hmem
                · exact Or.inr (Or.inl h3)
                · exact Or.inr (Or.inr h4)
        exact Or.inr (hlift hreach0)
  have hsub : MinPrimarySets (unadjChainDAG X Y hXY) X Y q ⊆ {∅} := by
    intro C hC
    rw [Finset.mem_singleton]
    have hdisj := ((mem_minPrimarySets _ X Y).mp hC).1.1
    apply Finset.eq_empty_of_forall_notMem
    intro v hvC
    exact Finset.disjoint_left.mp hdisj hvC
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hall_desc v))))
  calc (MinPrimarySets (unadjChainDAG X Y hXY) X Y q).card
      ≤ ({∅} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton ∅

end ChainFamily

/-! ### Theorem A: Sharp Model (ii) `δ ≥ 1` Impossibility & Exact `n = 2` Split -/

/-- Exact subset count `K(n, δ) = ∑_{r ≤ min(⌊δ⌋, n - 2)} C(n - 2, r)` for Interp. A lower bound. -/
noncomputable def subsetBallCard (n : ℕ) (δ : ℝ) : ℕ :=
  ∑ r ∈ Finset.range (min (Nat.floor δ) (n - 2) + 1), (n - 2).choose r

lemma subsetBallCard_ge {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 1 ≤ δ) :
    n - 1 ≤ subsetBallCard n δ := by
  unfold subsetBallCard
  have hfl : 1 ≤ Nat.floor δ := Nat.le_floor (by exact_mod_cast hδ)
  have hmin : 1 ≤ min (Nat.floor δ) (n - 2) := le_min hfl (by omega)
  have hsub : Finset.range 2 ⊆ Finset.range (min (Nat.floor δ) (n - 2) + 1) :=
    Finset.range_mono (by omega)
  have h2 : ∑ r ∈ Finset.range 2, (n - 2).choose r = n - 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right]
    omega
  calc n - 1 = ∑ r ∈ Finset.range 2, (n - 2).choose r := h2.symm
    _ ≤ ∑ r ∈ Finset.range (min (Nat.floor δ) (n - 2) + 1), (n - 2).choose r :=
      Finset.sum_le_sum_of_subset (f := fun r => (n - 2).choose r) hsub

open Classical in
/-- Theorem A(1a): Model (ii-det) & (ii-prob) impossibility for `δ ≥ 1` under Interp. B
(`familySet`),
for ALL `n ≥ 2` (exact `η ≥ 1 - 1 / (2^(n-2) + 1)`, matching Prop B0!). -/
theorem model2_delta_ge_one_familySet {n : ℕ} (_hn : 2 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)
    {δ η : ℝ} (hδ : 1 ≤ δ) {B : ℕ}
    (hach : AchievableModel2Det .familySet n X Y δ η B) :
    1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η := by
  rcases hach with ⟨π, hπ⟩
  -- Constant kernel returning `∅` on every query
  let N₀ : NoiseKernel (Query n) (Answer n .familySet) :=
    memNoise (fun _ => PMFFin.dirac ∅)
  -- Index set: `Option { S : Finset (Fin n) // S ⊆ otherVerts X Y }` of size `2^(n-2) + 1`
  set s : Finset (Option (Finset (Fin n))) := insert none ((otherVerts X Y).powerset.image some)
  have hcard : s.card = 2 ^ (n - 2) + 1 := by
    have hnone : (none : Option (Finset (Fin n))) ∉ (otherVerts X Y).powerset.image some := by simp
    rw [Finset.card_insert_of_notMem hnone,
        Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.card_powerset, card_otherVerts hXY]
  let E : Option (Finset (Fin n)) → Output n → Prop := fun idx out =>
    match idx with
    | none => Correct (unadjChainDAG X Y hXY) X Y out
    | some S => if hS : S ⊆ otherVerts X Y then Correct (chainDAG X Y hXY S hS) X Y out else False
  have hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out) := by
    intro i hi j hj hne out ⟨hi_ok, hj_ok⟩
    cases i with
    | none =>
      cases j with
      | none => exact hne rfl
      | some S =>
        have hS : S ⊆ otherVerts X Y := by
          simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hj
          rcases hj with h | ⟨S', hS', heq⟩
          · cases h
          · exact (Option.some.inj heq) ▸ hS'
        dsimp only [E] at hi_ok hj_ok
        rw [dite_eq_left hS] at hj_ok
        have hnone_out : out = none := by
          rcases hi_ok with ⟨hA, _⟩ | ⟨_, h⟩
          · exact absurd hA (unadjChainDAG_not_adjustable X Y hXY)
          · exact h
        rcases hj_ok with ⟨_, S', _, hsome⟩ | ⟨hnA, _⟩
        · rw [hnone_out] at hsome; cases hsome
        · exact hnA ⟨S, (chainDAG_valid_iff X Y S).mpr rfl⟩
    | some S₁ =>
      have hS₁ : S₁ ⊆ otherVerts X Y := by
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hi
        rcases hi with h | ⟨S', hS', heq⟩
        · cases h
        · exact (Option.some.inj heq) ▸ hS'
      cases j with
      | none =>
        dsimp only [E] at hi_ok hj_ok
        rw [dite_eq_left hS₁] at hi_ok
        have hnone_out : out = none := by
          rcases hj_ok with ⟨hA, _⟩ | ⟨_, h⟩
          · exact absurd hA (unadjChainDAG_not_adjustable X Y hXY)
          · exact h
        rcases hi_ok with ⟨_, S', _, hsome⟩ | ⟨hnA, _⟩
        · rw [hnone_out] at hsome; cases hsome
        · exact hnA ⟨S₁, (chainDAG_valid_iff X Y S₁).mpr rfl⟩
      | some S₂ =>
        have hS₂ : S₂ ⊆ otherVerts X Y := by
          simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hj
          rcases hj with h | ⟨S', hS', heq⟩
          · cases h
          · exact (Option.some.inj heq) ▸ hS'
        dsimp only [E] at hi_ok hj_ok
        rw [dite_eq_left hS₁] at hi_ok
        rw [dite_eq_left hS₂] at hj_ok
        rcases hi_ok with ⟨_, S₁', hV₁, hout₁⟩ | ⟨hnA, _⟩
        · rcases hj_ok with ⟨_, S₂', hV₂, hout₂⟩ | ⟨hnA, _⟩
          · rw [(chainDAG_valid_iff X Y S₁').mp hV₁] at hout₁
            rw [(chainDAG_valid_iff X Y S₂').mp hV₂] at hout₂
            rw [hout₁] at hout₂
            exact hne hout₂
          · exact hnA ⟨S₂, (chainDAG_valid_iff X Y S₂).mpr rfl⟩
        · exact hnA ⟨S₁, (chainDAG_valid_iff X Y S₁).mpr rfl⟩
  have hwin : ∀ i ∈ s, 1 - η ≤ evalRand π N₀ (E i) := by
    intro i hi
    cases i with
    | none =>
      dsimp only [E]
      apply hπ 1 (unadjChainDAG X Y hXY) (unadjChainDAG_no_Y_to_X X Y hXY)
        (MinPrimarySets (unadjChainDAG X Y hXY) X Y) (fun _ => rfl) N₀
      intro hist q
      have hwd : WithinDist .familySet ∅ (MinPrimarySets (unadjChainDAG X Y hXY) X Y q) δ := by
        dsimp [WithinDist]
        rw [← Finset.bot_eq_empty, bot_symmDiff]
        have hc : ((MinPrimarySets (unadjChainDAG X Y hXY) X Y q).card : ℝ) ≤ 1 := by
          exact_mod_cast unadjChainDAG_minPrimarySets_card_le_one X Y hXY q
        linarith
      calc (∑ a : Finset (Finset (Fin n)),
              if ¬ WithinDist .familySet a (MinPrimarySets (unadjChainDAG X Y hXY) X Y q) δ
              then (N₀ hist q).prob a else 0)
          = 0 := Finset.sum_eq_zero (fun a _ => by
            dsimp [N₀, memNoise, PMFFin.dirac]
            by_cases ha : a = ∅
            · subst ha; simp [hwd]
            · simp [ha])
        _ ≤ 0 := le_rfl
    | some S =>
      have hS : S ⊆ otherVerts X Y := by
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hi
        rcases hi with h | ⟨S', hS', heq⟩
        · cases h
        · exact (Option.some.inj heq) ▸ hS'
      dsimp only [E]
      simp only [dite_eq_left hS]
      apply hπ 0 (chainDAG X Y hXY S hS) (chainDAG_no_Y_to_X X Y hXY S hS)
        (MinPrimarySets (chainDAG X Y hXY S hS) X Y) (fun _ => rfl) N₀
      intro hist q
      rcases chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q with ⟨P, _, hL⟩
      have hwd : WithinDist .familySet ∅ (MinPrimarySets (chainDAG X Y hXY S hS) X Y q) δ := by
        dsimp [WithinDist]
        rw [← Finset.bot_eq_empty, bot_symmDiff, hL, Finset.card_singleton]
        simpa using hδ
      calc (∑ a : Finset (Finset (Fin n)),
              if ¬ WithinDist .familySet a (MinPrimarySets (chainDAG X Y hXY S hS) X Y q) δ
              then (N₀ hist q).prob a else 0)
          = 0 := Finset.sum_eq_zero (fun a _ => by
            dsimp [N₀, memNoise, PMFFin.dirac]
            by_cases ha : a = ∅
            · subst ha; simp [hwd]
            · simp [ha])
        _ ≤ 0 := le_rfl
  have hne : s.Nonempty := ⟨none, Finset.mem_insert_self none _⟩
  have hlb := pigeonhole_lower_bound s hne E hdisj π N₀ hwin
  rwa [hcard] at hlb

open Classical in
/-- Theorem A(1b): Model (ii-det) & (ii-prob) impossibility for `δ ≥ 1` under Interp. A
(`singleSet`)
for all `n ≥ 3`: `η ≥ 1 - 1 / K(n, δ) ≥ 1 - 1/(n-1) ≥ 1/2`. -/
theorem model2_delta_ge_one_singleSet {n : ℕ} (_hn : 3 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)
    {δ η : ℝ} (hδ : 1 ≤ δ) {B : ℕ}
    (hach : AchievableModel2Det .singleSet n X Y δ η B) :
    1 - (subsetBallCard n δ : ℝ)⁻¹ ≤ η := by
  rcases hach with ⟨π, hπ⟩
  let N₀ : NoiseKernel (Query n) (Answer n .singleSet) :=
    memNoise (fun _ => PMFFin.dirac (some ∅))
  set kmax := min (Nat.floor δ) (n - 2)
  set s : Finset (Finset (Fin n)) := (otherVerts X Y).powerset.filter (fun S => S.card ≤ kmax)
  have hs_card : s.card = subsetBallCard n δ := by
    have hdisj_part : s =
      (Finset.range (kmax + 1)).biUnion (fun r => (otherVerts X Y).powersetCard r) := by
      ext S
      simp only [s, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro ⟨hsub, hle⟩; exact ⟨S.card, by omega, hsub, rfl⟩
      · rintro ⟨r, hr, hsub, rfl⟩; exact ⟨hsub, by omega⟩
    rw [hdisj_part, Finset.card_biUnion]
    · unfold subsetBallCard
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.card_powersetCard, card_otherVerts hXY]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  let E : Finset (Fin n) → Output n → Prop := fun S out =>
    if hS : S ⊆ otherVerts X Y then Correct (chainDAG X Y hXY S hS) X Y out else False
  have hdisj : ∀ S₁ ∈ s, ∀ S₂ ∈ s, S₁ ≠ S₂ → ∀ out, ¬ (E S₁ out ∧ E S₂ out) := by
    intro S₁ h1 S₂ h2 hne out ⟨ho1, ho2⟩
    have hS₁ : S₁ ⊆ otherVerts X Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    have hS₂ : S₂ ⊆ otherVerts X Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
    dsimp only [E] at ho1 ho2
    rw [dite_eq_left hS₁] at ho1
    rw [dite_eq_left hS₂] at ho2
    rcases ho1 with ⟨_, S₁', hV₁, hout₁⟩ | ⟨hnA, _⟩
    · rcases ho2 with ⟨_, S₂', hV₂, hout₂⟩ | ⟨hnA, _⟩
      · rw [(chainDAG_valid_iff X Y S₁').mp hV₁] at hout₁
        rw [(chainDAG_valid_iff X Y S₂').mp hV₂] at hout₂
        rw [hout₁] at hout₂
        exact hne (Option.some.inj hout₂)
      · exact hnA ⟨S₂, (chainDAG_valid_iff X Y S₂).mpr rfl⟩
    · exact hnA ⟨S₁, (chainDAG_valid_iff X Y S₁).mpr rfl⟩
  have hwin : ∀ S ∈ s, 1 - η ≤ evalRand π N₀ (E S) := by
    intro S hSm
    have hS : S ⊆ otherVerts X Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
    have hScard : S.card ≤ kmax := (Finset.mem_filter.mp hSm).2
    dsimp only [E]
    simp only [dite_eq_left hS]
    let O : Query n → Answer n .singleSet := fun q =>
      some (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose
    have hO : IsValidOracle .singleSet (chainDAG X Y hXY S hS) X Y O := by
      intro q
      dsimp [O]
      set P := (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose
      have hL := (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose_spec.2
      change P ∈ MinPrimarySets (chainDAG X Y hXY S hS) X Y q
      rw [hL]
      exact Finset.mem_singleton_self P
    apply hπ 0 (chainDAG X Y hXY S hS) (chainDAG_no_Y_to_X X Y hXY S hS) O hO N₀
    intro hist q
    have hPsub : (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose ⊆ S :=
      (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose_spec.1
    have hwd : WithinDist .singleSet (some ∅) (O q) δ := by
      dsimp [WithinDist, O]
      rw [← Finset.bot_eq_empty, bot_symmDiff]
      have h1 : ((chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose.card : ℝ) ≤
        (Nat.floor δ : ℝ) := by
        have hnat : (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose.card ≤
          Nat.floor δ :=
          le_trans (Finset.card_le_card hPsub) (le_trans hScard (min_le_left _ _))
        exact_mod_cast hnat
      exact le_trans h1 (Nat.floor_le (by linarith))
    calc (∑ a : Answer n .singleSet,
      if ¬ WithinDist .singleSet a (O q) δ then (N₀ hist q).prob a else 0)
        = 0 := Finset.sum_eq_zero (fun a _ => by
          dsimp [N₀, memNoise, PMFFin.dirac]
          by_cases ha : a = some ∅
          · subst ha; simp [hwd]
          · simp [ha])
      _ ≤ 0 := le_rfl
  have hne : s.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le _⟩⟩
  have hlb := pigeonhole_lower_bound s hne E hdisj π N₀ hwin
  rwa [hs_card] at hlb

/-- Monotonicity: Model (ii-prob) achievability implies Model (ii-det) achievability (for any `ε ≥
0`). -/
lemma achievableModel2Det_of_prob {mode : OracleMode} {n : ℕ} {X Y : Fin n}
    {δ ε η : ℝ} (hε0 : 0 ≤ ε) {B : ℕ}
    (h : AchievableModel2Prob mode n X Y δ ε η B) :
    AchievableModel2Det mode n X Y δ η B := by
  rcases h with ⟨π, hπ⟩
  exact ⟨π, fun m G hno O hO N hN => hπ m G hno O hO N (fun hist q => le_trans (hN hist q) hε0)⟩

open Classical in
/-- Monotonicity: Model (ii-prob) achievability implies Model (i) achievability (for any `δ ≥ 0`).
-/
lemma achievableModel1_of_model2Prob {mode : OracleMode} {n : ℕ} {X Y : Fin n}
    {δ ε η : ℝ} (hδ0 : 0 ≤ δ) {B : ℕ}
    (h : AchievableModel2Prob mode n X Y δ ε η B) :
    AchievableModel1 mode n X Y ε η B := by
  rcases h with ⟨π, hπ⟩
  refine ⟨π, fun m G hno O hO N hN => hπ m G hno O hO N ?_⟩
  intro hist q
  have hself : WithinDist mode (O q) (O q) δ := by
    cases mode with
    | singleSet =>
      cases O q with
      | none => exact hδ0
      | some C => simp [WithinDist, symmDiff_self, hδ0]
    | familySet => simp [WithinDist, symmDiff_self, hδ0]
  calc (∑ a : Answer n mode, if ¬ WithinDist mode a (O q) δ then (N hist q).prob a else 0)
      ≤ ∑ a : Answer n mode, if a ≠ O q then (N hist q).prob a else 0 := by
        apply Finset.sum_le_sum; intro a _
        by_cases h1 : WithinDist mode a (O q) δ
        · simp only [h1, not_true_eq_false, ite_false];
            split_ifs <;> [exact (N hist q).nonneg a; exact le_rfl]
        · have hne : a ≠ O q := fun heq => h1 (heq ▸ hself)
          simp [h1, hne]
    _ = 1 - (N hist q).prob (O q) := (N hist q).sum_ne_eq_one_sub (O q)
    _ ≤ ε := hN hist q

open Classical in
/-- Theorem A(2): Sharp `n = 2` Interp. A (`singleSet`) split for ALL `δ ≥ 0`:
Model (ii-det) is solvable in `B = 1` with `η = 0`, and Model (ii-prob) collapses to Model (i). -/
theorem n2_singleSet_model2Det_achievable {X Y : Fin 2} (hXY : X ≠ Y) {δ : ℝ} (_hδ0 : 0 ≤ δ) :
    AchievableModel2Det .singleSet 2 X Y δ 0 1 := by
  let p₀ : Pair 2 := if h : X < Y then ⟨X, Y, h⟩ else ⟨Y, X, lt_of_le_of_ne (not_lt.mp h) hXY.symm⟩
  let q₀ : Query 2 := ⟨p₀, ∅, by simp, by simp⟩
  let outOf : Answer 2 .singleSet → Output 2 := Option.map (fun _ => ∅)
  let P : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2) :=
    .ask q₀ (fun r => .halt (outOf r))
  have hBP : P.UsesAtMost 1 := fun _ => trivial
  refine ⟨RandProtocol.ofDet P hBP, ?_⟩
  intro m G hnoYX O hO N hN
  rw [evalRand_ofDet]
  have hXY_p₀ : (p₀.fst = X ∧ p₀.snd = Y) ∨ (p₀.fst = Y ∧ p₀.snd = X) := by
    dsimp [p₀]; split_ifs with h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  -- For `n = 2`, every `v : Fin 2` is `X` or `Y`, so `descXY = Finset.univ` and `AdjustVLT = ∅`!
  have hall_XY : ∀ v : Fin 2, v = X ∨ v = Y := by
    intro v; omega
  have hZ_empty : AdjustVLT G X Y = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hnd := (Finset.mem_filter.mp hv).2.2
    rcases hall_XY v with hvX | hvY
    · rw [hvX] at hnd; exact hnd ⟨Sum.inl X, Or.inl rfl, Relation.ReflTransGen.refl⟩
    · rw [hvY] at hnd; exact hnd ⟨Sum.inl Y, Or.inr rfl, Relation.ReflTransGen.refl⟩
  have hvalid0 : (∃ S : Finset (Fin 2), IsValidAdjSet G X Y S) ↔ IsValidAdjSet G X Y ∅ := by
    rw [adjustVLT_complete G hXY hnoYX, hZ_empty]
  have hvalid_arc : IsValidAdjSet G X Y ∅ ↔ ¬ HasConfoundingArc G p₀.fst p₀.snd ∅ := by
    rw [district_criterion G hXY hnoYX (fun _ h => absurd h (Finset.notMem_empty _))]
    have hSbar_erase : ((insert X (insert Y (∅ : Finset (Fin 2)))).erase X).erase Y = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      simp only [Finset.mem_erase] at hv
      rcases hall_XY v with rfl | rfl
      · exact hv.2.1 rfl
      · exact hv.1 rfl
    have harc_iff : HasConfoundingArc G X Y ∅ ↔ HasConfoundingArc G p₀.fst p₀.snd ∅ := by
      rcases hXY_p₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, hasConfoundingArc_symm]
    rw [← harc_iff]
    constructor
    · intro hnoreach harc
      apply hnoreach
      apply Relation.ReflTransGen.single
      refine ⟨Finset.mem_insert_self X _, Finset.mem_insert_of_mem (Finset.mem_insert_self Y _),
        hXY, ?_⟩
      rwa [hSbar_erase]
    · intro hnoarc hreach
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨v, hde, _⟩
      · exact hXY heq
      · rcases hall_XY v with hv | hv
        · subst v; exact hde.2.2.1 rfl
        · subst v; have h := hde.2.2.2; rw [hSbar_erase] at h; exact hnoarc h
  -- Show `O q₀ = none ↔ ¬ IsValidAdjSet G X Y ∅`
  have hO_iff : O q₀ = none ↔ ¬ IsValidAdjSet G X Y ∅ := by
    have hOq := hO q₀
    have hdesc_all : ∀ v : Fin 2, v ∈ descXY G X Y := by
      intro v; rw [mem_descXY]
      rcases hall_XY v with rfl | rfl
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr Relation.ReflTransGen.refl
    rw [hvalid_arc, not_not]
    cases hval : O q₀ with
    | none =>
      rw [hval] at hOq
      simp only [true_iff]
      by_contra hnoarc
      have h0adm : IsAdmissibleBlocker G X Y q₀ ∅ :=
        ⟨Finset.disjoint_empty_left _, by simpa [q₀] using hnoarc⟩
      rcases exists_minPrimary_of_admissible G X Y h0adm with ⟨C, hC, _⟩
      rw [hOq] at hC; exact Finset.notMem_empty C hC
    | some C =>
      rw [hval] at hOq
      have hC0 : C = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro v hvC
        exact Finset.disjoint_left.mp ((mem_minPrimarySets G X Y).mp hOq).1.1 hvC
          (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hdesc_all v))))
      subst hC0
      have hnoarc : ¬ HasConfoundingArc G p₀.fst p₀.snd ∅ := by
        simpa [q₀] using ((mem_minPrimarySets G X Y).mp hOq).1.2
      simp [hnoarc]
  -- Under `ObeysModel2Det`, every `a` with `prob a > 0` has `WithinDist .singleSet a (O q₀) δ`,
  -- hence `a = none ↔ O q₀ = none`, so `P` is 100% correct!
  have hprob_zero : ∀ a : Answer 2 .singleSet, ¬ WithinDist .singleSet a (O q₀) δ →
    (N [] q₀).prob a = 0 := by
    intro a hnw
    have hle := hN [] q₀
    have hsingle : (if ¬ WithinDist .singleSet a (O q₀) δ then (N [] q₀).prob a else 0) ≤
        ∑ x : Answer 2 .singleSet,
          if ¬ WithinDist .singleSet x (O q₀) δ then (N [] q₀).prob x else 0 :=
      Finset.single_le_sum (f :=
        fun x => if ¬ WithinDist .singleSet x (O q₀) δ then (N [] q₀).prob x else 0)
        (fun x _ =>
          by split_ifs <;> [exact le_rfl; exact (N [] q₀).nonneg x]) (Finset.mem_univ a)
    rw [ite_eq_left hnw] at hsingle
    exact le_antisymm (le_trans hsingle hle) ((N [] q₀).nonneg a)
  simp only [P, evalProb, evalProbAt, sub_zero]
  have heq1 : (∑ a : Answer 2 .singleSet, (N [] q₀).prob a *
      (if Correct G X Y (outOf a) then (1 : ℝ) else 0)) =
      ∑ a : Answer 2 .singleSet, (N [] q₀).prob a := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases hwd : WithinDist .singleSet a (O q₀) δ
    · have hcor : Correct G X Y (outOf a) := by
        cases a with
        | none =>
          have hOn : O q₀ = none := by
            cases hO' : O q₀ with
            | none => rfl
            | some C => rw [hO'] at hwd; exact False.elim hwd
          have hnv : ¬ IsValidAdjSet G X Y ∅ := hO_iff.mp hOn
          exact Or.inr ⟨fun h => hnv (hvalid0.mp h), rfl⟩
        | some C =>
          have hOs : O q₀ ≠ none := by
            cases hO' : O q₀ with
            | none => rw [hO'] at hwd; exact False.elim hwd
            | some _ => simp
          have hv0 : IsValidAdjSet G X Y ∅ := not_not.mp (fun h => hOs (hO_iff.mpr h))
          exact Or.inl ⟨⟨∅, hv0⟩, ⟨∅, hv0, rfl⟩⟩
      rw [ite_eq_left hcor, mul_one]
    · rw [hprob_zero a hwd, zero_mul]
  rw [heq1, (N [] q₀).sum_eq_one]

/-- Auxiliary definition `collapseN2`. -/
def collapseN2 : Answer 2 .singleSet → Answer 2 .singleSet
  | none => none
  | some _ => some ∅

/-- Auxiliary definition `mapTreeN2`. -/
def mapTreeN2 : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2) →
    DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2)
  | .halt out => .halt out
  | .ask q cont => .ask q (fun a => mapTreeN2 (cont (collapseN2 a)))

/-- Auxiliary definition `mkRawN2`. -/
def mkRawN2 : (h_col : List (Query 2 × Answer 2 .singleSet)) →
    (Fin h_col.length → Answer 2 .singleSet) → List (Query 2 × Answer 2 .singleSet)
  | [], _ => []
  | (q, _) :: rest, v =>
    (q, v ⟨0, Nat.succ_pos _⟩) :: mkRawN2 rest (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Auxiliary definition `wRawN2`. -/
def wRawN2 (N : NoiseKernel (Query 2) (Answer 2 .singleSet)) :
    (h_col : List (Query 2 × Answer 2 .singleSet)) →
    (Fin h_col.length → Answer 2 .singleSet) → ℝ
  | [], _ => 1
  | (q, b) :: rest, v =>
    if collapseN2 (v ⟨0, Nat.succ_pos _⟩) = b then
      (N (mkRawN2 rest (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) q).prob (v ⟨0,
        Nat.succ_pos _⟩) *
        wRawN2 N rest (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    else 0


end ImpossibilityFamilies
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
