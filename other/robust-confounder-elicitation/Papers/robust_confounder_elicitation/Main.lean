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

public import Papers.robust_confounder_elicitation.Part09

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Main Theorems)

Part 10 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section FormalRefutations

/-- Minimal 4-vertex counterexample `G_desc4` (`X=0, Y=1, A=2, W=3`, `U_0=0, U_1=1`) for Prop E4a.
-/
def gDesc4 : CausalDAG 4 2 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v =>
        (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
    | Sum.inr lu, Sum.inl v =>
        (lu = 1 ∧ (v = 0 ∨ v = 2)) ∨ (lu = 0 ∧ (v = 2 ∨ v = 3))
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = 2 then 1 else if v = 3 then 2 else if v = 0 then 3 else 4
  acyclic := by
    intro a b hab
    cases a with
    | inr lu =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Prop E4a: `G_desc4` has `X → Y`, unique valid adjustment set `{A, W} = {2, 3}`, yet on query
`(A, Y; {X})` both literal Guo–Zhao Def. 7 and `scout.py` declare NO admissible blocker exists
(because `W ∈ de(A)`), whereas the repaired `(X, Y)`-admissible oracle uniquely returns `{W} =
{3}`. -/
theorem guo_zhao_def7_completeness_refutation_Gdesc4 :
    let qAY : Query 4 := ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩
    (¬ Reaches gDesc4.edge (Sum.inl 1) (Sum.inl 0)) ∧
    (∀ S : Finset (Fin 4), IsValidAdjSet gDesc4 0 1 S ↔ S = {2, 3}) ∧
    (∀ C : Finset (Fin 4), ¬ IsLiteralDef7Blocker gDesc4 qAY C) ∧
    (∀ C : Finset (Fin 4), ¬ IsScoutBuggyBlocker gDesc4 0 1 qAY C) ∧
    (MinPrimarySets gDesc4 0 1 qAY = {{3}}) := by
  intro qAY
  have hnoYX : ¬ Reaches gDesc4.edge (Sum.inl 1) (Sum.inl 0) := by
    intro h; have hle := reaches_topo_le gDesc4.acyclic h; simp [gDesc4] at hle
  have hdesc01 : ∀ v : Fin 4, v ∈ descXY gDesc4 0 1 ↔ v = 0 ∨ v = 1 := by
    intro v; rw [mem_descXY]; constructor
    · rintro (h | h) <;>
      · have hle := reaches_topo_le gDesc4.acyclic h
        rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp [gDesc4] at hle ⊢
    · rintro (rfl | rfl)
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr Relation.ReflTransGen.refl
  have hvalid : ∀ S : Finset (Fin 4), IsValidAdjSet gDesc4 0 1 S ↔ S = {2, 3} := by
    intro S
    constructor
    · intro hS
      have h2in : (2 : Fin 4) ∈ S := by
        by_contra h2not
        have e1 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 0) :=
          ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
        have e2 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 2) :=
          ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
        have e3 : pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inl 1) :=
          ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        let w : DAGWalk (pbdRel gDesc4 0 1) (Sum.inl 0) (Sum.inl 1) :=
          .cons (Or.inr e1) (.cons (Or.inl e2) (.cons (Or.inl e3) .nil))
        have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
        have hopen : IsAncOpen (pbdRel gDesc4 0 1) (obsSet S) w := by
          dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
          have hnc1 :
            ¬ (pbdRel gDesc4 0 1 (Sum.inl 0) (Sum.inr 1) ∧
            pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inr 1)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
          have hnc2 :
            ¬ (pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 2) ∧
            pbdRel gDesc4 0 1 (Sum.inl 1) (Sum.inl 2)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.2
          rw [ite_eq_right hnc1, ite_eq_right hnc2]
          exact ⟨inr_not_mem_obsSet, by simp [obsSet, h2not], trivial⟩
        exact hS.2.2.2 w hsimp hopen
      have h3in : (3 : Fin 4) ∈ S := by
        by_contra h3not
        have e1 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 0) :=
          ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
        have e2 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 2) :=
          ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
        have e3 : pbdRel gDesc4 0 1 (Sum.inr 0) (Sum.inl 2) :=
          ⟨Or.inr ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
        have e4 : pbdRel gDesc4 0 1 (Sum.inr 0) (Sum.inl 3) :=
          ⟨Or.inr ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
        have e5 : pbdRel gDesc4 0 1 (Sum.inl 3) (Sum.inl 1) :=
          ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        let w : DAGWalk (pbdRel gDesc4 0 1) (Sum.inl 0) (Sum.inl 1) :=
          .cons (Or.inr e1)
            (.cons (Or.inl e2) (.cons (Or.inr e3) (.cons (Or.inl e4) (.cons (Or.inl e5) .nil))))
        have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
        have hopen : IsAncOpen (pbdRel gDesc4 0 1) (obsSet S) w := by
          dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
          have hnc1 :
            ¬ (pbdRel gDesc4 0 1 (Sum.inl 0) (Sum.inr 1) ∧
            pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inr 1)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
          have hnc3 :
            ¬ (pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inr 0) ∧
            pbdRel gDesc4 0 1 (Sum.inl 3) (Sum.inr 0)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.1
          have hnc4 :
            ¬ (pbdRel gDesc4 0 1 (Sum.inr 0) (Sum.inl 3) ∧
            pbdRel gDesc4 0 1 (Sum.inl 1) (Sum.inl 3)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e5 hc.2
          rw [ite_eq_right hnc1, ite_eq_left ⟨e2, e3⟩, ite_eq_right hnc3, ite_eq_right hnc4]
          exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr h2in), inr_not_mem_obsSet,
            by simp [obsSet, h3not], trivial⟩
        exact hS.2.2.2 w hsimp hopen
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv; rcases fin4_cases v with rfl | rfl | rfl | rfl
        · exact absurd hv hS.1
        · exact absurd hv hS.2.1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> [exact h2in; exact h3in]
    · rintro rfl
      have hndesc : ∀ v ∈ ({2, 3} : Finset (Fin 4)), v ∉ descXY gDesc4 0 1 := by
        intro v hv hdv; rw [hdesc01] at hdv;
          rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp at hv hdv
      rw [district_criterion gDesc4 (by decide) hnoYX hndesc]
      -- `Y = 1` has no incident district edge in `D({2, 3})` because `Sbar = Finset.univ` and no
      -- latent points to `1`!
      have hnoY : ∀ u : Fin 4, ¬ DistrictEdge gDesc4 0 1 {2, 3} u 1 := by
        intro u hde
        rcases confoundingArc_exists_branch_peak gDesc4 hde.2.2.1 hde.2.2.2 with
          ⟨c, a₁, b₁, hc_av, _, hcb, _, _, hb_path⟩
        have huniv :
          insert u (insert (1 :
          Fin 4) (((insert 0 (insert 1 ({2, 3} : Finset (Fin 4)))).erase u).erase 1)) =
          Finset.univ := by
          ext z; rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rcases fin4_cases z with rfl |
            rfl | rfl | rfl <;> decide
        rw [huniv] at hc_av hb_path
        cases c with
        | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
        | inr lu =>
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            have hvb1 : vb = 1 := by
              rcases hb_path with h | hdp
              · exact Sum.inl.inj h
              · exact absurd (mem_obsSet.mpr (Finset.mem_univ vb)) hdp.choose_spec.2.2.1
            subst vb
            rcases hcb with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> exact absurd h (by decide)
      intro hreach
      rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨u, _, hde⟩
      · exact absurd heq (by decide)
      · exact hnoY u hde
  -- Confounding arc on `(1, 2; T)` holds iff `0 ∉ T ∨ 3 ∉ T`
  have harc_U0 : ∀ T : Finset (Fin 4), (3 : Fin 4) ∉ T → HasConfoundingArc gDesc4 1 2 T := by
    intro T h3T
    have e1 : gDesc4.edge (Sum.inr 0) (Sum.inl 2) := Or.inr ⟨rfl, Or.inl rfl⟩
    have e2 : gDesc4.edge (Sum.inr 0) (Sum.inl 3) := Or.inr ⟨rfl, Or.inr rfl⟩
    have e3 : gDesc4.edge (Sum.inl 3) (Sum.inl 1) := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have h3av : (Sum.inl 3 : Fin 4 ⊕ Fin 2) ∉ obsSet (insert 1 (insert 2 T)) := by
      simp [obsSet, h3T]
    exact ⟨Sum.inr 0,
      ⟨.cons (Or.inl e2) (.cons (Or.inl e3) .nil), Nat.succ_pos _, ⟨e2, e3, trivial⟩,
        inr_not_mem_obsSet, ⟨h3av, trivial⟩⟩,
      ⟨.cons (Or.inl e1) .nil, Nat.succ_pos 0, ⟨e1, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  have hno_arc_03 : ¬ HasConfoundingArc gDesc4 1 2 {0, 3} := by
    rintro ⟨c', ⟨w₁, _, hf₁, hc'av, hi₁⟩, _⟩
    have huniv : insert (1 : Fin 4) (insert 2 ({0, 3} : Finset (Fin 4))) = Finset.univ := by decide
    rw [huniv] at hc'av hi₁
    cases c' with
    | inl cv => exact hc'av (mem_obsSet.mpr (Finset.mem_univ cv))
    | inr lu' =>
      cases w₁ with
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hf₁.1
        | inl mv =>
          cases rest with
          | nil => rcases hf₁.1 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> exact absurd h (by decide)
          | cons _ _ => exact hi₁.1 (mem_obsSet.mpr (Finset.mem_univ mv))
  have h3_in_desc12 : (3 : Fin 4) ∈ descXY gDesc4 1 2 :=
    (mem_descXY gDesc4 1 2 (v :=
      3)).mpr (Or.inr (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hno_lit : ∀ C : Finset (Fin 4), ¬ IsLiteralDef7Blocker gDesc4 qAY C := by
    intro C ⟨hdisj, hno⟩
    have h3notC : (3 : Fin 4) ∉ C := fun h => Finset.disjoint_left.mp hdisj h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h3_in_desc12)))
    exact hno (harc_U0 ({0} ∪ C) (by simp [h3notC]))
  have hno_scout : ∀ C : Finset (Fin 4), ¬ IsScoutBuggyBlocker gDesc4 0 1 qAY C := by
    intro C ⟨hdisj, hno⟩
    have h3notC : (3 : Fin 4) ∉ C := fun h => Finset.disjoint_left.mp hdisj h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h3_in_desc12)))
    exact hno (harc_U0 ({0} ∪ C) (by simp [h3notC]))
  have hrep : MinPrimarySets gDesc4 0 1 qAY = {{3}} := by
    have h3adm : IsAdmissibleBlocker gDesc4 0 1 qAY {3} := by
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_singleton_left]
        simp only [qAY, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, hdesc01]
        decide
      · simpa [qAY, show ({0} ∪ {3} : Finset (Fin 4)) = {0, 3} by decide] using hno_arc_03
    ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdisj, hno⟩, hmin⟩
      have h3C : (3 : Fin 4) ∈ C := by
        by_contra h3nC
        exact hno (harc_U0 ({0} ∪ C) (by simp [h3nC]))
      by_contra hne
      exact hmin {3} (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr h3C,
        Ne.symm hne⟩) h3adm
    · rintro rfl
      refine ⟨h3adm, fun C' hss ⟨_, hno'⟩ => ?_⟩
      have h3nC' : (3 : Fin 4) ∉ C' := by
        intro h; exact hss.2 (Finset.singleton_subset_iff.mpr h)
      exact hno' (harc_U0 ({0} ∪ C') (by simp [h3nC']))
  exact ⟨hnoYX, hvalid, hno_lit, hno_scout, hrep⟩

/-- 4-vertex mediator counterexample `G_med` (`X=0, Y=1, Z=2, M=3`, `U_1=0, U_2=1`) for Prop E4b. -/
def gMed4 : CausalDAG 4 2 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1)
    | Sum.inr lu, Sum.inl v => (lu = 0 ∧ (v = 0 ∨ v = 2)) ∨ (lu = 1 ∧ (v = 2 ∨ v = 3))
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = 0 then 1 else if v = 2 then 2 else if v = 3 then 3 else 4
  acyclic := by
    intro a b hab
    cases a with
    | inr lu =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Prop E4b: `G_med` has `X → M → Y` and NO valid adjustment set (`A(G_med) = ∅`), yet literal
Guo–Zhao Def. 7 allows mediator `M = 3 ∉ de(Z) ∪ de(Y)` to block `(Z, Y; {X})`, breaking
soundness. -/
theorem guo_zhao_def7_soundness_refutation_Gmed :
    let qZY : Query 4 := ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩
    (¬ Reaches gMed4.edge (Sum.inl 1) (Sum.inl 0)) ∧
    (¬ ∃ S : Finset (Fin 4), IsValidAdjSet gMed4 0 1 S) ∧
    (IsLiteralDef7Blocker gMed4 qZY {3}) ∧
    (¬ IsAdmissibleBlocker gMed4 0 1 qZY {3}) := by
  intro qZY
  have hnoYX : ¬ Reaches gMed4.edge (Sum.inl 1) (Sum.inl 0) := by
    intro h; have hle := reaches_topo_le gMed4.acyclic h; simp [gMed4] at hle
  have h3forb : (Sum.inl 3 : Fin 4 ⊕ Fin 2) ∈ forb gMed4 0 1 :=
    ⟨Sum.inl 3, ⟨by decide, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
      Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, Relation.ReflTransGen.refl⟩
  have hnoAdj : ¬ ∃ S : Finset (Fin 4), IsValidAdjSet gMed4 0 1 S := by
    rintro ⟨S, hS⟩
    have h3notS : (3 : Fin 4) ∉ S := fun h => hS.2.2.1 3 h h3forb
    have h2inS : (2 : Fin 4) ∈ S := by
      by_contra h2notS
      have e1 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 0) :=
        ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
      have e2 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 2) :=
        ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
      have e3 : pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inl 1) :=
        ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
      let w : DAGWalk (pbdRel gMed4 0 1) (Sum.inl 0) (Sum.inl 1) :=
        .cons (Or.inr e1) (.cons (Or.inl e2) (.cons (Or.inl e3) .nil))
      have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
      have hopen : IsAncOpen (pbdRel gMed4 0 1) (obsSet S) w := by
        dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
        have hnc1 :
          ¬ (pbdRel gMed4 0 1 (Sum.inl 0) (Sum.inr 0) ∧ pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inr 0)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
        have hnc2 :
          ¬ (pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 2) ∧ pbdRel gMed4 0 1 (Sum.inl 1) (Sum.inl 2)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.2
        rw [ite_eq_right hnc1, ite_eq_right hnc2]
        exact ⟨inr_not_mem_obsSet, by simp [obsSet, h2notS], trivial⟩
      exact hS.2.2.2 w hsimp hopen
    have e1 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 0) :=
      ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have e2 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 2) :=
      ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have e3 : pbdRel gMed4 0 1 (Sum.inr 1) (Sum.inl 2) :=
      ⟨Or.inr ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have e4 : pbdRel gMed4 0 1 (Sum.inr 1) (Sum.inl 3) :=
      ⟨Or.inr ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have e5 : pbdRel gMed4 0 1 (Sum.inl 3) (Sum.inl 1) :=
      ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
    let w : DAGWalk (pbdRel gMed4 0 1) (Sum.inl 0) (Sum.inl 1) :=
      .cons (Or.inr e1)
        (.cons (Or.inl e2) (.cons (Or.inr e3) (.cons (Or.inl e4) (.cons (Or.inl e5) .nil))))
    have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
    have hopen : IsAncOpen (pbdRel gMed4 0 1) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 :
        ¬ (pbdRel gMed4 0 1 (Sum.inl 0) (Sum.inr 0) ∧ pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inr 0)) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
      have hnc3 :
        ¬ (pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inr 1) ∧ pbdRel gMed4 0 1 (Sum.inl 3) (Sum.inr 1)) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.1
      have hnc4 :
        ¬ (pbdRel gMed4 0 1 (Sum.inr 1) (Sum.inl 3) ∧ pbdRel gMed4 0 1 (Sum.inl 1) (Sum.inl 3)) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e5 hc.2
      rw [ite_eq_right hnc1, ite_eq_left ⟨e2, e3⟩, ite_eq_right hnc3, ite_eq_right hnc4]
      exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr h2inS), inr_not_mem_obsSet,
        by simp [obsSet, h3notS], trivial⟩
    exact hS.2.2.2 w hsimp hopen
  have h3_not_desc12 : (3 : Fin 4) ∉ descXY gMed4 1 2 := by
    rw [mem_descXY]; rintro (h | h)
    · have hle := reaches_topo_le gMed4.acyclic h; simp [gMed4] at hle
    · rcases Relation.ReflTransGen.cases_head h with heq | ⟨w, hst, hrest⟩
      · exact absurd (Sum.inl.inj heq) (by decide)
      · cases w with
        | inr _ => exact False.elim hst
        | inl wv =>
          rcases hst with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩
          · exact absurd h2 (by decide)
          · exact absurd h2 (by decide)
          · have hle := reaches_topo_le gMed4.acyclic hrest; simp [gMed4] at hle
  have hno_arc_03 : ¬ HasConfoundingArc gMed4 1 2 ({0} ∪ {3}) := by
    rintro ⟨c, ⟨w₁, _, hf₁, hc_av, hi₁⟩, _⟩
    have huniv : insert (1 : Fin 4) (insert 2 ({0} ∪ {3} : Finset (Fin 4))) = Finset.univ := by
      decide
    rw [huniv] at hc_av hi₁
    cases c with
    | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
    | inr lu =>
      cases w₁ with
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hf₁.1
        | inl mv =>
          cases rest with
          | nil => rcases hf₁.1 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> exact absurd h (by decide)
          | cons _ _ => exact hi₁.1 (mem_obsSet.mpr (Finset.mem_univ mv))
  have hlit_ok : IsLiteralDef7Blocker gMed4 qZY {3} := by
    refine ⟨?_, hno_arc_03⟩
    rw [Finset.disjoint_singleton_left]
    simp only [qZY, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, h3_not_desc12,
      or_false]
    decide
  have hrep_bad : ¬ IsAdmissibleBlocker gMed4 0 1 qZY {3} := by
    intro ⟨hdisj, _⟩
    have h3d : (3 : Fin 4) ∈ descXY gMed4 0 1 :=
      (mem_descXY gMed4 0 1 (v :=
        3)).mpr (Or.inl (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)))
    exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 3)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h3d)))
  exact ⟨hnoYX, hnoAdj, hlit_ok, hrep_bad⟩

/-- 3-vertex conditioning-drop counterexample `G_drop` (`X=0, Y=1, Z_1=2`, `U_1=0`) for Prop E4c. -/
def gDrop3 : CausalDAG 3 1 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1)
    | Sum.inr _, Sum.inl v => v = 0 ∨ v = 2
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = 2 then 1 else if v = 0 then 2 else 3
  acyclic := by
    intro a b hab
    cases a with
    | inr _ =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with rfl | rfl <;> (dsimp; decide)
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp; decide)

/-- Prop E4c: `G_drop` has `X → Y` and unique valid adjustment set `{Z_1} = {2}`, yet dropping
`{X, Y}`
from conditioning on `(Z_1, Y)` (querying `(Z_1, Y; ∅)`) yields `L* = ∅` (unblockable via `U_1 → X
→ Y`),
whereas retaining `{X}` (`(Z_1, Y; {X})`) yields `L* = {∅}`. -/
theorem guo_zhao_eq5_completeness_refutation_Gdrop :
    let qDrop : Query 3 := ⟨⟨1, 2, by decide⟩, ∅, by decide, by decide⟩
    let qKeep : Query 3 := ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩
    (¬ Reaches gDrop3.edge (Sum.inl 1) (Sum.inl 0)) ∧
    (∀ S : Finset (Fin 3), IsValidAdjSet gDrop3 0 1 S ↔ S = {2}) ∧
    (MinPrimarySets gDrop3 0 1 qDrop = ∅) ∧
    (MinPrimarySets gDrop3 0 1 qKeep = {∅}) := by
  intro qDrop qKeep
  have hnoYX : ¬ Reaches gDrop3.edge (Sum.inl 1) (Sum.inl 0) := by
    intro h; have hle := reaches_topo_le gDrop3.acyclic h; simp [gDrop3] at hle
  have hdesc01 : ∀ v : Fin 3, v ∈ descXY gDrop3 0 1 ↔ v = 0 ∨ v = 1 := by
    intro v; rw [mem_descXY]; constructor
    · rintro (h | h) <;>
      · have hle := reaches_topo_le gDrop3.acyclic h
        rcases fin3_cases v with rfl | rfl | rfl <;> simp [gDrop3] at hle ⊢
    · rintro (rfl | rfl)
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr Relation.ReflTransGen.refl
  have hvalid : ∀ S : Finset (Fin 3), IsValidAdjSet gDrop3 0 1 S ↔ S = {2} := by
    intro S
    constructor
    · intro hS
      have h2in : (2 : Fin 3) ∈ S := by
        by_contra h2nS
        have e1 : pbdRel gDrop3 0 1 (Sum.inl 2) (Sum.inl 0) :=
          ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        have e2 : pbdRel gDrop3 0 1 (Sum.inl 2) (Sum.inl 1) :=
          ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        let w : DAGWalk (pbdRel gDrop3 0 1) (Sum.inl 0) (Sum.inl 1) :=
          .cons (Or.inr e1) (.cons (Or.inl e2) .nil)
        have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
        have hopen : IsAncOpen (pbdRel gDrop3 0 1) (obsSet S) w := by
          dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
          have hnc :
            ¬ (pbdRel gDrop3 0 1 (Sum.inl 0) (Sum.inl 2) ∧
            pbdRel gDrop3 0 1 (Sum.inl 1) (Sum.inl 2)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
          rw [ite_eq_right hnc]; exact ⟨by simp [obsSet, h2nS], trivial⟩
        exact hS.2.2.2 w hsimp hopen
      ext v; rw [Finset.mem_singleton]; constructor
      · intro hv; rcases fin3_cases v with rfl | rfl | rfl
        · exact absurd hv hS.1
        · exact absurd hv hS.2.1
        · rfl
      · rintro rfl; exact h2in
    · rintro rfl
      have hndesc : ∀ v ∈ ({2} : Finset (Fin 3)), v ∉ descXY gDrop3 0 1 := by
        intro v hv hdv; rw [hdesc01] at hdv;
          rcases fin3_cases v with rfl | rfl | rfl <;> simp at hv hdv
      rw [district_criterion gDrop3 (by decide) hnoYX hndesc]
      have hnoY : ∀ u : Fin 3, ¬ DistrictEdge gDrop3 0 1 {2} u 1 := by
        intro u hde
        rcases hde.2.2.2 with ⟨c, _, ⟨w₂, _, hf₂, hc_av, hi₂⟩⟩
        have huniv :
          insert u (insert (1 :
          Fin 3) (((insert 0 (insert 1 ({2} : Finset (Fin 3)))).erase u).erase 1)) = Finset.univ :=
          by
          ext z; rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases z with rfl | rfl |
            rfl <;> decide
        rw [huniv] at hc_av hi₂
        cases c with
        | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
        | inr lu =>
          cases w₂ with
          | @cons _ mid _ _ rest =>
            cases mid with
            | inr _ => exact False.elim hf₂.1
            | inl mv =>
              cases rest with
              | nil => rcases hf₂.1 with h | h <;> exact absurd h (by decide)
              | cons _ _ => exact hi₂.1 (mem_obsSet.mpr (Finset.mem_univ mv))
      intro hreach
      rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨u, _, hde⟩
      · exact absurd heq (by decide)
      · exact hnoY u hde
  have hdrop_empty : MinPrimarySets gDrop3 0 1 qDrop = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro C hC
    have hblk := ((mem_minPrimarySets gDrop3 0 1).mp hC).1
    have h0nC : (0 : Fin 3) ∉ C := fun h => Finset.disjoint_left.mp hblk.1 h
      (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hdesc01 0).mpr (Or.inl rfl)))))
    apply hblk.2
    have e1 : gDrop3.edge (Sum.inr 0) (Sum.inl 0) := Or.inl rfl
    have e2 : gDrop3.edge (Sum.inl 0) (Sum.inl 1) := Or.inl ⟨rfl, rfl⟩
    have e3 : gDrop3.edge (Sum.inr 0) (Sum.inl 2) := Or.inr rfl
    have h0av : (Sum.inl 0 : Fin 3 ⊕ Fin 1) ∉ obsSet (insert 1 (insert 2 (∅ ∪ C))) := by
      simp [obsSet, h0nC]
    exact ⟨Sum.inr 0,
      ⟨.cons (Or.inl e1) (.cons (Or.inl e2) .nil), Nat.succ_pos _, ⟨e1, e2, trivial⟩,
        inr_not_mem_obsSet, ⟨h0av, trivial⟩⟩,
      ⟨.cons (Or.inl e3) .nil, Nat.succ_pos 0, ⟨e3, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  have hkeep_ok : MinPrimarySets gDrop3 0 1 qKeep = {∅} := by
    have hnoarc : ¬ HasConfoundingArc gDrop3 1 2 ({0} ∪ ∅) := by
      rintro ⟨c, ⟨w₁, _, hf₁, hc_av, hi₁⟩, _⟩
      have huniv : insert (1 : Fin 3) (insert 2 ({0} ∪ ∅ : Finset (Fin 3))) = Finset.univ := by
        decide
      rw [huniv] at hc_av hi₁
      cases c with
      | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
      | inr lu =>
        cases w₁ with
        | @cons _ mid _ _ rest =>
          cases mid with
          | inr _ => exact False.elim hf₁.1
          | inl mv =>
            cases rest with
            | nil => rcases hf₁.1 with h | h <;> exact absurd h (by decide)
            | cons _ _ => exact hi₁.1 (mem_obsSet.mpr (Finset.mem_univ mv))
    have h0adm : IsAdmissibleBlocker gDrop3 0 1 qKeep ∅ := ⟨Finset.disjoint_empty_left _, hnoarc⟩
    ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmin⟩; by_contra hne
      exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0adm
    · rintro rfl; exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
  exact ⟨hnoYX, hvalid, hdrop_empty, hkeep_ok⟩

end FormalRefutations

end SolveAll.RobustConfounderSelectionElicitation

/-!
## Section 7: Unified Main Characterization Theorem
(`SolveAll.RobustConfounderSelectionElicitation`)
-/

open SolveAll.RobustConfounderSelectionElicitation

/-- Statement of `SolveAll.RobustConfounderSelectionElicitation`: complete necessary-and-sufficient
characterization of robust confounder selection under imperfect primary-set elicitation across
Noise Models (i), (ii-det), and (ii-prob), both oracle interpretations, quantitative complexity
bounds, and formal refutations (Props E1–E4c). -/
abbrev RobustConfounderSelectionElicitationStatement : Prop :=
    -- (1) Model (i) sharp threshold for `η ∈ (0, 1/2)`: achievable iff `ε < 1/2`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε η : ℝ} (_ : 0 ≤ ε) (_ : 0 < η) (_ : η < 1 / 2),
      (∃ B : ℕ, AchievableModel1 mode n X Y ε η B) ↔ ε < 1 / 2) ∧
    -- (2) Model (i) exact-correctness threshold (`η = 0`): achievable iff `ε = 0`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε : ℝ} (_ : 0 ≤ ε) (_ : ε < 1),
      (∃ B : ℕ, AchievableModel1 mode n X Y ε 0 B) ↔ ε = 0) ∧
    -- (3) Model (i) quantitative query-complexity sandwich (constructive upper bound + adaptive
    -- Ω(n²) TV & KL lower bounds)
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε η : ℝ} (_ : 0 ≤ ε) (_ : ε < 1 / 2) (_ : 0 ≤ η) (_ : η < 1 / 2),
      ((ε = 0 ∨ 0 < η) → AchievableModel1 mode n X Y ε η (upperBudget n ε η)) ∧
      (∀ B : ℕ, AchievableModel1 mode n X Y ε η B →
        ((bridgeMult n : ℝ) * (1 - 2 * η) ≤ (1 - 2 * ε) * (B : ℝ)) ∧
        (0 < ε → 0 < η → (bridgeMult n : ℝ) * dKL η ≤ dKL ε * (B : ℝ)))) ∧
    -- (4) Model (i) high-noise barrier (`ε ≥ 1/2`): `η ≥ 1/2` for all `n ≥ 2`, and `η ≥ 1 -
    -- 2^(-⌊(n-2)/2⌋)` for `n ≥ 4`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε η : ℝ} (_ : 1 / 2 ≤ ε) {B : ℕ},
      AchievableModel1 mode n X Y ε η B →
        1 / 2 ≤ η ∧ (4 ≤ n → 1 - ((2 ^ ((n - 2) / 2) : ℕ) : ℝ)⁻¹ ≤ η)) ∧
    -- (5) Model (ii-det) sharp threshold & collapse (`n ≥ 3` or Interp. B): achievable iff `δ < 1`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) (_ : 3 ≤ n ∨ mode = .familySet)
        {X Y : Fin n} (_ : X ≠ Y) {δ η : ℝ} (_ : 0 ≤ δ) (_ : 0 ≤ η) (_ : η < 1 / 2),
      ((∃ B : ℕ, AchievableModel2Det mode n X Y δ η B) ↔ δ < 1) ∧
      (δ < 1 → ∀ B : ℕ, AchievableModel2Det mode n X Y δ η B ↔ AchievableModel1 mode n X Y 0 η B)) ∧
    -- (6) Model (ii-prob) sharp threshold & collapse (`n ≥ 3` or Interp. B):
    --     for `η ∈ (0, 1/2)`: achievable iff `δ < 1 ∧ ε < 1/2`; for `η = 0`: iff `δ < 1 ∧ ε = 0`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) (_ : 3 ≤ n ∨ mode = .familySet)
        {X Y : Fin n} (_ : X ≠ Y) {δ ε η : ℝ} (_ : 0 ≤ δ) (_ : 0 ≤ ε) (_ : 0 ≤ η) (_ : η < 1 / 2),
      (0 < η → ((∃ B : ℕ, AchievableModel2Prob mode n X Y δ ε η B) ↔ δ < 1 ∧ ε < 1 / 2)) ∧
      (ε < 1 → ((∃ B : ℕ, AchievableModel2Prob mode n X Y δ ε 0 B) ↔ δ < 1 ∧ ε = 0)) ∧
      (δ < 1 → ∀ B : ℕ, AchievableModel2Prob mode n X Y δ ε η B ↔
        AchievableModel1 mode n X Y ε η B)) ∧
    -- (7) Quantitative `δ ≥ 1` Model (ii-det)/(ii-prob) barriers & sharp `n = 2` Interp. A split
    ((∀ {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y) {δ η : ℝ} (_ : 1 ≤ δ) {B : ℕ},
        AchievableModel2Det .familySet n X Y δ η B → 1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η) ∧
     (∀ {n : ℕ} (_ : 3 ≤ n) {X Y : Fin n} (_ : X ≠ Y) {δ η : ℝ} (_ : 1 ≤ δ) {B : ℕ},
        AchievableModel2Det .singleSet n X Y δ η B → 1 - (subsetBallCard n δ : ℝ)⁻¹ ≤ η) ∧
     (∀ {X Y : Fin 2} (_ : X ≠ Y) {δ : ℝ} (_ : 0 ≤ δ),
        AchievableModel2Det .singleSet 2 X Y δ 0 1) ∧
     (∀ {X Y : Fin 2} (_ : X ≠ Y) {δ ε η : ℝ} (_ : 0 ≤ δ) {B : ℕ},
        AchievableModel2Prob .singleSet 2 X Y δ ε η B ↔ AchievableModel1 .singleSet 2 X Y ε η B)) ∧
    -- (8) Trivial 0-query uniform guessing boundary matching Interp. B's `δ ≥ 1` bound exactly
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {η : ℝ} (_ : 1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η) (B : ℕ),
      ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
        ∀ (m : ℕ) (G : CausalDAG n m) (N : NoiseKernel (Query n) (Answer n mode)),
          1 - η ≤ evalRand π N (Correct G X Y)) ∧
    -- (9) Formal refutations of verbatim specification ambiguities & Guo–Zhao (2026) Def. 7 / Eq.
    -- (5) bugs (Props E1–E4c)
    ((∀ (mode : OracleMode) {X Y : Fin 2} (hXY : X ≠ Y),
        let π_empty : RandProtocol (Query 2) (Answer 2 mode) (Output 2) 0 :=
          RandProtocol.ofDet (.halt (some ∅)) trivial
        (∀ (m : ℕ) (G : CausalDAG 2 m) (N : NoiseKernel (Query 2) (Answer 2 mode)),
          evalRand π_empty N (LiteralCorrect G X Y) = 1) ∧
        (∀ (N : NoiseKernel (Query 2) (Answer 2 mode)),
          evalRand π_empty N (Correct (smallUnadjDAG hXY) X Y) = 0)) ∧
     (∀ (mode : OracleMode) (B : ℕ) (π : RandProtocol (Query 3) (Answer 3 mode) (Output 3) B),
        ∃ (O : Query 3 → Answer 3 mode) (N₀ : NoiseKernel (Query 3) (Answer 3 mode)),
          IsValidOracle mode gFwd3 0 1 O ∧ IsValidOracle mode gRev3 0 1 O ∧
          ObeysModel1 O 0 N₀ ∧ ObeysModel2Det mode O 0 N₀ ∧
          min (evalRand π N₀ (Correct gFwd3 0 1)) (evalRand π N₀ (Correct gRev3 0 1)) ≤ 1 / 2 ∧
          min (evalRand π N₀ (LiteralCorrect gFwd3 0 1)) (evalRand π N₀ (LiteralCorrect gRev3 0 1))
            ≤ 1 / 2) ∧
     (∀ (mode : OracleMode) (B : ℕ) {η : ℝ}, η < 1 →
        ∃ (n : ℕ) (_ : 4 ≤ n) (X Y : Fin n) (_ : X ≠ Y), ¬ AchievableModel1 mode n X Y 0 η B) ∧
     ((∀ S : Finset (Fin 4), IsValidAdjSet gDesc4 0 1 S ↔ S = {2, 3}) ∧
      (∀ C, ¬ IsLiteralDef7Blocker gDesc4 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ C) ∧
      (MinPrimarySets gDesc4 0 1 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ = {{3}})) ∧
     ((¬ ∃ S : Finset (Fin 4), IsValidAdjSet gMed4 0 1 S) ∧
      IsLiteralDef7Blocker gMed4 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ {3} ∧
      ¬ IsAdmissibleBlocker gMed4 0 1 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ {3}) ∧
     ((∀ S : Finset (Fin 3), IsValidAdjSet gDrop3 0 1 S ↔ S = {2}) ∧
      MinPrimarySets gDrop3 0 1 ⟨⟨1, 2, by decide⟩, ∅, by decide, by decide⟩ = ∅ ∧
      MinPrimarySets gDrop3 0 1 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ = {∅}))

/-- **Main Unified Characterization Theorem (`SolveAll.RobustConfounderSelectionElicitation`):**
Complete necessary-and-sufficient characterization of robust confounder selection under imperfect
primary-set elicitation across Noise Models (i), (ii-det), and (ii-prob), both oracle
interpretations (`OracleMode.singleSet` / Interp. A and `OracleMode.familySet` / Interp. B),
all finite observed sizes `n = |V| ≥ 2` and arbitrary latent sizes `m : ℕ` under causal-direction
admissibility `Y ≁ X`, together with exact quantitative upper/lower query-complexity bounds, the
sharp `n = 2` Interp. A split, the 0-query guessing threshold, and formal refutations (Props
E1–E4c). -/
theorem SolveAll.RobustConfounderSelectionElicitation :
    RobustConfounderSelectionElicitationStatement := by
  -- Helper: `δ ≥ 1` implies `¬ AchievableModel2Det` for `η < 1/2` when `n ≥ 3 ∨ mode = .familySet`
  have hnot_m2det_ge1 :
    ∀ (mode : OracleMode) {n : ℕ} (hn : 2 ≤ n) (hreg : 3 ≤ n ∨ mode = .familySet)
      {X Y : Fin n} (hXY : X ≠ Y) {δ η : ℝ} (hδ : 1 ≤ δ) (hη : η < 1 / 2) {B : ℕ},
      ¬ AchievableModel2Det mode n X Y δ η B := by
    intro mode n hn hreg X Y hXY δ η hδ hη B hach
    cases mode with
    | familySet =>
      have hlb := model2_delta_ge_one_familySet hn hXY hδ hach
      have hge2 : (2 : ℝ) ≤ ((2 ^ (n - 2) + 1 : ℕ) : ℝ) := by
        have hnat : 2 ≤ 2 ^ (n - 2) + 1 := by
          have : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        exact_mod_cast hnat
      have hinv : ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        have h2eq : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        rw [h2eq]
        exact hge2
      linarith
    | singleSet =>
      have hn3 : 3 ≤ n := hreg.resolve_right (by decide)
      have hlb := model2_delta_ge_one_singleSet hn3 hXY hδ hach
      have hK_ge2 : (2 : ℝ) ≤ (subsetBallCard n δ : ℝ) := by
        have hnat : 2 ≤ subsetBallCard n δ := le_trans (by omega) (subsetBallCard_ge hn3 hδ)
        exact_mod_cast hnat
      have hinv : (subsetBallCard n δ : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        have h2eq : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        rw [h2eq]
        exact hK_ge2
      linarith
  -- Helper: exact collapse for `0 ≤ δ < 1`
  have hm2prob_collapse : ∀ (mode : OracleMode) {n : ℕ} {X Y : Fin n} {δ ε η : ℝ},
      0 ≤ δ → δ < 1 → ∀ B : ℕ,
        AchievableModel2Prob mode n X Y δ ε η B ↔ AchievableModel1 mode n X Y ε η B := by
    intro mode n X Y δ ε η hδ0 hδ1 B
    unfold AchievableModel2Prob AchievableModel1
    constructor <;> (rintro ⟨π, hπ⟩; refine ⟨π, fun m G hnoYX O hO N hN => hπ m G hnoYX O hO N ?_⟩)
    · exact (obeysModel2Prob_iff_model1_of_lt_one mode hδ0 hδ1 O ε N).mpr hN
    · exact (obeysModel2Prob_iff_model1_of_lt_one mode hδ0 hδ1 O ε N).mp hN
  have hm2det_collapse : ∀ (mode : OracleMode) {n : ℕ} {X Y : Fin n} {δ η : ℝ},
      0 ≤ δ → δ < 1 → ∀ B : ℕ,
        AchievableModel2Det mode n X Y δ η B ↔ AchievableModel1 mode n X Y 0 η B :=
    fun mode _ _ _ _ _ hδ0 hδ1 B => hm2prob_collapse mode hδ0 hδ1 B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Model (i) sharp threshold for `η ∈ (0, 1/2)`
    intro mode n hn X Y hXY ε η hε0 hη0 hη1
    constructor
    · rintro ⟨B, hB⟩
      by_contra hge; push Not at hge
      linarith [model1_eps_ge_half_impossibility mode hn hXY hge hB]
    · intro hεhalf
      exact ⟨upperBudget n ε η,
        model1_upper_bound mode hn hXY hε0 hεhalf (le_of_lt hη0) (Or.inr hη0) le_rfl⟩
  · -- (2) Model (i) exact-correctness threshold (`η = 0`)
    intro mode n hn X Y hXY ε hε0 hε1
    constructor
    · rintro ⟨B, hB⟩
      by_contra hne
      exact model1_eta_zero_impossibility mode hn hXY (lt_of_le_of_ne hε0 (Ne.symm hne)) hε1 hB
    · rintro rfl
      exact ⟨upperBudget n 0 0, model1_upper_bound mode hn hXY le_rfl (by
        norm_num) le_rfl (Or.inl rfl) le_rfl⟩
  · -- (3) Quantitative sandwich
    intro mode n hn X Y hXY ε η hε0 hε1 hη0 hη1
    exact ⟨fun hcase => model1_upper_bound mode hn hXY hε0 hε1 hη0 hcase le_rfl,
      fun B hB => model1_lower_bound mode hn hXY hε0 hε1 hη0 hη1 hB⟩
  · -- (4) High-noise barrier (`ε ≥ 1/2`)
    intro mode n hn X Y hXY ε η hε B hach
    exact ⟨model1_eps_ge_half_impossibility mode hn hXY hε hach,
      fun hn4 => model1_eps_ge_half_impossibility_ge4 mode hn4 hXY hε hach⟩
  · -- (5) Model (ii-det) sharp threshold & collapse
    intro mode n hn hreg X Y hXY δ η hδ0 hη0 hη1
    refine ⟨?_, fun hδ1 B => hm2det_collapse mode hδ0 hδ1 B⟩
    constructor
    · rintro ⟨B, hB⟩
      by_contra hge; push Not at hge
      exact hnot_m2det_ge1 mode hn hreg hXY hge hη1 hB
    · intro hδ1
      refine ⟨upperBudget n 0 η, (hm2det_collapse mode hδ0 hδ1 _).mpr ?_⟩
      exact model1_upper_bound mode hn hXY le_rfl (by norm_num) hη0 (Or.inl rfl) le_rfl
  · -- (6) Model (ii-prob) sharp threshold & collapse
    intro mode n hn hreg X Y hXY δ ε η hδ0 hε0 hη0 hη1
    refine ⟨?_, ?_, fun hδ1 B => hm2prob_collapse mode hδ0 hδ1 B⟩
    · intro hηpos
      constructor
      · rintro ⟨B, hB⟩
        constructor
        · by_contra hge; push Not at hge
          exact hnot_m2det_ge1 mode hn hreg hXY hge hη1 (achievableModel2Det_of_prob hε0 hB)
        · by_contra hge; push Not at hge
          linarith
            [model1_eps_ge_half_impossibility mode hn hXY hge
            (achievableModel1_of_model2Prob hδ0 hB)]
      · rintro ⟨hδ1, hε1⟩
        refine ⟨upperBudget n ε η, (hm2prob_collapse mode hδ0 hδ1 _).mpr ?_⟩
        exact model1_upper_bound mode hn hXY hε0 hε1 hη0 (Or.inr hηpos) le_rfl
    · intro hε1
      constructor
      · rintro ⟨B, hB⟩
        constructor
        · by_contra hge; push Not at hge
          exact hnot_m2det_ge1 mode hn hreg hXY hge (by
            norm_num) (achievableModel2Det_of_prob hε0 hB)
        · by_contra hne
          exact model1_eta_zero_impossibility mode hn hXY (lt_of_le_of_ne hε0 (Ne.symm hne)) hε1
            (achievableModel1_of_model2Prob hδ0 hB)
      · rintro ⟨hδ1, rfl⟩
        refine ⟨upperBudget n 0 0, (hm2prob_collapse mode hδ0 hδ1 _).mpr ?_⟩
        exact model1_upper_bound mode hn hXY le_rfl (by norm_num) le_rfl (Or.inl rfl) le_rfl
  · -- (7) Quantitative `δ ≥ 1` barriers & sharp `n = 2` Interp. A split
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn X Y hXY δ η hδ B hach; exact model2_delta_ge_one_familySet hn hXY hδ hach
    · intro n hn X Y hXY δ η hδ B hach; exact model2_delta_ge_one_singleSet hn hXY hδ hach
    · intro X Y hXY δ hδ0; exact n2_singleSet_model2Det_achievable hXY hδ0
    · intro X Y hXY δ ε η hδ0 B; exact n2_singleSet_model2Prob_iff_model1 hXY hδ0
  · -- (8) Trivial 0-query guessing boundary
    intro mode n hn X Y hXY η hη B
    exact trivial_zero_query_guessing mode hn hXY hη B
  · -- (9) Formal refutations (Props E1–E4c)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro mode X Y hXY; exact literal_biconditional_trivialization_n2 mode hXY
    · intro mode B π; exact (causal_direction_necessity_n3 mode B π).2
    · intro mode B η hη; exact unbounded_V_noiseless_impossibility mode B hη
    · exact ⟨guo_zhao_def7_completeness_refutation_Gdesc4.2.1,
        guo_zhao_def7_completeness_refutation_Gdesc4.2.2.1,
        guo_zhao_def7_completeness_refutation_Gdesc4.2.2.2.2⟩
    · exact ⟨guo_zhao_def7_soundness_refutation_Gmed.2.1,
        guo_zhao_def7_soundness_refutation_Gmed.2.2.1,
        guo_zhao_def7_soundness_refutation_Gmed.2.2.2⟩
    · exact ⟨guo_zhao_eq5_completeness_refutation_Gdrop.2.1,
        guo_zhao_eq5_completeness_refutation_Gdrop.2.2.1,
        guo_zhao_eq5_completeness_refutation_Gdrop.2.2.2⟩

end

end Papers.robust_confounder_elicitation
