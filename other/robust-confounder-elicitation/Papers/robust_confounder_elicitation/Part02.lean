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

public import Papers.robust_confounder_elicitation.Part01

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 2)

Part 2 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section DAGCore
variable {W : Type*}
namespace DAGWalk

lemma dirOpen_no_coll_is_colliderFree {R : W → W → Prop} {C : Set W} {u v : W} {w : DAGWalk R u v}
    (ho : IsOpenWith R (fun x => x ∈ C) (fun x => x ∉ C) w)
    (hno : InternalSatisfies (fun x => x ∉ C) w) :
    IsOpenWith R (fun _ => False) (fun _ => True) w := by
  induction w with
  | nil => trivial
  | cons _ rest ih =>
    cases rest with
    | nil => trivial
    | cons _ _ =>
      dsimp [IsOpenWith] at ho ⊢
      split_ifs with hc
      · rw [ite_eq_left hc] at ho
        exact False.elim (hno.1 ho.1)
      · exact ⟨trivial, ih ho.2 hno.2⟩

lemma map_startsBwd {R₁ R₂ : W → W → Prop} (hsub : ∀ u v, R₁ u v → R₂ u v)
    {u v : W} {w : DAGWalk R₁ u v} (hsb : w.StartsBwd) : (w.map hsub).StartsBwd := by
  cases w with
  | nil => exact absurd hsb id
  | cons _ _ => exact hsub _ _ hsb

lemma map_endsFwd {R₁ R₂ : W → W → Prop} (hsub : ∀ u v, R₁ u v → R₂ u v)
    {u v : W} {w : DAGWalk R₁ u v} (hef : w.EndsFwd) : (w.map hsub).EndsFwd := by
  induction w with
  | nil => exact absurd hef id
  | cons _ rest ih =>
    cases rest with
    | nil => exact hsub _ _ hef
    | cons _ _ => exact ih hef

lemma map_colliderFree_of_dirOpen {R₁ R₂ : W → W → Prop} {topo : W → ℕ}
    (hac₂ : ∀ u v, R₂ u v → topo u < topo v) (hsub : ∀ u v, R₁ u v → R₂ u v)
    {S₁ S₂ : Set W} (hS : S₁ ⊆ S₂) {u v : W} {w : DAGWalk R₁ u v}
    (ho : IsOpenWith R₁ (fun x => x ∈ S₁) (fun x => x ∉ S₁) w)
    (hno : InternalSatisfies (fun x => x ∉ S₂) w) :
    IsOpenWith R₂ (fun _ => False) (fun x => x ∉ S₂) (w.map hsub) := by
  induction w with
  | nil => trivial
  | cons h₁ rest ih =>
    rename_i u₁ v₁ _
    cases rest with
    | nil => trivial
    | cons h₂ r =>
      rename_i x₁
      dsimp [map, IsOpenWith] at ho ⊢
      have hnc₁ : ¬ (R₁ u₁ v₁ ∧ R₁ x₁ v₁) := by
        intro hc
        rw [ite_eq_left hc] at ho
        exact hno.1 (hS ho.1)
      have hnc₂ : ¬ (R₂ u₁ v₁ ∧ R₂ x₁ v₁) := by
        intro ⟨h2a, h2b⟩
        rcases h₁ with ha1 | ha1
        · rcases h₂ with ha2 | ha2
          · exact acyclic_asymm hac₂ (hsub _ _ ha2) h2b
          · exact hnc₁ ⟨ha1, ha2⟩
        · exact acyclic_asymm hac₂ (hsub _ _ ha1) h2a
      rw [ite_eq_right hnc₂]
      exact ⟨hno.1, ih ho.2 hno.2⟩

end DAGWalk

/-! ### Causal DAG Specific Definitions: `cn`, `forb`, `pbdRel`, `IsValidAdjSet`, `AdjustVLT`,
`HasConfoundingArc`, `DistrictEdge`, `MinPrimarySets` -/

section CausalDefs

variable {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)

/-- Observed embedding into `Fin n ⊕ Fin m`. -/
abbrev obs (v : Fin n) : Fin n ⊕ Fin m := Sum.inl v

/-- Causal nodes on directed paths from `X` to `Y` (excluding `X`). -/
def cn : Set (Fin n ⊕ Fin m) :=
  { v | v ≠ Sum.inl X ∧ Reaches G.edge (Sum.inl X) v ∧ Reaches G.edge v (Sum.inl Y) }

/-- Forbidden set `de_G(cn(X, Y))`. -/
def forb : Set (Fin n ⊕ Fin m) :=
  de G.edge (cn G X Y)

/-- Proper back-door graph relation `R_pbd`: deletes outgoing edges from `X` into `cn(X, Y)`. -/
def pbdRel (u v : Fin n ⊕ Fin m) : Prop :=
  G.edge u v ∧ ¬ (u = Sum.inl X ∧ v ∈ cn G X Y)

/-- Ancestrally `C`-open walk in `R`. -/
def IsAncOpen (R : W → W → Prop) (C : Set W) {u v : W} (w : DAGWalk R u v) : Prop :=
  DAGWalk.IsOpenWith R (fun x => x ∈ an R C) (fun x => x ∉ C) w

/-- Directly (non-ancestrally) `C`-open walk in `R`. -/
def IsDirOpen (R : W → W → Prop) (C : Set W) {u v : W} (w : DAGWalk R u v) : Prop :=
  DAGWalk.IsOpenWith R (fun x => x ∈ C) (fun x => x ∉ C) w

/-- `d`-separation: no simple ancestrally `C`-open path between `a` and `b` in `R`. -/
def DSep (R : W → W → Prop) (a b : W) (C : Set W) : Prop :=
  ∀ w : DAGWalk R a b, w.IsSimple → ¬ IsAncOpen R C w

/-- Observed image of a `Finset (Fin n)` inside `Fin n ⊕ Fin m`. -/
def obsSet (S : Finset (Fin n)) : Set (Fin n ⊕ Fin m) :=
  (fun v => Sum.inl v) '' (S : Set (Fin n))

lemma mem_obsSet {S : Finset (Fin n)} {v : Fin n} :
    (Sum.inl v : Fin n ⊕ Fin m) ∈ obsSet S ↔ v ∈ S := by
  simp [obsSet]

lemma inr_not_mem_obsSet {S : Finset (Fin n)} {u : Fin m} :
    (Sum.inr u : Fin n ⊕ Fin m) ∉ obsSet S := by
  simp [obsSet]

/-- Generalized Adjustment Criterion `S ∈ A(X, Y; G)` (Shpitser et al. 2010 / Perković et al.
2018). -/
def IsValidAdjSet (S : Finset (Fin n)) : Prop :=
  X ∉ S ∧ Y ∉ S ∧
  (∀ v ∈ S, (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y) ∧
  DSep (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) (obsSet S)

open Classical in
/-- Observed descendants of `{X, Y}`: `F_XY(G)`. -/
noncomputable def descXY : Finset (Fin n) :=
  Finset.univ.filter (fun v => (Sum.inl v : Fin n ⊕ Fin m) ∈ de G.edge {Sum.inl X, Sum.inl Y})

open Classical in
lemma mem_descXY {v : Fin n} :
    v ∈ descXY G X Y ↔
      Reaches G.edge (Sum.inl X) (Sum.inl v) ∨ Reaches G.edge (Sum.inl Y) (Sum.inl v) := by
  unfold descXY
  rw [Finset.mem_filter]
  simp [de]

open Classical in
/-- Canonical maximal non-descendant ancestral adjustment set `Z_G = Adjust_VLT`. -/
noncomputable def AdjustVLT : Finset (Fin n) :=
  Finset.univ.filter (fun v =>
    (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} ∧
    (Sum.inl v : Fin n ⊕ Fin m) ∉ de G.edge {Sum.inl X, Sum.inl Y})

open Classical in
lemma mem_adjustVLT {v : Fin n} :
    v ∈ AdjustVLT G X Y ↔
      (Reaches G.edge (Sum.inl v) (Sum.inl X) ∨ Reaches G.edge (Sum.inl v) (Sum.inl Y)) ∧
      ¬ Reaches G.edge (Sum.inl X) (Sum.inl v) ∧ ¬ Reaches G.edge (Sum.inl Y) (Sum.inl v) := by
  unfold AdjustVLT
  rw [Finset.mem_filter]
  simp [an, de, not_or]

/-- Directed path of length ≥ 1 avoiding `Avoid` on all vertices except the endpoint. -/
def DirPathAvoid (R : W → W → Prop) (Avoid : Set W) (c target : W) : Prop :=
  ∃ w : DAGWalk R c target, 0 < w.length ∧ DAGWalk.AllFwd w ∧
    c ∉ Avoid ∧ DAGWalk.InternalSatisfies (fun x => x ∉ Avoid) w

/-- Confounding arc `A ↔_G B | T`. -/
def HasConfoundingArc (A B : Fin n) (T : Finset (Fin n)) : Prop :=
  let Obs := obsSet (m := m) (insert A (insert B T))
  ∃ c : Fin n ⊕ Fin m,
    DirPathAvoid G.edge Obs c (Sum.inl A) ∧
    DirPathAvoid G.edge Obs c (Sum.inl B)

/-- District edge on `S̄ = S ∪ {X, Y}`. -/
def DistrictEdge (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  let Sbar := insert X (insert Y S)
  u ∈ Sbar ∧ v ∈ Sbar ∧ u ≠ v ∧ HasConfoundingArc G u v ((Sbar.erase u).erase v)

/-- Unordered distinct observed pair `(fst < snd)`. -/
structure Pair (n : ℕ) where
  /-- Field `fst` of `Pair`. -/
  fst : Fin n
  /-- Field `snd` of `Pair`. -/
  snd : Fin n
  hlt : fst < snd
  deriving DecidableEq

instance (n : ℕ) : Fintype (Pair n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 < p.2 }
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun p => ⟨(p.fst, p.snd), p.hlt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

lemma card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  have heq : Fintype.card (Pair n) = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card :=
    by
    symm
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun s =>
          let h2 := (Finset.mem_powersetCard.mp s.property).2
          have hne : s.val.Nonempty := Finset.card_pos.mp (by omega)
          let a := s.val.min' hne
          let b := s.val.max' hne
          have hlt : a < b := by
            by_contra hge
            have hle : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem _ hne)
            have hab : a = b := le_antisymm hle (le_of_not_gt hge)
            have hsub : s.val ⊆ {a} := by
              intro x hx
              rw [Finset.mem_singleton]
              have h1 := Finset.min'_le _ x hx
              have h2' := Finset.le_max' _ x hx
              exact le_antisymm (hab ▸ h2') h1
            have hcard := Finset.card_le_card hsub
            simp at hcard
            omega
          ⟨a, b, hlt⟩
        invFun := fun p =>
          ⟨{p.fst, p.snd}, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.hlt)⟩⟩
        left_inv := by
          intro ⟨s, hs⟩
          ext x
          have h2 := (Finset.mem_powersetCard.mp hs).2
          have hne : s.Nonempty := Finset.card_pos.mp (by omega)
          have hlt : s.min' hne < s.max' hne := by
            by_contra hge
            have hab : s.min' hne = s.max' hne :=
              le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ hne)) (le_of_not_gt hge)
            have hsub : s ⊆ {s.min' hne} := fun y hy =>
              Finset.mem_singleton.mpr
                (le_antisymm (hab ▸ Finset.le_max' _ y hy) (Finset.min'_le _ y hy))
            have := Finset.card_le_card hsub; simp at this; omega
          have hsub : ({s.min' hne, s.max' hne} : Finset (Fin n)) ⊆ s := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.min'_mem _ hne
            · exact Finset.max'_mem _ hne
          have hcard : ({s.min' hne, s.max' hne} : Finset (Fin n)).card = s.card := by
            rw [Finset.card_pair (ne_of_lt hlt), h2]
          have heqs := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          simp [heqs]
        right_inv := by
          intro ⟨a, b, hlt⟩
          have hne : ({a, b} : Finset (Fin n)).Nonempty := by simp
          have hmin : ({a, b} : Finset (Fin n)).min' hne = a := by
            apply le_antisymm
            · exact Finset.min'_le _ a (by simp)
            · apply Finset.le_min'; intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> [exact le_rfl; exact le_of_lt hlt]
          have hmax : ({a, b} : Finset (Fin n)).max' hne = b := by
            apply le_antisymm
            · apply Finset.max'_le; intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> [exact le_of_lt hlt; exact le_rfl]
            · exact Finset.le_max' _ b (by simp)
          dsimp only
          simp only [Pair.mk.injEq]
          exact ⟨hmin, hmax⟩ }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A primary-set query `(p, T)` with `p.fst ∉ T` and `p.snd ∉ T`. -/
structure Query (n : ℕ) where
  /-- Field `pair` of `Query`. -/
  pair : Pair n
  /-- Field `cond` of `Query`. -/
  cond : Finset (Fin n)
  hfst : pair.fst ∉ cond
  hsnd : pair.snd ∉ cond
  deriving DecidableEq

instance (n : ℕ) : Fintype (Query n) :=
  Fintype.ofEquiv { q : Pair n × Finset (Fin n) // q.1.fst ∉ q.2 ∧ q.1.snd ∉ q.2 }
    { toFun := fun q => ⟨q.val.1, q.val.2, q.property.1, q.property.2⟩
      invFun := fun q => ⟨(q.pair, q.cond), q.hfst, q.hsnd⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Repaired `(X, Y)`-admissible primary blocking set predicate (forbids ONLY `de(X) ∪ de(Y)`). -/
def IsAdmissibleBlocker (q : Query n) (C : Finset (Fin n)) : Prop :=
  Disjoint C (insert q.pair.fst (insert q.pair.snd (q.cond ∪ descXY G X Y))) ∧
  ¬ HasConfoundingArc G q.pair.fst q.pair.snd (q.cond ∪ C)

open Classical in
/-- Family `L*(A, B; T)` of inclusion-minimal `(X, Y)`-admissible primary blocking sets. -/
noncomputable def MinPrimarySets (q : Query n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun C =>
    IsAdmissibleBlocker G X Y q C ∧
    ∀ C' : Finset (Fin n), C' ⊂ C → ¬ IsAdmissibleBlocker G X Y q C')

lemma mem_minPrimarySets {q : Query n} {C : Finset (Fin n)} :
    C ∈ MinPrimarySets G X Y q ↔
      IsAdmissibleBlocker G X Y q C ∧
      ∀ C' : Finset (Fin n), C' ⊂ C → ¬ IsAdmissibleBlocker G X Y q C' := by
  simp [MinPrimarySets]

lemma exists_minPrimary_of_admissible {q : Query n} {C₀ : Finset (Fin n)}
    (hC₀ : IsAdmissibleBlocker G X Y q C₀) :
    ∃ C ∈ MinPrimarySets G X Y q, C ⊆ C₀ := by
  -- Strong induction on `C₀.card`
  suffices ∀ k (C : Finset (Fin n)), C.card ≤ k → IsAdmissibleBlocker G X Y q C →
      ∃ C' ∈ MinPrimarySets G X Y q, C' ⊆ C from this C₀.card C₀ le_rfl hC₀
  intro k
  induction k with
  | zero =>
    intro C hcard hC
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hC0
    refine ⟨∅,
      (mem_minPrimarySets G X Y).mpr ⟨hC, fun C' hss => absurd hss (Finset.not_ssubset_empty C')⟩,
      Finset.Subset.refl _⟩
  | succ k ih =>
    intro C hcard hC
    by_cases hmin : ∀ C' : Finset (Fin n), C' ⊂ C → ¬ IsAdmissibleBlocker G X Y q C'
    · exact ⟨C, (mem_minPrimarySets G X Y).mpr ⟨hC, hmin⟩, Finset.Subset.refl _⟩
    · push Not at hmin
      rcases hmin with ⟨C', hss, hC'⟩
      have hcard' : C'.card ≤ k :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hss) hcard)
      rcases ih C' hcard' hC' with ⟨C'', hmem'', hsub''⟩
      exact ⟨C'', hmem'', hsub''.trans hss.1⟩

/-- Lemma L1.1(4): `pbdRel` inherits strict topological acyclicity from `G`. -/
lemma pbdRel_acyclic (u v : Fin n ⊕ Fin m) (h : pbdRel G X Y u v) :
    G.topo u < G.topo v :=
  G.acyclic u v h.1

/-- Lemma L1.2: Properties of `forb` and `pbdRel`. -/
lemma forb_subset_deX : forb G X Y ⊆ de G.edge {Sum.inl X} \ {Sum.inl X} := by
  rintro v ⟨w, ⟨hwne, hXw, _⟩, hwv⟩
  refine ⟨⟨Sum.inl X, Set.mem_singleton _, hXw.trans hwv⟩, ?_⟩
  intro hvX
  rw [Set.mem_singleton_iff] at hvX
  subst hvX
  have h1 := reaches_topo_lt G.acyclic hXw (Ne.symm hwne)
  have h2 := reaches_topo_le G.acyclic hwv
  omega

lemma an_pbd_eq_an_of_disjoint_forb {C : Set (Fin n ⊕ Fin m)}
    (hdisj : ∀ c ∈ C, c ∉ forb G X Y) :
    an (pbdRel G X Y) C = an G.edge C := by
  ext u
  constructor
  · exact fun hu => an_mono (R₁ := pbdRel G X Y) (R₂ := G.edge) (fun _ _ h => h.1) subset_rfl hu
  · rintro ⟨c, hc, hreach⟩
    refine ⟨c, hc, ?_⟩
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep hrest ih =>
      rename_i a b
      apply Relation.ReflTransGen.head _ ih
      refine ⟨hstep, ?_⟩
      rintro ⟨rfl, hbcn⟩
      exact hdisj c hc ⟨b, hbcn, hrest⟩

lemma pbd_no_directed_XY (hXY : X ≠ Y) :
    ¬ Reaches (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) := by
  intro hreach
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨b, hstep, hrest⟩
  · exact hXY (Sum.inl.inj heq)
  · have hbne : b ≠ Sum.inl X := fun h => acyclic_irrefl G.acyclic (Sum.inl X) (h ▸ hstep.1)
    have hbcn : b ∈ cn G X Y :=
      ⟨hbne, Relation.ReflTransGen.single hstep.1,
        Relation.ReflTransGen.mono (fun _ _ h => h.1) b (Sum.inl Y) hrest⟩
    exact hstep.2 ⟨rfl, hbcn⟩

open Classical in
/-- Lemma L1.3: Under `Y ∉ an(X)`, `AdjustVLT` equals `(an(X,Y) ∩ V) \ (forb ∪ {X,Y})`. -/
lemma adjustVLT_eq_of_no_Y_to_X (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X)) :
    ∀ v : Fin n, v ∈ AdjustVLT G X Y ↔
      v ≠ X ∧ v ≠ Y ∧
      (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} ∧
      (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y := by
  intro v
  rw [AdjustVLT, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨han, hnde⟩
    refine ⟨?_, ?_, han, ?_⟩
    · intro hvX; subst hvX; exact hnde ⟨Sum.inl v, Or.inl rfl, Relation.ReflTransGen.refl⟩
    · intro hvY; subst hvY; exact hnde ⟨Sum.inl v, Or.inr rfl, Relation.ReflTransGen.refl⟩
    · intro hforb
      rcases forb_subset_deX G X Y hforb with ⟨⟨a, ha, hav⟩, _⟩
      rw [Set.mem_singleton_iff] at ha; subst ha
      exact hnde ⟨Sum.inl X, Or.inl rfl, hav⟩
  · rintro ⟨hvX, hvY, han, hnforb⟩
    refine ⟨han, ?_⟩
    rintro ⟨b, hb, hbv⟩
    rcases han with ⟨a, ha, hva⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have := reaches_antisymm G.acyclic hva hbv; exact hvX (Sum.inl.inj this)
    · exact hnoYX (hbv.trans hva)
    · exact hnforb ⟨Sum.inl v, ⟨fun h => hvX (Sum.inl.inj h), hbv, hva⟩, Relation.ReflTransGen.refl⟩
    · have := reaches_antisymm G.acyclic hva hbv; exact hvY (Sum.inl.inj this)

/-- Lemma L1.4(1): Confounding arc symmetry. -/
lemma hasConfoundingArc_symm {A B : Fin n} {T : Finset (Fin n)} :
    HasConfoundingArc G A B T ↔ HasConfoundingArc G B A T := by
  unfold HasConfoundingArc
  have heq : insert A (insert B T) = insert B (insert A T) := Finset.insert_comm A B T
  rw [heq]
  constructor <;> rintro ⟨c, h1, h2⟩ <;> exact ⟨c, h2, h1⟩

/-- Lemma L1.4(3): Monotonicity of confounding arcs in `T`. -/
lemma hasConfoundingArc_mono {A B : Fin n} {T₁ T₂ : Finset (Fin n)} (hsub : T₁ ⊆ T₂) :
    HasConfoundingArc G A B T₂ → HasConfoundingArc G A B T₁ := by
  rintro ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
  have hobs :
    obsSet (m := m) (insert A (insert B T₁)) ⊆ obsSet (m := m) (insert A (insert B T₂)) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert] at hv ⊢
    rcases hv with rfl | rfl | hT
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (hsub hT))
  refine ⟨c, ⟨w₁, hl₁, hf₁, fun h => hc₁ (hobs h), ?_⟩, ⟨w₂, hl₂, hf₂, fun h => hc₂ (hobs h), ?_⟩⟩
  · rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hi₁ ⊢
    exact DAGWalk.isOpenWith_mono (fun _ hx h => hx (hobs h)) (fun _ hx h => hx (hobs h)) w₁ hi₁
  · rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hi₂ ⊢
    exact DAGWalk.isOpenWith_mono (fun _ hx h => hx (hobs h)) (fun _ hx h => hx (hobs h)) w₂ hi₂

/-- Lemma L1.4(2): Collider-free walk characterization of confounding arcs. -/
lemma hasConfoundingArc_iff_walk {A B : Fin n} {T : Finset (Fin n)} :
    HasConfoundingArc G A B T ↔
      ∃ w : DAGWalk G.edge (Sum.inl A) (Sum.inl B),
        w.StartsBwd ∧ w.EndsFwd ∧
        DAGWalk.IsOpenWith G.edge (fun _ => False) (fun x =>
          x ∉ obsSet (insert A (insert B T))) w := by
  set Obs := obsSet (m := m) (insert A (insert B T))
  constructor
  · rintro ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
    have hcf₁ := DAGWalk.allFwd_isOpenWith G.acyclic (C := fun _ => False) hf₁ hi₁
    have hcf₂ := DAGWalk.allFwd_isOpenWith G.acyclic (C := fun _ => False) hf₂ hi₂
    refine ⟨w₁.reverse.append w₂, ?_, ?_, ?_⟩
    · rw [DAGWalk.startsBwd_append (by simpa using hl₁), DAGWalk.startsBwd_reverse]
      exact DAGWalk.allFwd_endsFwd hl₁ hf₁
    · rw [DAGWalk.endsFwd_append w₁.reverse hl₂]
      exact DAGWalk.allFwd_endsFwd hl₂ hf₂
    · rw [DAGWalk.isOpenWith_append_iff (by simpa using hl₁) hl₂]
      refine ⟨(DAGWalk.isOpenWith_reverse_iff w₁).mpr hcf₁, hcf₂, ?_⟩
      have hnb₂ : ¬ w₂.StartsBwd :=
        DAGWalk.startsFwd_not_bwd G.acyclic (DAGWalk.allFwd_startsFwd hl₂ hf₂)
      rw [ite_eq_right (fun h => hnb₂ h.2)]
      exact hc₁
  · rintro ⟨w, hsb, hef, hopen⟩
    suffices ∀ {u v : Fin n ⊕ Fin m} (w : DAGWalk G.edge u v),
        w.StartsBwd → w.EndsFwd →
        DAGWalk.IsOpenWith G.edge (fun _ => False) (fun x => x ∉ Obs) w →
        ∃ c, DirPathAvoid G.edge Obs c u ∧ DirPathAvoid G.edge Obs c v from
      this w hsb hef hopen
    intro u v w hsb hef hopen
    induction w with
    | nil => exact absurd hsb id
    | @cons u₁ mid _ h₁ rest ih =>
      cases rest with
      | nil => exact absurd hef (acyclic_asymm G.acyclic hsb)
      | @cons _ next _ h₂ r =>
        dsimp [DAGWalk.IsOpenWith] at hopen
        have hnc : ¬ (G.edge u₁ mid ∧ G.edge next mid) :=
          fun hc => acyclic_asymm G.acyclic hsb hc.1
        rw [ite_eq_right hnc] at hopen
        have hmid : mid ∉ Obs := hopen.1
        rcases h₂ with hfwd | hbwd
        · have hcf_true :
            DAGWalk.IsOpenWith G.edge (fun _ => False) (fun _ => True) (.cons (Or.inl hfwd) r) :=
            DAGWalk.isOpenWith_mono (fun _ h => h) (fun _ _ => trivial) _ hopen.2
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd G.acyclic hcf_true hfwd
          have hint : DAGWalk.InternalSatisfies (fun x => x ∉ Obs) (.cons (Or.inl hfwd) r) := by
            rw [DAGWalk.internalSatisfies_eq_isOpenWith]
            exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h) (fun _ h => h) _ hopen.2
          exact ⟨mid,
            ⟨.cons (Or.inl hsb) .nil, Nat.succ_pos 0, ⟨hsb, trivial⟩, hmid, trivial⟩,
            ⟨.cons (Or.inl hfwd) r, Nat.succ_pos _, hall, hmid, hint⟩⟩
        · rcases ih hbwd hef hopen.2 with ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, h₂'⟩
          refine ⟨c,
            ⟨w₁.append (.cons (Or.inl hsb) .nil), ?_, DAGWalk.allFwd_append hf₁ ⟨hsb, trivial⟩,
            hc₁, ?_⟩, h₂'⟩
          · simp only [DAGWalk.length_append]
            omega
          · have hsb' : G.edge mid u₁ := hsb
            rw [DAGWalk.internalSatisfies_append_iff hl₁ (q :=
              .cons (Or.inl hsb') .nil) (Nat.succ_pos 0)]
            exact ⟨hi₁, trivial, hmid⟩

/-- Key branching-peak lemma: every confounding arc between `A ≠ B` has a peak `c`
with two DISTINCT children `a₁ ≠ b₁` on its directed paths to `A` and `B`. -/
lemma confoundingArc_exists_branch_peak {A B : Fin n} (hAB : A ≠ B) {T : Finset (Fin n)}
    (harc : HasConfoundingArc G A B T) :
    let Obs := obsSet (m := m) (insert A (insert B T))
    ∃ (c a₁ b₁ : Fin n ⊕ Fin m),
      c ∉ Obs ∧ G.edge c a₁ ∧ G.edge c b₁ ∧ a₁ ≠ b₁ ∧
      (a₁ = Sum.inl A ∨ DirPathAvoid G.edge Obs a₁ (Sum.inl A)) ∧
      (b₁ = Sum.inl B ∨ DirPathAvoid G.edge Obs b₁ (Sum.inl B)) := by
  set Obs := obsSet (m := m) (insert A (insert B T))
  rcases harc with ⟨c₀, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
  suffices ∀ k (c : Fin n ⊕ Fin m)
      (w₁ : DAGWalk G.edge c (Sum.inl A)) (w₂ : DAGWalk G.edge c (Sum.inl B)),
      w₁.length ≤ k → 0 < w₁.length → 0 < w₂.length →
      DAGWalk.AllFwd w₁ → DAGWalk.AllFwd w₂ →
      c ∉ Obs →
      DAGWalk.InternalSatisfies (fun x => x ∉ Obs) w₁ →
      DAGWalk.InternalSatisfies (fun x => x ∉ Obs) w₂ →
      ∃ (c' a₁ b₁ : Fin n ⊕ Fin m),
        c' ∉ Obs ∧ G.edge c' a₁ ∧ G.edge c' b₁ ∧ a₁ ≠ b₁ ∧
        (a₁ = Sum.inl A ∨ DirPathAvoid G.edge Obs a₁ (Sum.inl A)) ∧
        (b₁ = Sum.inl B ∨ DirPathAvoid G.edge Obs b₁ (Sum.inl B)) from
    this w₁.length c₀ w₁ w₂ le_rfl hl₁ hl₂ hf₁ hf₂ hc₁ hi₁ hi₂
  intro k
  induction k with
  | zero =>
    intro c w₁ _ hlen hl₁
    omega
  | succ k ih =>
    intro c w₁ w₂ hlen hl₁ hl₂ hf₁ hf₂ hc hi₁ hi₂
    cases w₁ with
    | nil => exact absurd hl₁ (Nat.lt_irrefl 0)
    | @cons _ a₁ _ _ r₁ =>
      cases w₂ with
      | nil => exact absurd hl₂ (Nat.lt_irrefl 0)
      | @cons _ b₁ _ _ r₂ =>
        by_cases hne : a₁ ≠ b₁
        · refine ⟨c, a₁, b₁, hc, hf₁.1, hf₂.1, hne, ?_, ?_⟩
          · cases r₁ with
            | nil => exact Or.inl rfl
            | cons h' r' => exact Or.inr ⟨.cons h' r', Nat.succ_pos _, hf₁.2, hi₁.1, hi₁.2⟩
          · cases r₂ with
            | nil => exact Or.inl rfl
            | cons h' r' => exact Or.inr ⟨.cons h' r', Nat.succ_pos _, hf₂.2, hi₂.1, hi₂.2⟩
        · push Not at hne
          subst hne
          cases r₁ with
          | nil =>
            cases r₂ with
            | nil => exact absurd rfl hAB
            | cons _ _ =>
              exact absurd (mem_obsSet.mpr (Finset.mem_insert_self A _)) hi₂.1
          | cons h₁' r₁' =>
            cases r₂ with
            | nil =>
              exact absurd (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self B _)))
                hi₁.1
            | cons h₂' r₂' =>
              have hlen' : (DAGWalk.cons h₁' r₁').length ≤ k := by
                simp only [DAGWalk.length_cons] at hlen ⊢; omega
              exact ih a₁ (.cons h₁' r₁') (.cons h₂' r₂') hlen' (Nat.succ_pos _) (Nat.succ_pos _)
                hf₁.2 hf₂.2 hi₁.1 hi₁.2 hi₂.2

end CausalDefs
end DAGCore

/-!
## Section 2: Graphical Core & BFS-Free `O(n²)` Noiseless Closure
-/

section GraphicalClosure

variable {W : Type*}

/-- Lemma L2.1: Walk-Path d-Separation Equivalence (Guo-Zhao Lemma 2). -/
lemma walk_path_dsep_equiv {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {a b : W} (hab : a ≠ b)
    {C : Set W} (ha : a ∉ C) (hb : b ∉ C) :
    ((∃ w : DAGWalk R a b, w.IsSimple ∧ IsAncOpen R C w) ↔
     (∃ w : DAGWalk R a b, IsAncOpen R C w)) ∧
    ((∃ w : DAGWalk R a b, IsAncOpen R C w) ↔
     (∃ w : DAGWalk R a b, IsDirOpen R C w ∧
       DAGWalk.InternalSatisfies (fun x => x ≠ a ∧ x ≠ b) w)) := by
  -- Part 1: `(∃ simple anc-open) ↔ (∃ anc-open)` via minimum-length deduplication
  have h1 : (∃ w : DAGWalk R a b, w.IsSimple ∧ IsAncOpen R C w) ↔
            (∃ w : DAGWalk R a b, IsAncOpen R C w) := by
    constructor
    · rintro ⟨w, _, ho⟩; exact ⟨w, ho⟩
    · rintro ⟨w₀, ho₀⟩
      suffices ∀ k (w : DAGWalk R a b), w.length ≤ k → IsAncOpen R C w →
          ∃ w' : DAGWalk R a b, w'.IsSimple ∧ IsAncOpen R C w' from
        this w₀.length w₀ le_rfl ho₀
      intro k
      induction k with
      | zero =>
        intro w hlen _
        cases w with
        | nil => exact absurd rfl hab
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro w hlen ho
        by_cases hs : w.IsSimple
        · exact ⟨w, hs, ho⟩
        · rcases DAGWalk.exists_cycle_of_not_nodup w hs with ⟨v, p, q, r, hqpos, rfl⟩
          -- Case split on whether `p = nil`, `r = nil`, or both non-nil
          cases p with
          | nil =>
            have hrlen : r.length ≤ k := by simp at hlen; omega
            have hro : IsAncOpen R C r := by
              cases r with
              | nil => exact absurd rfl hab
              | cons h₁ r₁ =>
                exact ((DAGWalk.isOpenWith_append_iff hqpos (q :=
                  .cons h₁ r₁) (Nat.succ_pos _)).mp ho).2.1
            exact ih r hrlen hro
          | cons hp₁ pr =>
            cases r with
            | nil =>
              have hplen : (DAGWalk.cons hp₁ pr).length ≤ k := by simp at hlen ⊢; omega
              have hpo : IsAncOpen R C (.cons hp₁ pr) := by
                rw [DAGWalk.append_nil] at ho
                exact ((DAGWalk.isOpenWith_append_iff (p :=
                  .cons hp₁ pr) (Nat.succ_pos _) hqpos).mp ho).1
              exact ih (.cons hp₁ pr) hplen hpo
            | cons hr₁ rr =>
              set p' := DAGWalk.cons hp₁ pr
              set r' := DAGWalk.cons hr₁ rr
              have hpp : 0 < p'.length := Nat.succ_pos _
              have hrp : 0 < r'.length := Nat.succ_pos _
              have hqrp : 0 < (q.append r').length := by simp; omega
              have h1' := (DAGWalk.isOpenWith_append_iff hpp hqrp).mp ho
              have h2' := (DAGWalk.isOpenWith_append_iff hqpos hrp).mp h1'.2.1
              have hopen_pr : IsAncOpen R C (p'.append r') := by
                rw [IsAncOpen, DAGWalk.isOpenWith_append_iff hpp hrp]
                refine ⟨h1'.1, h2'.2.1, ?_⟩
                split_ifs with hcoll
                · -- `v` is a collider in `p'.append r'`: `p'.EndsFwd ∧ r'.StartsBwd`
                  rcases DAGWalk.startsFwd_or_bwd q hqpos with hqf | hqb
                  · rcases DAGWalk.endsFwd_or_bwd q hqpos with hqef | hqeb
                    · -- Subcase A2: `q.EndsFwd ∧ r'.StartsBwd` → `v` collider at `q|r'`
                      have hcond := h2'.2.2
                      rw [ite_eq_left ⟨hqef, hcoll.2⟩] at hcond
                      exact hcond
                    · -- Subcase A3: `q.StartsFwd ∧ q.EndsBwd` → internal collider in `q`
                      rcases DAGWalk.exists_collider_of_startsFwd_endsBwd hac q h2'.1 hqf hqeb with
                        ⟨c, hvc, hc_an⟩
                      exact an_trans hvc hc_an
                  · -- Subcase A1: `p'.EndsFwd ∧ q.StartsBwd` → `v` collider at `p'|q`
                    have hcond := h1'.2.2
                    rw [DAGWalk.startsBwd_append hqpos, ite_eq_left ⟨hcoll.1, hqb⟩] at hcond
                    exact hcond
                · -- `v` is a non-collider in `p'.append r'`: `¬ p'.EndsFwd ∨ ¬ r'.StartsBwd`
                  have hor : ¬ p'.EndsFwd ∨ ¬ r'.StartsBwd := not_and_or.mp hcoll
                  rcases hor with hnpf | hnrb
                  · have hcond := h1'.2.2
                    rw [ite_eq_right (fun h => hnpf h.1)] at hcond
                    exact hcond
                  · have hcond := h2'.2.2
                    rw [ite_eq_right (fun h => hnrb h.2)] at hcond
                    exact hcond
              have hlen_pr : (p'.append r').length ≤ k := by simp at hlen ⊢; omega
              exact ih (p'.append r') hlen_pr hopen_pr
  -- Part 2: `(∃ anc-open) ↔ (∃ dir-open avoiding {a, b} internally)`
  have h2 : (∃ w : DAGWalk R a b, IsAncOpen R C w) ↔
            (∃ w : DAGWalk R a b, IsDirOpen R C w ∧
              DAGWalk.InternalSatisfies (fun x => x ≠ a ∧ x ≠ b) w) := by
    constructor
    · -- `(⇒)`: first expand colliders outside `C` into detours, then trim endpoints by min length
      rintro ⟨w₀, ho₀⟩
      -- Step 2a: expand any ancestrally open walk into a directly open walk preserving first/last
      -- orientation
      have hexpand : ∀ {u v : W} (w : DAGWalk R u v), 0 < w.length → IsAncOpen R C w →
          ∃ w' : DAGWalk R u v, 0 < w'.length ∧ IsDirOpen R C w' ∧
            (w'.StartsFwd ↔ w.StartsFwd) ∧ (w'.StartsBwd ↔ w.StartsBwd) ∧
            (w'.EndsFwd ↔ w.EndsFwd) ∧ (w'.EndsBwd ↔ w.EndsBwd) := by
        intro u v w
        induction w with
        | nil => intro hl; exact absurd hl (Nat.lt_irrefl 0)
        | @cons u₁ mid _ h₁ rest ih =>
          intro _ ho
          cases rest with
          | nil =>
            exact ⟨.cons h₁ .nil, Nat.succ_pos 0, trivial, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
          | @cons _ next _ h₂ r =>
            dsimp [IsAncOpen, DAGWalk.IsOpenWith] at ho
            rcases ih (Nat.succ_pos _) ho.2 with ⟨w', hw'p, hw'o, hsf, hsb, hef, heb⟩
            by_cases hcoll : R u₁ mid ∧ R next mid
            · rw [ite_eq_left hcoll] at ho
              by_cases hmidC : mid ∈ C
              · refine ⟨.cons h₁ w', Nat.succ_pos _, ?_, Iff.rfl, Iff.rfl, ?_, ?_⟩
                · rw [IsDirOpen,
                    show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                      DAGWalk.isOpenWith_append_iff (p := .cons h₁ .nil) (Nat.succ_pos 0) hw'p]
                  refine ⟨trivial, hw'o, ?_⟩
                  rw [ite_eq_left ⟨hcoll.1, hsb.mpr hcoll.2⟩]
                  exact hmidC
                · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                      DAGWalk.endsFwd_append _ hw'p]
                  exact hef
                · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                      DAGWalk.endsBwd_append _ hw'p]
                  exact heb
              · rcases ho.1 with ⟨c₀, hc₀, hreach⟩
                rcases DAGWalk.exists_dir_walk_avoid_of_reaches hreach hc₀ hmidC with
                  ⟨c, d, hdp, hdfwd, hcC, _, hdint⟩
                have hdopen : IsDirOpen R C d := DAGWalk.allFwd_isOpenWith hac hdfwd hdint
                have hdsf : d.StartsFwd := DAGWalk.allFwd_startsFwd hdp hdfwd
                have hdef : d.EndsFwd := DAGWalk.allFwd_endsFwd hdp hdfwd
                have hd_rev_p : 0 < d.reverse.length := by simpa using hdp
                have hdet_open : IsDirOpen R C (d.append d.reverse) := by
                  rw [IsDirOpen, DAGWalk.isOpenWith_append_iff hdp hd_rev_p]
                  refine ⟨hdopen, (DAGWalk.isOpenWith_reverse_iff d).mpr hdopen, ?_⟩
                  rw [ite_eq_left ⟨hdef, (DAGWalk.startsBwd_reverse d).mpr hdef⟩]
                  exact hcC
                have hdet_p : 0 < (d.append d.reverse).length := by simp; omega
                have hdet_w'_open : IsDirOpen R C ((d.append d.reverse).append w') := by
                  rw [IsDirOpen, DAGWalk.isOpenWith_append_iff hdet_p hw'p]
                  refine ⟨hdet_open, hw'o, ?_⟩
                  have hnb : ¬ (d.append d.reverse).EndsFwd := by
                    rw [DAGWalk.endsFwd_append d hd_rev_p, DAGWalk.endsFwd_reverse]
                    exact DAGWalk.startsFwd_not_bwd hac hdsf
                  rw [ite_eq_right (fun h => hnb h.1)]
                  exact hmidC
                have hfull_open :
                  IsDirOpen R C ((DAGWalk.cons h₁ .nil).append ((d.append d.reverse).append w')) :=
                  by
                  rw [IsDirOpen,
                    DAGWalk.isOpenWith_append_iff (p := .cons h₁ .nil) (Nat.succ_pos 0) (by
                    simp; omega)]
                  refine ⟨trivial, hdet_w'_open, ?_⟩
                  have hnb : ¬ ((d.append d.reverse).append w').StartsBwd := by
                    rw [DAGWalk.startsBwd_append hdet_p, DAGWalk.startsBwd_append hdp]
                    exact DAGWalk.startsFwd_not_bwd hac hdsf
                  rw [ite_eq_right (fun h => hnb h.2)]
                  exact hmidC
                refine ⟨(DAGWalk.cons h₁ .nil).append ((d.append d.reverse).append w'),
                  (by
                    simp only [DAGWalk.length_append, DAGWalk.length_cons, DAGWalk.length_nil]
                    omega),
                  hfull_open, Iff.rfl, Iff.rfl, ?_, ?_⟩
                · rw [DAGWalk.endsFwd_append _ (by simp; omega), DAGWalk.endsFwd_append _ hw'p]
                  exact hef
                · rw [DAGWalk.endsBwd_append _ (by simp; omega), DAGWalk.endsBwd_append _ hw'p]
                  exact heb
            · rw [ite_eq_right hcoll] at ho
              refine ⟨.cons h₁ w', Nat.succ_pos _, ?_, Iff.rfl, Iff.rfl, ?_, ?_⟩
              · rw [IsDirOpen, show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                    DAGWalk.isOpenWith_append_iff (p := .cons h₁ .nil) (Nat.succ_pos 0) hw'p]
                have hnc' : ¬ (R u₁ mid ∧ w'.StartsBwd) := fun h => hcoll ⟨h.1, hsb.mp h.2⟩
                refine ⟨trivial, hw'o, ?_⟩
                dsimp [DAGWalk.EndsFwd]
                simp only [hnc', ite_false]
                exact ho.1
              · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                    DAGWalk.endsFwd_append _ hw'p]
                exact hef
              · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                    DAGWalk.endsBwd_append _ hw'p]
                exact heb
      have hw₀p : 0 < w₀.length := by
        cases w₀ with
        | nil => exact absurd rfl hab
        | cons _ _ => exact Nat.succ_pos _
      rcases hexpand w₀ hw₀p ho₀ with ⟨w₁, _, ho₁, _, _, _, _⟩
      -- Step 2b: trim internal occurrences of `a` or `b` by induction on length
      suffices ∀ k (w : DAGWalk R a b), w.length ≤ k → IsDirOpen R C w →
          ∃ w' : DAGWalk R a b, IsDirOpen R C w' ∧
            DAGWalk.InternalSatisfies (fun x => x ≠ a ∧ x ≠ b) w' from
        this w₁.length w₁ le_rfl ho₁
      intro k
      induction k with
      | zero =>
        intro w hlen _
        cases w with
        | nil => exact absurd rfl hab
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro w hlen ho
        rcases DAGWalk.split_first_internal (fun x =>
          x = a ∨ x = b) w with hsat | ⟨v, p, q, hp, hq, hv, _, rfl⟩
        · refine ⟨w, ho, ?_⟩
          rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hsat ⊢
          exact DAGWalk.isOpenWith_mono (fun _ h => not_or.mp h) (fun _ h => not_or.mp h) w hsat
        · have hopen := (DAGWalk.isOpenWith_append_iff hp hq).mp ho
          rcases hv with rfl | rfl
          · have hqlen : q.length ≤ k := by simp at hlen; omega
            exact ih q hqlen hopen.2.1
          · have hplen : p.length ≤ k := by simp at hlen; omega
            exact ih p hplen hopen.1
    · rintro ⟨w, hdir, _⟩
      exact ⟨w, DAGWalk.isOpenWith_mono (fun _ hx => subset_an R C hx) (fun _ hx => hx) w hdir⟩
  exact ⟨h1, h2⟩

/-- Lemma L2.2: Symmetric District Criterion under `Y ∉ an(X)`. -/
lemma district_criterion {n m : ℕ} (G : CausalDAG n m) {X Y : Fin n} (hXY : X ≠ Y)
    (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X))
    {S : Finset (Fin n)} (hS : ∀ v ∈ S, v ∉ descXY G X Y) :
    IsValidAdjSet G X Y S ↔ ¬ Reaches (DistrictEdge G X Y S) X Y := by
  have hXS : X ∉ S := fun h => hS X h ((mem_descXY G X Y).mpr (Or.inl Relation.ReflTransGen.refl))
  have hYS : Y ∉ S := fun h => hS Y h ((mem_descXY G X Y).mpr (Or.inr Relation.ReflTransGen.refl))
  have hforbS : ∀ v ∈ S, (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y := by
    intro v hv hfv
    rcases forb_subset_deX G X Y hfv with ⟨⟨a, ha, hav⟩, _⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact hS v hv ((mem_descXY G X Y).mpr (Or.inl hav))
  have hvalid_iff : IsValidAdjSet G X Y S ↔
      ¬ ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y),
          IsDirOpen (pbdRel G X Y) (obsSet S) w ∧
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w := by
    have heq := walk_path_dsep_equiv (pbdRel_acyclic G X Y)
      (a := (Sum.inl X : Fin n ⊕ Fin m)) (b := Sum.inl Y)
      (fun h => hXY (Sum.inl.inj h)) (C := obsSet S)
      (by simp [obsSet, hXS]) (by simp [obsSet, hYS])
    have hdsep_iff : DSep (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) (obsSet S) ↔
        ¬ ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y),
            w.IsSimple ∧ IsAncOpen (pbdRel G X Y) (obsSet S) w := by
      unfold DSep
      push Not
      rfl
    constructor
    · intro h
      rw [← (heq.1.trans heq.2)]
      exact hdsep_iff.mp h.2.2.2
    · intro h
      refine ⟨hXS, hYS, hforbS, hdsep_iff.mpr ?_⟩
      rwa [heq.1.trans heq.2]
  rw [hvalid_iff]
  apply not_congr
  set Sbar := insert X (insert Y S)
  set Cbar := obsSet (m := m) Sbar
  have hS_sub_Cbar : obsSet (m := m) S ⊆ Cbar := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
  constructor
  · rintro ⟨w, hdir, hnoXY⟩
    have hw_pos : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl hXY
      | cons _ _ => exact Nat.succ_pos _
    have hsb_w : w.StartsBwd := by
      rcases DAGWalk.startsFwd_or_bwd w hw_pos with hsf | hsb
      · exfalso
        rcases DAGWalk.split_first_internal (fun x =>
          x ∈ obsSet S) w with hnoC | ⟨v, p, q, hp, hq, hv, hnp, rfl⟩
        · have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hdir hnoC
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf
          exact pbd_no_directed_XY G X Y hXY (DAGWalk.allFwd_reaches hall)
        · have hopen_p := ((DAGWalk.isOpenWith_append_iff hp hq).mp hdir).1
          have hsf_p : p.StartsFwd := (DAGWalk.startsFwd_append hp q).mp hsf
          have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hopen_p hnp
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf_p
          rcases hv with ⟨sv, hsv, rfl⟩
          exact hS sv hsv
            ((mem_descXY G X Y).mpr
              (Or.inl (Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _
                (DAGWalk.allFwd_reaches hall))))
      · exact hsb
    have hef_w : w.EndsFwd := by
      have hdir_rev : IsDirOpen (pbdRel G X Y) (obsSet S) w.reverse :=
        (DAGWalk.isOpenWith_reverse_iff w).mpr hdir
      rw [← DAGWalk.startsBwd_reverse]
      rcases DAGWalk.startsFwd_or_bwd w.reverse (by simpa using hw_pos) with hsf | hsb
      · exfalso
        rcases DAGWalk.split_first_internal (fun x =>
          x ∈ obsSet S) w.reverse with hnoC | ⟨v, p, q, hp, hq, hv, hnp, heq⟩
        · have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hdir_rev hnoC
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf
          exact hnoYX (Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _
            (DAGWalk.allFwd_reaches hall))
        · rw [heq] at hdir_rev hsf
          have hopen_p := ((DAGWalk.isOpenWith_append_iff hp hq).mp hdir_rev).1
          have hsf_p : p.StartsFwd := (DAGWalk.startsFwd_append hp q).mp hsf
          have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hopen_p hnp
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf_p
          rcases hv with ⟨sv, hsv, rfl⟩
          exact hS sv hsv
            ((mem_descXY G X Y).mpr
              (Or.inr (Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _
                (DAGWalk.allFwd_reaches hall))))
      · exact hsb
    suffices ∀ k (u : Fin n) (w' : DAGWalk (pbdRel G X Y) (Sum.inl u) (Sum.inl Y)),
        w'.length ≤ k → u ∈ Sbar → w'.StartsBwd → w'.EndsFwd →
        IsDirOpen (pbdRel G X Y) (obsSet S) w' →
        DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w' →
        Reaches (DistrictEdge G X Y S) u Y from
      this w.length X w le_rfl (Finset.mem_insert_self X _) hsb_w hef_w hdir hnoXY
    intro k
    induction k with
    | zero =>
      intro u w' hlen _ hsb
      cases w' with
      | nil => exact absurd hsb id
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro u w' hlen hu hsb hef hdir' hnoXY'
      rcases DAGWalk.split_first_internal (fun x =>
        x ∈ Cbar) w' with hnoCbar | ⟨v, p, q, hp, hq, hvCbar, hnp, rfl⟩
      · by_cases huY : u = Y
        · subst huY; exact Relation.ReflTransGen.refl
        · apply Relation.ReflTransGen.single
          refine ⟨hu, Finset.mem_insert_of_mem (Finset.mem_insert_self Y _), huY, ?_⟩
          rw [hasConfoundingArc_iff_walk]
          have hSbar_eq : insert u (insert Y ((Sbar.erase u).erase Y)) = Sbar := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_erase]
            have hYmem : Y ∈ Sbar := Finset.mem_insert_of_mem (Finset.mem_insert_self Y _)
            constructor
            · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
            · intro hz
              by_cases hzu : z = u
              · exact Or.inl hzu
              · by_cases hzY : z = Y
                · exact Or.inr (Or.inl hzY)
                · exact Or.inr (Or.inr ⟨hzY, hzu, hz⟩)
          rw [hSbar_eq]
          exact ⟨w'.map (fun _ _ h => h.1),
            DAGWalk.map_startsBwd (fun _ _ h => h.1) hsb,
            DAGWalk.map_endsFwd (fun _ _ h => h.1) hef,
            DAGWalk.map_colliderFree_of_dirOpen G.acyclic (fun _ _ h =>
              h.1) hS_sub_Cbar hdir' hnoCbar⟩
      · have hnoXY_split := (DAGWalk.internalSatisfies_append_iff hp hq).mp hnoXY'
        rcases hvCbar with ⟨sv, hsvbar, rfl⟩
        have hsvbar' : sv ∈ Sbar := Finset.mem_coe.mp hsvbar
        have hsv : sv ∈ S := by
          simp only [Sbar, Finset.mem_insert] at hsvbar'
          rcases hsvbar' with rfl | rfl | hmem
          · exact absurd rfl hnoXY_split.2.2.1
          · exact absurd rfl hnoXY_split.2.2.2
          · exact hmem
        have hdir_split := (DAGWalk.isOpenWith_append_iff hp hq).mp hdir'
        have hcoll : p.EndsFwd ∧ q.StartsBwd := by
          by_contra hnc
          have hcond := hdir_split.2.2
          rw [ite_eq_right hnc] at hcond
          exact hcond (mem_obsSet.mpr hsv)
        have hstep_uv : Reaches (DistrictEdge G X Y S) u sv := by
          by_cases husv : u = sv
          · subst husv; exact Relation.ReflTransGen.refl
          · apply Relation.ReflTransGen.single
            refine ⟨hu, Finset.mem_coe.mp hsvbar, husv, ?_⟩
            rw [hasConfoundingArc_iff_walk]
            have hSbar_eq : insert u (insert sv ((Sbar.erase u).erase sv)) = Sbar := by
              ext z
              simp only [Finset.mem_insert, Finset.mem_erase]
              have hsvb : sv ∈ Sbar := Finset.mem_coe.mp hsvbar
              constructor
              · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
              · intro hz
                by_cases hzu : z = u
                · exact Or.inl hzu
                · by_cases hzsv : z = sv
                  · exact Or.inr (Or.inl hzsv)
                  · exact Or.inr (Or.inr ⟨hzsv, hzu, hz⟩)
            rw [hSbar_eq]
            exact ⟨p.map (fun _ _ h => h.1),
              DAGWalk.map_startsBwd (fun _ _ h => h.1) ((DAGWalk.startsBwd_append hp q).mp hsb),
              DAGWalk.map_endsFwd (fun _ _ h => h.1) hcoll.1,
              DAGWalk.map_colliderFree_of_dirOpen G.acyclic (fun _ _ h =>
                h.1) hS_sub_Cbar hdir_split.1 hnp⟩
        have hqlen : q.length ≤ k := by simp at hlen; omega
        have hef_q : q.EndsFwd := (DAGWalk.endsFwd_append p hq).mp hef
        exact hstep_uv.trans
          (ih sv q hqlen (Finset.mem_coe.mp hsvbar) hcoll.2 hef_q hdir_split.2.1 hnoXY_split.2.1)
  · intro hreach
    have hdsymm : ∀ u v, DistrictEdge G X Y S u v → DistrictEdge G X Y S v u := by
      intro u v ⟨hu, hv, hne, harc⟩
      refine ⟨hv, hu, hne.symm, ?_⟩
      rw [hasConfoundingArc_symm, Finset.erase_right_comm]
      exact harc
    have hw_dist : ∃ d : DAGWalk (DistrictEdge G X Y S) X Y,
        DAGWalk.InternalSatisfies (fun v => v ≠ X ∧ v ≠ Y) d := by
      rcases DAGWalk.exists_allFwd_of_reaches hreach with ⟨hd0, _⟩
      suffices ∀ k (d : DAGWalk (DistrictEdge G X Y S) X Y), d.length ≤ k →
          ∃ d' : DAGWalk (DistrictEdge G X Y S) X Y,
            DAGWalk.InternalSatisfies (fun v => v ≠ X ∧ v ≠ Y) d' from
        this hd0.length hd0 le_rfl
      intro k
      induction k with
      | zero =>
        intro d hlen
        cases d with
        | nil => exact absurd rfl hXY
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro d hlen
        rcases DAGWalk.split_first_internal (fun v =>
          v = X ∨ v = Y) d with hsat | ⟨v, p, q, hp, hq, hv, _, rfl⟩
        · refine ⟨d, ?_⟩
          rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hsat ⊢
          exact DAGWalk.isOpenWith_mono (fun _ h => not_or.mp h) (fun _ h => not_or.mp h) d hsat
        · rcases hv with rfl | rfl
          · exact ih q (by simp at hlen; omega)
          · exact ih p (by simp at hlen; omega)
    rcases hw_dist with ⟨d, hd_noXY⟩
    have hlift_edge : ∀ u v, DistrictEdge G X Y S u v →
        ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl u) (Sum.inl v),
          0 < w.length ∧ w.StartsBwd ∧ w.EndsFwd ∧
          IsDirOpen (pbdRel G X Y) (obsSet S) w ∧
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w := by
      intro u v ⟨hu, hv, huv, harc⟩
      rw [hasConfoundingArc_iff_walk] at harc
      have hSbar_eq : insert u (insert v ((Sbar.erase u).erase v)) = Sbar := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · by_cases hzv : z = v
            · exact Or.inr (Or.inl hzv)
            · exact Or.inr (Or.inr ⟨hzv, hzu, hz⟩)
      rw [hSbar_eq] at harc
      rcases harc with ⟨w, hsb, hef, hcf⟩
      have hlift_w : ∀ {a b : Fin n ⊕ Fin m} (w' : DAGWalk G.edge a b),
          (a = Sum.inl X → ¬ w'.StartsFwd) →
          (b = Sum.inl X → ¬ w'.EndsBwd) →
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X) w' →
          ∃ w'' : DAGWalk (pbdRel G X Y) a b,
            w''.length = w'.length ∧
            (w''.StartsBwd ↔ w'.StartsBwd) ∧
            (w''.EndsFwd ↔ w'.EndsFwd) ∧
            (∀ C N, DAGWalk.IsOpenWith G.edge C N w' → DAGWalk.IsOpenWith (pbdRel G X Y) C N w'') ∧
            (∀ P, DAGWalk.InternalSatisfies P w' → DAGWalk.InternalSatisfies P w'') := by
        intro a b w'
        induction w' with
        | nil =>
          intro _ _ _
          exact ⟨.nil, rfl, Iff.rfl, Iff.rfl, fun _ _ _ => trivial, fun _ _ => trivial⟩
        | @cons a₁ mid b₁ h₁ rest ih =>
          intro ha hb hint
          have h1_pbd : Adj (pbdRel G X Y) a₁ mid := by
            rcases h₁ with hfwd | hbwd
            · refine Or.inl ⟨hfwd, ?_⟩
              rintro ⟨rfl, _⟩
              exact ha rfl hfwd
            · refine Or.inr ⟨hbwd, ?_⟩
              rintro ⟨hmidX, _⟩
              cases rest with
              | nil => exact hb hmidX hbwd
              | cons _ _ => exact hint.1 hmidX
          have hrest_a : mid = Sum.inl X → ¬ rest.StartsFwd := by
            intro hmidX
            cases rest with
            | nil => exact id
            | cons _ _ => exact absurd hmidX hint.1
          have hrest_b : b₁ = Sum.inl X → ¬ rest.EndsBwd := by
            intro hbX
            cases rest with
            | nil => exact id
            | cons _ _ => exact hb hbX
          have hrest_int : DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X) rest := by
            cases rest with
            | nil => trivial
            | cons _ _ => exact hint.2
          rcases ih hrest_a hrest_b hrest_int with ⟨w'', hlen, hsb'', hef'', hopen'', hint''⟩
          refine ⟨.cons h1_pbd w'', by simp [hlen], ?_, ?_, ?_, ?_⟩
          · dsimp [DAGWalk.StartsBwd]
            constructor
            · intro h; exact h.1
            · intro h
              rcases h1_pbd with h1f | h1b
              · exact absurd h (acyclic_asymm G.acyclic h1f.1)
              · exact h1b
          · cases rest with
            | nil =>
              cases w'' with
              | nil =>
                dsimp [DAGWalk.EndsFwd]
                constructor
                · intro h; exact h.1
                · intro h
                  rcases h1_pbd with h1f | h1b
                  · exact h1f
                  · exact absurd h (acyclic_asymm G.acyclic h1b.1)
              | cons _ _ => simp at hlen
            | cons _ _ =>
              cases w'' with
              | nil => simp at hlen
              | cons _ _ => exact hef''
          · intro C N ho
            cases rest with
            | nil =>
              cases w'' with
              | nil => trivial
              | cons _ _ => simp at hlen
            | @cons _ next _ h₂ r =>
              cases w'' with
              | nil => simp at hlen
              | @cons _ next'' _ h₂'' r'' =>
                dsimp [DAGWalk.IsOpenWith] at ho ⊢
                have hiff_c : (pbdRel G X Y a₁ mid ∧ pbdRel G X Y next'' mid) ↔
                  (G.edge a₁ mid ∧ G.edge next mid) := by
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨h1.1, hsb''.mp h2⟩
                  · rintro ⟨h1, h2⟩
                    have h1' : pbdRel G X Y a₁ mid := by
                      rcases h1_pbd with ha1 | ha1
                      · exact ha1
                      · exact absurd h1 (acyclic_asymm G.acyclic ha1.1)
                    exact ⟨h1', hsb''.mpr h2⟩
                by_cases hc : G.edge a₁ mid ∧ G.edge next mid
                · rw [ite_eq_left hc] at ho; rw [ite_eq_left (hiff_c.mpr hc)];
                    exact ⟨ho.1, hopen'' C N ho.2⟩
                · rw [ite_eq_right hc] at ho; rw [ite_eq_right (fun h => hc (hiff_c.mp h))];
                    exact ⟨ho.1, hopen'' C N ho.2⟩
          · intro P hP
            cases rest with
            | nil =>
              cases w'' with
              | nil => trivial
              | cons _ _ => simp at hlen
            | cons _ _ =>
              cases w'' with
              | nil => simp at hlen
              | cons _ _ => exact ⟨hP.1, hint'' P hP.2⟩
      have hnotX_int : DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X) w := by
        rw [DAGWalk.internalSatisfies_eq_isOpenWith]
        exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h)
          (fun _ h hX => by subst hX; exact h (mem_obsSet.mpr (Finset.mem_insert_self X _))) w hcf
      rcases hlift_w w (fun _ hf => DAGWalk.startsFwd_not_bwd G.acyclic hf hsb)
        (fun _ hb => DAGWalk.endsFwd_not_bwd G.acyclic hef hb) hnotX_int with
        ⟨w'', hlen'', hsb'', hef'', hopen'', hint''⟩
      have hpos : 0 < w''.length := by
        cases w with
        | nil => exact absurd hsb id
        | cons _ _ => simp [hlen'']
      refine ⟨w'', hpos, hsb''.mpr hsb, hef''.mpr hef, ?_, ?_⟩
      · have hcf'' := hopen'' _ _ hcf
        exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h)
          (fun _ h hS' => h (hS_sub_Cbar hS')) w'' hcf''
      · apply hint''
        rw [DAGWalk.internalSatisfies_eq_isOpenWith]
        exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h)
          (fun _ h => ⟨fun hX => by subst hX; exact h (mem_obsSet.mpr (Finset.mem_insert_self X _)),
                       fun hY => (by
                         subst hY
                         exact h (mem_obsSet.mpr
                           (Finset.mem_insert_of_mem (Finset.mem_insert_self Y _))))⟩)
          w hcf
    suffices ∀ {u v : Fin n} (d' : DAGWalk (DistrictEdge G X Y S) u v),
        0 < d'.length →
        DAGWalk.InternalSatisfies (fun x => x ∈ S) d' →
        ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl u) (Sum.inl v),
          0 < w.length ∧ w.StartsBwd ∧ w.EndsFwd ∧
          IsDirOpen (pbdRel G X Y) (obsSet S) w ∧
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w by
      have hdpos : 0 < d.length := by
        cases d with | nil => exact absurd rfl hXY | cons _ _ => exact Nat.succ_pos _
      have hd_in_S_gen : ∀ {u v : Fin n} (d' : DAGWalk (DistrictEdge G X Y S) u v),
          DAGWalk.InternalSatisfies (fun x => x ≠ X ∧ x ≠ Y) d' →
          DAGWalk.InternalSatisfies (fun x => x ∈ S) d' := by
        intro u v d'
        induction d' with
        | nil => intro _; trivial
        | @cons u₁ mid _ h₁ rest ih =>
          cases rest with
          | nil => intro _; trivial
          | cons h₂ r =>
            intro hno
            have hvbar : mid ∈ Sbar := h₁.elim (fun h => h.2.1) (fun h => h.1)
            have hvS : mid ∈ S := by
              simp only [Sbar, Finset.mem_insert] at hvbar
              rcases hvbar with hX | hY | hS'
              · exact absurd hX hno.1.1
              · exact absurd hY hno.1.2
              · exact hS'
            exact ⟨hvS, ih hno.2⟩
      rcases this d hdpos (hd_in_S_gen d hd_noXY) with ⟨w, _, _, _, hdir, hnoXY⟩
      exact ⟨w, hdir, hnoXY⟩
    intro u v d'
    induction d' with
    | nil => intro h; exact absurd h (Nat.lt_irrefl 0)
    | @cons u₁ mid _ h₁ rest ih =>
      intro _ hint
      have hde₁ : DistrictEdge G X Y S u₁ mid := h₁.elim id (hdsymm mid u₁)
      rcases hlift_edge u₁ mid hde₁ with ⟨w₁, hl₁, hsb₁, hef₁, hdir₁, hnoXY₁⟩
      cases rest with
      | nil => exact ⟨w₁, hl₁, hsb₁, hef₁, hdir₁, hnoXY₁⟩
      | cons h₂ r =>
        rcases ih (Nat.succ_pos _) hint.2 with ⟨w₂, hl₂, hsb₂, hef₂, hdir₂, hnoXY₂⟩
        refine ⟨w₁.append w₂, by simp; omega,
          (DAGWalk.startsBwd_append hl₁ w₂).mpr hsb₁,
          (DAGWalk.endsFwd_append w₁ hl₂).mpr hef₂, ?_, ?_⟩
        · rw [IsDirOpen, DAGWalk.isOpenWith_append_iff hl₁ hl₂]
          refine ⟨hdir₁, hdir₂, ?_⟩
          rw [ite_eq_left ⟨hef₁, hsb₂⟩]
          exact mem_obsSet.mpr hint.1
        · rw [DAGWalk.internalSatisfies_append_iff hl₁ hl₂]
          refine ⟨hnoXY₁, hnoXY₂, ?_, ?_⟩
          · intro hX; exact hXS (Sum.inl.inj hX ▸ hint.1)
          · intro hY; exact hYS (Sum.inl.inj hY ▸ hint.1)


end GraphicalClosure
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
