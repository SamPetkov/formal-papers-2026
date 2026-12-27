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

public import Papers.robust_confounder_elicitation.Part02

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 3)

Part 3 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section GraphicalClosure
variable {W : Type*}

/-- Helper for L2.3 Step 1: on an ancestrally `C`-open walk ending at `b`, any step `R u v`
implies `u ∈ an R (C ∪ {b})`. -/
lemma mem_an_of_startsFwd_ancOpen {R : W → W → Prop} {C : Set W} {a b : W} (w : DAGWalk R a b)
    (ho : IsAncOpen R C w) (hs : w.StartsFwd) :
    a ∈ an R (C ∪ {b}) := by
  induction w with
  | nil => exact absurd hs id
  | cons h₁ rest ih =>
    cases rest with
    | nil => exact ⟨_, Or.inr rfl, Relation.ReflTransGen.single hs⟩
    | cons h₂ r =>
      dsimp [IsAncOpen, DAGWalk.IsOpenWith] at ho
      rcases h₂ with hfwd | hbwd
      · exact an_trans (Relation.ReflTransGen.single hs) (ih ho.2 hfwd)
      · rw [ite_eq_left ⟨hs, hbwd⟩] at ho
        exact an_trans (Relation.ReflTransGen.single hs)
          (an_mono (fun _ _ h => h) Set.subset_union_left ho.1)

open Classical in
/-- Bad-collider count for L2.3 Step 2. -/
noncomputable def badColliderCount {R : W → W → Prop} (GoodColl : W → Prop) :
    {u v : W} → DAGWalk R u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ .nil => 0
  | u, _, .cons (v := v) _ (.cons (v := x) h₂ rest) =>
      (if R u v ∧ R x v ∧ ¬ GoodColl v then 1 else 0) + badColliderCount GoodColl (.cons h₂ rest)

open Classical in
lemma badColliderCount_append {R : W → W → Prop} (GoodColl : W → Prop)
    {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c} (hp : 0 < p.length) (hq : 0 < q.length) :
    badColliderCount GoodColl (p.append q) =
      badColliderCount GoodColl p + badColliderCount GoodColl q +
      (if p.EndsFwd ∧ q.StartsBwd ∧ ¬ GoodColl b then 1 else 0) := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons h₁ p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons _ _ =>
        simp only [DAGWalk.append, badColliderCount, DAGWalk.EndsFwd, DAGWalk.StartsBwd, zero_add]
        rw [Nat.add_comm]
        congr 1
    | cons h₂ r =>
      simp only [DAGWalk.append, badColliderCount, DAGWalk.EndsFwd]
      have hih := ih (q := q) (Nat.succ_pos _) hq
      rw [DAGWalk.append] at hih
      rw [hih, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
      congr 1

lemma badColliderCount_zero_of_allFwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) (GoodColl : W → Prop)
    {a b : W} {w : DAGWalk R a b} (hf : DAGWalk.AllFwd w) :
    badColliderCount GoodColl w = 0 := by
  induction w with
  | nil => rfl
  | @cons u₁ v₁ _ _ rest ih =>
    cases rest with
    | nil => rfl
    | @cons _ x₁ _ _ _ =>
      dsimp [badColliderCount]
      have hnc : ¬ (R u₁ v₁ ∧ R x₁ v₁ ∧ ¬ GoodColl v₁) :=
        fun h => acyclic_asymm hac hf.2.1 h.2.1
      rw [ite_eq_right hnc, zero_add]
      exact ih hf.2

lemma badColliderCount_reverse {R : W → W → Prop} (GoodColl : W → Prop)
    {a b : W} (w : DAGWalk R a b) :
    badColliderCount GoodColl w.reverse = badColliderCount GoodColl w := by
  induction w with
  | nil => rfl
  | @cons u₁ v₁ _ h p ih =>
    cases p with
    | nil => simp [DAGWalk.reverse, DAGWalk.append, badColliderCount]
    | @cons _ x₁ _ h₂ r =>
      have hp' : 0 < (DAGWalk.cons h₂ r).reverse.length := by simp
      rw [DAGWalk.reverse,
        badColliderCount_append GoodColl hp' (q := .cons h.symm .nil) (Nat.succ_pos 0), ih]
      simp only [badColliderCount, DAGWalk.StartsBwd]
      by_cases h1 : R u₁ v₁ <;> by_cases h2 : R x₁ v₁ <;> by_cases h3 :
        GoodColl v₁ <;> simp [h1, h2, h3, DAGWalk.endsFwd_reverse, DAGWalk.StartsBwd, Nat.add_comm]

lemma isOpenWith_of_badColliderCount_zero {R : W → W → Prop}
    {GoodColl Extra NonColl : W → Prop} {a b : W} {w : DAGWalk R a b}
    (h0 : badColliderCount GoodColl w = 0)
    (hgood : DAGWalk.IsOpenWith R (fun x => GoodColl x ∨ Extra x) NonColl w) :
    DAGWalk.IsOpenWith R GoodColl NonColl w := by
  induction w with
  | nil => trivial
  | @cons u₁ v₁ _ _ rest ih =>
    cases rest with
    | nil => trivial
    | @cons _ x₁ _ _ _ =>
      dsimp [badColliderCount, DAGWalk.IsOpenWith] at h0 hgood ⊢
      split_ifs with hc
      · by_cases hgc : GoodColl v₁
        · exact ⟨hgc, ih (by split_ifs at h0 <;> omega) hgood.2⟩
        · rw [ite_eq_left ⟨hc.1, hc.2, hgc⟩] at h0; omega
      · rw [ite_eq_right hc] at hgood
        exact ⟨hgood.1, ih (by split_ifs at h0 <;> omega) hgood.2⟩

lemma split_first_badCollider {R : W → W → Prop} (GoodColl : W → Prop)
    {a b : W} (w : DAGWalk R a b) (hpos : 0 < badColliderCount GoodColl w) :
    ∃ (v : W) (p : DAGWalk R a v) (q : DAGWalk R v b),
      0 < p.length ∧ 0 < q.length ∧ p.EndsFwd ∧ q.StartsBwd ∧ ¬ GoodColl v ∧
      w = p.append q := by
  induction w with
  | nil => simp [badColliderCount] at hpos
  | @cons u₁ v₁ _ h₁ rest ih =>
    cases rest with
    | nil => simp [badColliderCount] at hpos
    | @cons _ x₁ _ h₂ r =>
      dsimp [badColliderCount] at hpos
      by_cases hbad : R u₁ v₁ ∧ R x₁ v₁ ∧ ¬ GoodColl v₁
      · exact ⟨v₁, .cons h₁ .nil, .cons h₂ r, Nat.succ_pos 0, Nat.succ_pos _, hbad.1, hbad.2.1,
          hbad.2.2, rfl⟩
      · rw [ite_eq_right hbad, zero_add] at hpos
        rcases ih hpos with ⟨v, p, q, hp, hq, hef, hsb, hng, heq⟩
        refine ⟨v, .cons h₁ p, q, Nat.succ_pos _, hq, ?_, hsb, hng, by rw [heq]; rfl⟩
        cases p with
        | nil => exact absurd hp (Nat.lt_irrefl 0)
        | cons _ _ => exact hef

open Classical in
/-- Lemma L2.3: `Adjust_VLT` Completeness under `Y ∉ an(X)`. -/
lemma adjustVLT_complete {n m : ℕ} (G : CausalDAG n m) {X Y : Fin n} (hXY : X ≠ Y)
    (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X)) :
    (∃ S : Finset (Fin n), IsValidAdjSet G X Y S) ↔ IsValidAdjSet G X Y (AdjustVLT G X Y) := by
  constructor
  · rintro ⟨S₀, hS₀⟩
    -- Step 1: Ancestral restriction `S₁ := S₀ ∩ an({X, Y}) ⊆ AdjustVLT`
    set S₁ : Finset (Fin n) :=
      S₀.filter (fun v => (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y})
    have hS₁_sub_S₀ : S₁ ⊆ S₀ := Finset.filter_subset _ _
    have hS₁_sub_Z : S₁ ⊆ AdjustVLT G X Y := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [adjustVLT_eq_of_no_Y_to_X G X Y hnoYX]
      exact ⟨fun h => hS₀.1 (h ▸ hv.1), fun h => hS₀.2.1 (h ▸ hv.1), hv.2, hS₀.2.2.1 v hv.1⟩
    have hS₁_valid : IsValidAdjSet G X Y S₁ := by
      refine ⟨fun h => hS₀.1 (hS₁_sub_S₀ h), fun h => hS₀.2.1 (hS₁_sub_S₀ h),
              fun v hv => hS₀.2.2.1 v (hS₁_sub_S₀ hv), ?_⟩
      intro w hsimple ho
      apply hS₀.2.2.2 w hsimple
      -- Every internal non-collider on `w` lies in `an_G({X, Y})`, hence outside `S₀`!
      have hmem_an_all : ∀ {u : Fin n ⊕ Fin m} (p : DAGWalk (pbdRel G X Y) (Sum.inl X) u)
          (q : DAGWalk (pbdRel G X Y) u (Sum.inl Y)),
          0 < p.length → 0 < q.length →
          IsAncOpen (pbdRel G X Y) (obsSet S₁) (p.append q) →
          ¬ (p.EndsFwd ∧ q.StartsBwd) →
          u ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
        intro u p q hp hq hop hnc
        have hsp := (DAGWalk.isOpenWith_append_iff hp hq).mp hop
        have hS₁_an :
          an (pbdRel G X Y) (obsSet S₁ ∪ {Sum.inl Y}) ⊆ an G.edge {Sum.inl X, Sum.inl Y} := by
          rintro z ⟨c, hc, hzc⟩
          have hzcG := Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hzc
          rcases hc with ⟨sv, hsv, rfl⟩ | rfl
          · exact an_trans hzcG ((Finset.mem_filter.mp hsv).2)
          · exact ⟨Sum.inl Y, Or.inr rfl, hzcG⟩
        have hS₁_anX :
          an (pbdRel G X Y) (obsSet S₁ ∪ {Sum.inl X}) ⊆ an G.edge {Sum.inl X, Sum.inl Y} := by
          rintro z ⟨c, hc, hzc⟩
          have hzcG := Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hzc
          rcases hc with ⟨sv, hsv, rfl⟩ | rfl
          · exact an_trans hzcG ((Finset.mem_filter.mp hsv).2)
          · exact ⟨Sum.inl X, Or.inl rfl, hzcG⟩
        rcases DAGWalk.startsFwd_or_bwd q hq with hqf | hqb
        · exact hS₁_an (mem_an_of_startsFwd_ancOpen q hsp.2.1 hqf)
        · have hnpf : ¬ p.EndsFwd := fun h => hnc ⟨h, hqb⟩
          have hpeb : p.EndsBwd := (DAGWalk.endsFwd_or_bwd p hp).resolve_left hnpf
          have hrev_sf : p.reverse.StartsFwd := (DAGWalk.startsFwd_reverse p).mpr hpeb
          have hrev_o : IsAncOpen (pbdRel G X Y) (obsSet S₁) p.reverse :=
            (DAGWalk.isOpenWith_reverse_iff p).mpr hsp.1
          exact hS₁_anX (mem_an_of_startsFwd_ancOpen p.reverse hrev_o hrev_sf)
      -- Convert `IsAncOpen S₁ w` to `IsAncOpen S₀ w` by induction on `q.length`
      suffices ∀ {a : Fin n ⊕ Fin m} (k : ℕ) (p : DAGWalk (pbdRel G X Y) (Sum.inl X) a)
          (q : DAGWalk (pbdRel G X Y) a (Sum.inl Y)),
          q.length ≤ k →
          IsAncOpen (pbdRel G X Y) (obsSet S₁) (p.append q) →
          IsAncOpen (pbdRel G X Y) (obsSet S₀) q from
        this w.length .nil w le_rfl ho
      intro a k
      induction k generalizing a with
      | zero =>
        intro p q hqlen _
        cases q with
        | nil => trivial
        | cons _ _ => simp at hqlen
      | succ k ih =>
        intro p q hqlen hop
        cases q with
        | nil => trivial
        | @cons _ mid _ h₁ rest =>
          cases rest with
          | nil => trivial
          | @cons _ nxt _ h₂ r =>
            have hpeq : p.append (.cons h₁ (.cons h₂ r)) =
                (p.append (.cons h₁ .nil)).append (.cons h₂ r) := by
              rw [DAGWalk.append_assoc]; rfl
            have hopen_q : IsAncOpen (pbdRel G X Y) (obsSet S₁) (.cons h₁ (.cons h₂ r)) := by
              cases p with
              | nil => exact hop
              | cons hp1 pr =>
                exact ((DAGWalk.isOpenWith_append_iff (p := .cons hp1 pr) (q :=
                  .cons h₁ (.cons h₂ r))
                  (Nat.succ_pos _) (Nat.succ_pos _)).mp hop).2.1
            dsimp [IsAncOpen, DAGWalk.IsOpenWith] at hopen_q ⊢
            refine ⟨?_, ih (p.append (.cons h₁ .nil)) (.cons h₂ r)
              (by simp only [DAGWalk.length_cons] at hqlen ⊢; omega) (by rw [← hpeq]; exact hop)⟩
            split_ifs with hc
            · rw [ite_eq_left hc] at hopen_q
              exact an_mono (fun _ _ h => h) (fun x hx => by
                rcases hx with ⟨sv, hsv, rfl⟩; exact mem_obsSet.mpr (hS₁_sub_S₀ hsv)) hopen_q.1
            · rw [ite_eq_right hc] at hopen_q
              intro hmem0
              rcases hmem0 with ⟨sv, hsv0, heq⟩
              have hmid_an : mid ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
                rw [hpeq] at hop
                apply hmem_an_all (p.append (.cons h₁ .nil)) (.cons h₂ r) (by
                  simp) (Nat.succ_pos _) hop
                rw [DAGWalk.endsFwd_append p (q := .cons h₁ .nil) (Nat.succ_pos 0)]
                exact hc
              dsimp at heq
              subst heq
              have hsv1 : sv ∈ S₁ := Finset.mem_filter.mpr ⟨hsv0, hmid_an⟩
              exact hopen_q.1 (mem_obsSet.mpr hsv1)
    -- Step 2: Inductive collider splicing from `Z := AdjustVLT` to `S₁`
    set Z := AdjustVLT G X Y
    have hZ_XZ : X ∉ Z := fun h => ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX X).mp h).1 rfl
    have hZ_YZ : Y ∉ Z := fun h => ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX Y).mp h).2.1 rfl
    have hZ_forb : ∀ v ∈ Z, (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y :=
      fun v hv => ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX v).mp hv).2.2.2
    refine ⟨hZ_XZ, hZ_YZ, hZ_forb, ?_⟩
    by_contra hnotdsep
    unfold DSep at hnotdsep
    push Not at hnotdsep
    rcases hnotdsep with ⟨w_s, _, hw_anc⟩
    have heqZ := walk_path_dsep_equiv (pbdRel_acyclic G X Y)
      (a := (Sum.inl X : Fin n ⊕ Fin m)) (b := Sum.inl Y)
      (fun h => hXY (Sum.inl.inj h)) (C := obsSet Z)
      (by simp [obsSet, hZ_XZ]) (by simp [obsSet, hZ_YZ])
    rcases heqZ.2.mp ⟨w_s, hw_anc⟩ with ⟨w₀, hw₀_dir, _⟩
    set GoodColl : Fin n ⊕ Fin m → Prop := fun x => x ∈ an (pbdRel G X Y) (obsSet S₁)
    set IsGood : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) → Prop :=
      DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z) (fun x =>
        x ∉ obsSet S₁)
    have hw₀_good : IsGood w₀ :=
      DAGWalk.isOpenWith_mono (fun _ h => Or.inr h)
        (fun _ h h1 => h (by rcases h1 with ⟨v, hv, rfl⟩; exact mem_obsSet.mpr (hS₁_sub_Z hv)))
        w₀ hw₀_dir
    suffices ∀ k (w : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y)),
        badColliderCount GoodColl w ≤ k → IsGood w → False from
      this (badColliderCount GoodColl w₀) w₀ le_rfl hw₀_good
    intro k
    induction k with
    | zero =>
      intro w hbad hgood
      have hw_anc1 : IsAncOpen (pbdRel G X Y) (obsSet S₁) w :=
        isOpenWith_of_badColliderCount_zero (Nat.eq_zero_of_le_zero hbad) hgood
      have heq1 := walk_path_dsep_equiv (pbdRel_acyclic G X Y)
        (a := (Sum.inl X : Fin n ⊕ Fin m)) (b := Sum.inl Y)
        (fun h => hXY (Sum.inl.inj h)) (C := obsSet S₁)
        (by simp [obsSet, hS₁_valid.1]) (by simp [obsSet, hS₁_valid.2.1])
      rcases heq1.1.mpr ⟨w, hw_anc1⟩ with ⟨ws, hsimp, hanc⟩
      exact hS₁_valid.2.2.2 ws hsimp hanc
    | succ k ih =>
      intro w hbad hgood
      by_cases h0 : badColliderCount GoodColl w = 0
      · exact ih w (by omega) hgood
      · rcases split_first_badCollider GoodColl w (Nat.pos_of_ne_zero h0) with
          ⟨v, p, q, hp, hq, hef, hsb, hng, rfl⟩
        have hgsplit := (DAGWalk.isOpenWith_append_iff hp hq).mp hgood
        have hvZ : v ∈ obsSet Z := by
          have hc := hgsplit.2.2
          rw [ite_eq_left ⟨hef, hsb⟩] at hc
          exact hc.resolve_left hng
        rcases hvZ with ⟨zv, hzvZ, rfl⟩
        have hzv_an : (Sum.inl zv : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} :=
          ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX zv).mp hzvZ).2.2.1
        have hzv_neXY : (Sum.inl zv : Fin n ⊕ Fin m) ∉ ({Sum.inl X, Sum.inl Y} : Set _) := by
          rintro (h | h)
          · exact hZ_XZ (Sum.inl.inj h ▸ hzvZ)
          · exact hZ_YZ (Sum.inl.inj h ▸ hzvZ)
        rcases hzv_an with ⟨target, htmem, hreach_t⟩
        rcases DAGWalk.exists_dir_walk_avoid_of_reaches (P :=
          fun x => x = Sum.inl X ∨ x = Sum.inl Y)
          hreach_t htmem (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hzv_neXY) with
          ⟨c, dG, hdp, hdfwd, hcXY, hdsupp, hdint⟩
        have hlift_d : ∀ {u c' : Fin n ⊕ Fin m} (dw : DAGWalk G.edge u c'),
            DAGWalk.AllFwd dw → (∀ x ∈ dw.support, x ≠ c' → x ≠ Sum.inl X) →
            ∃ dw' : DAGWalk (pbdRel G X Y) u c',
              dw'.length = dw.length ∧ DAGWalk.AllFwd dw' ∧
              (∀ x ∈ dw'.support, x ∈ dw.support) := by
          intro u c' dw
          induction dw with
          | nil => intro _ _; exact ⟨.nil, rfl, trivial, fun _ h => h⟩
          | @cons u₁ nxt c₁ h₁ rest ihd =>
            intro hfd hneX
            have hu_neX : u₁ ≠ Sum.inl X := by
              have hu_nec : u₁ ≠ c₁ := fun h => by
                have hlt := G.acyclic u₁ nxt hfd.1
                have hle := reaches_topo_le G.acyclic (DAGWalk.allFwd_reaches hfd.2)
                rw [h] at hlt; omega
              exact hneX u₁ (by simp [DAGWalk.support]) hu_nec
            have h1_pbd : pbdRel G X Y u₁ nxt := ⟨hfd.1, fun h => hu_neX h.1⟩
            rcases ihd hfd.2 (fun x hx hxc => hneX x (by simp [DAGWalk.support, hx]) hxc) with
              ⟨dw', hlen', hfd', hsub'⟩
            refine ⟨.cons (Or.inl h1_pbd) dw', by simp [DAGWalk.length, hlen'], ⟨h1_pbd, hfd'⟩, ?_⟩
            intro x hx
            simp only [DAGWalk.support, List.mem_cons] at hx ⊢
            exact hx.imp_right (hsub' x)
        rcases hlift_d dG hdfwd (fun x hx hxc hX => (hdsupp x hx hxc) (Or.inl hX)) with
          ⟨d, hdlen, hdfwd_pbd, hdsupp_sub⟩
        have hdp' : 0 < d.length := by omega
        have hd_noS₁ : ∀ {u : Fin n ⊕ Fin m} (dw : DAGWalk (pbdRel G X Y) u c),
            Reaches (pbdRel G X Y) (Sum.inl zv) u → DAGWalk.AllFwd dw →
            (∀ x ∈ dw.support, x ≠ c → x ∉ obsSet S₁) := by
          intro u dw hzu hfd x hx hxc hxS₁
          rcases DAGWalk.split_at_mem_support dw hx with ⟨d1, _, rfl⟩
          exact hng ⟨x, hxS₁, hzu.trans (DAGWalk.allFwd_reaches (DAGWalk.allFwd_append_left hfd))⟩
        have hzv_noS₁ : (Sum.inl zv : Fin n ⊕ Fin m) ∉ obsSet S₁ :=
          fun h => hng ⟨Sum.inl zv, h, Relation.ReflTransGen.refl⟩
        have hd_int_noS₁ : DAGWalk.InternalSatisfies (fun x => x ∉ obsSet S₁) d := by
          have hno := hd_noS₁ d Relation.ReflTransGen.refl hdfwd_pbd
          suffices ∀ {u c' : Fin n ⊕ Fin m} (dw : DAGWalk (pbdRel G X Y) u c'),
              DAGWalk.AllFwd dw → (∀ x ∈ dw.support, x ≠ c' → x ∉ obsSet S₁) →
              DAGWalk.InternalSatisfies (fun x => x ∉ obsSet S₁) dw from
            this d hdfwd_pbd hno
          intro u c' dw
          induction dw with
          | nil => intro _ _; trivial
          | @cons u₁ mid c₁ _ rest ihd =>
            intro hfd hno'
            cases rest with
            | nil => trivial
            | @cons _ nxt _ _ _ =>
              have hmid_nec : mid ≠ c₁ := fun h => by
                have hlt := pbdRel_acyclic G X Y mid nxt hfd.2.1
                have hle := reaches_topo_le (pbdRel_acyclic G X Y) (DAGWalk.allFwd_reaches hfd.2.2)
                rw [h] at hlt; omega
              exact ⟨hno' mid (by simp [DAGWalk.support]) hmid_nec,
                     ihd hfd.2 (fun x hx hxc => hno' x (List.mem_cons_of_mem u₁ hx) hxc)⟩
        have hd_good : DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z)
            (fun x => x ∉ obsSet S₁) d :=
          DAGWalk.allFwd_isOpenWith (pbdRel_acyclic G X Y) hdfwd_pbd hd_int_noS₁
        have hdsf : d.StartsFwd := DAGWalk.allFwd_startsFwd hdp' hdfwd_pbd
        have hbad_split := badColliderCount_append GoodColl hp hq
        rw [ite_eq_left ⟨hef, hsb, hng⟩] at hbad_split
        rcases hcXY with rfl | rfl
        · have hdrp : 0 < d.reverse.length := by simpa using hdp'
          have hnef : ¬ d.reverse.EndsFwd := by
            rw [DAGWalk.endsFwd_reverse]
            exact DAGWalk.startsFwd_not_bwd (pbdRel_acyclic G X Y) hdsf
          have hnew_good : IsGood (d.reverse.append q) := by
            rw [show IsGood = DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z)
                (fun x => x ∉ obsSet S₁) from rfl,
                DAGWalk.isOpenWith_append_iff hdrp hq]
            refine ⟨(DAGWalk.isOpenWith_reverse_iff d).mpr hd_good, hgsplit.2.1, ?_⟩
            rw [ite_eq_right (fun h => hnef h.1)]
            exact hzv_noS₁
          have hnew_bad : badColliderCount GoodColl (d.reverse.append q) ≤ k := by
            rw [badColliderCount_append GoodColl hdrp hq, badColliderCount_reverse,
                badColliderCount_zero_of_allFwd (pbdRel_acyclic G X Y) GoodColl hdfwd_pbd]
            rw [ite_eq_right (fun h => hnef h.1)]
            omega
          exact ih (d.reverse.append q) hnew_bad hnew_good
        · have hnsb : ¬ d.StartsBwd := DAGWalk.startsFwd_not_bwd (pbdRel_acyclic G X Y) hdsf
          have hnew_good : IsGood (p.append d) := by
            rw [show IsGood = DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z)
                (fun x => x ∉ obsSet S₁) from rfl,
                DAGWalk.isOpenWith_append_iff hp hdp']
            refine ⟨hgsplit.1, hd_good, ?_⟩
            rw [ite_eq_right (fun h => hnsb h.2)]
            exact hzv_noS₁
          have hnew_bad : badColliderCount GoodColl (p.append d) ≤ k := by
            rw [badColliderCount_append GoodColl hp hdp',
                badColliderCount_zero_of_allFwd (pbdRel_acyclic G X Y) GoodColl hdfwd_pbd]
            rw [ite_eq_right (fun h => hnsb h.2.1)]
            omega
          exact ih (p.append d) hnew_bad hnew_good
  · intro hZ; exact ⟨AdjustVLT G X Y, hZ⟩

open Classical in
/-- Lemma L2.4: Ancestral support, `Z_G`-closure, and unblockability transfer of repaired primary
sets. -/
lemma repaired_primary_anc_support {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    {q : Query n} {C : Finset (Fin n)} (hC : C ∈ MinPrimarySets G X Y q) :
    ∀ v ∈ C, (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl q.pair.fst, Sum.inl q.pair.snd} := by
  rw [mem_minPrimarySets] at hC
  set C' :=
    C.filter (fun v =>
    (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl q.pair.fst, Sum.inl q.pair.snd})
  have hsub : C' ⊆ C := Finset.filter_subset _ _
  have hC'_adm : IsAdmissibleBlocker G X Y q C' := by
    refine ⟨Finset.disjoint_of_subset_left hsub hC.1.1, ?_⟩
    intro harc
    apply hC.1.2
    rcases harc with ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
    -- Every vertex of `w₁` (resp. `w₂`) lies in `an_G({inl fst, inl snd})`, so avoiding `C'`
    -- avoids `C`!
    have havoid : ∀ {u t : Fin n ⊕ Fin m} (w : DAGWalk G.edge u t),
        DAGWalk.AllFwd w → (t = Sum.inl q.pair.fst ∨ t = Sum.inl q.pair.snd) →
        u ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C'))) →
        DAGWalk.InternalSatisfies (fun x =>
          x ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C')))) w →
        u ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C))) ∧
        DAGWalk.InternalSatisfies (fun x =>
          x ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C)))) w := by
      intro u t w
      induction w with
      | nil =>
        intro _ ht hu _
        refine ⟨?_, trivial⟩
        intro hmem
        apply hu
        rcases hmem with ⟨v, hv, rfl⟩
        have hv' : v ∈ insert q.pair.fst (insert q.pair.snd (q.cond ∪ C)) := Finset.mem_coe.mp hv
        refine mem_obsSet.mpr ?_
        simp only [Finset.mem_insert, Finset.mem_union] at hv' ⊢
        rcases hv' with rfl | rfl | hT | hCv
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hT))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hCv,
            ⟨_, ht, Relation.ReflTransGen.refl⟩⟩)))
      | @cons u₁ _ t₁ _ rest ih =>
        intro hfd ht hu hint
        have hu_an : u₁ ∈ an G.edge {Sum.inl q.pair.fst, Sum.inl q.pair.snd} :=
          ⟨t₁, ht, DAGWalk.allFwd_reaches hfd⟩
        have hu' : u₁ ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C))) := by
          intro hmem
          apply hu
          rcases hmem with ⟨v, hv, heq⟩
          have hv' : v ∈ insert q.pair.fst (insert q.pair.snd (q.cond ∪ C)) := Finset.mem_coe.mp hv
          dsimp at heq; subst heq
          refine mem_obsSet.mpr ?_
          simp only [Finset.mem_insert, Finset.mem_union] at hv' ⊢
          rcases hv' with rfl | rfl | hT | hCv
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl hT))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hCv, hu_an⟩)))
        cases rest with
        | nil => exact ⟨hu', trivial⟩
        | cons _ _ =>
          have ih' := ih hfd.2 ht hint.1 hint.2
          exact ⟨hu', ⟨ih'.1, ih'.2⟩⟩
    have h1 := havoid w₁ hf₁ (Or.inl rfl) hc₁ hi₁
    have h2 := havoid w₂ hf₂ (Or.inr rfl) hc₂ hi₂
    exact ⟨c, ⟨w₁, hl₁, hf₁, h1.1, h1.2⟩, ⟨w₂, hl₂, hf₂, h2.1, h2.2⟩⟩
  have heq : C' = C := by
    by_contra hne
    exact hC.2 C' (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hC'_adm
  intro v hv
  rw [← heq, Finset.mem_filter] at hv
  exact hv.2

open Classical in
lemma repaired_primary_subset_Z {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    {S : Finset (Fin n)} (hSZ : S ⊆ AdjustVLT G X Y)
    {q : Query n} (h1 : q.pair.fst ∈ insert X (insert Y S))
    (h2 : q.pair.snd ∈ insert X (insert Y S))
    {C : Finset (Fin n)} (hC : C ∈ MinPrimarySets G X Y q) :
    C ⊆ AdjustVLT G X Y := by
  have hbar_an : ∀ u ∈ insert X (insert Y S),
      (Sum.inl u : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
    intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hS
    · exact subset_an G.edge _ (Or.inl rfl)
    · exact subset_an G.edge _ (Or.inr rfl)
    · exact (Finset.mem_filter.mp (hSZ hS)).2.1
  intro v hv
  have hv_an_pq := repaired_primary_anc_support G X Y hC v hv
  have hv_an_XY : (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
    rcases hv_an_pq with ⟨a, ha, hva⟩
    rcases ha with rfl | rfl
    · exact an_trans hva (hbar_an _ h1)
    · exact an_trans hva (hbar_an _ h2)
  have hv_ndesc : v ∉ descXY G X Y := by
    have hdisj := ((mem_minPrimarySets G X Y).mp hC).1.1
    intro hmem
    exact Finset.disjoint_left.mp hdisj hv
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem)))
  rw [AdjustVLT, Finset.mem_filter]
  refine ⟨Finset.mem_univ v, hv_an_XY, ?_⟩
  intro hde
  exact hv_ndesc (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hde⟩)

open Classical in
lemma repaired_primary_empty_imp_district_Z {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    {S : Finset (Fin n)} (hSZ : S ⊆ AdjustVLT G X Y)
    {q : Query n} (h1 : q.pair.fst ∈ insert X (insert Y S))
    (h2 : q.pair.snd ∈ insert X (insert Y S))
    (hcond : q.cond = ((insert X (insert Y S)).erase q.pair.fst).erase q.pair.snd)
    (hempty : MinPrimarySets G X Y q = ∅) :
    DistrictEdge G X Y (AdjustVLT G X Y) q.pair.fst q.pair.snd := by
  set Z := AdjustVLT G X Y
  set Sbar := insert X (insert Y S)
  set Zbar := insert X (insert Y Z)
  have hSbar_sub : Sbar ⊆ Zbar :=
    Finset.insert_subset_insert X (Finset.insert_subset_insert Y hSZ)
  refine ⟨hSbar_sub h1, hSbar_sub h2, ne_of_lt q.pair.hlt, ?_⟩
  by_contra hnoarc
  set C₀ := Z \ Sbar
  have hC₀_adm : IsAdmissibleBlocker G X Y q C₀ := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hbad
      rw [Finset.mem_sdiff] at hv
      simp only [Finset.mem_insert, Finset.mem_union] at hbad
      rcases hbad with rfl | rfl | hT | hdesc
      · exact hv.2 h1
      · exact hv.2 h2
      · rw [hcond] at hT
        exact hv.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT))
      · exact (Finset.mem_filter.mp hv.1).2.2 (Finset.mem_filter.mp hdesc).2
    · have hunion : q.cond ∪ C₀ = (Zbar.erase q.pair.fst).erase q.pair.snd := by
        ext v
        rw [hcond]
        simp only [Finset.mem_union, Finset.mem_erase, C₀, Finset.mem_sdiff]
        constructor
        · rintro (⟨h2', h1', hmem⟩ | ⟨hvZ, hnot⟩)
          · exact ⟨h2', h1', hSbar_sub hmem⟩
          · refine ⟨?_, ?_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvZ)⟩
            · intro hv2; subst hv2; exact hnot h2
            · intro hv1; subst hv1; exact hnot h1
        · rintro ⟨h2', h1', hmem⟩
          by_cases hvs : v ∈ Sbar
          · exact Or.inl ⟨h2', h1', hvs⟩
          · simp only [Zbar, Finset.mem_insert] at hmem
            rcases hmem with hvX | hvY | hvZ
            · subst hvX; exact absurd (Finset.mem_insert_self v _) hvs
            · subst hvY; exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) hvs
            · exact Or.inr ⟨hvZ, hvs⟩
      rw [hunion]
      exact hnoarc
  rcases exists_minPrimary_of_admissible G X Y hC₀_adm with ⟨C, hC, _⟩
  rw [hempty] at hC
  exact Finset.notMem_empty C hC

/-! ### Oracle Modes, Outcomes, Deterministic Protocols, and Lemma L2.5 (`closureTree`) -/

/-- The two oracle answer alphabets unified in one parameter:
  - `singleSet` (Interp. A): `Option (Finset (Fin n))` (single minimal primary set or `none`)
  - `familySet` (Interp. B): `Finset (Finset (Fin n))` (full family `L*(q)`) -/
inductive OracleMode
  | singleSet
  | familySet
  deriving DecidableEq

/-- Answer alphabet for a given oracle mode. -/
abbrev Answer (n : ℕ) : OracleMode → Type
  | .singleSet => Option (Finset (Fin n))
  | .familySet => Finset (Finset (Fin n))

instance (n : ℕ) (mode : OracleMode) : Fintype (Answer n mode) := by
  cases mode <;> infer_instance

instance (n : ℕ) (mode : OracleMode) : DecidableEq (Answer n mode) := by
  cases mode <;> infer_instance

instance (n : ℕ) (mode : OracleMode) : Inhabited (Answer n mode) := by
  cases mode
  · exact ⟨none⟩
  · exact ⟨∅⟩

/-- Valid deterministic primary-set oracle for DAG `G` under `mode`. -/
def IsValidOracle (mode : OracleMode) {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    (O : Query n → Answer n mode) : Prop :=
  match mode with
  | .singleSet =>
    ∀ q : Query n, match O q with
      | none => MinPrimarySets G X Y q = ∅
      | some C => C ∈ MinPrimarySets G X Y q
  | .familySet =>
    ∀ q : Query n, O q = MinPrimarySets G X Y q

/-- Canonical extraction from either oracle alphabet to `Option (Finset (Fin n))`. -/
noncomputable def extractPrimary {n : ℕ} (mode : OracleMode) :
    Answer n mode → Option (Finset (Fin n)) :=
  match mode with
  | .singleSet => id
  | .familySet => fun L => if h : L.Nonempty then some h.choose else none

lemma extractPrimary_valid {n m : ℕ} (mode : OracleMode) (G : CausalDAG n m) (X Y : Fin n)
    {O : Query n → Answer n mode} (hO : IsValidOracle mode G X Y O) (q : Query n) :
    match extractPrimary mode (O q) with
    | none => MinPrimarySets G X Y q = ∅
    | some C => C ∈ MinPrimarySets G X Y q := by
  cases mode with
  | singleSet => exact hO q
  | familySet =>
    dsimp [extractPrimary]
    rw [hO q]
    split_ifs with hne
    · exact hne.choose_spec
    · exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Output type of a confounder-selection procedure: `some S` (`S ⊆ V \ {X, Y}`) or `none` (`⊥`). -/
abbrev Output (n : ℕ) := Option (Finset (Fin n))

/-- Intended soundness-and-completeness correctness event. -/
def Correct {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n) (out : Output n) : Prop :=
  ((∃ S : Finset (Fin n), IsValidAdjSet G X Y S) ∧
    ∃ S : Finset (Fin n), IsValidAdjSet G X Y S ∧ out = some S) ∨
  ((¬ ∃ S : Finset (Fin n), IsValidAdjSet G X Y S) ∧ out = none)

/-- Literal biconditional event from the verbatim SolveAll statement (documented in Prop E1). -/
def LiteralCorrect {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n) (out : Output n) : Prop :=
  (∃ S : Finset (Fin n), IsValidAdjSet G X Y S ∧ out = some S) ↔
  (∃ S : Finset (Fin n), IsValidAdjSet G X Y S)

/-- Non-indexed deterministic adaptive query decision tree. -/
inductive DetProtocol (Q Ans Out : Type*) where
  | halt (out : Out) : DetProtocol Q Ans Out
  | ask (q : Q) (cont : Ans → DetProtocol Q Ans Out) : DetProtocol Q Ans Out

namespace DetProtocol

/-- Budget predicate: uses at most `b` queries along every branch. -/
def UsesAtMost {Q Ans Out : Type*} : ℕ → DetProtocol Q Ans Out → Prop
  | _, .halt _ => True
  | 0, .ask _ _ => False
  | b + 1, .ask _ cont => ∀ a, UsesAtMost b (cont a)

lemma usesAtMost_mono {Q Ans Out : Type*} {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    {P : DetProtocol Q Ans Out} → P.UsesAtMost b₁ → P.UsesAtMost b₂
  | .halt _, _ => by cases b₂ <;> trivial
  | .ask _ cont, h => by
    cases b₁ with
    | zero => exact False.elim h
    | succ b₁' =>
      cases b₂ with
      | zero => omega
      | succ b₂' => exact fun a => usesAtMost_mono (Nat.le_of_succ_le_succ hb) (h a)

/-- Noiseless deterministic evaluation against an oracle `O`. -/
def evalDet {Q Ans Out : Type*} (O : Q → Ans) : DetProtocol Q Ans Out → Out
  | .halt out => out
  | .ask q cont => evalDet O (cont (O q))

end DetProtocol

/-- Undirected edge relation induced by a finset `By : Finset (Pair n)`. -/
def ByEdge {n : ℕ} (By : Finset (Pair n)) (u v : Fin n) : Prop :=
  ∃ p ∈ By, (p.fst = u ∧ p.snd = v) ∨ (p.fst = v ∧ p.snd = u)

open Classical in
/-- BFS-free monotone lattice closure decision tree (Lemma L2.5). -/
noncomputable def closureTreeAux {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    ℕ → Finset (Fin n) → Finset (Pair n) → Finset (Pair n) →
    DetProtocol (Query n) (Answer n mode) (Output n)
  | 0, S, _, By =>
      .halt (if Reaches (ByEdge By) X Y then none else some S)
  | d + 1, S, Bn, By =>
      let Sbar := insert X (insert Y S)
      let U := Finset.univ.filter (fun p : Pair n =>
        p.fst ∈ Sbar ∧ p.snd ∈ Sbar ∧ p ∉ Bn ∧ p ∉ By)
      if hU : U.Nonempty then
        let p := hU.choose
        let q : Query n :=
          ⟨p, (Sbar.erase p.fst).erase p.snd,
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
            fun h => (Finset.mem_erase.mp h).1 rfl⟩
        .ask q (fun r =>
          match extractPrimary mode r with
          | none => closureTreeAux mode X Y d S Bn (insert p By)
          | some C => closureTreeAux mode X Y d (S ∪ ((C.erase X).erase Y)) (insert p Bn) By)
      else
        .halt (if Reaches (ByEdge By) X Y then none else some S)

lemma closureTreeAux_usesAtMost {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    ∀ (d : ℕ) (S : Finset (Fin n)) (Bn By : Finset (Pair n)),
      (closureTreeAux mode X Y d S Bn By).UsesAtMost d := by
  intro d
  induction d with
  | zero => intro S Bn By; trivial
  | succ d ih =>
    intro S Bn By
    dsimp [closureTreeAux]
    by_cases hU : (Finset.univ.filter (fun p : Pair n =>
        p.fst ∈ insert X (insert Y S) ∧ p.snd ∈ insert X (insert Y S) ∧ p ∉ Bn ∧ p ∉ By)).Nonempty
    · rw [dite_eq_left hU]
      intro r
      dsimp only
      cases extractPrimary mode r
      · exact ih _ _ _
      · exact ih _ _ _
    · rw [dite_eq_right hU]
      trivial

/-- Canonical noiseless `≤ C(n, 2)` closure tree `T_cl`. -/
noncomputable def closureTree {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    DetProtocol (Query n) (Answer n mode) (Output n) :=
  closureTreeAux mode X Y (n.choose 2) ∅ ∅ ∅

lemma closureTree_usesAtMost {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    (closureTree mode X Y).UsesAtMost (n.choose 2) :=
  closureTreeAux_usesAtMost mode X Y (n.choose 2) ∅ ∅ ∅

open Classical in
/-- Lemma L2.5: Soundness & completeness of `closureTree` under `Y ∉ an(X)` for both oracle modes.
-/
lemma closureTree_correct {n m : ℕ} (mode : OracleMode) (G : CausalDAG n m)
    {X Y : Fin n} (hXY : X ≠ Y) (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X))
    {O : Query n → Answer n mode} (hO : IsValidOracle mode G X Y O) :
    Correct G X Y ((closureTree mode X Y).evalDet O) := by
  set Z := AdjustVLT G X Y
  have hZ_ndesc : ∀ v ∈ Z, v ∉ descXY G X Y := by
    intro v hv hd
    exact (Finset.mem_filter.mp hv).2.2 (Finset.mem_filter.mp hd).2
  -- Prove invariant preservation by induction on `d`
  suffices ∀ (d : ℕ) (S : Finset (Fin n)) (Bn By : Finset (Pair n)),
      (Finset.univ \ (Bn ∪ By)).card ≤ d →
      S ⊆ Z →
      (∀ p ∈ Bn ∪ By, p.fst ∈ insert X (insert Y S) ∧ p.snd ∈ insert X (insert Y S)) →
      (∀ p ∈ Bn,
        ¬ HasConfoundingArc G p.fst p.snd (((insert X (insert Y S)).erase p.fst).erase p.snd)) →
      (∀ p ∈ By, DistrictEdge G X Y Z p.fst p.snd) →
      Correct G X Y ((closureTreeAux mode X Y d S Bn By).evalDet O) by
    apply this (n.choose 2) ∅ ∅ ∅
    · simp [card_pair]
    · exact Finset.empty_subset _
    · intro p hp; simp at hp
    · intro p hp; simp at hp
    · intro p hp; simp at hp
  -- Helper for terminal state when `U = ∅`
  have hterm : ∀ (S : Finset (Fin n)) (Bn By : Finset (Pair n)),
      (∀ p : Pair n, p.fst ∈ insert X (insert Y S) → p.snd ∈ insert X (insert Y S) →
        p ∈ Bn ∨ p ∈ By) →
      S ⊆ Z →
      (∀ p ∈ Bn,
        ¬ HasConfoundingArc G p.fst p.snd (((insert X (insert Y S)).erase p.fst).erase p.snd)) →
      (∀ p ∈ By, DistrictEdge G X Y Z p.fst p.snd) →
      Correct G X Y (if Reaches (ByEdge By) X Y then none else some S) := by
    intro S Bn By hcov hSZ hBn hBy
    split_ifs with hreach
    · right
      refine ⟨?_, rfl⟩
      rw [adjustVLT_complete G hXY hnoYX, district_criterion G hXY hnoYX hZ_ndesc, not_not]
      refine Relation.ReflTransGen.mono ?_ _ _ hreach
      intro u v ⟨p, hp, hcase⟩
      have hde := hBy p hp
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hde
      · refine ⟨hde.2.1, hde.1, hde.2.2.1.symm, ?_⟩
        rw [hasConfoundingArc_symm, Finset.erase_right_comm]
        exact hde.2.2.2
    · left
      have hS_valid : IsValidAdjSet G X Y S := by
        rw [district_criterion G hXY hnoYX (fun v hv => hZ_ndesc v (hSZ hv))]
        intro hreachS
        apply hreach
        refine Relation.ReflTransGen.mono ?_ _ _ hreachS
        intro u v ⟨hu, hv, huv, harc⟩
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · set p : Pair n := ⟨u, v, hlt⟩
          rcases hcov p hu hv with hpBn | hpBy
          · exact absurd harc (hBn p hpBn)
          · exact ⟨p, hpBy, Or.inl ⟨rfl, rfl⟩⟩
        · set p : Pair n := ⟨v, u, hgt⟩
          have harc' : HasConfoundingArc G v u (((insert X (insert Y S)).erase v).erase u) := by
            rw [hasConfoundingArc_symm, Finset.erase_right_comm]
            exact harc
          rcases hcov p hv hu with hpBn | hpBy
          · exact absurd harc' (hBn p hpBn)
          · exact ⟨p, hpBy, Or.inr ⟨rfl, rfl⟩⟩
      exact ⟨⟨S, hS_valid⟩, ⟨S, hS_valid, rfl⟩⟩
  intro d
  induction d with
  | zero =>
    intro S Bn By hcard hSZ hI2 hBn hBy
    dsimp [closureTreeAux, DetProtocol.evalDet]
    apply hterm S Bn By _ hSZ hBn hBy
    intro p _ _
    have hempty : Finset.univ \ (Bn ∪ By) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hmem : p ∈ Bn ∪ By := by
      by_contra hnot
      have : p ∈ Finset.univ \ (Bn ∪ By) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hnot⟩
      rw [hempty] at this
      exact Finset.notMem_empty p this
    exact Finset.mem_union.mp hmem
  | succ d ih =>
    intro S Bn By hcard hSZ hI2 hBn hBy
    dsimp [closureTreeAux]
    set Sbar := insert X (insert Y S)
    set U := Finset.univ.filter (fun p : Pair n => p.fst ∈ Sbar ∧ p.snd ∈ Sbar ∧ p ∉ Bn ∧ p ∉ By)
    by_cases hU : U.Nonempty
    · rw [dite_eq_left hU]
      dsimp [DetProtocol.evalDet]
      set p := hU.choose
      have hpU : p ∈ U := hU.choose_spec
      have hp_props := (Finset.mem_filter.mp hpU).2
      have hp1 : p.fst ∈ Sbar := hp_props.1
      have hp2 : p.snd ∈ Sbar := hp_props.2.1
      have hpBn : p ∉ Bn := hp_props.2.2.1
      have hpBy : p ∉ By := hp_props.2.2.2
      set q : Query n :=
        ⟨p, (Sbar.erase p.fst).erase p.snd,
          fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
          fun h => (Finset.mem_erase.mp h).1 rfl⟩
      have hextr := extractPrimary_valid mode G X Y hO q
      cases hr : extractPrimary mode (O q) with
      | none =>
        rw [hr] at hextr
        have hde : DistrictEdge G X Y Z p.fst p.snd :=
          repaired_primary_empty_imp_district_Z G X Y hSZ hp1 hp2 rfl hextr
        apply ih S Bn (insert p By) _ hSZ _ hBn _
        · have hp_in : p ∈ Finset.univ \ (Bn ∪ By) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, by simp [hpBn, hpBy]⟩
          have heq : Finset.univ \ (Bn ∪ insert p By) = (Finset.univ \ (Bn ∪ By)).erase p := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase]
          rw [heq, Finset.card_erase_of_mem hp_in]
          omega
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert] at hx
          rcases hx with hxBn | rfl | hxBy
          · exact hI2 x (Finset.mem_union_left _ hxBn)
          · exact ⟨hp1, hp2⟩
          · exact hI2 x (Finset.mem_union_right _ hxBy)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxBy
          · exact hde
          · exact hBy x hxBy
      | some C =>
        rw [hr] at hextr
        have hCZ : C ⊆ Z := repaired_primary_subset_Z G X Y hSZ hp1 hp2 hextr
        set C' := (C.erase X).erase Y
        have hC'Z : C' ⊆ Z := fun v hv => hCZ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
        have hS'Z : S ∪ C' ⊆ Z := Finset.union_subset hSZ hC'Z
        have hC_eq_C' : C' = C := by
          ext v
          simp only [C', Finset.mem_erase]
          constructor
          · exact fun h => h.2.2
          · intro hv
            refine ⟨?_, ?_, hv⟩
            · intro hvY; subst hvY;
                exact hZ_ndesc v (hCZ hv)
                ((mem_descXY G X v).mpr (Or.inr Relation.ReflTransGen.refl))
            · intro hvX; subst hvX;
                exact hZ_ndesc v (hCZ hv)
                ((mem_descXY G v Y).mpr (Or.inl Relation.ReflTransGen.refl))
        have hSbar_sub : Sbar ⊆ insert X (insert Y (S ∪ C')) :=
          Finset.insert_subset_insert X (Finset.insert_subset_insert Y Finset.subset_union_left)
        apply ih (S ∪ C') (insert p Bn) By _ hS'Z _ _ hBy
        · have hp_in : p ∈ Finset.univ \ (Bn ∪ By) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, by simp [hpBn, hpBy]⟩
          have heq : Finset.univ \ (insert p Bn ∪ By) = (Finset.univ \ (Bn ∪ By)).erase p := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase]
          rw [heq, Finset.card_erase_of_mem hp_in]
          omega
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert] at hx
          rcases hx with (rfl | hxBn) | hxBy
          · exact ⟨hSbar_sub hp1, hSbar_sub hp2⟩
          · exact ⟨hSbar_sub (hI2 x (Finset.mem_union_left _ hxBn)).1,
                   hSbar_sub (hI2 x (Finset.mem_union_left _ hxBn)).2⟩
          · exact ⟨hSbar_sub (hI2 x (Finset.mem_union_right _ hxBy)).1,
                   hSbar_sub (hI2 x (Finset.mem_union_right _ hxBy)).2⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxBn
          · have hblock := ((mem_minPrimarySets G X Y).mp hextr).1
            have hunion : q.cond ∪ C = ((insert X (insert Y (S ∪ C'))).erase p.fst).erase p.snd :=
              by
              ext v
              rw [hC_eq_C']
              simp only [q, Sbar, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro (⟨h2', h1', hmem⟩ | hvC)
                · exact ⟨h2', h1', by rcases hmem with rfl | rfl | hS <;> tauto⟩
                · refine ⟨?_, ?_, Or.inr (Or.inr (Or.inr hvC))⟩
                  · rintro rfl
                    exact Finset.disjoint_left.mp hblock.1 hvC
                      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · rintro rfl
                    exact Finset.disjoint_left.mp hblock.1 hvC (Finset.mem_insert_self _ _)
              · rintro ⟨h2', h1', hmem⟩
                rcases hmem with rfl | rfl | hS | hvC
                · exact Or.inl ⟨h2', h1', Or.inl rfl⟩
                · exact Or.inl ⟨h2', h1', Or.inr (Or.inl rfl)⟩
                · exact Or.inl ⟨h2', h1', Or.inr (Or.inr hS)⟩
                · exact Or.inr hvC
            rw [← hunion]
            exact hblock.2
          · intro harc
            apply hBn x hxBn
            exact hasConfoundingArc_mono G
              (Finset.erase_subset_erase _ (Finset.erase_subset_erase _ hSbar_sub)) harc
    · rw [dite_eq_right hU]
      dsimp [DetProtocol.evalDet]
      apply hterm S Bn By _ hSZ hBn hBy
      intro p hp1 hp2
      by_contra hnot
      push Not at hnot
      exact hU ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1, hp2, hnot.1, hnot.2⟩⟩

end GraphicalClosure

/-!
## Section 3: Finite-Tree Interactive Protocols, Adaptive Noise, & Upper Bound
-/

section NoisyProtocols

/-- Finite probability mass function on a `Fintype`. -/
structure PMFFin (α : Type*) [Fintype α] where
  /-- Field `prob` of `PMFFin`. -/
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace PMFFin

lemma prob_le_one {α : Type*} [Fintype α] (p : PMFFin α) (a : α) : p.prob a ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ a)

lemma sum_ne_eq_one_sub {α : Type*} [Fintype α] [DecidableEq α] (p : PMFFin α) (a₀ : α) :
    (∑ a : α, if a ≠ a₀ then p.prob a else 0) = 1 - p.prob a₀ := by
  have hsplit : ∑ a : α, p.prob a =
      (∑ a : α, if a = a₀ then p.prob a else 0) + (∑ a : α, if a ≠ a₀ then p.prob a else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a = a₀ <;> simp [h]
  have h1 : (∑ a : α, if a = a₀ then p.prob a else 0) = p.prob a₀ := by simp
  linarith [p.sum_eq_one]

/-- Point mass at `a₀`. -/
noncomputable def dirac {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : PMFFin α where
  prob a := if a = a₀ then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Two-point distribution putting mass `p` on `a` and `1 - p` on `b` (`a ≠ b`). -/
noncomputable def twoPoint {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMFFin α where
  prob x := if x = a then p else if x = b then 1 - p else 0
  nonneg x := by split_ifs <;> linarith
  sum_eq_one := by
    have hsum : (∑ x : α, (if x = a then p else if x = b then 1 - p else 0)) =
        (∑ x : α, if x = a then p else 0) + (∑ x : α, if x = b then 1 - p else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxa : x = a
      · subst hxa; simp [hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hab.symm]
        · simp [hxa, hxb]
    rw [hsum]; simp

/-- Uniform distribution on a nonempty `Fintype`. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : PMFFin α where
  prob _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp

end PMFFin

/-- Randomized budget-`B` interactive protocol (finite convex combination of deterministic trees).
-/
structure RandProtocol (Q Ans Out : Type*) (B : ℕ) where
  /-- Field `numCoins` of `RandProtocol`. -/
  numCoins : ℕ
  hCoins : 0 < numCoins
  /-- Field `weights` of `RandProtocol`. -/
  weights : PMFFin (Fin numCoins)
  /-- Field `tree` of `RandProtocol`. -/
  tree : Fin numCoins → DetProtocol Q Ans Out
  hBudget : ∀ i, (tree i).UsesAtMost B

/-- Lift a deterministic protocol using `≤ B` queries into a `RandProtocol`. -/
noncomputable def RandProtocol.ofDet {Q Ans Out : Type*} {B : ℕ}
    (P : DetProtocol Q Ans Out) (hB : P.UsesAtMost B) : RandProtocol Q Ans Out B where
  numCoins := 1
  hCoins := Nat.zero_lt_one
  weights := PMFFin.dirac ⟨0, Nat.zero_lt_one⟩
  tree _ := P
  hBudget _ := hB

/-- Adaptive noise kernel: conditioned on full interaction history `H_{t-1}` and query `q_t`,
outputs a finite distribution over responses `Ans`. -/
abbrev NoiseKernel (Q Ans : Type*) [Fintype Ans] := List (Q × Ans) → Q → PMFFin Ans

/-- Memoryless noise kernel from a fixed per-query channel `K`. -/
def memNoise {Q Ans : Type*} [Fintype Ans] (K : Q → PMFFin Ans) : NoiseKernel Q Ans :=
  fun _ q => K q

open Classical in
/-- Exact probability that deterministic tree `P` outputs an element satisfying `E`,
starting from interaction history `hist` under adaptive noise kernel `N`. -/
noncomputable def evalProbAt {Q Ans Out : Type*} [Fintype Ans]
    (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans)
    (E : Out → Prop) : ℝ :=
  match P with
  | .halt out => if E out then 1 else 0
  | .ask q cont => ∑ a : Ans, (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N E

/-- Exact evaluation probability of deterministic tree `P` starting from empty history. -/
noncomputable def evalProb {Q Ans Out : Type*} [Fintype Ans]
    (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) : ℝ :=
  evalProbAt [] P N E

/-- Exact evaluation probability of randomized protocol `π` under adaptive noise kernel `N`. -/
noncomputable def evalRand {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out → Prop) : ℝ :=
  ∑ i : Fin π.numCoins, π.weights.prob i * evalProb (π.tree i) N E

@[simp] lemma evalRand_ofDet {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (P : DetProtocol Q Ans Out) (hB : P.UsesAtMost B) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalRand (RandProtocol.ofDet P hB) N E = evalProb P N E := by
  unfold evalRand RandProtocol.ofDet
  simp [PMFFin.dirac]

/-- Metric distance constraint `d(a, b) ≤ δ` under Interp. A (`singleSet`) and Interp. B
(`familySet`). -/
def WithinDist {n : ℕ} (mode : OracleMode) : Answer n mode → Answer n mode → ℝ → Prop :=
  match mode with
  | .singleSet => fun a b δ =>
      match a, b with
      | none, none => 0 ≤ δ
      | some C₁, some C₂ => ((symmDiff C₁ C₂).card : ℝ) ≤ δ
      | _, _ => False
  | .familySet => fun L₁ L₂ δ => ((symmDiff L₁ L₂).card : ℝ) ≤ δ

/-- Model (i): `Pr(P_hat_t ≠ P_t* | H_{t-1}) ≤ ε` for every history and query. -/
def ObeysModel1 {Q Ans : Type*} [Fintype Ans] (O : Q → Ans) (ε : ℝ) (N : NoiseKernel Q Ans) :
  Prop :=
  ∀ hist q, 1 - (N hist q).prob (O q) ≤ ε

open Classical in
/-- Model (ii-prob): `Pr(d(P_hat_t, P_t*) > δ | H_{t-1}) ≤ ε` for every history and query. -/
def ObeysModel2Prob {n : ℕ} (mode : OracleMode) (O : Query n → Answer n mode) (δ ε : ℝ)
    (N : NoiseKernel (Query n) (Answer n mode)) : Prop :=
  ∀ hist q, (∑ a : Answer n mode, if ¬ WithinDist mode a (O q) δ then (N hist q).prob a else 0) ≤ ε

/-- Model (ii-det): deterministic set-error bound `d(P_hat_t, P_t*) ≤ δ` a.s. (i.e., `ε = 0`). -/
def ObeysModel2Det {n : ℕ} (mode : OracleMode) (O : Query n → Answer n mode) (δ : ℝ)
    (N : NoiseKernel (Query n) (Answer n mode)) : Prop :=
  ObeysModel2Prob mode O δ 0 N

/-- Uniform `(1 - η)`-achievability with budget `B` under Model (i) (for fixed `n`, `X ≠ Y`, `Y ∉
an(X)`). -/
def AchievableModel1 (mode : OracleMode) (n : ℕ) (X Y : Fin n) (ε η : ℝ) (B : ℕ) : Prop :=
  ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
    ∀ (m : ℕ) (G : CausalDAG n m), ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X) →
      ∀ O : Query n → Answer n mode, IsValidOracle mode G X Y O →
        ∀ N : NoiseKernel (Query n) (Answer n mode), ObeysModel1 O ε N →
          1 - η ≤ evalRand π N (Correct G X Y)

/-- Uniform `(1 - η)`-achievability with budget `B` under Model (ii-det). -/
def AchievableModel2Det (mode : OracleMode) (n : ℕ) (X Y : Fin n) (δ η : ℝ) (B : ℕ) : Prop :=
  ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
    ∀ (m : ℕ) (G : CausalDAG n m), ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X) →
      ∀ O : Query n → Answer n mode, IsValidOracle mode G X Y O →
        ∀ N : NoiseKernel (Query n) (Answer n mode), ObeysModel2Det mode O δ N →
          1 - η ≤ evalRand π N (Correct G X Y)

/-- Uniform `(1 - η)`-achievability with budget `B` under Model (ii-prob). -/
def AchievableModel2Prob (mode : OracleMode) (n : ℕ) (X Y : Fin n) (δ ε η : ℝ) (B : ℕ) : Prop :=
  ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
    ∀ (m : ℕ) (G : CausalDAG n m), ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X) →
      ∀ O : Query n → Answer n mode, IsValidOracle mode G X Y O →
        ∀ N : NoiseKernel (Query n) (Answer n mode), ObeysModel2Prob mode O δ ε N →
          1 - η ≤ evalRand π N (Correct G X Y)

/-! ### Lemma L3.1: Basic probability properties and pigeonhole indistinguishability. -/
section EvalProbBasic

variable {Q Ans Out : Type*} [Fintype Ans]

lemma evalProbAt_nonneg (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) (E : Out → Prop) : 0 ≤ evalProbAt hist P N E := by
  induction P generalizing hist with
  | halt out => unfold evalProbAt; split_ifs <;> norm_num
  | ask q cont ih =>
    unfold evalProbAt
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg ((N hist q).nonneg a) (ih a ((q, a) :: hist))

lemma evalProbAt_le_one (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) (E : Out → Prop) : evalProbAt hist P N E ≤ 1 := by
  induction P generalizing hist with
  | halt out => unfold evalProbAt; split_ifs <;> norm_num
  | ask q cont ih =>
    unfold evalProbAt
    calc ∑ a : Ans, (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N E
        ≤ ∑ a : Ans, (N hist q).prob a * 1 := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((N hist q).nonneg a)
      _ = 1 := by simp [(N hist q).sum_eq_one]

lemma evalProbAt_add_compl (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalProbAt hist P N E + evalProbAt hist P N (fun x => ¬ E x) = 1 := by
  induction P generalizing hist with
  | halt out => unfold evalProbAt; by_cases h : E out <;> simp [h]
  | ask q cont ih =>
    unfold evalProbAt
    rw [← Finset.sum_add_distrib]
    calc ∑ a : Ans, ((N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N E +
            (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N (fun x => ¬ E x))
        = ∑ a : Ans, (N hist q).prob a * 1 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← mul_add, ih a ((q, a) :: hist)]
      _ = 1 := by simp [(N hist q).sum_eq_one]

lemma evalProbAt_mono (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) {E₁ E₂ : Out → Prop} (h : ∀ x, E₁ x → E₂ x) :
    evalProbAt hist P N E₁ ≤ evalProbAt hist P N E₂ := by
  induction P generalizing hist with
  | halt out =>
    unfold evalProbAt
    by_cases h1 : E₁ out
    · simp [h1, h out h1]
    · simp only [h1, ite_false]; split_ifs <;> norm_num
  | ask q cont ih =>
    unfold evalProbAt
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((N hist q).nonneg a)

lemma evalProb_nonneg (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    0 ≤ evalProb P N E := evalProbAt_nonneg [] P N E

lemma evalProb_le_one (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalProb P N E ≤ 1 := evalProbAt_le_one [] P N E

lemma evalProb_add_compl (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalProb P N E + evalProb P N (fun x => ¬ E x) = 1 := evalProbAt_add_compl [] P N E


end EvalProbBasic
end NoisyProtocols
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
