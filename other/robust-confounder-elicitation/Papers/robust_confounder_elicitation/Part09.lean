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

public import Papers.robust_confounder_elicitation.Part08

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 9)

Part 9 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section AdaptiveKLAndBridges
section BipartiteStarBridge
variable {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y)

/-- Base graph `H₀` (`opt = none`) is adjustable via `S = otherVerts X Y` (`A ∪ B`). -/
lemma bridgeBaseDAG_valid :
    IsValidAdjSet (bridgeDAG hXY none) X Y (otherVerts X Y) := by
  have hndesc : ∀ v ∈ otherVerts X Y, v ∉ descXY (bridgeDAG hXY none) X Y := by
    intro v hv hdv
    rw [bridgeDAG_descXY] at hdv
    have ho := mem_otherVerts.mp hv
    rcases hdv with rfl | rfl <;> [exact ho.1 rfl; exact ho.2 rfl]
  rw [district_criterion _ hXY (bridgeDAG_no_Y_to_X hXY none) hndesc]
  -- Left component `{X} ∪ A` is closed under `DistrictEdge` in `D(otherVerts X Y)`!
  let isLeft : Fin n → Prop := fun v => v = X ∨ ∃ i : Fin (bridgeP n), v = bridgeA hXY i
  have hSbar_univ : insert X (insert Y (otherVerts X Y)) = Finset.univ := by
    ext v; simp only [Finset.mem_insert, mem_otherVerts, Finset.mem_univ, iff_true]
    by_cases h1 : v = X; · exact Or.inl h1
    by_cases h2 : v = Y; · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hstep_left : ∀ {u v : Fin n},
      DistrictEdge (bridgeDAG hXY none) X Y (otherVerts X Y) u v → isLeft u → isLeft v := by
    intro u v hde hu
    rcases confoundingArc_exists_branch_peak (bridgeDAG hXY none) hde.2.2.1 hde.2.2.2 with
      ⟨c, a₁, b₁, hc_av, hca, hcb, _, ha_path, hb_path⟩
    -- Notice `Obs = obsSet Finset.univ`, so `c` MUST be latent (`inr`) and `a₁ = inl u, b₁ = inl
    -- v`!
    have hObs_univ :
      insert u (insert v (((insert X (insert Y (otherVerts X Y))).erase u).erase v)) =
      Finset.univ := by
      ext z; simp only [Finset.mem_insert, Finset.mem_erase, hSbar_univ, Finset.mem_univ, and_true,
        iff_true]
      by_cases h1 : z = u; · exact Or.inl h1
      by_cases h2 : z = v; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h2, h1⟩)
    rw [hObs_univ] at hc_av ha_path hb_path
    cases c with
    | inl cv => exact absurd (mem_obsSet.mpr (Finset.mem_univ cv)) hc_av
    | inr lu =>
      cases a₁ with | inr _ => exact False.elim hca | inl va =>
      cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
      have hva : va = u := by
        rcases ha_path with h | hdp
        · exact Sum.inl.inj h
        · exact absurd (mem_obsSet.mpr (Finset.mem_univ va)) hdp.choose_spec.2.2.1
      have hvb : vb = v := by
        rcases hb_path with h | hdp
        · exact Sum.inl.inj h
        · exact absurd (mem_obsSet.mpr (Finset.mem_univ vb)) hdp.choose_spec.2.2.1
      subst va; subst vb
      rcases hca with ⟨i, rfl, _⟩ | ⟨j, rfl, huB⟩ | ⟨_, _, hnone, _⟩
      · rcases hcb with ⟨i', heq, hv_eq⟩ | ⟨j', heq, _⟩ | ⟨_, _, hnone, _⟩
        · have hij : i = i' := Fin.ext (by simpa [bridgeUX] using congrArg Fin.val heq)
          subst hij
          rcases hv_eq with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨i, rfl⟩
        · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUY] at this; omega
        · cases hnone
      · -- `u ∈ {Y, B_j}` contradicts `isLeft u`!
        exfalso
        rcases hu with rfl | ⟨i, rfl⟩ <;> rcases huB with h1 | h2
        · exact hXY h1
        · exact bridgeB_ne_X hXY j h2.symm
        · exact bridgeA_ne_Y hXY i h1
        · exact bridgeA_ne_B hXY i j h2
      · cases hnone
  intro hreach
  have hYleft : isLeft Y := by
    have hinv : ∀ {a b : Fin n},
        Reaches (DistrictEdge (bridgeDAG hXY none) X Y (otherVerts X Y)) a b → isLeft a →
          isLeft b := by
      intro a b hr
      induction hr with
      | refl => exact id
      | tail _ hst ih => intro ha; exact hstep_left hst (ih ha)
    exact hinv hreach (Or.inl rfl)
  rcases hYleft with hYX | ⟨i, hYA⟩
  · exact hXY hYX.symm
  · exact bridgeA_ne_Y hXY i hYA.symm

/-- Every bridge graph `H_e` (`opt = some (i₀, j₀)`) has NO valid adjustment set (`A(H_e) = ∅`). -/
lemma bridgeDAG_not_adjustable (i₀ : Fin (bridgeP n)) (j₀ : Fin (bridgeQ n)) :
    ¬ ∃ S, IsValidAdjSet (bridgeDAG hXY (some (i₀, j₀))) X Y S := by
  rw [adjustVLT_complete _ hXY (bridgeDAG_no_Y_to_X hXY (some (i₀, j₀)))]
  -- Compute `AdjustVLT (bridgeDAG (some (i₀, j₀))) X Y = otherVerts X Y`
  have hZ_eq : AdjustVLT (bridgeDAG hXY (some (i₀, j₀))) X Y = otherVerts X Y := by
    ext v
    unfold AdjustVLT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_otherVerts]
    have hnd_iff : (Sum.inl v : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∉
        de (bridgeDAG hXY (some (i₀, j₀))).edge {Sum.inl X, Sum.inl Y} ↔ v ≠ X ∧ v ≠ Y := by
      have hmem := bridgeDAG_descXY hXY (some (i₀, j₀)) v
      rw [mem_descXY] at hmem
      have hde : (Sum.inl v : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∈
          de (bridgeDAG hXY (some (i₀, j₀))).edge {Sum.inl X, Sum.inl Y} ↔
          Reaches (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inl X) (Sum.inl v) ∨
          Reaches (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inl Y) (Sum.inl v) := by
        unfold de; simp
      rw [hde, hmem, not_or]
    rw [hnd_iff]
    constructor
    · intro h; exact h.2
    · intro ⟨hvX, hvY⟩
      refine ⟨?_, hvX, hvY⟩
      rcases otherVerts_eq_bridgeA_or_bridgeB hXY (mem_otherVerts.mpr ⟨hvX, hvY⟩) with ⟨i,
        rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Sum.inl Y, Or.inr rfl, Relation.ReflTransGen.single (Or.inr (Or.inl ⟨i, rfl, rfl⟩))⟩
      · exact ⟨Sum.inl X, Or.inl rfl, Relation.ReflTransGen.single (Or.inr (Or.inr ⟨j, rfl, rfl⟩))⟩
  rw [hZ_eq]
  have hndesc : ∀ v ∈ otherVerts X Y, v ∉ descXY (bridgeDAG hXY (some (i₀, j₀))) X Y := by
    intro v hv hdv
    rw [bridgeDAG_descXY] at hdv
    have ho := mem_otherVerts.mp hv
    rcases hdv with rfl | rfl <;> [exact ho.1 rfl; exact ho.2 rfl]
  rw [district_criterion _ hXY (bridgeDAG_no_Y_to_X hXY (some (i₀, j₀))) hndesc]
  push Not
  -- District path `X — A_{i₀} — B_{j₀} — Y` in `D(otherVerts X Y)`!
  have hmk : ∀ {lu : Fin (bridgeP n + bridgeQ n + 1)} {u v : Fin n},
      u ≠ v →
      (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr lu) (Sum.inl u) →
      (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr lu) (Sum.inl v) →
      DistrictEdge (bridgeDAG hXY (some (i₀, j₀))) X Y (otherVerts X Y) u v := by
    intro lu u v huv h1 h2
    have hmem : ∀ w : Fin n, w ∈ insert X (insert Y (otherVerts X Y)) := fun w => by
      by_cases h1 : w = X; · subst h1; exact Finset.mem_insert_self _ _
      by_cases h2 : w = Y; · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_otherVerts.mpr ⟨h1, h2⟩))
    exact ⟨hmem u, hmem v, huv, Sum.inr lu,
      ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
      ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  have he1 : DistrictEdge (bridgeDAG hXY (some (i₀, j₀))) X Y (otherVerts X Y) X (bridgeA hXY i₀) :=
    hmk (bridgeA_ne_X hXY i₀).symm (Or.inl ⟨i₀, rfl, Or.inl rfl⟩) (Or.inl ⟨i₀, rfl, Or.inr rfl⟩)
  have he2 :
    DistrictEdge (bridgeDAG hXY (some (i₀,
    j₀))) X Y (otherVerts X Y) (bridgeA hXY i₀) (bridgeB hXY j₀) :=
    hmk (bridgeA_ne_B hXY i₀ j₀)
      (Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inl rfl⟩))
      (Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inr rfl⟩))
  have he3 : DistrictEdge (bridgeDAG hXY (some (i₀, j₀))) X Y (otherVerts X Y) (bridgeB hXY j₀) Y :=
    hmk (bridgeB_ne_Y hXY j₀)
      (Or.inr (Or.inl ⟨j₀, rfl, Or.inr rfl⟩))
      (Or.inr (Or.inl ⟨j₀, rfl, Or.inl rfl⟩))
  exact (Relation.ReflTransGen.single he1).trans
    ((Relation.ReflTransGen.single he2).trans (Relation.ReflTransGen.single he3))

/-- Exact zero-leakage theorem (Lemma L5.5(3)-(4)):
for every `(i₀, j₀)` and every query `q`:
- if `q.pair = bridgePair (i₀, j₀)`: `L*(H₀, q) = {∅}` and `L*(H_e, q) = ∅`;
- if `q.pair ≠ bridgePair (i₀, j₀)`: `L*(H_e, q) = L*(H₀, q)` identically! -/
lemma bridgeDAG_zero_leakage (i₀ : Fin (bridgeP n)) (j₀ : Fin (bridgeQ n)) (q : Query n) :
    (q.pair = bridgePair hXY (i₀, j₀) →
      MinPrimarySets (bridgeDAG hXY none) X Y q = {∅} ∧
      MinPrimarySets (bridgeDAG hXY (some (i₀, j₀))) X Y q = ∅) ∧
    (q.pair ≠ bridgePair hXY (i₀, j₀) →
      MinPrimarySets (bridgeDAG hXY (some (i₀, j₀))) X Y q =
      MinPrimarySets (bridgeDAG hXY none) X Y q) := by
  -- Forward-path characterization from observed vertices (identical in `none` and `some (i₀, j₀)`!)
  have hstep_Y : ∀ {opt} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      ¬ DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl Y) (Sum.inl t) := by
    intro opt t Obs ⟨w, hlw, hfw, _, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ _ =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl _ =>
        rcases hfw.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
        · exact hXY h.symm
        · exact bridgeA_ne_Y hXY i h.symm
        · exact bridgeB_ne_Y hXY j h.symm
  have hstep_X : ∀ {opt} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl X) (Sum.inl t) →
      t = Y ∧ Sum.inl X ∉ Obs := by
    intro opt t Obs ⟨w, hlw, hfw, hXav, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl m₁ =>
        have hmY : m₁ = Y := by
          rcases hfw.1 with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
          · rfl
          · exact absurd h.symm (bridgeA_ne_X hXY i)
          · exact absurd h.symm (bridgeB_ne_X hXY j)
        subst hmY
        cases rest with
        | nil => exact ⟨rfl, hXav⟩
        | @cons _ m₂ _ _ _ =>
          cases m₂ with
          | inr _ => exact False.elim hfw.2.1
          | inl _ =>
            rcases hfw.2.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
            · exact absurd h.symm hXY
            · exact absurd h.symm (bridgeA_ne_Y hXY i)
            · exact absurd h.symm (bridgeB_ne_Y hXY j)
  have hstep_A :
    ∀ {opt} {i : Fin (bridgeP n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl (bridgeA hXY i)) (Sum.inl t) →
      t = Y ∧ Sum.inl (bridgeA hXY i) ∉ Obs := by
    intro opt i t Obs ⟨w, hlw, hfw, hAav, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl m₁ =>
        have hmY : m₁ = Y := by
          rcases hfw.1 with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, h, _⟩
          · exact absurd h (bridgeA_ne_X hXY i)
          · rfl
          · exact absurd h (bridgeA_ne_B hXY i j)
        subst hmY
        cases rest with
        | nil => exact ⟨rfl, hAav⟩
        | @cons _ m₂ _ _ _ =>
          cases m₂ with
          | inr _ => exact False.elim hfw.2.1
          | inl _ =>
            rcases hfw.2.1 with ⟨h, _⟩ | ⟨i', h, _⟩ | ⟨j, h, _⟩
            · exact absurd h.symm hXY
            · exact absurd h.symm (bridgeA_ne_Y hXY i')
            · exact absurd h.symm (bridgeB_ne_Y hXY j)
  have hstep_B :
    ∀ {opt} {j : Fin (bridgeQ n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl (bridgeB hXY j)) (Sum.inl t) →
      (t = X ∧ Sum.inl (bridgeB hXY j) ∉ Obs) ∨
      (t = Y ∧ Sum.inl (bridgeB hXY j) ∉ Obs ∧ Sum.inl X ∉ Obs) := by
    intro opt j t Obs ⟨w, hlw, hfw, hBav, hiw⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl m₁ =>
        have hmX : m₁ = X := by
          rcases hfw.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨_, _, rfl⟩
          · exact absurd h (bridgeB_ne_X hXY j)
          · exact absurd h (bridgeA_ne_B hXY i j).symm
          · rfl
        subst hmX
        cases rest with
        | nil => exact Or.inl ⟨rfl, hBav⟩
        | @cons _ m₂ _ h' r' =>
          have hXt := hstep_X ⟨.cons h' r', Nat.succ_pos _, hfw.2, hiw.1, hiw.2⟩
          exact Or.inr ⟨hXt.1, hBav, hXt.2⟩
  -- Helper: lift any confounding arc from `H₀` (`none`) to `H_e` (`some (i₀, j₀)`)
  have hmono_arc : ∀ {P Q : Fin n} {T : Finset (Fin n)},
      HasConfoundingArc (bridgeDAG hXY none) P Q T →
      HasConfoundingArc (bridgeDAG hXY (some (i₀, j₀))) P Q T := by
    intro P Q T ⟨c, ⟨w₁, hl₁, hf₁, ha₁, hi₁⟩, ⟨w₂, hl₂, hf₂, ha₂, hi₂⟩⟩
    have hedge_mono : ∀ {a b}, (bridgeDAG hXY none).edge a b →
      (bridgeDAG hXY (some (i₀, j₀))).edge a b := by
      intro a b hab
      cases a with
      | inl _ =>
        cases b with
        | inr _ => exact hab
        | inl _ => exact hab
      | inr _ =>
        cases b with
        | inr _ => exact hab
        | inl _ =>
          rcases hab with h1 | h2 | ⟨_, _, hnone, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · cases hnone
    have hmap_dp : ∀ {a b} (w : DAGWalk (bridgeDAG hXY none).edge a b),
        w.AllFwd → 0 < w.length → a ∉ obsSet (insert P (insert Q T)) →
        DAGWalk.InternalSatisfies (fun z => z ∉ obsSet (insert P (insert Q T))) w →
        DirPathAvoid (bridgeDAG hXY (some (i₀, j₀))).edge (obsSet (insert P (insert Q T))) a b := by
      intro a b w hfw hlw hav hiw
      have hlen_map : ∀ {x y} (w' : DAGWalk (bridgeDAG hXY none).edge x y),
          (w'.map (fun _ _ e => hedge_mono e)).length = w'.length := by
        intro x y w'
        induction w' with
        | nil => rfl
        | cons _ _ ih => simp [DAGWalk.map, ih]
      refine ⟨w.map (fun _ _ e => hedge_mono e), by rw [hlen_map]; exact hlw, ?_, hav, ?_⟩
      · clear hlw hav hiw
        induction w with
        | nil => trivial
        | cons _ _ ih => exact ⟨hedge_mono hfw.1, ih hfw.2⟩
      · clear hfw hlw hav
        induction w with
        | nil => trivial
        | @cons _ mid _ _ rest ih =>
          cases rest with
          | nil => trivial
          | cons _ _ => exact ⟨hiw.1, ih hiw.2⟩
    exact ⟨c, hmap_dp w₁ hf₁ hl₁ ha₁ hi₁, hmap_dp w₂ hf₂ hl₂ ha₂ hi₂⟩
  -- Key 5-case zero-leakage equivalence for EVERY pair `{P, Q} ≠ {A_{i₀}, B_{j₀}}` and EVERY `T`!
  have harc_eq_off : ∀ {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      ¬ ((P = bridgeA hXY i₀ ∧ Q = bridgeB hXY j₀) ∨ (P = bridgeB hXY j₀ ∧ Q = bridgeA hXY i₀)) →
      (HasConfoundingArc (bridgeDAG hXY (some (i₀, j₀))) P Q T ↔
        HasConfoundingArc (bridgeDAG hXY none) P Q T) := by
    intro P Q hPQ T hne_br
    constructor
    · intro harc
      rcases confoundingArc_exists_branch_peak (bridgeDAG hXY (some (i₀, j₀))) hPQ harc with
        ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
      -- Helper constructors for `H₀` confounding arcs
      have hmk1_0 : ∀ {lu : Fin (bridgeP n + bridgeQ n + 1)} {U V : Fin n},
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl U) →
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl V) →
          HasConfoundingArc (bridgeDAG hXY none) U V T := fun {lu} _ _ h1 h2 =>
        ⟨Sum.inr lu,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
      have hmk2_0 : ∀ {lu : Fin (bridgeP n + bridgeQ n + 1)} {U M V : Fin n},
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl U) →
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl M) →
          (bridgeDAG hXY none).edge (Sum.inl M) (Sum.inl V) →
          (Sum.inl M : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∉ obsSet (insert U (insert V T)) →
          HasConfoundingArc (bridgeDAG hXY none) U V T := fun {lu} _ _ _ h1 h2 h3 hMav =>
        ⟨Sum.inr lu,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) (.cons (Or.inl h3) .nil), Nat.succ_pos _, ⟨h2, h3, trivial⟩,
            inr_not_mem_obsSet, ⟨hMav, trivial⟩⟩⟩
      cases c with
      | inl cv =>
        -- Every observed vertex in `bridgeDAG` has out-degree ≤ 1, contradicting `hab₁`!
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        exfalso
        rcases hca with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
        · rcases hcb with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
          · exact hab₁ rfl
          · exact bridgeA_ne_X hXY i h.symm
          · exact bridgeB_ne_X hXY j h.symm
        · rcases hcb with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, h, _⟩
          · exact bridgeA_ne_X hXY i h
          · exact hab₁ rfl
          · exact bridgeA_ne_B hXY i j h
        · rcases hcb with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨_, _, rfl⟩
          · exact bridgeB_ne_X hXY j h
          · exact bridgeA_ne_B hXY i j h.symm
          · exact hab₁ rfl
      | inr lu =>
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        -- Helper: if `lu ≠ bridgeUbr n`, every edge in `some (i₀, j₀)` from `lu` or any `inl` IS
        -- ALREADY an edge of `none`!
        have hlift_not_ubr : lu ≠ bridgeUbr n → HasConfoundingArc (bridgeDAG hXY none) P Q T := by
          intro hlune
          have hca0 : (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl va) := by
            rcases hca with h1 | h2 | ⟨_, _, _, hlu, _⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact absurd hlu hlune
          have hcb0 : (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl vb) := by
            rcases hcb with h1 | h2 | ⟨_, _, _, hlu, _⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact absurd hlu hlune
          -- Observed-to-observed edges are identical in `none` and `some (i₀, j₀)`!
          have hobs_dp : ∀ {s t : Fin n},
              DirPathAvoid (bridgeDAG hXY (some (i₀,
                j₀))).edge (obsSet (insert P (insert Q T))) (Sum.inl s) (Sum.inl t) →
              DirPathAvoid (bridgeDAG hXY none).edge (obsSet (insert P (insert Q T))) (Sum.inl s)
                (Sum.inl t) := by
            intro s t ⟨w, hlw, hfw, hav, hiw⟩
            have hconv : ∀ {x y : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)}
                (w' : DAGWalk (bridgeDAG hXY (some (i₀, j₀))).edge x y),
                (∃ u : Fin n, x = Sum.inl u) → w'.AllFwd →
                ∃ w0 : DAGWalk (bridgeDAG hXY none).edge x y, w0.length = w'.length ∧ w0.AllFwd ∧
                  (DAGWalk.InternalSatisfies (fun z => z ∉ obsSet (insert P (insert Q T))) w' →
                    DAGWalk.InternalSatisfies (fun z => z ∉ obsSet (insert P (insert Q T))) w0) :=
                      by
              intro x y w'
              induction w' with
              | nil => intro _ _; exact ⟨.nil, rfl, trivial, fun _ => trivial⟩
              | @cons x₁ mid y₁ _ rest ih =>
                intro ⟨u, hx⟩ hfw'
                subst hx
                cases mid with
                | inr _ => exact False.elim hfw'.1
                | inl m₁ =>
                  have he0 : (bridgeDAG hXY none).edge (Sum.inl u) (Sum.inl m₁) := hfw'.1
                  rcases ih ⟨m₁, rfl⟩ hfw'.2 with ⟨w0, hlen0, hfwd0, hint0⟩
                  refine ⟨.cons (Or.inl he0) w0, by simp [DAGWalk.length, hlen0],
                    ⟨he0, hfwd0⟩, fun hi' => ?_⟩
                  cases rest with
                  | nil =>
                    cases w0 with
                    | nil => trivial
                    | cons _ _ => simp at hlen0
                  | cons _ _ =>
                    cases w0 with
                    | nil => simp at hlen0
                    | cons _ _ => exact ⟨hi'.1, hint0 hi'.2⟩
            rcases hconv w ⟨s, rfl⟩ hfw with ⟨w0, hlen0, hfwd0, hint0⟩
            exact ⟨w0, hlen0 ▸ hlw, hfwd0, hav, hint0 hiw⟩
          have ha0 :
            DirPathAvoid (bridgeDAG hXY none).edge (obsSet (insert P (insert Q T))) (Sum.inr lu)
            (Sum.inl P) := by
            rcases ha_path with heq | hdp
            · have h : va = P := Sum.inl.inj heq; subst va
              exact ⟨.cons (Or.inl hca0) .nil, Nat.succ_pos 0, ⟨hca0, trivial⟩, inr_not_mem_obsSet,
                trivial⟩
            · rcases hobs_dp hdp with ⟨w0, hlw0, hfw0, hav0, hiw0⟩
              refine ⟨.cons (Or.inl hca0) w0, Nat.succ_pos _, ⟨hca0, hfw0⟩, inr_not_mem_obsSet, ?_⟩
              cases w0 with
              | nil => exact absurd hlw0 (Nat.lt_irrefl 0)
              | cons _ _ => exact ⟨hav0, hiw0⟩
          have hb0 :
            DirPathAvoid (bridgeDAG hXY none).edge (obsSet (insert P (insert Q T))) (Sum.inr lu)
            (Sum.inl Q) := by
            rcases hb_path with heq | hdp
            · have h : vb = Q := Sum.inl.inj heq; subst vb
              exact ⟨.cons (Or.inl hcb0) .nil, Nat.succ_pos 0, ⟨hcb0, trivial⟩, inr_not_mem_obsSet,
                trivial⟩
            · rcases hobs_dp hdp with ⟨w0, hlw0, hfw0, hav0, hiw0⟩
              refine ⟨.cons (Or.inl hcb0) w0, Nat.succ_pos _, ⟨hcb0, hfw0⟩, inr_not_mem_obsSet, ?_⟩
              cases w0 with
              | nil => exact absurd hlw0 (Nat.lt_irrefl 0)
              | cons _ _ => exact ⟨hav0, hiw0⟩
          exact ⟨Sum.inr lu, ha0, hb0⟩
        by_cases hlub : lu = bridgeUbr n
        · -- Peak is `U_br`: check the 5 non-bridge pairs and witness each in `H₀`!
          subst lu
          have hva_br : va = bridgeA hXY i₀ ∨ va = bridgeB hXY j₀ := by
            rcases hca with ⟨i, heq, _⟩ | ⟨j, heq, _⟩ | ⟨i', j', hopt, _, h⟩
            · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUbr] at this; omega
            · have := congrArg Fin.val heq; simp [bridgeUY, bridgeUbr] at this; omega
            · injection hopt with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact h
          have hvb_br : vb = bridgeA hXY i₀ ∨ vb = bridgeB hXY j₀ := by
            rcases hcb with ⟨i, heq, _⟩ | ⟨j, heq, _⟩ | ⟨i', j', hopt, _, h⟩
            · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUbr] at this; omega
            · have := congrArg Fin.val heq; simp [bridgeUY, bridgeUbr] at this; omega
            · injection hopt with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact h
          -- Ordered helper: `A_{i₀} →* U` and `B_{j₀} →* V` (`U ≠ V`, `{U, V} ≠ {A_{i₀},
          -- B_{j₀}}`) implies arc in `H₀`!
          have h5cases : ∀ {U V : Fin n}, U ≠ V →
              ¬ ((U = bridgeA hXY i₀ ∧ V = bridgeB hXY j₀) ∨
                (U = bridgeB hXY j₀ ∧ V = bridgeA hXY i₀)) →
              (Sum.inl (bridgeA hXY i₀) = (Sum.inl U : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∨
                DirPathAvoid (bridgeDAG hXY (some (i₀, j₀))).edge (obsSet (insert U (insert V T)))
                  (Sum.inl (bridgeA hXY i₀)) (Sum.inl U)) →
              (Sum.inl (bridgeB hXY j₀) = (Sum.inl V : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∨
                DirPathAvoid (bridgeDAG hXY (some (i₀, j₀))).edge (obsSet (insert U (insert V T)))
                  (Sum.inl (bridgeB hXY j₀)) (Sum.inl V)) →
              HasConfoundingArc (bridgeDAG hXY none) U V T := by
            intro U V hUV hneUV hAU hBV
            rcases hAU with hUA | hAdp <;> rcases hBV with hVB | hBdp
            · exact absurd (Or.inl ⟨(Sum.inl.inj hUA).symm, (Sum.inl.inj hVB).symm⟩) hneUV
            · have hUeq : U = bridgeA hXY i₀ := (Sum.inl.inj hUA).symm
              subst U
              rcases hstep_B hBdp with ⟨hVX, _⟩ | ⟨hVY, _, hXav⟩
              · subst V
                -- `{A_{i₀}, X}`: already in `H₀` via `U^X_{i₀}`!
                exact hmk1_0 (lu :=
                  bridgeUX i₀) (Or.inl ⟨i₀, rfl, Or.inr rfl⟩) (Or.inl ⟨i₀, rfl, Or.inl rfl⟩)
              · subst V
                -- `{A_{i₀}, Y}` with `X ∉ Obs`: already in `H₀` via `U^X_{i₀} → X → Y`!
                exact hmk2_0 (lu := bridgeUX i₀) (M := X)
                  (Or.inl ⟨i₀, rfl, Or.inr rfl⟩) (Or.inl ⟨i₀, rfl, Or.inl rfl⟩) (Or.inl ⟨rfl,
                    rfl⟩) hXav
            · rcases hstep_A hAdp with ⟨hUY, _⟩
              have hVeq : V = bridgeB hXY j₀ := (Sum.inl.inj hVB).symm
              subst U; subst V
              -- `{Y, B_{j₀}}`: already in `H₀` via `U^Y_{j₀}`!
              exact hmk1_0 (lu :=
                bridgeUY j₀) (Or.inr (Or.inl ⟨j₀, rfl, Or.inl rfl⟩)) (Or.inr (Or.inl ⟨j₀, rfl,
                Or.inr rfl⟩))
            · rcases hstep_A hAdp with ⟨hUY, hAav⟩
              rcases hstep_B hBdp with ⟨hVX, _⟩ | ⟨hVY, _, _⟩
              · subst U; subst V
                -- `{Y, X}` with `A_{i₀} ∉ Obs`: already in `H₀` via `U^X_{i₀} → A_{i₀} → Y`!
                rw [hasConfoundingArc_symm]
                exact hmk2_0 (lu := bridgeUX i₀) (M := bridgeA hXY i₀)
                  (Or.inl ⟨i₀, rfl, Or.inl rfl⟩) (Or.inl ⟨i₀, rfl, Or.inr rfl⟩)
                  (Or.inr (Or.inl ⟨i₀, rfl, rfl⟩))
                  (by rwa [Finset.insert_comm X Y T])
              · exact absurd (hUY.trans hVY.symm) hUV
          rcases hva_br with hva | hva <;> rcases hvb_br with hvb | hvb
          · subst va; subst vb; exact absurd rfl hab₁
          · subst va; subst vb; exact h5cases hPQ hne_br ha_path hb_path
          · subst va; subst vb
            rw [Finset.insert_comm P Q T] at ha_path hb_path
            rw [hasConfoundingArc_symm]
            exact h5cases hPQ.symm
              (fun h =>
                hne_br (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)))
              hb_path ha_path
          · subst va; subst vb; exact absurd rfl hab₁
        · exact hlift_not_ubr hlub
    · exact hmono_arc
  -- Also characterize `A_{i₀} ↔ B_{j₀}` in `H₀` (FALSE) vs `H_e` (TRUE)!
  have hno_br_0 : ∀ T : Finset (Fin n),
    ¬ HasConfoundingArc (bridgeDAG hXY none) (bridgeA hXY i₀) (bridgeB hXY j₀) T := by
    intro T harc
    rcases confoundingArc_exists_branch_peak (bridgeDAG hXY none) (bridgeA_ne_B hXY i₀ j₀) harc with
      ⟨c, a₁, b₁, _, hca, hcb, hab₁, ha_path, hb_path⟩
    cases c with
    | inl cv =>
      cases a₁ with | inr _ => exact False.elim hca | inl va =>
      cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
      rcases hca with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · rcases hcb with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
        · exact hab₁ rfl
        · exact bridgeA_ne_X hXY i h.symm
        · exact bridgeB_ne_X hXY j h.symm
      · rcases hcb with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, h, _⟩
        · exact bridgeA_ne_X hXY i h
        · exact hab₁ rfl
        · exact bridgeA_ne_B hXY i j h
      · rcases hcb with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨_, _, rfl⟩
        · exact bridgeB_ne_X hXY j h
        · exact bridgeA_ne_B hXY i j h.symm
        · exact hab₁ rfl
    | inr lu =>
      cases a₁ with | inr _ => exact False.elim hca | inl va =>
      cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
      rcases hca with ⟨i, hlu, _⟩ | ⟨j, hlu, hva | hva⟩ | ⟨_, _, hnone, _⟩
      · -- `lu = U^X_i`: `vb ∈ {X, A_i}` can only reach `{X, A_i, Y}`, NEVER `B_{j₀}`!
        subst lu
        rcases hcb with ⟨i', heq, hvb | hvb⟩ | ⟨j', heq, _⟩ | ⟨_, _, hnone, _⟩
        · subst vb
          rcases hb_path with h | hdp
          · exact bridgeB_ne_X hXY j₀ (Sum.inl.inj h).symm
          · exact bridgeB_ne_Y hXY j₀ (hstep_X hdp).1
        · subst vb
          rcases hb_path with h | hdp
          · exact bridgeA_ne_B hXY i' j₀ (Sum.inl.inj h)
          · exact bridgeB_ne_Y hXY j₀ (hstep_A hdp).1
        · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUY] at this; omega
        · cases hnone
      · -- `lu = U^Y_j`, `va = Y`: reaches only `Y`, NEVER `A_{i₀}`!
        subst va
        rcases ha_path with h | hdp
        · exact bridgeA_ne_Y hXY i₀ (Sum.inl.inj h).symm
        · exact hstep_Y hdp
      · -- `lu = U^Y_j`, `va = B_j`: reaches only `{B_j, X, Y}`, NEVER `A_{i₀}`!
        subst va
        rcases ha_path with h | hdp
        · exact bridgeA_ne_B hXY i₀ j (Sum.inl.inj h).symm
        · rcases hstep_B hdp with ⟨h, _⟩ | ⟨h, _, _⟩
          · exact bridgeA_ne_X hXY i₀ h
          · exact bridgeA_ne_Y hXY i₀ h
      · cases hnone
  have hyes_br_e : ∀ T : Finset (Fin n),
      HasConfoundingArc (bridgeDAG hXY (some (i₀, j₀))) (bridgeA hXY i₀) (bridgeB hXY j₀) T := by
    intro T
    have h1 :
      (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr (bridgeUbr n)) (Sum.inl (bridgeA hXY i₀)) :=
      Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inl rfl⟩)
    have h2 :
      (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr (bridgeUbr n)) (Sum.inl (bridgeB hXY j₀)) :=
      Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inr rfl⟩)
    exact ⟨Sum.inr (bridgeUbr n),
      ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
      ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  constructor
  · intro hpair
    have hp := (bridgePair_eq_iff hXY q.pair i₀ j₀).mp hpair
    constructor
    · -- `L*(H₀, q) = {∅}`
      have hno0 : ∀ T, ¬ HasConfoundingArc (bridgeDAG hXY none) q.pair.fst q.pair.snd T := by
        intro T harc
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at harc; exact hno_br_0 T harc
        · rw [h1, h2, hasConfoundingArc_symm] at harc; exact hno_br_0 T harc
      ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
      have h0adm : IsAdmissibleBlocker (bridgeDAG hXY none) X Y q ∅ :=
        ⟨Finset.disjoint_empty_left _, hno0 _⟩
      constructor
      · rintro ⟨_, hmin⟩; by_contra hne
        exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0adm
      · rintro rfl; exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
    · -- `L*(H_e, q) = ∅`
      apply Finset.eq_empty_of_forall_notMem
      intro C hC
      apply ((mem_minPrimarySets _ X Y).mp hC).1.2
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hyes_br_e _
      · rw [h1, h2, hasConfoundingArc_symm]; exact hyes_br_e _
  · intro hne
    have hne_br : ¬ ((q.pair.fst = bridgeA hXY i₀ ∧ q.pair.snd = bridgeB hXY j₀) ∨
        (q.pair.fst = bridgeB hXY j₀ ∧ q.pair.snd = bridgeA hXY i₀)) :=
      fun h => hne ((bridgePair_eq_iff hXY q.pair i₀ j₀).mpr h)
    have hdesc_eq : descXY (bridgeDAG hXY (some (i₀, j₀))) X Y = descXY (bridgeDAG hXY none) X Y :=
      by
      ext v; simp [bridgeDAG_descXY]
    have hadm_iff : ∀ C, IsAdmissibleBlocker (bridgeDAG hXY (some (i₀, j₀))) X Y q C ↔
        IsAdmissibleBlocker (bridgeDAG hXY none) X Y q C := by
      intro C
      unfold IsAdmissibleBlocker
      rw [hdesc_eq, harc_eq_off (ne_of_lt q.pair.hlt) _ hne_br]
    ext C
    rw [mem_minPrimarySets, mem_minPrimarySets]
    simp_rw [hadm_iff]

end BipartiteStarBridge

/-- Bridge multiplicity `M(n) = max(1, ⌊(n-2)²/4⌋)` for Theorem B3. -/
def bridgeMult (n : ℕ) : ℕ := max 1 ((n - 2) ^ 2 / 4)

lemma bridgeMult_pos (n : ℕ) : 0 < bridgeMult n := by
  unfold bridgeMult; omega

/-- Theorem B3: Adaptive `Ω(n²)` Query-Complexity Lower Bound under Model (i) (both Interp. A and
B):
1. TV bound (all `0 ≤ ε < 1/2`, `0 ≤ η < 1/2`, including `ε = 0`):
   `M(n) * (1 - 2η) ≤ (1 - 2ε) * B`.
2. KL bound (all `0 < ε < 1/2`, `0 < η < 1/2`):
   `M(n) * dKL(η) ≤ dKL(ε) * B`. -/
theorem model1_lower_bound (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y)
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    ((bridgeMult n : ℝ) * (1 - 2 * η) ≤ (1 - 2 * ε) * (B : ℝ)) ∧
    (0 < ε → 0 < η → (bridgeMult n : ℝ) * dKL η ≤ dKL ε * (B : ℝ)) := by
  by_cases hn4 : 4 ≤ n
  · have hres := bridge_family_lower_bound mode
      (I := Fin (bridgeP n) × Fin (bridgeQ n))
      (bridgePair hXY) (bridgePair_inj hXY)
      (bridgeDAG hXY none) (bridgeDAG_no_Y_to_X hXY none)
      (fun e => bridgeDAG hXY (some e)) (fun e => bridgeDAG_no_Y_to_X hXY (some e))
      ⟨otherVerts X Y, bridgeBaseDAG_valid hXY⟩
      (fun e => bridgeDAG_not_adjustable hXY e.1 e.2)
      (fun e q hq => (bridgeDAG_zero_leakage hXY e.1 e.2 q).1 hq)
      (fun e q hq => (bridgeDAG_zero_leakage hXY e.1 e.2 q).2 hq)
      hε0 hε1 hη0 hη1 hach
    have hcard : Fintype.card (Fin (bridgeP n) × Fin (bridgeQ n)) = bridgeMult n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, bridgeP_mul_bridgeQ]
      unfold bridgeMult
      have hge1 : 1 ≤ (n - 2) ^ 2 / 4 := by
        have h2 : 2 ≤ n - 2 := by omega
        have hsq : 4 ≤ (n - 2) ^ 2 := by nlinarith
        omega
      omega
    rwa [hcard] at hres
  · have hres := bridge_family_lower_bound mode
      (I := Unit)
      (fun _ => pairXY hXY) (fun _ _ _ => rfl)
      (smallBaseDAG hXY) (smallBaseDAG_no_Y_to_X hXY)
      (fun _ => smallUnadjDAG hXY) (fun _ => smallUnadjDAG_no_Y_to_X hXY)
      ⟨∅, smallBaseDAG_valid_empty hXY⟩
      (fun _ => smallUnadjDAG_not_adjustable hXY)
      (fun _ q hq => ⟨smallBaseDAG_minPrimarySets hXY q, (smallUnadjDAG_minPrimarySets hXY q).1 hq⟩)
      (fun _ q hq =>
        by rw [(smallUnadjDAG_minPrimarySets hXY q).2 hq, smallBaseDAG_minPrimarySets hXY q])
      hε0 hε1 hη0 hη1 hach
    have hcard : Fintype.card Unit = bridgeMult n := by
      simp only [Fintype.card_unit, bridgeMult]
      have hsq : (n - 2) ^ 2 / 4 ≤ 1 := by
        have : n - 2 ≤ 1 := by omega
        have : (n - 2) ^ 2 ≤ 1 := by nlinarith
        omega
      omega
    rwa [hcard] at hres

end AdaptiveKLAndBridges

/-!
## Section 6: Formal Refutations of Verbatim Specification Ambiguities & Source-Paper Bugs (Props
E1–E4c)
-/

section FormalRefutations

lemma fin3_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  rcases v with ⟨_ | _ | _ | _, hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

lemma fin4_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  rcases v with ⟨_ | _ | _ | _ | _, hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-! ### Proposition E1: Literal Biconditional Trivialization at `n = 2` -/

/-- Prop E1: At `n = 2`, the 0-query constant protocol `π_∅ = halt (some ∅)` achieves probability
`1`
under the verbatim `LiteralCorrect` biconditional on EVERY causal DAG `G` (even without `Y ≁ X`, for
any noise kernel `N`), while failing intended `Correct` with probability `1` on `smallUnadjDAG`. -/
theorem literal_biconditional_trivialization_n2 (mode : OracleMode) {X Y : Fin 2} (hXY : X ≠ Y) :
    let π_empty : RandProtocol (Query 2) (Answer 2 mode) (Output 2) 0 :=
      RandProtocol.ofDet (.halt (some ∅)) trivial
    (∀ (m : ℕ) (G : CausalDAG 2 m) (N : NoiseKernel (Query 2) (Answer 2 mode)),
      evalRand π_empty N (LiteralCorrect G X Y) = 1) ∧
    (∀ (N : NoiseKernel (Query 2) (Answer 2 mode)),
      evalRand π_empty N (Correct (smallUnadjDAG hXY) X Y) = 0) := by
  intro π_empty
  constructor
  · intro m G N
    rw [show evalRand π_empty N (LiteralCorrect G X Y) =
      evalProb (.halt (some ∅)) N (LiteralCorrect G X Y) from
      evalRand_ofDet (B := 0) (.halt (some ∅)) trivial N (LiteralCorrect G X Y)]
    have hlit : LiteralCorrect G X Y (some ∅) := by
      unfold LiteralCorrect
      constructor
      · rintro ⟨S, hS, _⟩; exact ⟨S, hS⟩
      · rintro ⟨S, hS⟩
        have hS0 : S = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro v hv
          have hvXY : v = X ∨ v = Y := by omega
          rcases hvXY with rfl | rfl
          · exact hS.1 hv
          · exact hS.2.1 hv
        exact ⟨∅, hS0 ▸ hS, rfl⟩
    simp [evalProb, evalProbAt, hlit]
  · intro N
    rw [show evalRand π_empty N (Correct (smallUnadjDAG hXY) X Y) =
      evalProb (.halt (some ∅)) N (Correct (smallUnadjDAG hXY) X Y) from
      evalRand_ofDet (B := 0) (.halt (some ∅)) trivial N (Correct (smallUnadjDAG hXY) X Y)]
    have hnot : ¬ Correct (smallUnadjDAG hXY) X Y (some ∅) := by
      rintro (⟨hA, _⟩ | ⟨_, hnone⟩)
      · exact smallUnadjDAG_not_adjustable hXY hA
      · cases hnone
    simp [evalProb, evalProbAt, hnot]

/-! ### Proposition E2: Necessity of Causal-Direction Assumption (`n = 3`) -/

/-- Auxiliary definition `gFwd3`. -/
def gFwd3 : CausalDAG 3 0 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v => if v = 0 then 0 else if v = 2 then 1 else 2
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr i => exact Fin.elim0 i
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Auxiliary definition `gRev3`. -/
def gRev3 : CausalDAG 3 0 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v => if v = 1 then 0 else if v = 2 then 1 else 2
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr i => exact Fin.elim0 i
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma gFwd3_valid_iff (S : Finset (Fin 3)) :
    IsValidAdjSet gFwd3 0 1 S ↔ S = ∅ := by
  constructor
  · intro hS
    have h2cn : (Sum.inl 2 : Fin 3 ⊕ Fin 0) ∈ cn gFwd3 0 1 :=
      ⟨by decide, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
        Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)⟩
    have h2forb : (Sum.inl 2 : Fin 3 ⊕ Fin 0) ∈ forb gFwd3 0 1 :=
      ⟨Sum.inl 2, h2cn, Relation.ReflTransGen.refl⟩
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    rcases fin3_cases v with rfl | rfl | rfl
    · exact hS.1 hv
    · exact hS.2.1 hv
    · exact hS.2.2.1 2 hv h2forb
  · rintro rfl
    refine ⟨by simp, by simp, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
    intro w _ _
    cases w with
    | @cons _ mid _ h1 _ =>
      have h2cn : (Sum.inl 2 : Fin 3 ⊕ Fin 0) ∈ cn gFwd3 0 1 :=
        ⟨by decide, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
          Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)⟩
      cases mid with
      | inr i => exact Fin.elim0 i
      | inl mv =>
        rcases h1 with ⟨he, hnot⟩ | ⟨he, _⟩
        · rcases he with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hnot ⟨rfl, h2cn⟩
          · exact absurd h (by decide)
        · rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

lemma gRev3_valid_iff (S : Finset (Fin 3)) :
    IsValidAdjSet gRev3 0 1 S ↔ S = {2} := by
  have hcn_empty : ∀ x, x ∉ cn gRev3 0 1 := by
    rintro x ⟨_, h0x, hx1⟩
    have hle := reaches_topo_le gRev3.acyclic (h0x.trans hx1)
    simp [gRev3] at hle
  constructor
  · intro hS
    have h2in : (2 : Fin 3) ∈ S := by
      by_contra h2not
      have he1 : pbdRel gRev3 0 1 (Sum.inl 2) (Sum.inl 0) :=
        ⟨Or.inr ⟨rfl, rfl⟩, fun h => hcn_empty _ h.2⟩
      have he2 : pbdRel gRev3 0 1 (Sum.inl 1) (Sum.inl 2) :=
        ⟨Or.inl ⟨rfl, rfl⟩, fun h => hcn_empty _ h.2⟩
      let w : DAGWalk (pbdRel gRev3 0 1) (Sum.inl 0) (Sum.inl 1) :=
        .cons (Or.inr he1) (.cons (Or.inr he2) .nil)
      have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
      have hopen : IsAncOpen (pbdRel gRev3 0 1) (obsSet S) w := by
        dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
        have hnc : ¬ (pbdRel gRev3 0 1 (Sum.inl 0) (Sum.inl 2) ∧
            pbdRel gRev3 0 1 (Sum.inl 1) (Sum.inl 2)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) he1 hc.1
        rw [ite_eq_right hnc]; exact ⟨by simp [obsSet, h2not], trivial⟩
      exact hS.2.2.2 w hsimp hopen
    ext v
    rw [Finset.mem_singleton]
    constructor
    · intro hv
      rcases fin3_cases v with rfl | rfl | rfl
      · exact absurd hv hS.1
      · exact absurd hv hS.2.1
      · rfl
    · rintro rfl; exact h2in
  · rintro rfl
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro _ _ ⟨c, hc, _⟩; exact hcn_empty c hc
    · intro w hsimp hopen
      cases w with
      | @cons _ mid _ h1 rest =>
        cases mid with
        | inr i => exact Fin.elim0 i
        | inl mv =>
          have hmv2 : mv = 2 := by
            rcases h1 with ⟨he, _⟩ | ⟨he, _⟩
            · rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
            · rcases he with ⟨_, h⟩ | ⟨rfl, _⟩
              · exact absurd h (by decide)
              · rfl
          subst mv
          cases rest with
          | @cons _ nxt _ h2 rest2 =>
            cases nxt with
            | inr i => exact Fin.elim0 i
            | inl nv =>
              have hnv : nv = 0 ∨ nv = 1 := by
                rcases h2 with ⟨he, _⟩ | ⟨he, _⟩
                · rcases he with ⟨h, _⟩ | ⟨_, rfl⟩
                  · exact absurd h (by decide)
                  · exact Or.inl rfl
                · rcases he with ⟨rfl, _⟩ | ⟨_, h⟩
                  · exact Or.inr rfl
                  · exact absurd h (by decide)
              rcases hnv with rfl | rfl
              · simp only [DAGWalk.IsSimple, DAGWalk.support, List.nodup_cons, List.mem_cons,
                  not_or] at hsimp
                cases rest2 with
                | cons _ _ => exact hsimp.1.2 (by simp [DAGWalk.support])
              · dsimp [IsAncOpen, DAGWalk.IsOpenWith] at hopen
                have hnc : ¬ (pbdRel gRev3 0 1 (Sum.inl 0) (Sum.inl 2) ∧
                    pbdRel gRev3 0 1 (Sum.inl 1) (Sum.inl 2)) := by
                  rintro ⟨h02, _⟩
                  rcases h02.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
                rw [ite_eq_right hnc] at hopen
                exact hopen.1 (mem_obsSet.mpr (Finset.mem_singleton_self 2))

/-- Prop E2: Without `Y ≁ X`, even noiselessly (`ε = δ = 0`) at ANY budget `B`, `gFwd3 = (0 → 2 →
1)`
and `gRev3 = (1 → 2 → 0)` have identical primary-set oracles `{∅}` on every query, yet non-empty
disjoint adjustment-set families `{∅}` vs `{{2}}`, forcing `η ≥ 1/2` under both `Correct` and
`LiteralCorrect`. -/
theorem causal_direction_necessity_n3 (mode : OracleMode) (B : ℕ)
    (π : RandProtocol (Query 3) (Answer 3 mode) (Output 3) B) :
    (∀ q : Query 3, MinPrimarySets gFwd3 0 1 q = {∅} ∧ MinPrimarySets gRev3 0 1 q = {∅}) ∧
    (∃ (O : Query 3 → Answer 3 mode) (N₀ : NoiseKernel (Query 3) (Answer 3 mode)),
      IsValidOracle mode gFwd3 0 1 O ∧ IsValidOracle mode gRev3 0 1 O ∧
      ObeysModel1 O 0 N₀ ∧ ObeysModel2Det mode O 0 N₀ ∧
      min (evalRand π N₀ (Correct gFwd3 0 1)) (evalRand π N₀ (Correct gRev3 0 1)) ≤ 1 / 2 ∧
      min (evalRand π N₀ (LiteralCorrect gFwd3 0 1)) (evalRand π N₀ (LiteralCorrect gRev3 0 1)) ≤
        1 / 2) := by
  have hnoarc_fwd : ∀ {P Q : Fin 3}, P ≠ Q → ∀ T, ¬ HasConfoundingArc gFwd3 P Q T := by
    intro P Q hPQ T harc
    rcases confoundingArc_exists_branch_peak gFwd3 hPQ harc with ⟨c, a₁, b₁, _, hca, hcb, hab₁, _,
      _⟩
    cases c with | inr i => exact Fin.elim0 i | inl cv =>
    cases a₁ with | inr i => exact Fin.elim0 i | inl va =>
    cases b₁ with | inr i => exact Fin.elim0 i | inl vb =>
    rcases hca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcb with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact hab₁ rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hab₁ rfl
  have hnoarc_rev : ∀ {P Q : Fin 3}, P ≠ Q → ∀ T, ¬ HasConfoundingArc gRev3 P Q T := by
    intro P Q hPQ T harc
    rcases confoundingArc_exists_branch_peak gRev3 hPQ harc with ⟨c, a₁, b₁, _, hca, hcb, hab₁, _,
      _⟩
    cases c with | inr i => exact Fin.elim0 i | inl cv =>
    cases a₁ with | inr i => exact Fin.elim0 i | inl va =>
    cases b₁ with | inr i => exact Fin.elim0 i | inl vb =>
    rcases hca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcb with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact hab₁ rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hab₁ rfl
  have hmin : ∀ q : Query 3, MinPrimarySets gFwd3 0 1 q = {∅} ∧ MinPrimarySets gRev3 0 1 q = {∅} :=
    by
    intro q
    constructor
    · ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
      have h0 : IsAdmissibleBlocker gFwd3 0 1 q ∅ :=
        ⟨Finset.disjoint_empty_left _, hnoarc_fwd (ne_of_lt q.pair.hlt) _⟩
      constructor
      · rintro ⟨_, hmin⟩; by_contra hne
        exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0
      · rintro rfl; exact ⟨h0, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
    · ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
      have h0 : IsAdmissibleBlocker gRev3 0 1 q ∅ :=
        ⟨Finset.disjoint_empty_left _, hnoarc_rev (ne_of_lt q.pair.hlt) _⟩
      constructor
      · rintro ⟨_, hmin⟩; by_contra hne
        exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0
      · rintro rfl; exact ⟨h0, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
  refine ⟨hmin, ?_⟩
  let a_blk : Answer 3 mode := match mode with | .familySet => {∅} | .singleSet => some ∅
  let O : Query 3 → Answer 3 mode := fun _ => a_blk
  let N₀ : NoiseKernel (Query 3) (Answer 3 mode) := memNoise (fun _ => PMFFin.dirac a_blk)
  have hO_fwd : IsValidOracle mode gFwd3 0 1 O := by
    cases mode <;> intro q <;> dsimp [O, a_blk]
    · rw [(hmin q).1]; exact Finset.mem_singleton_self ∅
    · exact (hmin q).1.symm
  have hO_rev : IsValidOracle mode gRev3 0 1 O := by
    cases mode <;> intro q <;> dsimp [O, a_blk]
    · rw [(hmin q).2]; exact Finset.mem_singleton_self ∅
    · exact (hmin q).2.symm
  have hN1 : ObeysModel1 O 0 N₀ := by
    intro hist q; simp [N₀, memNoise, O, PMFFin.dirac]
  have hN2 : ObeysModel2Det mode O 0 N₀ :=
    (obeysModel2Det_iff_model1_zero_of_lt_one mode le_rfl zero_lt_one O N₀).mpr hN1
  have hdisj_lit : ∀ out : Output 3,
    ¬ (LiteralCorrect gFwd3 0 1 out ∧ LiteralCorrect gRev3 0 1 out) := by
    intro out ⟨h1, h2⟩
    rcases h1.mpr ⟨∅, (gFwd3_valid_iff ∅).mpr rfl⟩ with ⟨S₁, hV₁, hout₁⟩
    rcases h2.mpr ⟨{2}, (gRev3_valid_iff {2}).mpr rfl⟩ with ⟨S₂, hV₂, hout₂⟩
    rw [(gFwd3_valid_iff S₁).mp hV₁] at hout₁
    rw [(gRev3_valid_iff S₂).mp hV₂] at hout₂
    rw [hout₁] at hout₂
    have h02 : (∅ : Finset (Fin 3)) = {2} := Option.some.inj hout₂
    exact Finset.notMem_empty 2 (h02.symm ▸ Finset.mem_singleton_self 2)
  have hsum_lit : evalRand π N₀ (LiteralCorrect gFwd3 0 1) +
    evalRand π N₀ (LiteralCorrect gRev3 0 1) ≤ 1 := by
    have hle := disjoint_evalRand_sum_le_one (Finset.univ : Finset Bool)
      (fun b out => if b then LiteralCorrect gFwd3 0 1 out else LiteralCorrect gRev3 0 1 out)
      (fun b₁ _ b₂ _ hne out ⟨h1, h2⟩ => by
        cases b₁ <;> cases b₂
        · exact hne rfl
        · exact hdisj_lit out ⟨h2, h1⟩
        · exact hdisj_lit out ⟨h1, h2⟩
        · exact hne rfl) π N₀
    simp at hle
    linarith
  have hcor_le_lit : ∀ {m : ℕ} (G : CausalDAG 3 m),
      evalRand π N₀ (Correct G 0 1) ≤ evalRand π N₀ (LiteralCorrect G 0 1) := by
    intro m G
    apply evalRand_mono
    intro out hc
    rcases hc with ⟨hA, hS⟩ | ⟨hnA, _⟩
    · exact ⟨fun _ => hA, fun _ => hS⟩
    · exact ⟨fun ⟨S, hV, _⟩ => absurd ⟨S, hV⟩ hnA, fun hA => absurd hA hnA⟩
  refine ⟨O, N₀, hO_fwd, hO_rev, hN1, hN2, ?_, ?_⟩
  · have h1 := hcor_le_lit gFwd3
    have h2 := hcor_le_lit gRev3
    rw [min_le_iff]
    by_cases h : evalRand π N₀ (Correct gFwd3 0 1) ≤ 1 / 2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rw [min_le_iff]
    by_cases h : evalRand π N₀ (LiteralCorrect gFwd3 0 1) ≤ 1 / 2
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-! ### Proposition E3: Unbounded-`|V|` Noiseless Impossibility -/

lemma evalProbAt_memNoise_eq {Q Ans Out : Type*} [Fintype Ans]
    (K : Q → PMFFin Ans) (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, evalProbAt hist P (memNoise K) E = evalProb P (memNoise K) E := by
  induction P with
  | halt out => intro hist; rfl
  | ask q cont ih =>
    intro hist
    unfold evalProb evalProbAt
    apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [ih a ((q, a) :: hist), ih a [(q, a)]]

/-- Prop E3 (finite-`n` exponential bound): Even noiselessly (`ε = δ = 0`), on the Parallel M-Bias
family of size `2^⌊(n-2)/2⌋` (`n ≥ 4`), every budget-`B` protocol obeys `2^⌊(n-2)/2⌋ * (1 - η) ≤
2^B`. -/
theorem mbias_noiseless_budget_bound (mode : OracleMode) {n : ℕ} (_hn : 4 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {η : ℝ} {B : ℕ}
    (hach : AchievableModel1 mode n X Y 0 η B) :
    ((2 ^ ((n - 2) / 2) : ℕ) : ℝ) * (1 - η) ≤ ((2 ^ B : ℕ) : ℝ) := by
  rcases hach with ⟨π, hπ⟩
  set k := mbiasK n
  let O_of : (Fin k → Bool) → Query n → Answer n mode := fun b q =>
    match mode with
    | .familySet => MinPrimarySets (mbiasDAG hXY b) X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets (mbiasDAG hXY b) X Y q)
  have hO_valid : ∀ b, IsValidOracle mode (mbiasDAG hXY b) X Y (O_of b) := by
    intro b; cases mode <;> intro q
    · exact extractPrimary_valid .familySet (mbiasDAG hXY b) X Y (fun _ => rfl) q
    · rfl
  let N_of : (Fin k → Bool) → NoiseKernel (Query n) (Answer n mode) := fun b =>
    memNoise (fun q => PMFFin.dirac (O_of b q))
  have hN_obeys : ∀ b, ObeysModel1 (O_of b) 0 (N_of b) := fun b _ q => by
    simp [N_of, memNoise, PMFFin.dirac]
  have hdisj : ∀ b₁ b₂ : Fin k → Bool, b₁ ≠ b₂ →
      ∀ out, ¬ (Correct (mbiasDAG hXY b₁) X Y out ∧ Correct (mbiasDAG hXY b₂) X Y out) := by
    intro b₁ b₂ hne out ⟨h1, h2⟩
    rcases h1 with ⟨_, S₁, hV₁, hout₁⟩ | ⟨hnA, _⟩
    · rcases h2 with ⟨_, S₂, hV₂, hout₂⟩ | ⟨hnA, _⟩
      · rw [hout₁] at hout₂
        have hS : S₁ = S₂ := Option.some.inj hout₂; subst hS
        apply hne; funext i
        have hiff := (mbiasDAG_valid_recovers_bit hXY b₁ hV₁ i).2.symm.trans
          (mbiasDAG_valid_recovers_bit hXY b₂ hV₂ i).2
        cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
      · exact hnA ⟨mbiasTargetSet hXY b₂, mbiasDAG_target_valid hXY b₂⟩
    · exact hnA ⟨mbiasTargetSet hXY b₁, mbiasDAG_target_valid hXY b₁⟩
  -- Key deterministic counting induction: any tree using at most `d` queries wins on `≤ 2^d`
  -- bitstrings!
  have htree_bound : ∀ {d : ℕ} (T : DetProtocol (Query n) (Answer n mode) (Output n)),
      T.UsesAtMost d →
      ∑ b : Fin k → Bool, evalProb T (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤ ((2 ^ d : ℕ) : ℝ) :=
        by
    intro d T
    induction T generalizing d with
    | halt out =>
      intro _
      have hle1 : ∑ b : Fin k →
        Bool, evalProb (.halt out) (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤ 1 := by
        by_cases hex : ∃ b₀ : Fin k → Bool, Correct (mbiasDAG hXY b₀) X Y out
        · rcases hex with ⟨b₀, hb₀⟩
          rw [Finset.sum_eq_single b₀]
          · simp [evalProb, evalProbAt, hb₀]
          · intro b _ hne
            have hnb : ¬ Correct (mbiasDAG hXY b) X Y out := fun hb => hdisj b b₀ hne out ⟨hb, hb₀⟩
            simp [evalProb, evalProbAt, hnb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hex
          have h0 : ∑ b : Fin k →
            Bool, evalProb (.halt out) (N_of b) (Correct (mbiasDAG hXY b) X Y) = 0 :=
            Finset.sum_eq_zero (fun b _ => by simp [evalProb, evalProbAt, hex b])
          linarith
      have hpow : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
      linarith
    | ask q cont ih =>
      intro hT
      cases d with
      | zero => exact False.elim hT
      | succ d' =>
        -- `O_of b q` takes at most 2 values `v₀, v₁` across all `b`!
        rcases (mbiasDAG_oracle_le_two hXY q).2 with ⟨L₀, L₁, hL⟩
        have htwo : ∃ v₀ v₁ : Answer n mode, ∀ b, O_of b q = v₀ ∨ O_of b q = v₁ := by
          cases mode with
          | familySet => exact ⟨L₀, L₁, hL⟩
          | singleSet =>
            refine ⟨extractPrimary .familySet L₀, extractPrimary .familySet L₁, fun b => ?_⟩
            rcases hL b with h0 | h1
            · exact Or.inl (by dsimp [O_of]; rw [h0])
            · exact Or.inr (by dsimp [O_of]; rw [h1])
        rcases htwo with ⟨v₀, v₁, hv⟩
        have hstep_b : ∀ b : Fin k → Bool,
            evalProb (.ask q cont) (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤
            evalProb (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y) +
            evalProb (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
          intro b
          have heq : evalProb (.ask q cont) (N_of b) (Correct (mbiasDAG hXY b) X Y) =
              evalProb (cont (O_of b q)) (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
            conv_lhs => unfold evalProb evalProbAt
            rw [Finset.sum_eq_single (O_of b q)]
            · simp only [N_of, memNoise, PMFFin.dirac, ite_true, one_mul]
              exact evalProbAt_memNoise_eq (fun q => PMFFin.dirac (O_of b q))
                (cont (O_of b q)) (Correct (mbiasDAG hXY b) X Y) _
            · intro a _ hne; simp [N_of, memNoise, PMFFin.dirac, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [heq]
          rcases hv b with h0 | h1
          · rw [h0]; linarith [evalProb_nonneg (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y)]
          · rw [h1]; linarith [evalProb_nonneg (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y)]
        calc ∑ b : Fin k → Bool, evalProb (.ask q cont) (N_of b) (Correct (mbiasDAG hXY b) X Y)
            ≤ ∑ b : Fin k → Bool, (evalProb (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y) +
                evalProb (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y)) :=
              Finset.sum_le_sum (fun b _ => hstep_b b)
          _ = (∑ b, evalProb (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y)) +
              (∑ b, evalProb (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y)) :=
              Finset.sum_add_distrib
          _ ≤ ((2 ^ d' : ℕ) : ℝ) + ((2 ^ d' : ℕ) : ℝ) := add_le_add (ih v₀ (hT v₀)) (ih v₁ (hT v₁))
          _ = ((2 ^ (d' + 1) : ℕ) : ℝ) := by push_cast [pow_succ]; ring
  have hsum_rand : ∑ b : Fin k →
    Bool, evalRand π (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤ ((2 ^ B : ℕ) : ℝ) := by
    unfold evalRand
    rw [Finset.sum_comm]
    calc ∑ i : Fin π.numCoins, ∑ b : Fin k → Bool,
            π.weights.prob i * evalProb (π.tree i) (N_of b) (Correct (mbiasDAG hXY b) X Y)
        = ∑ i : Fin π.numCoins, π.weights.prob i *
            ∑ b : Fin k → Bool, evalProb (π.tree i) (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
          apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
      _ ≤ ∑ i : Fin π.numCoins, π.weights.prob i * ((2 ^ B : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (htree_bound (π.tree i) (π.hBudget i)) (π.weights.nonneg i))
      _ = ((2 ^ B : ℕ) : ℝ) := by rw [← Finset.sum_mul, π.weights.sum_eq_one, one_mul]
  have hwin_sum : ((2 ^ k : ℕ) : ℝ) * (1 - η) ≤
      ∑ b : Fin k → Bool, evalRand π (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
    have hcard : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      simp [Fintype.card_bool, Fintype.card_fin]
    calc ((2 ^ k : ℕ) : ℝ) * (1 - η)
        = ∑ _b : Fin k → Bool, (1 - η) := by simp [hcard]; ring
      _ ≤ ∑ b : Fin k → Bool, evalRand π (N_of b) (Correct (mbiasDAG hXY b) X Y) :=
          Finset.sum_le_sum (fun b _ => hπ (3 * k) (mbiasDAG hXY b) (mbiasDAG_no_Y_to_X hXY b)
            (O_of b) (hO_valid b) (N_of b) (hN_obeys b))
  exact le_trans hwin_sum hsum_rand

/-- Prop E3 (corollary): No fixed finite budget `B` can achieve any `η < 1` uniformly over all
observed graph sizes `n = |V|`, even noiselessly (`ε = δ = 0`). -/
theorem unbounded_V_noiseless_impossibility (mode : OracleMode) (B : ℕ) {η : ℝ} (hη : η < 1) :
    ∃ (n : ℕ) (_ : 4 ≤ n) (X Y : Fin n) (_ : X ≠ Y),
      ¬ AchievableModel1 mode n X Y 0 η B := by
  have h1η : 0 < 1 - η := by linarith
  rcases exists_nat_gt ((2 ^ B : ℕ) / (1 - η)) with ⟨m, hm⟩
  set k := max 1 m
  set n := 2 * k + 2
  have hn4 : 4 ≤ n := by omega
  let X : Fin n := ⟨0, by omega⟩
  let Y : Fin n := ⟨1, by omega⟩
  have hXY : X ≠ Y := by intro h; have := congrArg Fin.val h; simp [X, Y] at this
  refine ⟨n, hn4, X, Y, hXY, fun hach => ?_⟩
  have hbd := mbias_noiseless_budget_bound mode hn4 hXY hach
  have hk_eq : (n - 2) / 2 = k := by omega
  rw [hk_eq] at hbd
  have hmk : (m : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    have hnat : m < 2 ^ k := lt_of_le_of_lt (le_max_right 1 m) (Nat.lt_two_pow_self)
    exact_mod_cast hnat
  have hgt : ((2 ^ B : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) * (1 - η) := by
    have h1 : ((2 ^ B : ℕ) : ℝ) / (1 - η) < ((2 ^ k : ℕ) : ℝ) := lt_trans hm hmk
    exact (div_lt_iff₀ h1η).mp h1
  linarith

/-! ### Propositions E4a, E4b, E4c: Formal Refutations of Guo & Zhao (2026) Def. 7 & Eq. (5) -/

/-- Literal Guo & Zhao (2026) Def. 7 primary-set admissibility (forbids `de(A) ∪ de(B)` instead of
`de(X) ∪ de(Y)`). -/
def IsLiteralDef7Blocker {n m : ℕ} (G : CausalDAG n m) (q : Query n) (C : Finset (Fin n)) : Prop :=
  Disjoint C (insert q.pair.fst (insert q.pair.snd (q.cond ∪ descXY G q.pair.fst q.pair.snd))) ∧
  ¬ HasConfoundingArc G q.pair.fst q.pair.snd (q.cond ∪ C)

/-- `scout.py` buggy admissibility (forbids both `de(X, Y)` and `de(A, B)`). -/
def IsScoutBuggyBlocker {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n) (q : Query n) (C :
  Finset (Fin n)) : Prop :=
  Disjoint C
    (insert q.pair.fst
    (insert q.pair.snd (q.cond ∪ descXY G X Y ∪ descXY G q.pair.fst q.pair.snd))) ∧
  ¬ HasConfoundingArc G q.pair.fst q.pair.snd (q.cond ∪ C)


end FormalRefutations
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
