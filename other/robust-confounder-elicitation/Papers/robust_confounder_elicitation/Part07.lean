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

public import Papers.robust_confounder_elicitation.Part06

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 7)

Part 7 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section ImpossibilityFamilies
section ParallelMBias
variable {n : ℕ} (hn : 4 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)

/-- Lemma L4.2(3): For every query `q` on `mbiasDAG b`, `|L*(q)| ≤ 1` and `b ↦ L*(q)` depends
on at most ONE coordinate `b i`, taking at most 2 distinct values across all `2^k` bitstrings. -/
lemma mbiasDAG_oracle_le_two (q : Query n) :
    (∀ b : Fin (mbiasK n) → Bool, (MinPrimarySets (mbiasDAG hXY b) X Y q).card ≤ 1) ∧
    ∃ (L₀ L₁ : Finset (Finset (Fin n))),
      ∀ b : Fin (mbiasK n) → Bool,
        MinPrimarySets (mbiasDAG hXY b) X Y q = L₀ ∨
        MinPrimarySets (mbiasDAG hXY b) X Y q = L₁ := by
  -- Helper: characterize `HasConfoundingArc (mbiasDAG hXY b) P Q T` for ANY `P ≠ Q` and `T`!
  -- Notice every branching peak `c` belongs to gadget `i` (`uX i`, `uM1 i`, `uM2 i`, or `B_i`).
  -- Specifically, `HasConfoundingArc (mbiasDAG hXY b) P Q T` holds iff `∃ i, GadgetArc b i P Q T`
  -- where:
  --   - `{P, Q} = {X, Y}`: `∃ i, mbiasA i ∉ T` (independent of `b`!)
  --   - `{P, Q} = {X, A_i}`: `True` (via `uX i`, independent of `b`!)
  --   - `{P, Q} = {A_i, Y}`: `X ∉ T ∨ (b i = true ∧ mbiasB i ∉ T)` (depends ONLY on `b i`!)
  --   - `{P, Q} = {X, B_i}` or `{Y, B_i}`: `b i = false` (depends ONLY on `b i`!)
  --   - all other pairs: `False`!
  have harc_char : ∀ (b : Fin (mbiasK n) → Bool) {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      HasConfoundingArc (mbiasDAG hXY b) P Q T ↔
        (((P = X ∧ Q = Y) ∨ (P = Y ∧ Q = X)) ∧ ∃ i, mbiasA hXY i ∉ T) ∨
        (∃ i, (P = X ∧ Q = mbiasA hXY i) ∨ (P = mbiasA hXY i ∧ Q = X)) ∨
        (∃ i, ((P = mbiasA hXY i ∧ Q = Y) ∨ (P = Y ∧ Q = mbiasA hXY i)) ∧
          (X ∉ T ∨ (b i = true ∧ mbiasB hXY i ∉ T))) ∨
        (∃ i, b i = false ∧ ((P = X ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = X) ∨
          (P = Y ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = Y))) := by
    intro b P Q hPQ T
    -- Helper: what vertices can be reached by a non-empty forward path in `mbiasDAG b`?
    have hstep_X : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl X) (Sum.inl t) →
        t = Y ∧ Sum.inl X ∉ Obs := by
      intro t Obs ⟨w, hlw, hfw, hXav, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl m₁ =>
          have hmY : m₁ = Y := by
            rcases hfw.1 with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
            · rfl
            · exact absurd h.symm (mbiasA_ne_X hXY i)
            · exact absurd h.symm (mbiasB_ne_X hXY i)
          subst hmY
          cases rest with
          | nil => exact ⟨rfl, hXav⟩
          | @cons _ m₂ _ _ _ =>
            cases m₂ with
            | inr _ => exact False.elim hfw.2.1
            | inl _ =>
              rcases hfw.2.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
              · exact absurd h.symm hXY
              · exact absurd h.symm (mbiasA_ne_Y hXY i)
              · exact absurd h.symm (mbiasB_ne_Y hXY i)
    have hstep_Y : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        ¬ DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl Y) (Sum.inl t) := by
      intro t Obs ⟨w, hlw, hfw, _, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ _ =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl _ =>
          rcases hfw.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
          · exact hXY h.symm
          · exact mbiasA_ne_Y hXY i h.symm
          · exact mbiasB_ne_Y hXY i h.symm
    have hstep_A : ∀ {i : Fin (mbiasK n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl (mbiasA hXY i)) (Sum.inl t) →
        t = Y ∧ Sum.inl (mbiasA hXY i) ∉ Obs := by
      intro i t Obs ⟨w, hlw, hfw, hAav, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl m₁ =>
          have hmY : m₁ = Y := by
            rcases hfw.1 with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, _, h, _⟩
            · exact absurd h (mbiasA_ne_X hXY i)
            · rfl
            · exact absurd h (mbiasA_ne_B hXY i j)
          subst hmY
          cases rest with
          | nil => exact ⟨rfl, hAav⟩
          | @cons _ m₂ _ _ _ =>
            cases m₂ with
            | inr _ => exact False.elim hfw.2.1
            | inl _ =>
              rcases hfw.2.1 with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, _, h, _⟩
              · exact absurd h.symm hXY
              · exact absurd h.symm (mbiasA_ne_Y hXY j)
              · exact absurd h.symm (mbiasB_ne_Y hXY j)
    have hstep_B_false :
      ∀ {i : Fin (mbiasK n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        b i = false →
          ¬ DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl (mbiasB hXY i)) (Sum.inl t) := by
      intro i t Obs hbi ⟨w, hlw, hfw, _, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ _ =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl _ =>
          rcases hfw.1 with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, hbj, h, _⟩
          · exact mbiasB_ne_X hXY i h
          · exact mbiasA_ne_B hXY j i h.symm
          · rw [mbiasB_inj hXY h] at hbi; rw [hbi] at hbj; cases hbj
    constructor
    · intro harc
      rcases confoundingArc_exists_branch_peak (mbiasDAG hXY b) hPQ harc with
        ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
      cases c with
      | inl cv =>
        cases a₁ with
        | inr _ => exact False.elim hca
        | inl va =>
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            -- Only `cv = mbiasB hXY i` with `b i = true` can have two distinct children `mbiasA
            -- i` and `Y`!
            have hcvB : ∃ i, b i = true ∧ cv = mbiasB hXY i ∧
                ((va = mbiasA hXY i ∧ vb = Y) ∨ (va = Y ∧ vb = mbiasA hXY i)) := by
              rcases hca with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hbi, rfl, rfl | rfl⟩
              · rcases hcb with ⟨_, rfl⟩ | ⟨j, h, _⟩ | ⟨j, _, h, _⟩
                · exact absurd rfl hab₁
                · exact absurd h.symm (mbiasA_ne_X hXY j)
                · exact absurd h.symm (mbiasB_ne_X hXY j)
              · rcases hcb with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, _, h, _⟩
                · exact absurd h (mbiasA_ne_X hXY i)
                · exact absurd rfl hab₁
                · exact absurd h (mbiasA_ne_B hXY i j)
              · rcases hcb with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, _, h, rfl | rfl⟩
                · exact absurd h (mbiasB_ne_X hXY i)
                · exact absurd h (mbiasA_ne_B hXY j i).symm
                · rw [mbiasB_inj hXY h] at hab₁; exact absurd rfl hab₁
                · exact ⟨i, hbi, rfl, Or.inl ⟨rfl, rfl⟩⟩
              · rcases hcb with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, _, h, rfl | rfl⟩
                · exact absurd h (mbiasB_ne_X hXY i)
                · exact absurd h (mbiasA_ne_B hXY j i).symm
                · have hij := mbiasB_inj hXY h; subst hij; exact ⟨i, hbi, rfl, Or.inr ⟨rfl, rfl⟩⟩
                · exact absurd rfl hab₁
            rcases hcvB with ⟨i, hbi, hcv, ⟨hva, hvb⟩ | ⟨hva, hvb⟩⟩
            · subst cv; subst va; subst vb
              have hBiT : mbiasB hXY i ∉ T := fun h =>
                hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
              have hQY : Q = Y := by
                rcases hb_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              subst Q
              have hPA : P = mbiasA hXY i := by
                rcases ha_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd (hstep_A hdp).1 hPQ
              subst P
              exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨hbi, hBiT⟩⟩))
            · subst cv; subst va; subst vb
              have hBiT : mbiasB hXY i ∉ T := fun h =>
                hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
              have hPY : P = Y := by
                rcases ha_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              subst P
              have hQA : Q = mbiasA hXY i := by
                rcases hb_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd (hstep_A hdp).1 hPQ.symm
              subst Q
              exact Or.inr (Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨hbi, hBiT⟩⟩))
      | inr lu =>
        cases a₁ with
        | inr _ => exact False.elim hca
        | inl va =>
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            rcases hca with ⟨i, hlu, hva | hva⟩ | ⟨i, hbi, hlu, hva | hva⟩ | ⟨i, hbi, hlu,
              hva | hva⟩
            · -- `lu = uX i`, `va = X`, so `vb = A_i`!
              subst lu; subst va
              have hvb : vb = mbiasA hXY i := by
                rcases hcb with ⟨j, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, _⟩
                · subst vb; exact absurd rfl hab₁
                · have hij : i = j := Fin.ext (by simpa [mbiasUX] using congrArg Fin.val heq)
                  subst hij; exact h2
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
              subst vb
              rcases ha_path with hPX | hXdp <;> rcases hb_path with hQA | hAdp
              · exact Or.inr (Or.inl ⟨i, Or.inl ⟨(Sum.inl.inj hPX).symm, (Sum.inl.inj hQA).symm⟩⟩)
              · rcases hstep_A hAdp with ⟨hQY, hAav⟩
                have hPX' := (Sum.inl.inj hPX).symm; subst P; subst Q
                exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, i, fun h =>
                  hAav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))⟩
              · rcases hstep_X hXdp with ⟨hPY, hXav⟩
                have hQA' := (Sum.inl.inj hQA).symm; subst P; subst Q
                exact Or.inr (Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩,
                  Or.inl (fun h =>
                  hXav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))⟩))
              · exact absurd ((hstep_X hXdp).1.trans (hstep_A hAdp).1.symm) hPQ
            · -- `lu = uX i`, `va = A_i`, so `vb = X`!
              subst lu; subst va
              have hvb : vb = X := by
                rcases hcb with ⟨j, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, _⟩
                · exact h1
                · have hij : i = j := Fin.ext (by simpa [mbiasUX] using congrArg Fin.val heq)
                  subst hij; subst vb; exact absurd rfl hab₁
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
              subst vb
              rcases ha_path with hPA | hAdp <;> rcases hb_path with hQX | hXdp
              · exact Or.inr (Or.inl ⟨i, Or.inr ⟨(Sum.inl.inj hPA).symm, (Sum.inl.inj hQX).symm⟩⟩)
              · rcases hstep_X hXdp with ⟨hQY, hXav⟩
                have hPA' := (Sum.inl.inj hPA).symm; subst P; subst Q
                exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩,
                  Or.inl (fun h =>
                  hXav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))⟩))
              · rcases hstep_A hAdp with ⟨hPY, hAav⟩
                have hQX' := (Sum.inl.inj hQX).symm; subst P; subst Q
                exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, i, fun h =>
                  hAav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))⟩
              · exact absurd ((hstep_A hAdp).1.trans (hstep_X hXdp).1.symm) hPQ
            · -- `lu = uM1 i`, `b i = false`, `va = X`, `vb = B_i`!
              subst lu; subst va
              have hvb : vb = mbiasB hXY i := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · subst vb; exact absurd rfl hab₁
                · have hij : i = j := Fin.ext (by
                    have := congrArg Fin.val heq; simp [mbiasUM1] at this; omega)
                  subst hij; exact h2
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
              subst vb
              have hQB : Q = mbiasB hXY i := by
                rcases hb_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              subst Q
              rcases ha_path with hPX | hXdp
              · exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inl ⟨(Sum.inl.inj hPX).symm, rfl⟩⟩))
              · rcases hstep_X hXdp with ⟨hPY, _⟩; subst P
                exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
            · -- `lu = uM1 i`, `b i = false`, `va = B_i`, `vb = X`!
              subst lu; subst va
              have hvb : vb = X := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · exact h1
                · have hij : i = j := Fin.ext (by
                    have := congrArg Fin.val heq; simp [mbiasUM1] at this; omega)
                  subst hij; subst vb; exact absurd rfl hab₁
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
              subst vb
              have hPB : P = mbiasB hXY i := by
                rcases ha_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              subst P
              rcases hb_path with hQX | hXdp
              · exact Or.inr (Or.inr (Or.inr ⟨i, hbi,
                  Or.inr (Or.inl ⟨rfl, (Sum.inl.inj hQX).symm⟩)⟩))
              · rcases hstep_X hXdp with ⟨hQY, _⟩; subst Q
                exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
            · -- `lu = uM2 i`, `b i = false`, `va = Y`, `vb = B_i`!
              subst lu; subst va
              have hvb : vb = mbiasB hXY i := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
                · subst vb; exact absurd rfl hab₁
                · have hij : i = j := Fin.ext (by
                    have := congrArg Fin.val heq; simp [mbiasUM2] at this; omega)
                  subst hij; exact h2
              subst vb
              have hPY : P = Y := by
                rcases ha_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              have hQB : Q = mbiasB hXY i := by
                rcases hb_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inl ⟨hPY, hQB⟩))⟩))
            · -- `lu = uM2 i`, `b i = false`, `va = B_i`, `vb = Y`!
              subst lu; subst va
              have hvb : vb = Y := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
                · exact h1
                · have hij : i = j := Fin.ext (by
                    have := congrArg Fin.val heq; simp [mbiasUM2] at this; omega)
                  subst hij; subst vb; exact absurd rfl hab₁
              subst vb
              have hPB : P = mbiasB hXY i := by
                rcases ha_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              have hQY : Q = Y := by
                rcases hb_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inr ⟨hPB, hQY⟩))⟩))
    · -- `(⇐)`: construct explicit 1-step or 2-step confounding arcs!
      have hmk1 : ∀ {u : Fin (3 * mbiasK n)} {U V : Fin n},
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl U) →
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl V) →
          HasConfoundingArc (mbiasDAG hXY b) U V T := fun {u} _ _ h1 h2 =>
        ⟨Sum.inr u,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
      have hmk2 : ∀ {u : Fin (3 * mbiasK n)} {U M V : Fin n},
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl U) →
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl M) →
          (mbiasDAG hXY b).edge (Sum.inl M) (Sum.inl V) →
          (Sum.inl M : Fin n ⊕ Fin (3 * mbiasK n)) ∉ obsSet (insert U (insert V T)) →
          HasConfoundingArc (mbiasDAG hXY b) U V T := fun {u} _ _ _ h1 h2 h3 hMav =>
        ⟨Sum.inr u,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) (.cons (Or.inl h3) .nil), Nat.succ_pos _, ⟨h2, h3, trivial⟩,
            inr_not_mem_obsSet, ⟨hMav, trivial⟩⟩⟩
      have hmkObs1 : ∀ {C U V : Fin n},
          (mbiasDAG hXY b).edge (Sum.inl C) (Sum.inl U) →
          (mbiasDAG hXY b).edge (Sum.inl C) (Sum.inl V) →
          (Sum.inl C : Fin n ⊕ Fin (3 * mbiasK n)) ∉ obsSet (insert U (insert V T)) →
          HasConfoundingArc (mbiasDAG hXY b) U V T := fun {C} _ _ h1 h2 hCav =>
        ⟨Sum.inl C,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, hCav, trivial⟩,
          ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, hCav, trivial⟩⟩
      rintro (⟨⟨hP, hQ⟩ | ⟨hP, hQ⟩, i, hiT⟩ | ⟨i, ⟨hP, hQ⟩ | ⟨hP, hQ⟩⟩ |
          ⟨i, ⟨hP, hQ⟩ | ⟨hP, hQ⟩, hXT | ⟨hbi, hBiT⟩⟩ |
          ⟨i, hbi, ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩⟩)
      · subst P; subst Q
        exact hmk2 (u := mbiasUX i) (M := mbiasA hXY i)
          (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨i, rfl,
            Or.inr rfl⟩) (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
          (by simp [obsSet, mbiasA_ne_X hXY i, mbiasA_ne_Y hXY i, hiT])
      · subst P; subst Q; rw [hasConfoundingArc_symm]
        exact hmk2 (u := mbiasUX i) (M := mbiasA hXY i)
          (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨i, rfl,
            Or.inr rfl⟩) (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
          (by simp [obsSet, mbiasA_ne_X hXY i, mbiasA_ne_Y hXY i, hiT])
      · subst P; subst Q
        exact hmk1 (u := mbiasUX i) (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨i, rfl, Or.inr rfl⟩)
      · subst P; subst Q
        exact hmk1 (u := mbiasUX i) (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inl ⟨i, rfl, Or.inl rfl⟩)
      · subst P; subst Q
        exact hmk2 (u := mbiasUX i) (M := X)
          (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          (by simp [obsSet, (mbiasA_ne_X hXY i).symm, hXY, hXT])
      · subst P; subst Q
        exact hmkObs1 (C := mbiasB hXY i)
          (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inr rfl⟩))
          (by simp [obsSet, (mbiasA_ne_B hXY i i).symm, mbiasB_ne_Y hXY i, hBiT])
      · subst P; subst Q; rw [hasConfoundingArc_symm]
        exact hmk2 (u := mbiasUX i) (M := X)
          (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          (by simp [obsSet, (mbiasA_ne_X hXY i).symm, hXY, hXT])
      · subst P; subst Q; rw [hasConfoundingArc_symm]
        exact hmkObs1 (C := mbiasB hXY i)
          (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inr rfl⟩))
          (by simp [obsSet, (mbiasA_ne_B hXY i i).symm, mbiasB_ne_Y hXY i, hBiT])
      · subst P; subst Q
        exact hmk1 (u :=
          mbiasUM1 i) (Or.inr (Or.inl ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inl ⟨i, hbi, rfl,
          Or.inr rfl⟩))
      · subst P; subst Q
        exact hmk1 (u :=
          mbiasUM1 i) (Or.inr (Or.inl ⟨i, hbi, rfl, Or.inr rfl⟩)) (Or.inr (Or.inl ⟨i, hbi, rfl,
          Or.inl rfl⟩))
      · subst P; subst Q
        exact hmk1 (u :=
          mbiasUM2 i) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl,
          Or.inr rfl⟩))
      · subst P; subst Q
        exact hmk1 (u :=
          mbiasUM2 i) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inr rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl,
          Or.inl rfl⟩))
  -- Now read off `MinPrimarySets` directly from `harc_char`!
  -- Notice `descXY (mbiasDAG hXY b) X Y = {X, Y}` is independent of `b`!
  have hdesc_eq : ∀ b, descXY (mbiasDAG hXY b) X Y = {X, Y} := by
    intro b; ext v; simp [mbiasDAG_descXY]
  set P := q.pair.fst
  set Q := q.pair.snd
  have hPQ : P ≠ Q := ne_of_lt q.pair.hlt
  -- Helper: if `∀ b, L(b) = L(b_const)` when `b i` agrees, then `L` takes at most 2 values!
  -- Even cleaner: directly compute the exact `MinPrimarySets` in each case (always `∅` or
  -- `{S_uniq}`)!
  have hsingle_or_empty : ∀ (b : Fin (mbiasK n) → Bool) (R : Finset (Fin n)),
      (∀ C, IsAdmissibleBlocker (mbiasDAG hXY b) X Y q C ↔
        Disjoint C (insert P (insert Q (q.cond ∪ {X, Y}))) ∧ R ⊆ C) →
      (Disjoint R (insert P (insert Q (q.cond ∪ {X, Y}))) →
        MinPrimarySets (mbiasDAG hXY b) X Y q = {R}) := by
    intro b R hiff hRdisj
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    have hRadm : IsAdmissibleBlocker (mbiasDAG hXY b) X Y q R :=
      (hiff R).mpr ⟨hRdisj, Finset.Subset.refl R⟩
    constructor
    · rintro ⟨hC, hmin⟩
      have hRC := ((hiff C).mp hC).2
      by_contra hne
      exact hmin R (Finset.ssubset_iff_subset_ne.mpr ⟨hRC, Ne.symm hne⟩) hRadm
    · rintro rfl
      refine ⟨hRadm, fun C' hss hC' => hss.2 ((hiff C').mp hC').2⟩
  -- Split on the pair `(P, Q)`!
  by_cases hXY_pair : (P = X ∧ Q = Y) ∨ (P = Y ∧ Q = X)
  · set allA : Finset (Fin n) := (Finset.univ.image (mbiasA hXY)) \ q.cond
    have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = {allA} := by
      intro b
      apply hsingle_or_empty b allA
      · intro C
        unfold IsAdmissibleBlocker
        rw [hdesc_eq b, harc_char b hPQ]
        constructor
        · rintro ⟨hdisj, hno⟩
          refine ⟨hdisj, fun v hv => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_image] at hv
          rcases hv.1 with ⟨i, _, rfl⟩
          by_contra hvC
          exact hno (Or.inl ⟨hXY_pair, i, by simp [hv.2, hvC]⟩)
        · rintro ⟨hdisj, hsub⟩
          refine ⟨hdisj, ?_⟩
          rintro (⟨_, i, hi⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ | ⟨i, _, h4⟩)
          · by_cases hT : mbiasA hXY i ∈ q.cond
            · exact hi (Finset.mem_union_left _ hT)
            · exact hi
                (Finset.mem_union_right _
                (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hT⟩)))
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_Y hXY i (h2.symm.trans hQ)
            · exact hXY (h1.symm.trans hP)
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasA_ne_Y hXY i (h1.symm.trans hP)
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasA_ne_Y hXY i (h1.symm.trans hP)
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_Y hXY i (h2.symm.trans hQ)
            · exact mbiasA_ne_X hXY i (h2.symm.trans hQ)
          · rcases h4 with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;>
            rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasB_ne_Y hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasB_ne_Y hXY i (h1.symm.trans hP)
            · exact mbiasB_ne_Y hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasB_ne_Y hXY i (h1.symm.trans hP)
      · rw [Finset.disjoint_left]
        intro v hv hbad
        rw [Finset.mem_sdiff, Finset.mem_image] at hv
        rcases hv.1 with ⟨i, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hbad
        rcases hbad with h1 | h2 | hT | hX | hY
        · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
          · exact mbiasA_ne_X hXY i (h1.trans hP)
          · exact mbiasA_ne_Y hXY i (h1.trans hP)
        · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
          · exact mbiasA_ne_Y hXY i (h2.trans hQ)
          · exact mbiasA_ne_X hXY i (h2.trans hQ)
        · exact hv.2 hT
        · exact mbiasA_ne_X hXY i hX
        · exact mbiasA_ne_Y hXY i hY
    exact ⟨fun b => by rw [hL_eq b, Finset.card_singleton], {allA}, {allA}, fun b =>
      Or.inl (hL_eq b)⟩
  · by_cases hXA : ∃ i, (P = X ∧ Q = mbiasA hXY i) ∨ (P = mbiasA hXY i ∧ Q = X)
    · have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = ∅ := by
        intro b
        apply Finset.eq_empty_of_forall_notMem
        intro C hC
        apply ((mem_minPrimarySets _ X Y).mp hC).1.2
        rw [harc_char b hPQ]
        exact Or.inr (Or.inl hXA)
      exact ⟨fun b => by rw [hL_eq b, Finset.card_empty]; omega, ∅, ∅, fun b => Or.inl (hL_eq b)⟩
    · by_cases hAY : ∃ i, (P = mbiasA hXY i ∧ Q = Y) ∨ (P = Y ∧ Q = mbiasA hXY i)
      · rcases hAY with ⟨i, hAYi⟩
        -- Depends ONLY on `b i`!
        by_cases hXT : X ∈ q.cond
        -- `X ∈ T`, so `uX i` is blocked; if `b i = false` or `B_i ∈ T` → `{∅}`; if `b i = true`
        -- and `B_i ∉ T` → `{{B_i}}`
        · have hL_false : ∀ b : Fin (mbiasK n) → Bool, (b i = false ∨ mbiasB hXY i ∈ q.cond) →
              MinPrimarySets (mbiasDAG hXY b) X Y q = {∅} := by
            intro b hcase
            apply hsingle_or_empty b ∅ _ (Finset.disjoint_empty_left _)
            intro C
            unfold IsAdmissibleBlocker
            rw [hdesc_eq b, harc_char b hPQ]
            constructor
            · intro ⟨hdisj, _⟩; exact ⟨hdisj, Finset.empty_subset _⟩
            · intro ⟨hdisj, _⟩
              refine ⟨hdisj, ?_⟩
              rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, hjAY, hXnot | ⟨hbj, hBjnot⟩⟩ | ⟨j, _, h4⟩)
              · exact hXY_pair h1
              · exact hXA ⟨j, h2⟩
              · exact hXnot (Finset.mem_union_left _ hXT)
              · have hij : j = i := by
                  rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;> rcases hjAY with ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩
                  · exact mbiasA_inj hXY (hP'.symm.trans hP)
                  · exact absurd (hP'.symm.trans hP) (mbiasA_ne_Y hXY i).symm
                  · exact absurd (hQ'.symm.trans hQ) (mbiasA_ne_Y hXY i).symm
                  · exact mbiasA_inj hXY (hQ'.symm.trans hQ)
                subst hij
                rcases hcase with hbf | hBT
                · rw [hbf] at hbj; cases hbj
                · exact hBjnot (Finset.mem_union_left _ hBT)
              · rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
                rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact mbiasA_ne_X hXY i (hP.symm.trans h1)
                · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                · exact mbiasA_ne_Y hXY i (hP.symm.trans h1)
                · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                · exact hXY (h1.symm.trans hP)
                · exact mbiasA_ne_X hXY i (hQ.symm.trans h2)
                · exact mbiasA_ne_B hXY i j (hQ.symm.trans h2)
                · exact mbiasB_ne_Y hXY j (h1.symm.trans hP)
          have hL_true : ∀ b : Fin (mbiasK n) → Bool, b i = true → mbiasB hXY i ∉ q.cond →
              MinPrimarySets (mbiasDAG hXY b) X Y q = {{mbiasB hXY i}} := by
            intro b hbt hBnT
            apply hsingle_or_empty b {mbiasB hXY i}
            · intro C
              unfold IsAdmissibleBlocker
              rw [hdesc_eq b, harc_char b hPQ]
              constructor
              · rintro ⟨hdisj, hno⟩
                refine ⟨hdisj, Finset.singleton_subset_iff.mpr ?_⟩
                by_contra hBnC
                exact hno (Or.inr (Or.inr (Or.inl ⟨i, hAYi, Or.inr ⟨hbt, by simp [hBnT, hBnC]⟩⟩)))
              · rintro ⟨hdisj, hsub⟩
                refine ⟨hdisj, ?_⟩
                rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, hjAY, hXnot | ⟨hbj, hBjnot⟩⟩ | ⟨j, _, h4⟩)
                · exact hXY_pair h1
                · exact hXA ⟨j, h2⟩
                · exact hXnot (Finset.mem_union_left _ hXT)
                · have hij : j = i := by
                    rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;> rcases hjAY with ⟨hP', hQ'⟩ | ⟨hP',
                      hQ'⟩
                    · exact mbiasA_inj hXY (hP'.symm.trans hP)
                    · exact absurd (hP'.symm.trans hP) (mbiasA_ne_Y hXY i).symm
                    · exact absurd (hQ'.symm.trans hQ) (mbiasA_ne_Y hXY i).symm
                    · exact mbiasA_inj hXY (hQ'.symm.trans hQ)
                  subst hij
                  exact hBjnot (Finset.mem_union_right _ (Finset.singleton_subset_iff.mp hsub))
                · rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
                  rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact mbiasA_ne_X hXY i (hP.symm.trans h1)
                  · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                  · exact mbiasA_ne_Y hXY i (hP.symm.trans h1)
                  · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                  · exact hXY (h1.symm.trans hP)
                  · exact mbiasA_ne_X hXY i (hQ.symm.trans h2)
                  · exact mbiasA_ne_B hXY i j (hQ.symm.trans h2)
                  · exact mbiasB_ne_Y hXY j (h1.symm.trans hP)
            · rw [Finset.disjoint_singleton_left]
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
              rintro (h1 | h2 | hT | hX | hY)
              · rcases hAYi with ⟨hP, _⟩ | ⟨hP, _⟩
                · exact mbiasA_ne_B hXY i i (h1.trans hP).symm
                · exact mbiasB_ne_Y hXY i (h1.trans hP)
              · rcases hAYi with ⟨_, hQ⟩ | ⟨_, hQ⟩
                · exact mbiasB_ne_Y hXY i (h2.trans hQ)
                · exact mbiasA_ne_B hXY i i (h2.trans hQ).symm
              · exact hBnT hT
              · exact mbiasB_ne_X hXY i hX
              · exact mbiasB_ne_Y hXY i hY
          refine ⟨fun b => ?_, {∅}, {{mbiasB hXY i}}, fun b => ?_⟩
          · by_cases h : b i = false ∨ mbiasB hXY i ∈ q.cond
            · rw [hL_false b h, Finset.card_singleton]
            · push Not at h
              rw [hL_true b (Bool.eq_true_of_not_eq_false h.1) h.2, Finset.card_singleton]
          · by_cases h : b i = false ∨ mbiasB hXY i ∈ q.cond
            · exact Or.inl (hL_false b h)
            · push Not at h
              exact Or.inr (hL_true b (Bool.eq_true_of_not_eq_false h.1) h.2)
        · -- `X ∉ q.cond`: unblockable for every `b` since `X ∈ descXY`!
          have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = ∅ := by
            intro b
            apply Finset.eq_empty_of_forall_notMem
            intro C hC
            have hblock := ((mem_minPrimarySets _ X Y).mp hC).1
            have hXnC : X ∉ C := fun h => Finset.disjoint_left.mp hblock.1 h
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (by rw [hdesc_eq b]; simp))))
            apply hblock.2
            rw [harc_char b hPQ]
            exact Or.inr (Or.inr (Or.inl ⟨i, hAYi, Or.inl (by simp [hXT, hXnC])⟩))
          exact ⟨fun b => by rw [hL_eq b, Finset.card_empty]; omega, ∅, ∅, fun b =>
            Or.inl (hL_eq b)⟩
      · by_cases hBpair : ∃ i, (P = X ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = X) ∨
            (P = Y ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = Y)
        · rcases hBpair with ⟨i, hBi_pair⟩
          have hL_false : ∀ b : Fin (mbiasK n) → Bool, b i = false →
              MinPrimarySets (mbiasDAG hXY b) X Y q = ∅ := by
            intro b hbf
            apply Finset.eq_empty_of_forall_notMem
            intro C hC
            apply ((mem_minPrimarySets _ X Y).mp hC).1.2
            rw [harc_char b hPQ]
            exact Or.inr (Or.inr (Or.inr ⟨i, hbf, hBi_pair⟩))
          have hL_true : ∀ b : Fin (mbiasK n) → Bool, b i = true →
              MinPrimarySets (mbiasDAG hXY b) X Y q = {∅} := by
            intro b hbt
            apply hsingle_or_empty b ∅ _ (Finset.disjoint_empty_left _)
            intro C
            unfold IsAdmissibleBlocker
            rw [hdesc_eq b, harc_char b hPQ]
            constructor
            · intro ⟨hdisj, _⟩; exact ⟨hdisj, Finset.empty_subset _⟩
            · intro ⟨hdisj, _⟩
              refine ⟨hdisj, ?_⟩
              rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, h3, _⟩ | ⟨j, hbj, h4⟩)
              · exact hXY_pair h1
              · exact hXA ⟨j, h2⟩
              · exact hAY ⟨j, h3⟩
              · have hij : j = i := by
                  rcases hBi_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
                  rcases h4 with ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ <;>
                  first
                  | exact mbiasB_inj hXY (hQ'.symm.trans hQ)
                  | exact mbiasB_inj hXY (hP'.symm.trans hP)
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_X hXY j)
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_X hXY i).symm
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_Y hXY j)
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_Y hXY i).symm
                subst hij; rw [hbt] at hbj; cases hbj
          refine ⟨fun b => ?_, ∅, {∅}, fun b => ?_⟩
          · cases hb : b i
            · rw [hL_false b hb, Finset.card_empty]; omega
            · rw [hL_true b hb, Finset.card_singleton]
          · cases hb : b i
            · exact Or.inl (hL_false b hb)
            · exact Or.inr (hL_true b hb)
        · -- All other pairs: NO confounding arc for any `b` → `{∅}`!
          have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = {∅} := by
            intro b
            apply hsingle_or_empty b ∅ _ (Finset.disjoint_empty_left _)
            intro C
            unfold IsAdmissibleBlocker
            rw [hdesc_eq b, harc_char b hPQ]
            constructor
            · intro ⟨hdisj, _⟩; exact ⟨hdisj, Finset.empty_subset _⟩
            · intro ⟨hdisj, _⟩
              refine ⟨hdisj, ?_⟩
              rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, h3, _⟩ | ⟨j, _, h4⟩)
              · exact hXY_pair h1
              · exact hXA ⟨j, h2⟩
              · exact hAY ⟨j, h3⟩
              · exact hBpair ⟨j, h4⟩
          exact ⟨fun b => by rw [hL_eq b, Finset.card_singleton], {∅}, {∅}, fun b =>
            Or.inl (hL_eq b)⟩

end ParallelMBias

/-- Theorem B1(2): Stronger Model (i) impossibility for `ε ≥ 1/2` and `n ≥ 4`:
`η ≥ 1 - 2^(-⌊(n-2)/2⌋)` (for both oracle modes). -/
theorem model1_eps_ge_half_impossibility_ge4 (mode : OracleMode) {n : ℕ} (_hn : 4 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {ε η : ℝ} (hε : 1 / 2 ≤ ε) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    1 - ((2 ^ ((n - 2) / 2) : ℕ) : ℝ)⁻¹ ≤ η := by
  rcases hach with ⟨π, hπ⟩
  set k := mbiasK n
  -- For each `b : Fin k → Bool`, canonical valid oracle `O_b` (unique since `|L*| ≤ 1`!)
  let O_of : (Fin k → Bool) → Query n → Answer n mode := fun b q =>
    match mode with
    | .familySet => MinPrimarySets (mbiasDAG hXY b) X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets (mbiasDAG hXY b) X Y q)
  have hO_valid : ∀ b, IsValidOracle mode (mbiasDAG hXY b) X Y (O_of b) := by
    intro b
    cases mode with
    | familySet => intro q; rfl
    | singleSet =>
      intro q
      exact extractPrimary_valid .familySet (mbiasDAG hXY b) X Y (fun _ => rfl) q
  -- For each query `q`, `O_of b q` takes at most 2 values `v₀ q, v₁ q` across all `b`!
  have htwo : ∀ q : Query n, ∃ v₀ v₁ : Answer n mode, ∀ b, O_of b q = v₀ ∨ O_of b q = v₁ := by
    intro q
    rcases (mbiasDAG_oracle_le_two hXY q).2 with ⟨L₀, L₁, hL⟩
    cases mode with
    | familySet => exact ⟨L₀, L₁, hL⟩
    | singleSet =>
      refine ⟨extractPrimary .familySet L₀, extractPrimary .familySet L₁, fun b => ?_⟩
      rcases hL b with h0 | h1
      · exact Or.inl (by dsimp [O_of]; rw [h0])
      · exact Or.inr (by dsimp [O_of]; rw [h1])
  -- Define single shared memoryless channel `K_unif` putting `1/2` on `v₀` and `1/2` on `v₁` (if
  -- distinct)
  let K_unif : Query n → PMFFin (Answer n mode) := fun q =>
    let v₀ := (htwo q).choose
    let v₁ := (htwo q).choose_spec.choose
    if hne : v₀ ≠ v₁ then
      PMFFin.twoPoint v₀ v₁ hne (1 / 2) (by norm_num) (by norm_num)
    else PMFFin.dirac v₀
  let N_unif := memNoise K_unif
  have hN_obeys : ∀ b, ObeysModel1 (O_of b) ε N_unif := by
    intro b hist q
    dsimp [N_unif, memNoise, K_unif]
    set v₀ := (htwo q).choose
    set v₁ := (htwo q).choose_spec.choose
    have hmem : O_of b q = v₀ ∨ O_of b q = v₁ := (htwo q).choose_spec.choose_spec b
    by_cases hne : v₀ ≠ v₁
    · rw [dite_eq_left hne]
      rcases hmem with h0 | h1
      · rw [h0]; simp only [PMFFin.twoPoint, v₀, ite_true]; linarith
      · rw [h1]; simp only [PMFFin.twoPoint, v₀, v₁, ite_eq_right hne.symm, ite_true]; linarith
    · rw [dite_eq_right hne]
      have heq : O_of b q = v₀ := hmem.elim id (fun h => h.trans (not_ne_iff.mp hne).symm)
      rw [heq]; simp only [PMFFin.dirac, v₀, ite_true, sub_self]; linarith
  -- Pairwise-disjoint winning events over `Finset.univ : Finset (Fin k → Bool)`
  have hdisj : ∀ b₁ ∈ (Finset.univ : Finset (Fin k → Bool)),
      ∀ b₂ ∈ (Finset.univ : Finset (Fin k → Bool)), b₁ ≠ b₂ →
      ∀ out, ¬ (Correct (mbiasDAG hXY b₁) X Y out ∧ Correct (mbiasDAG hXY b₂) X Y out) := by
    intro b₁ _ b₂ _ hne out ⟨h1, h2⟩
    rcases h1 with ⟨_, S₁, hV₁, hout₁⟩ | ⟨hnA, _⟩
    · rcases h2 with ⟨_, S₂, hV₂, hout₂⟩ | ⟨hnA, _⟩
      · rw [hout₁] at hout₂
        have hS : S₁ = S₂ := Option.some.inj hout₂
        subst hS
        apply hne
        funext i
        have hi₁ := (mbiasDAG_valid_recovers_bit hXY b₁ hV₁ i).2
        have hi₂ := (mbiasDAG_valid_recovers_bit hXY b₂ hV₂ i).2
        have hiff : b₁ i = true ↔ b₂ i = true := hi₁.symm.trans hi₂
        cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
      · exact hnA ⟨mbiasTargetSet hXY b₂, mbiasDAG_target_valid hXY b₂⟩
    · exact hnA ⟨mbiasTargetSet hXY b₁, mbiasDAG_target_valid hXY b₁⟩
  have hwin : ∀ b ∈ (Finset.univ : Finset (Fin k → Bool)),
      1 - η ≤ evalRand π N_unif (Correct (mbiasDAG hXY b) X Y) :=
    fun b _ =>
      hπ (3 * k) (mbiasDAG hXY b) (mbiasDAG_no_Y_to_X hXY b) (O_of b) (hO_valid b) N_unif
      (hN_obeys b)
  have hlb := pigeonhole_lower_bound Finset.univ Finset.univ_nonempty
    (fun b => Correct (mbiasDAG hXY b) X Y) hdisj π N_unif hwin
  have hcard : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rwa [hcard] at hlb

/-- Theorem B1(1): Model (i) impossibility for `ε ≥ 1/2` and ALL `n ≥ 2`: `η ≥ 1/2`. -/
theorem model1_eps_ge_half_impossibility (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {ε η : ℝ} (hε : 1 / 2 ≤ ε) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    1 / 2 ≤ η := by
  rcases hach with ⟨π, hπ⟩
  -- Works uniformly for ALL `n ≥ 2` using the 2-graph pair `G₀ := chainDAG ∅` (`A = {∅}`) vs `G₁
  -- := unadjChainDAG` (`A = ∅`)!
  let G₀ := chainDAG X Y hXY ∅ (Finset.empty_subset _)
  let G₁ := unadjChainDAG X Y hXY
  let O₀ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₀ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₀ X Y q)
  let O₁ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₁ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₁ X Y q)
  have hO₀ : IsValidOracle mode G₀ X Y O₀ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₀ X Y (fun _ => rfl) q
    · rfl
  have hO₁ : IsValidOracle mode G₁ X Y O₁ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₁ X Y (fun _ => rfl) q
    · rfl
  let K_mid : Query n → PMFFin (Answer n mode) := fun q =>
    if hne : O₀ q ≠ O₁ q then
      PMFFin.twoPoint (O₀ q) (O₁ q) hne (1 / 2) (by norm_num) (by norm_num)
    else PMFFin.dirac (O₀ q)
  let N_mid := memNoise K_mid
  have hN₀ : ObeysModel1 O₀ ε N_mid := by
    intro hist q; dsimp [N_mid, memNoise, K_mid]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dite_eq_left hne]; simp only [PMFFin.twoPoint, ite_true]; linarith
    · rw [dite_eq_right hne]; simp only [PMFFin.dirac, ite_true, sub_self]; linarith
  have hN₁ : ObeysModel1 O₁ ε N_mid := by
    intro hist q; dsimp [N_mid, memNoise, K_mid]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dite_eq_left hne]; simp only [PMFFin.twoPoint, ite_eq_right hne.symm, ite_true]; linarith
    · rw [dite_eq_right hne, ← not_ne_iff.mp hne]; simp only [PMFFin.dirac, ite_true, sub_self];
        linarith
  have hw0 := hπ 0 G₀ (chainDAG_no_Y_to_X X Y hXY ∅ _) O₀ hO₀ N_mid hN₀
  have hw1 := hπ 1 G₁ (unadjChainDAG_no_Y_to_X X Y hXY) O₁ hO₁ N_mid hN₁
  have hdisj : ∀ b₁ ∈ (Finset.univ : Finset Bool), ∀ b₂ ∈ (Finset.univ : Finset Bool),
      b₁ ≠ b₂ → ∀ out, ¬ ((if b₁ then Correct G₀ X Y out else Correct G₁ X Y out) ∧
        (if b₂ then Correct G₀ X Y out else Correct G₁ X Y out)) := by
    intro b₁ _ b₂ _ hne out ⟨h1, h2⟩
    have hcontra : Correct G₀ X Y out → Correct G₁ X Y out → False := by
      intro hc0 hc1
      rcases hc0 with ⟨_, S, _, hout⟩ | ⟨hnA, _⟩
      · rcases hc1 with ⟨hA1, _⟩ | ⟨_, hnone⟩
        · exact unadjChainDAG_not_adjustable X Y hXY hA1
        · rw [hout] at hnone; cases hnone
      · exact hnA ⟨∅, (chainDAG_valid_iff X Y ∅).mpr rfl⟩
    cases b₁ <;> cases b₂
    · exact hne rfl
    · exact hcontra h2 h1
    · exact hcontra h1 h2
    · exact hne rfl
  have hlb := pigeonhole_lower_bound (Finset.univ : Finset Bool) Finset.univ_nonempty
    (fun b out => if b then Correct G₀ X Y out else Correct G₁ X Y out) hdisj π N_mid
    (fun b _ => by cases b with | false => exact hw1 | true => exact hw0)
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat] at hlb
  linarith

end ImpossibilityFamilies

/-!
## Section 5: Elementary Adaptive KL/TV Tree Bounds, Bipartite-Star Bridges & Ω(n²) Lower Bound
-/

section AdaptiveKLAndBridges

/-- Binary KL divergence `kl0(p, q) = p * ln(p / q) + (1 - p) * ln((1 - p) / (1 - q))`
(using exact `rlog`, where `rlog 0 = 0`). -/
noncomputable def kl0 (p q : ℝ) : ℝ :=
  p * rlog (p / q) + (1 - p) * rlog ((1 - p) / (1 - q))

/-- Symmetric binary KL divergence `dKL(ε) = (1 - 2ε) * ln((1 - ε) / ε)`. -/
noncomputable def dKL (ε : ℝ) : ℝ :=
  (1 - 2 * ε) * rlog ((1 - ε) / ε)

lemma kl0_symm_eq_dKL {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    kl0 (1 - ε) ε = dKL ε := by
  unfold kl0 dKL
  have h1ε : 0 < 1 - ε := by linarith
  have hsub : 1 - (1 - ε) = ε := by ring
  rw [hsub]
  have hinv : ε / (1 - ε) = ((1 - ε) / ε)⁻¹ := by field_simp
  rw [hinv, rlog_inv (div_pos h1ε hε0)]
  ring

lemma dKL_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : 0 < dKL ε := by
  unfold dKL
  have h1 : 0 < 1 - 2 * ε := by linarith
  have hgt : 1 < (1 - ε) / ε := by
    rw [one_lt_div hε0]; linarith
  exact mul_pos h1 (rlog_pos hgt)

/-- Total variation distance on finite PMFs. -/
noncomputable def tv {Ans : Type*} [Fintype Ans] (p q : PMFFin Ans) : ℝ :=
  (1 / 2) * ∑ a : Ans, |p.prob a - q.prob a|

open Classical in
/-- Expected number of hits of query predicate `S_hit` by a deterministic tree under memoryless
`K`. -/
noncomputable def expHits {Q Ans Out : Type*} [Fintype Ans]
    (S_hit : Q → Prop) (K : Q → PMFFin Ans) : DetProtocol Q Ans Out → ℝ
  | .halt _ => 0
  | .ask q cont =>
      (if S_hit q then (1 : ℝ) else 0) +
      ∑ a : Ans, (K q).prob a * expHits S_hit K (cont a)

/-- Expected number of hits of query predicate `S_hit` by a randomized protocol under memoryless
`K`. -/
noncomputable def expHitsRand {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (S_hit : Q → Prop) (K : Q → PMFFin Ans) (π : RandProtocol Q Ans Out B) : ℝ :=
  ∑ i : Fin π.numCoins, π.weights.prob i * expHits S_hit K (π.tree i)

/-! ### Lemma L5.1: Finite Log-Sum Inequality & Zero-Calculus Bregman Monotonicity -/

lemma log_sum_ineq {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (hsupp : ∀ x, 0 < u x → 0 < v x) :
    (∑ x, u x) * rlog ((∑ x, u x) / (∑ x, v x)) ≤ ∑ x, u x * rlog (u x / v x) := by
  set U := ∑ x, u x
  set V := ∑ x, v x
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun x _ => hu x)
  rcases eq_or_lt_of_le hU0 with hUeq | hUpos
  · have hU_zero : U = 0 := hUeq.symm
    have hall0 : ∀ x, u x = 0 := by
      intro x
      have hle : u x ≤ U := Finset.single_le_sum (fun y _ => hu y) (Finset.mem_univ x)
      linarith [hu x]
    rw [hU_zero, zero_mul]
    have hsum0 : ∑ x, u x * rlog (u x / v x) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hall0 x, zero_mul])
    linarith
  · -- Since `U > 0`, some `u x₀ > 0`, hence `v x₀ > 0`, so `V > 0`.
    have hex : ∃ x₀, 0 < u x₀ := by
      by_contra h
      push Not at h
      have h0 : U = 0 := Finset.sum_eq_zero (fun x _ => le_antisymm (h x) (hu x))
      linarith
    rcases hex with ⟨x₀, hx₀⟩
    have hVpos : 0 < V := lt_of_lt_of_le (hsupp x₀ hx₀)
      (Finset.single_le_sum (fun y _ => hv y) (Finset.mem_univ x₀))
    have hterm : ∀ x : ι,
        u x * rlog (U / V) - u x * rlog (u x / v x) ≤ (U / V) * v x - u x := by
      intro x
      rcases eq_or_lt_of_le (hu x) with hux0 | huxpos
      · rw [← hux0, zero_mul, zero_mul, sub_self, sub_zero]
        exact mul_nonneg (div_nonneg (le_of_lt hUpos) (le_of_lt hVpos)) (hv x)
      · have hvxpos : 0 < v x := hsupp x huxpos
        have htpos : 0 < (U * v x) / (V * u x) :=
          div_pos (mul_pos hUpos hvxpos) (mul_pos hVpos huxpos)
        have hlog_eq : rlog (U / V) - rlog (u x / v x) = rlog ((U * v x) / (V * u x)) := by
          rw [rlog_div hUpos hVpos, rlog_div huxpos hvxpos,
              rlog_div (mul_pos hUpos hvxpos) (mul_pos hVpos huxpos),
              rlog_mul hUpos hvxpos, rlog_mul hVpos huxpos]
          ring
        have hstep : rlog ((U * v x) / (V * u x)) ≤ (U * v x) / (V * u x) - 1 :=
          rlog_le_sub_one htpos
        have hmul := mul_le_mul_of_nonneg_left (hlog_eq ▸ hstep) (le_of_lt huxpos)
        have hlhs : u x * (rlog (U / V) - rlog (u x / v x)) =
          u x * rlog (U / V) - u x * rlog (u x / v x) := by ring
        have hrhs : u x * ((U * v x) / (V * u x) - 1) = (U / V) * v x - u x := by
          have hune : u x ≠ 0 := ne_of_gt huxpos
          have hVne : V ≠ 0 := ne_of_gt hVpos
          field_simp
        linarith
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hUV : (U / V) * V = U := div_mul_cancel₀ U (ne_of_gt hVpos)
    linarith

lemma kl0_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ kl0 p q := by
  let u : Bool → ℝ := fun b => if b then p else 1 - p
  let v : Bool → ℝ := fun b => if b then q else 1 - q
  have h := log_sum_ineq u v
    (fun b => by cases b <;> dsimp [u] <;> linarith)
    (fun b => by cases b <;> dsimp [v] <;> linarith)
    (fun b _ => by cases b <;> dsimp [v] <;> linarith)
  have hU : ∑ b : Bool, u b = 1 := by simp [u]
  have hV : ∑ b : Bool, v b = 1 := by simp [v]
  have hrhs : ∑ b : Bool, u b * rlog (u b / v b) = kl0 p q := by
    simp [u, v, kl0]
  rw [hU, hV, div_one, rlog_one, mul_zero, hrhs] at h
  exact h

/-- Zero-calculus Bregman monotonicity of `kl0`: for `0 < q ≤ η < 1/2` and `1 - η ≤ p < 1`,
`dKL η ≤ kl0 p q`. -/
lemma kl0_mono_bregman {p q η : ℝ} (hq0 : 0 < q) (hqη : q ≤ η) (hη : η < 1 / 2)
    (hpη : 1 - η ≤ p) (hp1 : p < 1) :
    dKL η ≤ kl0 p q := by
  set p₀ := 1 - η
  set q₀ := η
  have hη0 : 0 < η := lt_of_lt_of_le hq0 hqη
  have hη1 : η < 1 := by linarith
  have hp₀0 : 0 < p₀ := by linarith
  have hp₀1 : p₀ < 1 := by linarith
  have hq₀0 : 0 < q₀ := hη0
  have hq₀1 : q₀ < 1 := hη1
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h1p₀ : 0 < 1 - p₀ := by linarith
  have h1q₀ : 0 < 1 - q₀ := by linarith
  -- Step 1: `kl0 p₀ q ≤ kl0 p q` via exact Bregman 3-point identity
  have hstep1 : kl0 p₀ q ≤ kl0 p q := by
    have hid : kl0 p q - kl0 p₀ q =
        kl0 p p₀ + (p - p₀) * rlog ((p₀ * (1 - q)) / (q * (1 - p₀))) := by
      unfold kl0
      rw [rlog_div hp0 hq0, rlog_div h1p h1q, rlog_div hp₀0 hq0, rlog_div h1p₀ h1q,
          rlog_div hp0 hp₀0, rlog_div h1p h1p₀,
          rlog_div (mul_pos hp₀0 h1q) (mul_pos hq0 h1p₀),
          rlog_mul hp₀0 h1q, rlog_mul hq0 h1p₀]
      ring
    have hkl_nn : 0 ≤ kl0 p p₀ := kl0_nonneg hp0 hp1 hp₀0 hp₀1
    have hrat_gt : 1 < (p₀ * (1 - q)) / (q * (1 - p₀)) := by
      rw [one_lt_div (mul_pos hq0 h1p₀)]
      nlinarith
    have hlog_pos : 0 < rlog ((p₀ * (1 - q)) / (q * (1 - p₀))) := rlog_pos hrat_gt
    have hprod_nn : 0 ≤ (p - p₀) * rlog ((p₀ * (1 - q)) / (q * (1 - p₀))) :=
      mul_nonneg (by linarith) (le_of_lt hlog_pos)
    linarith
  -- Step 2: `kl0 p₀ q₀ ≤ kl0 p₀ q` via `rlog (1/t) ≥ 1 - t`
  have hstep2 : kl0 p₀ q₀ ≤ kl0 p₀ q := by
    have hid : kl0 p₀ q - kl0 p₀ q₀ =
        p₀ * rlog (q₀ / q) + (1 - p₀) * rlog ((1 - q₀) / (1 - q)) := by
      unfold kl0
      rw [rlog_div hp₀0 hq0, rlog_div h1p₀ h1q, rlog_div hp₀0 hq₀0, rlog_div h1p₀ h1q₀,
          rlog_div hq₀0 hq0, rlog_div h1q₀ h1q]
      ring
    have h1 : 1 - q / q₀ ≤ rlog (q₀ / q) := by
      have hinv : q₀ / q = (q / q₀)⁻¹ := by field_simp
      rw [hinv, rlog_inv (div_pos hq0 hq₀0)]
      linarith [rlog_le_sub_one (div_pos hq0 hq₀0)]
    have h2 : 1 - (1 - q) / (1 - q₀) ≤ rlog ((1 - q₀) / (1 - q)) := by
      have hinv : (1 - q₀) / (1 - q) = ((1 - q) / (1 - q₀))⁻¹ := by field_simp
      rw [hinv, rlog_inv (div_pos h1q h1q₀)]
      linarith [rlog_le_sub_one (div_pos h1q h1q₀)]
    have hcomb : p₀ * (1 - q / q₀) + (1 - p₀) * (1 - (1 - q) / (1 - q₀)) =
        (q₀ - q) * (p₀ - q₀) / (q₀ * (1 - q₀)) := by
      have hq₀ne : q₀ ≠ 0 := ne_of_gt hq₀0
      have h1q₀ne : 1 - q₀ ≠ 0 := ne_of_gt h1q₀
      field_simp; ring
    have hcomb_nn : 0 ≤ (q₀ - q) * (p₀ - q₀) / (q₀ * (1 - q₀)) :=
      div_nonneg (mul_nonneg (by linarith) (by
        linarith)) (mul_nonneg (le_of_lt hq₀0) (le_of_lt h1q₀))
    have hmul1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp₀0)
    have hmul2 := mul_le_mul_of_nonneg_left h2 (le_of_lt h1p₀)
    linarith
  rw [← kl0_symm_eq_dKL hη0 hη1]
  exact le_trans hstep2 hstep1

/-! ### Lemma L5.2: Same-Support Invariance & Adaptive KL Tree Bound -/

lemma same_support_evalProbAt {Q Ans Out : Type*} [Fintype Ans]
    (K₀ K₁ : Q → PMFFin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, 0 < evalProbAt hist P (memNoise K₀) E ↔ 0 < evalProbAt hist P (memNoise K₁) E := by
  induction P with
  | halt out =>
    intro hist; simp [evalProbAt]
  | ask q cont ih =>
    intro hist
    unfold evalProbAt memNoise
    have hpos_iff : ∀ (K : Q → PMFFin Ans) (f : Ans → ℝ),
        (∀ a, 0 ≤ f a) →
        (0 < ∑ a : Ans, (K q).prob a * f a ↔ ∃ a : Ans, 0 < (K q).prob a ∧ 0 < f a) := by
      intro K f hf
      constructor
      · intro hsum
        by_contra hno
        push Not at hno
        have hzero : ∑ a : Ans, (K q).prob a * f a = 0 := by
          apply Finset.sum_eq_zero; intro a _
          rcases eq_or_lt_of_le ((K q).nonneg a) with hKa | hKa
          · rw [← hKa, zero_mul]
          · rw [le_antisymm (hno a hKa) (hf a), mul_zero]
        linarith
      · rintro ⟨a, hKa, hfa⟩
        exact lt_of_lt_of_le (mul_pos hKa hfa)
          (Finset.single_le_sum (fun x _ => mul_nonneg ((K q).nonneg x) (hf x)) (Finset.mem_univ a))
    rw [hpos_iff K₀ _ (fun a => evalProbAt_nonneg _ _ _ _),
        hpos_iff K₁ _ (fun a => evalProbAt_nonneg _ _ _ _)]
    constructor
    · rintro ⟨a, h1, h2⟩; exact ⟨a, (hsym q a).mp h1, (ih a _).mp h2⟩
    · rintro ⟨a, h1, h2⟩; exact ⟨a, (hsym q a).mpr h1, (ih a _).mpr h2⟩

lemma same_support_evalRand {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (K₀ K₁ : Q → PMFFin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (π : RandProtocol Q Ans Out B) (E : Out → Prop) :
    0 < evalRand π (memNoise K₀) E ↔ 0 < evalRand π (memNoise K₁) E := by
  unfold evalRand evalProb
  have hpos_iff : ∀ (K : Q → PMFFin Ans),
      (0 < ∑ i : Fin π.numCoins, π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K) E ↔
        ∃ i : Fin π.numCoins, 0 < π.weights.prob i ∧
          0 < evalProbAt [] (π.tree i) (memNoise K) E) := by
    intro K
    constructor
    · intro hsum
      by_contra hno
      push Not at hno
      have hzero : ∑ i : Fin π.numCoins,
        π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K) E = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rcases eq_or_lt_of_le (π.weights.nonneg i) with hwi | hwi
        · rw [← hwi, zero_mul]
        · rw [le_antisymm (hno i hwi) (evalProbAt_nonneg _ _ _ _), mul_zero]
      linarith
    · rintro ⟨i, hwi, hfi⟩
      exact lt_of_lt_of_le (mul_pos hwi hfi)
        (Finset.single_le_sum (fun j _ =>
          mul_nonneg (π.weights.nonneg j) (evalProbAt_nonneg _ _ _ _)) (Finset.mem_univ i))
  rw [hpos_iff K₀, hpos_iff K₁]
  constructor
  · rintro ⟨i, hw, hp⟩; exact ⟨i, hw, (same_support_evalProbAt K₀ K₁ hsym (π.tree i) E []).mp hp⟩
  · rintro ⟨i, hw, hp⟩; exact ⟨i, hw, (same_support_evalProbAt K₀ K₁ hsym (π.tree i) E []).mpr hp⟩


end AdaptiveKLAndBridges
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
