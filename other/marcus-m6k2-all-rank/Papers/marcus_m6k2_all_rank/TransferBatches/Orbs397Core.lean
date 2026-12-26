module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at
Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T
Certificates",
Hexagon 2612.01617v1 (2026), https://hexagonmath.org/2612.01617v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c
-/

public import Papers.marcus_m6k2_all_rank.TransferCorePart2


/-!
# Orbs397Core
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
  Shared binary tree container and pure-kernel checker for all `397` pure `S_6`-orbit
  representatives.
-/


namespace Marcus62

/-- Six `Fin 21` row indices representing a `(6, 2)`-routing matrix. -/
abbrev Row6 := Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21

/-- Convert a `Row6` record into its corresponding `M6` routing matrix. -/
@[inline] def Row6.toM6 (t : Row6) : M6 :=
  M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

/-- Boolean predicate checking whether a `Row6` routing matrix is unsplit. -/
@[inline] def Row6.isUnsplitBool (t : Row6) : Bool :=
  decide (t.1.val < 6) && decide (t.2.1.val < 6) && decide (t.2.2.1.val < 6) &&
  decide (t.2.2.2.1.val < 6) && decide (t.2.2.2.2.1.val < 6) && decide (t.2.2.2.2.2.val < 6)

lemma Row6_isUnsplitBool_eq (t : Row6) :
    (if t.isUnsplitBool then (0 : ℤ) else 1) = splitInd t.toM6.get := by
  have hmat : t.toM6.get = matOfRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
    ext i j; exact M6_ofRows6_get _ _ _ _ _ _ i j
  rw [hmat]
  have hiff : isUnsplit (matOfRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) ↔
      t.isUnsplitBool = true := by
    unfold isUnsplit Row6.isUnsplitBool
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
        Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [matOfRows6, Fin.val_zero, Fin.val_succ, row21_has_two_iff,
      Bool.and_eq_true, decide_eq_true_eq]
    tauto
  unfold splitInd
  by_cases hu : isUnsplit (matOfRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
  · simp [hu, hiff.mp hu]
  · have hf : t.isUnsplitBool = false := by
      cases hb : t.isUnsplitBool
      · rfl
      · exact (hu (hiff.mpr hb)).elim
    simp [hu, hf]

/-- Pure-kernel check of the exact 41-subset identity on a single `Row6` routing matrix. -/
def checkOrbRep (t : Row6) : Bool :=
  let exp : ℤ := if t.isUnsplitBool then 0 else 72000000
  decide (avg41Fast t.toM6 = exp)

theorem checkOrbRep_sound {t : Row6} (h : checkOrbRep t = true) :
    avg41 t.toM6.get = 72000000 * splitInd t.toM6.get := by
  unfold checkOrbRep at h
  have hEq := of_decide_eq_true h
  rw [← avg41Fast_eq_avg41, hEq, ← Row6_isUnsplitBool_eq]
  cases t.isUnsplitBool <;> simp

/-- Balanced BST mapping `oid : ℕ` (`0..396`) to its pure `S_6`-orbit representative `Row6`. -/
inductive OrbTree where
  | leaf : OrbTree
  | node : ℕ → Row6 → OrbTree → OrbTree → OrbTree

/-- Auxiliary def `OrbTree`. -/
def OrbTree.lookup (oid : ℕ) : OrbTree → Option Row6
  | .leaf => none
  | .node k v l r =>
      if oid < k then l.lookup oid
      else if k < oid then r.lookup oid
      else some v

/-- Auxiliary def `OrbTree`. -/
def OrbTree.allOk : OrbTree → Bool
  | .leaf => true
  | .node _ v l r => checkOrbRep v && l.allOk && r.allOk

/-- Auxiliary def `OrbTree`. -/
def OrbTree.size : OrbTree → ℕ
  | .leaf => 0
  | .node _ _ l r => 1 + l.size + r.size

theorem OrbTree.lookup_sound {T : OrbTree} (hT : T.allOk = true)
    {oid : ℕ} {t : Row6} (hl : T.lookup oid = some t) :
    avg41 t.toM6.get = 72000000 * splitInd t.toM6.get := by
  induction T with
  | leaf => simp [OrbTree.lookup] at hl
  | node k v l r ihl ihr =>
    simp only [OrbTree.allOk, Bool.and_eq_true] at hT
    unfold OrbTree.lookup at hl
    split_ifs at hl with h1 h2
    · exact ihl hT.1.2 hl
    · exact ihr hT.2 hl
    · cases hl; exact checkOrbRep_sound hT.1.1

end Marcus62

end

end Papers.marcus_m6k2_all_rank
