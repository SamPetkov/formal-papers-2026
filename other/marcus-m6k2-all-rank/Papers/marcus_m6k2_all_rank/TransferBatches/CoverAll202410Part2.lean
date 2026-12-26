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

public import Papers.marcus_m6k2_all_rank.TransferBatches.CoverAll202410Part1

/-!
# Exhaustive 202,410-Matrix Witness Verification (Part 2)
-/

namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
  Complete Pure-Kernel Universal Coverage of ALL `202,410` Routing Matrices in `M_6`.
  Reduces any `M : Matrix (Fin 6) (Fin 6) ℕ` with `IsRouting6 M` via `vscore`-maximality
  and 2-level `(row 0, col 0, row 1, col 1)` canonicalization (`75` subcases, `1,815` matrices)
  to an exact `S_6`-conjugate inside `pureOrbs397Tree`, proving unconditionally:
    - `avg41_eq_72M_splitInd : ∀ M, IsRouting6 M → avg41 M = 72000000 * splitInd M`
    - `avgS6_eq_864M_splitInd : ∀ M, IsRouting6 M → avgS6 M = 864000000 * splitInd M`
-/


open scoped BigOperators Matrix
open Equiv Finset Matrix

namespace Marcus62


/-! ## Section 2: Packed `S_6` Witness Verification Across All `75` Subcases (`1,815` Matrices) -/

/-- Pack six row indices into a single natural-number key. -/
@[inline] def packRows6 (r0 r1 r2 r3 r4 r5 : Fin 21) : ℕ :=
  r0.val + 21 * (r1.val + 21 * (r2.val + 21 * (r3.val + 21 * (r4.val + 21 * r5.val))))

/-- Unpack a permutation index in `S_6` into a function on `Fin 6`. -/
@[inline] def unpackPerm6 (code : ℕ) (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨code % 6, by omega⟩
  | 1 => ⟨(code / 6) % 6, by omega⟩
  | 2 => ⟨(code / 36) % 6, by omega⟩
  | 3 => ⟨(code / 216) % 6, by omega⟩
  | 4 => ⟨(code / 1296) % 6, by omega⟩
  | _ => ⟨(code / 7776) % 6, by omega⟩

/-- Boolean equality test for `V6` tuples. -/
@[inline] def eqV6 (u v : V6) : Bool :=
  (u.x0 == v.x0) && (u.x1 == v.x1) && (u.x2 == v.x2) &&
  (u.x3 == v.x3) && (u.x4 == v.x4) && (u.x5 == v.x5)

/-- Boolean equality test for `M6` matrices. -/
@[inline] def eqM6 (A B : M6) : Bool :=
  eqV6 A.r0 B.r0 && eqV6 A.r1 B.r1 && eqV6 A.r2 B.r2 &&
  eqV6 A.r3 B.r3 && eqV6 A.r4 B.r4 && eqV6 A.r5 B.r5

lemma eqV6_sound {u v : V6} (h : eqV6 u v = true) (j : Fin 6) : u.get j = v.get j := by
  simp only [eqV6, Bool.and_eq_true, beq_iff_eq] at h
  fin_cases j <;> simp [V6.get, h]

lemma eqM6_sound {A B : M6} (h : eqM6 A B = true) : A.get = B.get := by
  simp only [eqM6, Bool.and_eq_true] at h
  ext i j
  fin_cases i
  · exact eqV6_sound h.1.1.1.1.1 j
  · exact eqV6_sound h.1.1.1.1.2 j
  · exact eqV6_sound h.1.1.1.2 j
  · exact eqV6_sound h.1.1.2 j
  · exact eqV6_sound h.1.2 j
  · exact eqV6_sound h.2 j

/-- Check that `M = M6.ofRows6 r0..r5` either fails `vscore`-maximality at `0`, or matches an exact
    `S_6`-conjugate inside `pureOrbs397Tree` via `witnessBST1815`. -/
def checkMatrixWitness (r0 r1 r2 r3 r4 r5 : Fin 21) : Bool :=
  let M := M6.ofRows6 r0 r1 r2 r3 r4 r5
  let v0 := vscoreM6 M 0
  if vscoreM6 M 1 > v0 || vscoreM6 M 2 > v0 || vscoreM6 M 3 > v0 ||
     vscoreM6 M 4 > v0 || vscoreM6 M 5 > v0 then true
  else
    match witnessBST1815.lookup (packRows6 r0 r1 r2 r3 r4 r5) with
    | none => false
    | some (oid, pc, qc) =>
      let p := unpackPerm6 pc
      let q := unpackPerm6 qc
      let invOk := (List.finRange 6).all fun x => (q (p x) == x) && (p (q x) == x)
      if !invOk then false
      else
        match pureOrbs397Tree.lookup oid with
        | none => false
        | some rep => eqM6 (M.conjFn p) rep.toM6

lemma checkMatrixWitness_sound {r0 r1 r2 r3 r4 r5 : Fin 21}
    (hchk : checkMatrixWitness r0 r1 r2 r3 r4 r5 = true)
    (hmax : ∀ v : Fin 6, vscore (M6.ofRows6 r0 r1 r2 r3 r4 r5).get v ≤
      vscore (M6.ofRows6 r0 r1 r2 r3 r4 r5).get 0) :
    avg41 (M6.ofRows6 r0 r1 r2 r3 r4 r5).get = 72000000 *
      splitInd (M6.ofRows6 r0 r1 r2 r3 r4 r5).get := by
  dsimp only [checkMatrixWitness] at hchk
  set M := M6.ofRows6 r0 r1 r2 r3 r4 r5
  have hle : ∀ v : Fin 6, vscoreM6 M v ≤ vscoreM6 M 0 := fun v => by
    rw [vscoreM6_eq, vscoreM6_eq]; exact hmax v
  have hskip : (decide (vscoreM6 M 1 > vscoreM6 M 0) || decide (vscoreM6 M 2 > vscoreM6 M 0) ||
                decide (vscoreM6 M 3 > vscoreM6 M 0) || decide (vscoreM6 M 4 > vscoreM6 M 0) ||
                decide (vscoreM6 M 5 > vscoreM6 M 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨⟨⟨⟨hle 1, hle 2⟩, hle 3⟩, hle 4⟩, hle 5⟩
  rw [hskip] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  cases hlook : witnessBST1815.lookup (packRows6 r0 r1 r2 r3 r4 r5) with
  | none => rw [hlook] at hchk; simp at hchk
  | some w =>
    rcases w with ⟨oid, pc, qc⟩
    rw [hlook] at hchk
    dsimp only at hchk
    set p := unpackPerm6 pc
    set q := unpackPerm6 qc
    set invOk := (List.finRange 6).all fun x => (q (p x) == x) && (p (q x) == x)
    cases hinv : invOk with
    | false => rw [hinv] at hchk; simp at hchk
    | true =>
      rw [hinv] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases horb : pureOrbs397Tree.lookup oid with
      | none => rw [horb] at hchk; simp at hchk
      | some rep =>
        rw [horb] at hchk
        dsimp only at hchk
        have hbi : ∀ x : Fin 6, q (p x) = x ∧ p (q x) = x := fun x => by
          have hx := List.all_eq_true.mp hinv x (List.mem_finRange x)
          simpa only [Bool.and_eq_true, beq_iff_eq] using hx
        let π : Perm (Fin 6) := ⟨p, q, fun x => (hbi x).1, fun x => (hbi x).2⟩
        have hconj : conjPerm π M.get = rep.toM6.get := by
          rw [← eqM6_sound hchk]
          ext i j; exact (M6_conjFn_get p M i j).symm
        have hrep := OrbTree.lookup_sound pureOrbs397Tree_allOk horb
        rw [← avg41_conjPerm π M.get, ← splitInd_conjPerm π M.get, hconj]
        exact hrep

/-- Pruned branch-and-bound checker for one canonical `(k, r1, c1)` subcase. -/
def checkSubcase (k : Fin 10) (r1 c1 : Fin 21) : Bool :=
  let r0 := (canonRC0 k).1
  let c0 := (canonRC0 k).2
  let s2 := row21 r0 2 + row21 r1 2; let s3 := row21 r0 3 + row21 r1 3
  let s4 := row21 r0 4 + row21 r1 4; let s5 := row21 r0 5 + row21 r1 5
  (rowsWithCol01 (row21 c0 2) (row21 c1 2)).all fun r2 =>
    let d2 := s2 + row21 r2 2; let d3 := s3 + row21 r2 3
    let d4 := s4 + row21 r2 4; let d5 := s5 + row21 r2 5
    if d2 > 2 || d3 > 2 || d4 > 2 || d5 > 2 then true else
    (rowsWithCol01 (row21 c0 3) (row21 c1 3)).all fun r3 =>
      let e2 := d2 + row21 r3 2; let e3 := d3 + row21 r3 3
      let e4 := d4 + row21 r3 4; let e5 := d5 + row21 r3 5
      if e2 > 2 || e3 > 2 || e4 > 2 || e5 > 2 then true else
      (rowsWithCol01 (row21 c0 4) (row21 c1 4)).all fun r4 =>
        let f2 := e2 + row21 r4 2; let f3 := e3 + row21 r4 3
        let f4 := e4 + row21 r4 4; let f5 := e5 + row21 r4 5
        if f2 > 2 || f3 > 2 || f4 > 2 || f5 > 2 then true else
        (rowsWithCol01 (row21 c0 5) (row21 c1 5)).all fun r5 =>
          if f2 + row21 r5 2 != 2 || f3 + row21 r5 3 != 2 ||
             f4 + row21 r5 4 != 2 || f5 + row21 r5 5 != 2 then true
          else checkMatrixWitness r0 r1 r2 r3 r4 r5

private lemma checkSubcase_0_0 : checkSubcase 0 1 1 = true := by decide
private lemma checkSubcase_0_1 : checkSubcase 0 2 2 = true := by decide
private lemma checkSubcase_0_2 : checkSubcase 0 2 3 = true := by decide
private lemma checkSubcase_0_3 : checkSubcase 0 2 15 = true := by decide
private lemma checkSubcase_0_4 : checkSubcase 0 2 18 = true := by decide
private lemma checkSubcase_0_5 : checkSubcase 0 11 11 = true := by decide
private lemma checkSubcase_0_6 : checkSubcase 0 11 12 = true := by decide
private lemma checkSubcase_0_7 : checkSubcase 0 15 15 = true := by decide
private lemma checkSubcase_0_8 : checkSubcase 0 15 16 = true := by decide
private lemma checkSubcase_0_9 : checkSubcase 0 15 20 = true := by decide
private lemma checkSubcase_k0 : (canonRC1 0).all (fun p => checkSubcase 0 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_0_0, checkSubcase_0_1, checkSubcase_0_2, checkSubcase_0_3,
    checkSubcase_0_4, checkSubcase_0_5, checkSubcase_0_6, checkSubcase_0_7, checkSubcase_0_8,
    checkSubcase_0_9]

private lemma checkSubcase_1_0 : checkSubcase 1 6 6 = true := by decide
private lemma checkSubcase_1_1 : checkSubcase 1 7 7 = true := by decide
private lemma checkSubcase_1_2 : checkSubcase 1 7 8 = true := by decide
private lemma checkSubcase_k1 : (canonRC1 1).all (fun p => checkSubcase 1 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_1_0, checkSubcase_1_1, checkSubcase_1_2]

private lemma checkSubcase_2_0 : checkSubcase 2 2 7 = true := by decide
private lemma checkSubcase_2_1 : checkSubcase 2 2 8 = true := by decide
private lemma checkSubcase_2_2 : checkSubcase 2 3 7 = true := by decide
private lemma checkSubcase_2_3 : checkSubcase 2 3 8 = true := by decide
private lemma checkSubcase_2_4 : checkSubcase 2 3 9 = true := by decide
private lemma checkSubcase_2_5 : checkSubcase 2 11 6 = true := by decide
private lemma checkSubcase_2_6 : checkSubcase 2 12 6 = true := by decide
private lemma checkSubcase_2_7 : checkSubcase 2 15 7 = true := by decide
private lemma checkSubcase_2_8 : checkSubcase 2 15 8 = true := by decide
private lemma checkSubcase_2_9 : checkSubcase 2 15 9 = true := by decide
private lemma checkSubcase_2_10 : checkSubcase 2 18 7 = true := by decide
private lemma checkSubcase_2_11 : checkSubcase 2 18 8 = true := by decide
private lemma checkSubcase_2_12 : checkSubcase 2 18 10 = true := by decide
private lemma checkSubcase_k2 : (canonRC1 2).all (fun p => checkSubcase 2 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_2_0, checkSubcase_2_1, checkSubcase_2_2, checkSubcase_2_3,
    checkSubcase_2_4, checkSubcase_2_5, checkSubcase_2_6, checkSubcase_2_7, checkSubcase_2_8,
    checkSubcase_2_9, checkSubcase_2_10, checkSubcase_2_11, checkSubcase_2_12]

private lemma checkSubcase_3_0 : checkSubcase 3 0 0 = true := by decide
private lemma checkSubcase_k3 : (canonRC1 3).all (fun p => checkSubcase 3 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_3_0]

private lemma checkSubcase_4_0 : checkSubcase 4 2 0 = true := by decide
private lemma checkSubcase_4_1 : checkSubcase 4 3 0 = true := by decide
private lemma checkSubcase_4_2 : checkSubcase 4 15 0 = true := by decide
private lemma checkSubcase_4_3 : checkSubcase 4 18 0 = true := by decide
private lemma checkSubcase_k4 : (canonRC1 4).all (fun p => checkSubcase 4 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_4_0, checkSubcase_4_1, checkSubcase_4_2, checkSubcase_4_3]

private lemma checkSubcase_5_0 : checkSubcase 5 7 0 = true := by decide
private lemma checkSubcase_5_1 : checkSubcase 5 8 0 = true := by decide
private lemma checkSubcase_k5 : (canonRC1 5).all (fun p => checkSubcase 5 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_5_0, checkSubcase_5_1]

private lemma checkSubcase_6_0 : checkSubcase 6 2 0 = true := by decide
private lemma checkSubcase_6_1 : checkSubcase 6 4 0 = true := by decide
private lemma checkSubcase_6_2 : checkSubcase 6 15 0 = true := by decide
private lemma checkSubcase_6_3 : checkSubcase 6 16 0 = true := by decide
private lemma checkSubcase_6_4 : checkSubcase 6 20 0 = true := by decide
private lemma checkSubcase_k6 : (canonRC1 6).all (fun p => checkSubcase 6 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_6_0, checkSubcase_6_1, checkSubcase_6_2, checkSubcase_6_3,
    checkSubcase_6_4]

private lemma checkSubcase_7_0 : checkSubcase 7 6 6 = true := by decide
private lemma checkSubcase_7_1 : checkSubcase 7 7 7 = true := by decide
private lemma checkSubcase_7_2 : checkSubcase 7 7 8 = true := by decide
private lemma checkSubcase_7_3 : checkSubcase 7 8 8 = true := by decide
private lemma checkSubcase_7_4 : checkSubcase 7 8 9 = true := by decide
private lemma checkSubcase_k7 : (canonRC1 7).all (fun p => checkSubcase 7 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_7_0, checkSubcase_7_1, checkSubcase_7_2, checkSubcase_7_3,
    checkSubcase_7_4]

private lemma checkSubcase_8_0 : checkSubcase 8 6 6 = true := by decide
private lemma checkSubcase_8_1 : checkSubcase 8 7 7 = true := by decide
private lemma checkSubcase_8_2 : checkSubcase 8 7 8 = true := by decide
private lemma checkSubcase_8_3 : checkSubcase 8 7 9 = true := by decide
private lemma checkSubcase_8_4 : checkSubcase 8 8 7 = true := by decide
private lemma checkSubcase_8_5 : checkSubcase 8 8 9 = true := by decide
private lemma checkSubcase_8_6 : checkSubcase 8 9 9 = true := by decide
private lemma checkSubcase_8_7 : checkSubcase 8 9 10 = true := by decide
private lemma checkSubcase_k8 : (canonRC1 8).all (fun p => checkSubcase 8 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_8_0, checkSubcase_8_1, checkSubcase_8_2, checkSubcase_8_3,
    checkSubcase_8_4, checkSubcase_8_5, checkSubcase_8_6, checkSubcase_8_7]

private lemma checkSubcase_9_0 : checkSubcase 9 3 7 = true := by decide
private lemma checkSubcase_9_1 : checkSubcase 9 3 8 = true := by decide
private lemma checkSubcase_9_2 : checkSubcase 9 3 9 = true := by decide
private lemma checkSubcase_9_3 : checkSubcase 9 3 10 = true := by decide
private lemma checkSubcase_9_4 : checkSubcase 9 5 7 = true := by decide
private lemma checkSubcase_9_5 : checkSubcase 9 5 8 = true := by decide
private lemma checkSubcase_9_6 : checkSubcase 9 5 10 = true := by decide
private lemma checkSubcase_9_7 : checkSubcase 9 11 6 = true := by decide
private lemma checkSubcase_9_8 : checkSubcase 9 12 6 = true := by decide
private lemma checkSubcase_9_9 : checkSubcase 9 14 6 = true := by decide
private lemma checkSubcase_9_10 : checkSubcase 9 15 7 = true := by decide
private lemma checkSubcase_9_11 : checkSubcase 9 15 8 = true := by decide
private lemma checkSubcase_9_12 : checkSubcase 9 15 9 = true := by decide
private lemma checkSubcase_9_13 : checkSubcase 9 15 10 = true := by decide
private lemma checkSubcase_9_14 : checkSubcase 9 17 7 = true := by decide
private lemma checkSubcase_9_15 : checkSubcase 9 17 8 = true := by decide
private lemma checkSubcase_9_16 : checkSubcase 9 17 10 = true := by decide
private lemma checkSubcase_9_17 : checkSubcase 9 18 7 = true := by decide
private lemma checkSubcase_9_18 : checkSubcase 9 18 8 = true := by decide
private lemma checkSubcase_9_19 : checkSubcase 9 18 10 = true := by decide
private lemma checkSubcase_9_20 : checkSubcase 9 19 7 = true := by decide
private lemma checkSubcase_9_21 : checkSubcase 9 19 8 = true := by decide
private lemma checkSubcase_9_22 : checkSubcase 9 19 9 = true := by decide
private lemma checkSubcase_9_23 : checkSubcase 9 19 10 = true := by decide
private lemma checkSubcase_k9 : (canonRC1 9).all (fun p => checkSubcase 9 p.1 p.2) = true := by
  simp [canonRC1, checkSubcase_9_0, checkSubcase_9_1, checkSubcase_9_2, checkSubcase_9_3,
    checkSubcase_9_4, checkSubcase_9_5, checkSubcase_9_6, checkSubcase_9_7, checkSubcase_9_8,
    checkSubcase_9_9, checkSubcase_9_10, checkSubcase_9_11, checkSubcase_9_12, checkSubcase_9_13,
    checkSubcase_9_14, checkSubcase_9_15, checkSubcase_9_16, checkSubcase_9_17, checkSubcase_9_18,
    checkSubcase_9_19, checkSubcase_9_20, checkSubcase_9_21, checkSubcase_9_22, checkSubcase_9_23]

lemma checkSubcase_all (k : Fin 10) (r1 c1 : Fin 21) (hmem : (r1, c1) ∈ canonRC1 k) :
    checkSubcase k r1 c1 = true := by
  have hall : (canonRC1 k).all (fun p => checkSubcase k p.1 p.2) = true := by
    fin_cases k
    · exact checkSubcase_k0
    · exact checkSubcase_k1
    · exact checkSubcase_k2
    · exact checkSubcase_k3
    · exact checkSubcase_k4
    · exact checkSubcase_k5
    · exact checkSubcase_k6
    · exact checkSubcase_k7
    · exact checkSubcase_k8
    · exact checkSubcase_k9
  exact List.all_eq_true.mp hall (r1, c1) hmem

lemma avg41_of_canonSubcase (k : Fin 10) (r1 c1 r2 r3 r4 r5 : Fin 21)
    (hmem : (r1, c1) ∈ canonRC1 k)
    (hcol01_2 : row21 r2 0 = row21 (canonRC0 k).2 2 ∧ row21 r2 1 = row21 c1 2)
    (hcol01_3 : row21 r3 0 = row21 (canonRC0 k).2 3 ∧ row21 r3 1 = row21 c1 3)
    (hcol01_4 : row21 r4 0 = row21 (canonRC0 k).2 4 ∧ row21 r4 1 = row21 c1 4)
    (hcol01_5 : row21 r5 0 = row21 (canonRC0 k).2 5 ∧ row21 r5 1 = row21 c1 5)
    (hcols : ∀ j : Fin 6, 2 ≤ j.val →
      row21 (canonRC0 k).1 j + row21 r1 j + row21 r2 j + row21 r3 j + row21 r4 j + row21 r5 j = 2)
    (hmax : ∀ v : Fin 6,
      vscore (M6.ofRows6 (canonRC0 k).1 r1 r2 r3 r4 r5).get v ≤
      vscore (M6.ofRows6 (canonRC0 k).1 r1 r2 r3 r4 r5).get 0) :
    avg41 (M6.ofRows6 (canonRC0 k).1 r1 r2 r3 r4 r5).get =
      72000000 * splitInd (M6.ofRows6 (canonRC0 k).1 r1 r2 r3 r4 r5).get := by
  have hchk := checkSubcase_all k r1 c1 hmem
  unfold checkSubcase at hchk
  have hm2 : r2 ∈ rowsWithCol01 (row21 (canonRC0 k).2 2) (row21 c1 2) := by
    rw [← hcol01_2.1, ← hcol01_2.2]; exact mem_rowsWithCol01 r2
  have hm3 : r3 ∈ rowsWithCol01 (row21 (canonRC0 k).2 3) (row21 c1 3) := by
    rw [← hcol01_3.1, ← hcol01_3.2]; exact mem_rowsWithCol01 r3
  have hm4 : r4 ∈ rowsWithCol01 (row21 (canonRC0 k).2 4) (row21 c1 4) := by
    rw [← hcol01_4.1, ← hcol01_4.2]; exact mem_rowsWithCol01 r4
  have hm5 : r5 ∈ rowsWithCol01 (row21 (canonRC0 k).2 5) (row21 c1 5) := by
    rw [← hcol01_5.1, ← hcol01_5.2]; exact mem_rowsWithCol01 r5
  have hc2 := hcols 2 (by decide); have hc3 := hcols 3 (by decide)
  have hc4 := hcols 4 (by decide); have hc5 := hcols 5 (by decide)
  have h2 := List.all_eq_true.mp hchk r2 hm2
  have hd : (decide (row21 (canonRC0 k).1 2 + row21 r1 2 + row21 r2 2 > 2) ||
             decide (row21 (canonRC0 k).1 3 + row21 r1 3 + row21 r2 3 > 2) ||
             decide (row21 (canonRC0 k).1 4 + row21 r1 4 + row21 r2 4 > 2) ||
             decide (row21 (canonRC0 k).1 5 + row21 r1 5 + row21 r2 5 > 2)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 r3 hm3
  have he : (decide (row21 (canonRC0 k).1 2 + row21 r1 2 + row21 r2 2 + row21 r3 2 > 2) ||
             decide (row21 (canonRC0 k).1 3 + row21 r1 3 + row21 r2 3 + row21 r3 3 > 2) ||
             decide (row21 (canonRC0 k).1 4 + row21 r1 4 + row21 r2 4 + row21 r3 4 > 2) ||
             decide (row21 (canonRC0 k).1 5 + row21 r1 5 + row21 r2 5 + row21 r3 5 > 2)) =
               false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [he, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 r4 hm4
  have hf : (decide (row21 (canonRC0 k).1 2 + row21 r1 2 + row21 r2 2 + row21 r3 2 + row21 r4 2 >
    2) ||
             decide (row21 (canonRC0 k).1 3 + row21 r1 3 + row21 r2 3 + row21 r3 3 + row21 r4 3 > 2)
             ||
             decide (row21 (canonRC0 k).1 4 + row21 r1 4 + row21 r2 4 + row21 r3 4 + row21 r4 4 > 2)
             ||
             decide (row21 (canonRC0 k).1 5 + row21 r1 5 + row21 r2 5 + row21 r3 5 + row21 r4 5 >
               2)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at h4
  have h5 := List.all_eq_true.mp h4 r5 hm5
  have hg : (bne (row21 (canonRC0 k).1 2 + row21 r1 2 + row21 r2 2 + row21 r3 2 + row21 r4 2 +
    row21 r5 2) 2 ||
             bne (row21 (canonRC0 k).1 3 + row21 r1 3 + row21 r2 3 + row21 r3 3 + row21 r4 3 + row21
             r5 3) 2 ||
             bne (row21 (canonRC0 k).1 4 + row21 r1 4 + row21 r2 4 + row21 r3 4 + row21 r4 4 + row21
             r5 4) 2 ||
             bne (row21 (canonRC0 k).1 5 + row21 r1 5 + row21 r2 5 + row21 r3 5 + row21 r4 5 +
               row21 r5 5) 2) = false := by
    simp [hc2, hc3, hc4, hc5]
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at h5
  exact checkMatrixWitness_sound h5 hmax

/-- **Universal 41-Subset Averaging Identity (ALL `202,410` Routing Matrices in `M_6`):**
    For EVERY `(6, 2)`-routing matrix `M`, `avg41 M = 72,000,000 * splitInd M`. -/
theorem avg41_eq_72M_splitInd (M : Matrix (Fin 6) (Fin 6) ℕ) (hM : IsRouting6 M) :
    avg41 M = 72000000 * splitInd M := by
  -- Step 1: Put a `vscore`-maximizing vertex at `0` via `Equiv.swap 0 v₀`
  obtain ⟨v₀, hv₀⟩ := exists_max_vscore M
  set M1 := conjPerm (Equiv.swap 0 v₀) M
  have hM1 : IsRouting6 M1 := isRouting6_conjPerm hM
  have hmax1 : ∀ v : Fin 6, vscore M1 v ≤ vscore M1 0 := fun v => by
    simp only [M1, vscore_conjPerm, Equiv.swap_apply_left]; exact hv₀ _
  rw [← avg41_conjPerm (Equiv.swap 0 v₀) M, ← splitInd_conjPerm (Equiv.swap 0 v₀) M]
  change avg41 M1 = 72000000 * splitInd M1
  -- Step 2: Canonicalize `(row 0, col 0)` under `S_5` fixing `0` + optional transpose
  obtain ⟨r0, hr0⟩ := exists_row21_of_sum_eq_two (fun j => M1 0 j) (hM1.1 0)
  obtain ⟨c0, hc0⟩ := exists_row21_of_sum_eq_two (fun i => M1 i 0) (hM1.2 0)
  have h00 : row21 r0 0 = row21 c0 0 := (hr0 0).trans (hc0 0).symm
  have hw0 := canon0Wit_spec r0 c0 h00
  set idx5 := (canon0Wit r0 c0).1
  set tr0 := (canon0Wit r0 c0).2.1
  set k := (canon0Wit r0 c0).2.2
  set M1' := if tr0 then M1ᵀ else M1
  have hM1' : IsRouting6 M1' := by
    dsimp only [M1']; split_ifs
    · exact isRouting6_transpose hM1
    · exact hM1
  have havg1' : avg41 M1' = avg41 M1 := by
    dsimp only [M1']; split_ifs
    · exact avg41_transpose M1
    · rfl
  have hsp1' : splitInd M1' = splitInd M1 := by
    dsimp only [M1']; split_ifs
    · exact splitInd_transpose hM1
    · rfl
  have hmax1' : ∀ v : Fin 6, vscore M1' v ≤ vscore M1' 0 := fun v => by
    dsimp only [M1']; split_ifs
    · rw [vscore_transpose, vscore_transpose]; exact hmax1 v
    · exact hmax1 v
  rw [← havg1', ← hsp1']
  set M2 := conjPerm (permS5 idx5) M1'
  have hM2 : IsRouting6 M2 := isRouting6_conjPerm hM1'
  have hmax2 : ∀ v : Fin 6, vscore M2 v ≤ vscore M2 0 := fun v => by
    simp only [M2, vscore_conjPerm, permS5_zero]; exact hmax1' _
  rw [← avg41_conjPerm (permS5 idx5) M1', ← splitInd_conjPerm (permS5 idx5) M1']
  change avg41 M2 = 72000000 * splitInd M2
  have hM2_r0 : ∀ j : Fin 6, M2 0 j = row21 (canonRC0 k).1 j := fun j => by
    have h0 := hw0.1 j
    simp only [M2, M1', conjPerm, submatrix_apply, permS5_zero]
    change (if (canon0Wit r0 c0).2.1 = true then M1ᵀ else M1) 0 (permS5Fn idx5 j) = row21 (canonRC0
    k).1 j
    split_ifs with htr
    · simp only [htr, ↓reduceIte] at h0
      rw [transpose_apply, ← hc0 (permS5Fn idx5 j)]; exact h0
    · simp only [htr] at h0
      rw [← hr0 (permS5Fn idx5 j)]; exact h0
  have hM2_c0 : ∀ i : Fin 6, M2 i 0 = row21 (canonRC0 k).2 i := fun i => by
    have h0 := hw0.2 i
    simp only [M2, M1', conjPerm, submatrix_apply, permS5_zero]
    change (if (canon0Wit r0 c0).2.1 = true then M1ᵀ else M1) (permS5Fn idx5 i) 0 = row21 (canonRC0
    k).2 i
    split_ifs with htr
    · simp only [htr, ↓reduceIte] at h0
      rw [transpose_apply, ← hr0 (permS5Fn idx5 i)]; exact h0
    · simp only [htr] at h0
      rw [← hc0 (permS5Fn idx5 i)]; exact h0
  -- Step 3: Canonicalize `(row 1, col 1)` under `S_4` fixing `0, 1` + optional transpose
  obtain ⟨r1, hr1⟩ := exists_row21_of_sum_eq_two (fun j => M2 1 j) (hM2.1 1)
  obtain ⟨c1, hc1⟩ := exists_row21_of_sum_eq_two (fun i => M2 i 1) (hM2.2 1)
  have hr10 : row21 r1 0 = row21 (canonRC0 k).2 1 := (hr1 0).trans (hM2_c0 1)
  have hc10 : row21 c1 0 = row21 (canonRC0 k).1 1 := (hc1 0).trans (hM2_r0 1)
  have h11 : row21 r1 1 = row21 c1 1 := (hr1 1).trans (hc1 1).symm
  have hrsum : ∀ j : Fin 6, row21 (canonRC0 k).1 j + row21 r1 j ≤ 2 := fun j => by
    rw [← hM2_r0 j, hr1 j]
    have hcol := hM2.2 j
    rw [Fin.sum_univ_six] at hcol; omega
  have hcsum : ∀ i : Fin 6, row21 (canonRC0 k).2 i + row21 c1 i ≤ 2 := fun i => by
    rw [← hM2_c0 i, hc1 i]
    have hrow := hM2.1 i
    rw [Fin.sum_univ_six] at hrow; omega
  have hw1 := canon1Wit_spec k r1 c1 hr10 hc10 h11 hrsum hcsum
  set idx4 := (canon1Wit k r1 c1).1
  set tr1 := (canon1Wit k r1 c1).2.1
  set r1' := (canon1Wit k r1 c1).2.2.1
  set c1' := (canon1Wit k r1 c1).2.2.2
  set M2' := if tr1 then M2ᵀ else M2
  have hM2' : IsRouting6 M2' := by
    dsimp only [M2']; split_ifs
    · exact isRouting6_transpose hM2
    · exact hM2
  have havg2' : avg41 M2' = avg41 M2 := by
    dsimp only [M2']; split_ifs
    · exact avg41_transpose M2
    · rfl
  have hsp2' : splitInd M2' = splitInd M2 := by
    dsimp only [M2']; split_ifs
    · exact splitInd_transpose hM2
    · rfl
  have hmax2' : ∀ v : Fin 6, vscore M2' v ≤ vscore M2' 0 := fun v => by
    dsimp only [M2']; split_ifs
    · rw [vscore_transpose, vscore_transpose]; exact hmax2 v
    · exact hmax2 v
  rw [← havg2', ← hsp2']
  set M3 := conjPerm (permS4Fix01 idx4) M2'
  have hM3 : IsRouting6 M3 := isRouting6_conjPerm hM2'
  have hmax3 : ∀ v : Fin 6, vscore M3 v ≤ vscore M3 0 := fun v => by
    simp only [M3, vscore_conjPerm, permS4Fix01_zero]; exact hmax2' _
  rw [← avg41_conjPerm (permS4Fix01 idx4) M2', ← splitInd_conjPerm (permS4Fix01 idx4) M2']
  change avg41 M3 = 72000000 * splitInd M3
  have hM3_r0 : ∀ j : Fin 6, M3 0 j = row21 (canonRC0 k).1 j := fun j => by
    have h0 := hw1.2.1 j
    simp only [M3, M2', conjPerm, submatrix_apply, permS4Fix01_zero]
    change (if (canon1Wit k r1 c1).2.1 = true then M2ᵀ else M2) 0 (permS4Fix01Fn idx4 j) =
      row21 (canonRC0 k).1 j
    split_ifs with htr
    · simp only [htr, ↓reduceIte] at h0
      rw [transpose_apply, hM2_c0 (permS4Fix01Fn idx4 j)]; exact h0
    · simp only [htr] at h0
      rw [hM2_r0 (permS4Fix01Fn idx4 j)]; exact h0
  have hM3_c0 : ∀ i : Fin 6, M3 i 0 = row21 (canonRC0 k).2 i := fun i => by
    have h0 := hw1.2.2.1 i
    simp only [M3, M2', conjPerm, submatrix_apply, permS4Fix01_zero]
    change (if (canon1Wit k r1 c1).2.1 = true then M2ᵀ else M2) (permS4Fix01Fn idx4 i) 0 =
      row21 (canonRC0 k).2 i
    split_ifs with htr
    · simp only [htr, ↓reduceIte] at h0
      rw [transpose_apply, hM2_r0 (permS4Fix01Fn idx4 i)]; exact h0
    · simp only [htr] at h0
      rw [hM2_c0 (permS4Fix01Fn idx4 i)]; exact h0
  have hM3_r1 : ∀ j : Fin 6, M3 1 j = row21 r1' j := fun j => by
    have h0 := hw1.2.2.2.1 j
    simp only [M3, M2', conjPerm, submatrix_apply, permS4Fix01_one]
    change (if (canon1Wit k r1 c1).2.1 = true then M2ᵀ else M2) 1 (permS4Fix01Fn idx4 j) =
      row21 r1' j
    split_ifs with htr
    · simp only [htr, ↓reduceIte] at h0
      rw [transpose_apply, ← hc1 (permS4Fix01Fn idx4 j)]; exact h0
    · simp only [htr] at h0
      rw [← hr1 (permS4Fix01Fn idx4 j)]; exact h0
  have hM3_c1 : ∀ i : Fin 6, M3 i 1 = row21 c1' i := fun i => by
    have h0 := hw1.2.2.2.2 i
    simp only [M3, M2', conjPerm, submatrix_apply, permS4Fix01_one]
    change (if (canon1Wit k r1 c1).2.1 = true then M2ᵀ else M2) (permS4Fix01Fn idx4 i) 1 =
      row21 c1' i
    split_ifs with htr
    · simp only [htr, ↓reduceIte] at h0
      rw [transpose_apply, ← hr1 (permS4Fix01Fn idx4 i)]; exact h0
    · simp only [htr] at h0
      rw [← hc1 (permS4Fix01Fn idx4 i)]; exact h0
  -- Step 4: Match remaining 4 rows `(r2, r3, r4, r5)` and invoke `avg41_of_canonSubcase`
  obtain ⟨r2, hr2⟩ := exists_row21_of_sum_eq_two (fun j => M3 2 j) (hM3.1 2)
  obtain ⟨r3, hr3⟩ := exists_row21_of_sum_eq_two (fun j => M3 3 j) (hM3.1 3)
  obtain ⟨r4, hr4⟩ := exists_row21_of_sum_eq_two (fun j => M3 4 j) (hM3.1 4)
  obtain ⟨r5, hr5⟩ := exists_row21_of_sum_eq_two (fun j => M3 5 j) (hM3.1 5)
  have hM3_eq : M3 = (M6.ofRows6 (canonRC0 k).1 r1' r2 r3 r4 r5).get := by
    ext i j
    rw [M6_ofRows6_get]
    fin_cases i
    · exact hM3_r0 j
    · exact hM3_r1 j
    · exact (hr2 j).symm
    · exact (hr3 j).symm
    · exact (hr4 j).symm
    · exact (hr5 j).symm
  rw [hM3_eq]
  refine avg41_of_canonSubcase k r1' c1' r2 r3 r4 r5 hw1.1 ?_ ?_ ?_ ?_ ?_ (hM3_eq ▸ hmax3)
  · exact ⟨(hr2 0).trans (hM3_c0 2), (hr2 1).trans (hM3_c1 2)⟩
  · exact ⟨(hr3 0).trans (hM3_c0 3), (hr3 1).trans (hM3_c1 3)⟩
  · exact ⟨(hr4 0).trans (hM3_c0 4), (hr4 1).trans (hM3_c1 4)⟩
  · exact ⟨(hr5 0).trans (hM3_c0 5), (hr5 1).trans (hM3_c1 5)⟩
  · intro j _
    have hc := hM3.2 j
    rw [Fin.sum_univ_six, hM3_eq] at hc
    simpa [M6_ofRows6_get, matOfRows6] using hc

/-- **Universal Pure 720-Element `S_6`-Conjugation Averaging Identity (ALL `202,410` Routing
    Matrices):**
    For EVERY `(6, 2)`-routing matrix `M`, `avgS6 M = 864,000,000 * splitInd M`
    (i.e. `[1,200,000 * (Q*_{5+1*} + Q*_{4+2*} + Q*_{3+3*})]_{S_6} = 1,200,000 * X_6` with 0
    residual). -/
theorem avgS6_eq_864M_splitInd (M : Matrix (Fin 6) (Fin 6) ℕ) (hM : IsRouting6 M) :
    avgS6 M = 864000000 * splitInd M := by
  rw [avgS6_eq_twelve_mul_avg41, avg41_eq_72M_splitInd M hM]
  ring

end Marcus62

end

end Papers.marcus_m6k2_all_rank
