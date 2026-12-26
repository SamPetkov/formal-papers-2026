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

public import Papers.marcus_m6k2_all_rank.TransferCorePart1

/-!
# Transfer Core (Part 2: 21 Valid Rows, Coset Representatives, and 387 Orbit Representatives)
-/

namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
# Core 3-Channel Transfer Weights, Double-Coset Invariance, and Coset Decompositions (Marcus m = 6,
k = 2)

This module proves unconditionally (zero `sorry`, zero `native_decide`, standard axioms only):
1. Routing matrix infrastructure for `(m = 6, k = 2)` (`IsRouting6`, `isUnsplit`, `splitInd`,
   `conjPerm`, `liftBlockPerm`, `routingOfPerm`, and all wreath/block-local equivariance lemmas).
2. Unified parametric `(S_A × S_B)^2 ⋊ ℤ_2`-invariant `orbitKey a M` separating ALL `387`
double-coset+transpose
   orbits across all three channels (`45` in `(5+1*)`, `142` in `(4+2*)`, `200` in `(3+3*)`) with
   ZERO collisions.
3. Exact 387-coefficient integer weights `1,200,000 * Q*_{5+1*}`, `1,200,000 * Q*_{4+2*}`,
`1,200,000 * Q*_{3+3*}`
   matching `anc/marcus_m6k2_q.txt`, with:
   - `q51_zero_cap`, `q42_zero_cap`, `q33_zero_cap` (all `26/26` zero-cap orbits identically `0`),
   - `q51_inv`, `q42_inv`, `q33_inv` (exact `(S_A × S_B)^2` double-coset invariance),
   - `q51_transpose`, `q42_transpose`, `q33_transpose` (exact transpose invariance),
   - Pure-kernel `decide` verification of all `387/387` orbit representatives.
4. Exact coset decompositions for `S_6 / (S_5 × S_1)` (`6` subsets), `S_6 / (S_4 × S_2)` (`15`
subsets),
   and `S_6 / (S_3 × S_3)` (`20` subsets), proving `avgS6 M = 12 * avg41 M`, `avg41_conjPerm`, and
   `avg41_transpose`.
5. Ultra-fast flat-`ℕ` kernel evaluator `avg41Flat` with exact equivalence `avg41Flat_eq_avg41`.
-/


open scoped BigOperators Matrix
open Equiv Finset Matrix

namespace Marcus62


/-! ## Section 3: The 21 Valid Rows & Fast Flat-`ℕ` Kernel Evaluator -/

/-- The 21 valid rows of a `(6, 2)`-routing matrix (`0..5` have a `2`; `6..20` have two `1`s). -/
def row21 (r : Fin 21) (j : Fin 6) : ℕ :=
  match r.val, j.val with
  | 0, 0 => 2 | 1, 1 => 2 | 2, 2 => 2 | 3, 3 => 2 | 4, 4 => 2 | 5, 5 => 2
  | 6, 0 => 1 | 6, 1 => 1
  | 7, 0 => 1 | 7, 2 => 1
  | 8, 0 => 1 | 8, 3 => 1
  | 9, 0 => 1 | 9, 4 => 1
  | 10, 0 => 1 | 10, 5 => 1
  | 11, 1 => 1 | 11, 2 => 1
  | 12, 1 => 1 | 12, 3 => 1
  | 13, 1 => 1 | 13, 4 => 1
  | 14, 1 => 1 | 14, 5 => 1
  | 15, 2 => 1 | 15, 3 => 1
  | 16, 2 => 1 | 16, 4 => 1
  | 17, 2 => 1 | 17, 5 => 1
  | 18, 3 => 1 | 18, 4 => 1
  | 19, 3 => 1 | 19, 5 => 1
  | 20, 4 => 1 | 20, 5 => 1
  | _, _ => 0

/-- Auxiliary def `matOfRows6`. -/
def matOfRows6 (r0 r1 r2 r3 r4 r5 : Fin 21) : Matrix (Fin 6) (Fin 6) ℕ :=
  fun i j =>
    match i.val with
    | 0 => row21 r0 j
    | 1 => row21 r1 j
    | 2 => row21 r2 j
    | 3 => row21 r3 j
    | 4 => row21 r4 j
    | _ => row21 r5 j

/-- Auxiliary def `findRow21`. -/
def findRow21 (a0 a1 a2 a3 a4 a5 : ℕ) : Fin 21 :=
  if a0 = 2 then 0 else if a1 = 2 then 1 else if a2 = 2 then 2
  else if a3 = 2 then 3 else if a4 = 2 then 4 else if a5 = 2 then 5
  else if a0 = 1 && a1 = 1 then 6 else if a0 = 1 && a2 = 1 then 7
  else if a0 = 1 && a3 = 1 then 8 else if a0 = 1 && a4 = 1 then 9
  else if a0 = 1 && a5 = 1 then 10 else if a1 = 1 && a2 = 1 then 11
  else if a1 = 1 && a3 = 1 then 12 else if a1 = 1 && a4 = 1 then 13
  else if a1 = 1 && a5 = 1 then 14 else if a2 = 1 && a3 = 1 then 15
  else if a2 = 1 && a4 = 1 then 16 else if a2 = 1 && a5 = 1 then 17
  else if a3 = 1 && a4 = 1 then 18 else if a3 = 1 && a5 = 1 then 19
  else 20

lemma findRow21_spec (a0 a1 a2 a3 a4 a5 : Fin 3)
    (hsum : a0.val + a1.val + a2.val + a3.val + a4.val + a5.val = 2) :
    let r := findRow21 a0.val a1.val a2.val a3.val a4.val a5.val
    row21 r 0 = a0.val ∧ row21 r 1 = a1.val ∧ row21 r 2 = a2.val ∧
      row21 r 3 = a3.val ∧ row21 r 4 = a4.val ∧ row21 r 5 = a5.val := by
  revert a0 a1 a2 a3 a4 a5 hsum; decide

lemma exists_row21_of_sum_eq_two (f : Fin 6 → ℕ) (hf : ∑ j : Fin 6, f j = 2) :
    ∃ r : Fin 21, ∀ j : Fin 6, row21 r j = f j := by
  rw [Fin.sum_univ_six] at hf
  have hspec := findRow21_spec ⟨f 0, by omega⟩ ⟨f 1, by omega⟩ ⟨f 2, by omega⟩
    ⟨f 3, by omega⟩ ⟨f 4, by omega⟩ ⟨f 5, by omega⟩ hf
  refine ⟨findRow21 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5), fun j => ?_⟩
  rcases hspec with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases j <;> assumption

lemma row21_has_two_iff (r : Fin 21) : (∃ j : Fin 6, row21 r j = 2) ↔ r.val < 6 := by
  revert r; decide

/-! ### Explicit Coset Representatives `subset51` (6), `subset42` (15), `subset33` (20) & Exact
`S_6` Identity -/

/-- Function representation of the `k`-th `(5+1)` subset permutation on `Fin 6`. -/
def subset51Fn (k : Fin 6) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 5 | 0, 5 => 0
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 2
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4 | 3, 4 => 5 | 3, 5 => 3
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 5 | 4, 5 => 4
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 3 | 5, 4 => 4 | 5, 5 => 5
  | _, _ => 0

/-- Auxiliary def `subset51InvFn`. -/
def subset51InvFn (k : Fin 6) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 5 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 4
  | 1, 0 => 0 | 1, 1 => 5 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 5 | 2, 3 => 2 | 2, 4 => 3 | 2, 5 => 4
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 5 | 3, 4 => 3 | 3, 5 => 4
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 5 | 4, 5 => 4
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 3 | 5, 4 => 4 | 5, 5 => 5
  | _, _ => 0

lemma subset51_left_inv (k : Fin 6) (x : Fin 6) : subset51InvFn k (subset51Fn k x) = x := by
  revert k x; decide

lemma subset51_right_inv (k : Fin 6) (x : Fin 6) : subset51Fn k (subset51InvFn k x) = x := by
  revert k x; decide

/-- Auxiliary def `subset51`. -/
def subset51 (k : Fin 6) : Perm (Fin 6) :=
  ⟨subset51Fn k, subset51InvFn k, subset51_left_inv k, subset51_right_inv k⟩

/-- Auxiliary def `subset42Fn`. -/
def subset42Fn (k : Fin 15) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 4 | 0, 3 => 5 | 0, 4 => 0 | 0, 5 => 1
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 0 | 1, 5 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 4 | 2, 3 => 5 | 2, 4 => 0 | 2, 5 => 3
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 5 | 3, 4 => 0 | 3, 5 => 4
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 5
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 1 | 5, 5 => 2
  | 6, 0 => 0 | 6, 1 => 2 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 1 | 6, 5 => 3
  | 7, 0 => 0 | 7, 1 => 2 | 7, 2 => 3 | 7, 3 => 5 | 7, 4 => 1 | 7, 5 => 4
  | 8, 0 => 0 | 8, 1 => 2 | 8, 2 => 3 | 8, 3 => 4 | 8, 4 => 1 | 8, 5 => 5
  | 9, 0 => 0 | 9, 1 => 1 | 9, 2 => 4 | 9, 3 => 5 | 9, 4 => 2 | 9, 5 => 3
  | 10, 0 => 0 | 10, 1 => 1 | 10, 2 => 3 | 10, 3 => 5 | 10, 4 => 2 | 10, 5 => 4
  | 11, 0 => 0 | 11, 1 => 1 | 11, 2 => 3 | 11, 3 => 4 | 11, 4 => 2 | 11, 5 => 5
  | 12, 0 => 0 | 12, 1 => 1 | 12, 2 => 2 | 12, 3 => 5 | 12, 4 => 3 | 12, 5 => 4
  | 13, 0 => 0 | 13, 1 => 1 | 13, 2 => 2 | 13, 3 => 4 | 13, 4 => 3 | 13, 5 => 5
  | 14, 0 => 0 | 14, 1 => 1 | 14, 2 => 2 | 14, 3 => 3 | 14, 4 => 4 | 14, 5 => 5
  | _, _ => 0

/-- Auxiliary def `subset42InvFn`. -/
def subset42InvFn (k : Fin 15) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 4 | 0, 1 => 5 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 2 | 0, 5 => 3
  | 1, 0 => 4 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 4 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 5 | 2, 4 => 2 | 2, 5 => 3
  | 3, 0 => 4 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 5 | 3, 5 => 3
  | 4, 0 => 4 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 3 | 4, 5 => 5
  | 5, 0 => 0 | 5, 1 => 4 | 5, 2 => 5 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 3
  | 6, 0 => 0 | 6, 1 => 4 | 6, 2 => 1 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3
  | 7, 0 => 0 | 7, 1 => 4 | 7, 2 => 1 | 7, 3 => 2 | 7, 4 => 5 | 7, 5 => 3
  | 8, 0 => 0 | 8, 1 => 4 | 8, 2 => 1 | 8, 3 => 2 | 8, 4 => 3 | 8, 5 => 5
  | 9, 0 => 0 | 9, 1 => 1 | 9, 2 => 4 | 9, 3 => 5 | 9, 4 => 2 | 9, 5 => 3
  | 10, 0 => 0 | 10, 1 => 1 | 10, 2 => 4 | 10, 3 => 2 | 10, 4 => 5 | 10, 5 => 3
  | 11, 0 => 0 | 11, 1 => 1 | 11, 2 => 4 | 11, 3 => 2 | 11, 4 => 3 | 11, 5 => 5
  | 12, 0 => 0 | 12, 1 => 1 | 12, 2 => 2 | 12, 3 => 4 | 12, 4 => 5 | 12, 5 => 3
  | 13, 0 => 0 | 13, 1 => 1 | 13, 2 => 2 | 13, 3 => 4 | 13, 4 => 3 | 13, 5 => 5
  | 14, 0 => 0 | 14, 1 => 1 | 14, 2 => 2 | 14, 3 => 3 | 14, 4 => 4 | 14, 5 => 5
  | _, _ => 0

lemma subset42_left_inv (k : Fin 15) (x : Fin 6) : subset42InvFn k (subset42Fn k x) = x := by
  revert k x; decide

lemma subset42_right_inv (k : Fin 15) (x : Fin 6) : subset42Fn k (subset42InvFn k x) = x := by
  revert k x; decide

/-- Auxiliary def `subset42`. -/
def subset42 (k : Fin 15) : Perm (Fin 6) :=
  ⟨subset42Fn k, subset42InvFn k, subset42_left_inv k, subset42_right_inv k⟩

/-- Auxiliary def `subset33Fn`. -/
def subset33Fn (k : Fin 20) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 2
  | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 3
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 5 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 4
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 5
  | 4, 0 => 1 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 2 | 4, 5 => 3
  | 5, 0 => 1 | 5, 1 => 3 | 5, 2 => 5 | 5, 3 => 0 | 5, 4 => 2 | 5, 5 => 4
  | 6, 0 => 1 | 6, 1 => 3 | 6, 2 => 4 | 6, 3 => 0 | 6, 4 => 2 | 6, 5 => 5
  | 7, 0 => 1 | 7, 1 => 2 | 7, 2 => 5 | 7, 3 => 0 | 7, 4 => 3 | 7, 5 => 4
  | 8, 0 => 1 | 8, 1 => 2 | 8, 2 => 4 | 8, 3 => 0 | 8, 4 => 3 | 8, 5 => 5
  | 9, 0 => 1 | 9, 1 => 2 | 9, 2 => 3 | 9, 3 => 0 | 9, 4 => 4 | 9, 5 => 5
  | 10, 0 => 0 | 10, 1 => 4 | 10, 2 => 5 | 10, 3 => 1 | 10, 4 => 2 | 10, 5 => 3
  | 11, 0 => 0 | 11, 1 => 3 | 11, 2 => 5 | 11, 3 => 1 | 11, 4 => 2 | 11, 5 => 4
  | 12, 0 => 0 | 12, 1 => 3 | 12, 2 => 4 | 12, 3 => 1 | 12, 4 => 2 | 12, 5 => 5
  | 13, 0 => 0 | 13, 1 => 2 | 13, 2 => 5 | 13, 3 => 1 | 13, 4 => 3 | 13, 5 => 4
  | 14, 0 => 0 | 14, 1 => 2 | 14, 2 => 4 | 14, 3 => 1 | 14, 4 => 3 | 14, 5 => 5
  | 15, 0 => 0 | 15, 1 => 2 | 15, 2 => 3 | 15, 3 => 1 | 15, 4 => 4 | 15, 5 => 5
  | 16, 0 => 0 | 16, 1 => 1 | 16, 2 => 5 | 16, 3 => 2 | 16, 4 => 3 | 16, 5 => 4
  | 17, 0 => 0 | 17, 1 => 1 | 17, 2 => 4 | 17, 3 => 2 | 17, 4 => 3 | 17, 5 => 5
  | 18, 0 => 0 | 18, 1 => 1 | 18, 2 => 3 | 18, 3 => 2 | 18, 4 => 4 | 18, 5 => 5
  | 19, 0 => 0 | 19, 1 => 1 | 19, 2 => 2 | 19, 3 => 3 | 19, 4 => 4 | 19, 5 => 5
  | _, _ => 0

/-- Auxiliary def `subset33InvFn`. -/
def subset33InvFn (k : Fin 20) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 2
  | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 1 | 1, 5 => 2
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 5 | 2, 5 => 2
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 2 | 3, 5 => 5
  | 4, 0 => 3 | 4, 1 => 0 | 4, 2 => 4 | 4, 3 => 5 | 4, 4 => 1 | 4, 5 => 2
  | 5, 0 => 3 | 5, 1 => 0 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 5 | 5, 5 => 2
  | 6, 0 => 3 | 6, 1 => 0 | 6, 2 => 4 | 6, 3 => 1 | 6, 4 => 2 | 6, 5 => 5
  | 7, 0 => 3 | 7, 1 => 0 | 7, 2 => 1 | 7, 3 => 4 | 7, 4 => 5 | 7, 5 => 2
  | 8, 0 => 3 | 8, 1 => 0 | 8, 2 => 1 | 8, 3 => 4 | 8, 4 => 2 | 8, 5 => 5
  | 9, 0 => 3 | 9, 1 => 0 | 9, 2 => 1 | 9, 3 => 2 | 9, 4 => 4 | 9, 5 => 5
  | 10, 0 => 0 | 10, 1 => 3 | 10, 2 => 4 | 10, 3 => 5 | 10, 4 => 1 | 10, 5 => 2
  | 11, 0 => 0 | 11, 1 => 3 | 11, 2 => 4 | 11, 3 => 1 | 11, 4 => 5 | 11, 5 => 2
  | 12, 0 => 0 | 12, 1 => 3 | 12, 2 => 4 | 12, 3 => 1 | 12, 4 => 2 | 12, 5 => 5
  | 13, 0 => 0 | 13, 1 => 3 | 13, 2 => 1 | 13, 3 => 4 | 13, 4 => 5 | 13, 5 => 2
  | 14, 0 => 0 | 14, 1 => 3 | 14, 2 => 1 | 14, 3 => 4 | 14, 4 => 2 | 14, 5 => 5
  | 15, 0 => 0 | 15, 1 => 3 | 15, 2 => 1 | 15, 3 => 2 | 15, 4 => 4 | 15, 5 => 5
  | 16, 0 => 0 | 16, 1 => 1 | 16, 2 => 3 | 16, 3 => 4 | 16, 4 => 5 | 16, 5 => 2
  | 17, 0 => 0 | 17, 1 => 1 | 17, 2 => 3 | 17, 3 => 4 | 17, 4 => 2 | 17, 5 => 5
  | 18, 0 => 0 | 18, 1 => 1 | 18, 2 => 3 | 18, 3 => 2 | 18, 4 => 4 | 18, 5 => 5
  | 19, 0 => 0 | 19, 1 => 1 | 19, 2 => 2 | 19, 3 => 3 | 19, 4 => 4 | 19, 5 => 5
  | _, _ => 0

lemma subset33_left_inv (k : Fin 20) (x : Fin 6) : subset33InvFn k (subset33Fn k x) = x := by
  revert k x; decide

lemma subset33_right_inv (k : Fin 20) (x : Fin 6) : subset33Fn k (subset33InvFn k x) = x := by
  revert k x; decide

/-- Auxiliary def `subset33`. -/
def subset33 (k : Fin 20) : Perm (Fin 6) :=
  ⟨subset33Fn k, subset33InvFn k, subset33_left_inv k, subset33_right_inv k⟩


/-- Build an element of `S_a × S_{6 - a} ⊆ Perm (Fin 6)` for any split `a + b = 6`. -/
def splitPerm {a b : ℕ} (hab : a + b = 6) (σA : Perm (Fin a))
  (σB : Perm (Fin b)) : Perm (Fin 6) where
  toFun k :=
    if h : k.val < a then ⟨(σA ⟨k.val, h⟩).val, by omega⟩
    else ⟨a + (σB ⟨k.val - a, by omega⟩).val, by omega⟩
  invFun k :=
    if h : k.val < a then ⟨(σA.symm ⟨k.val, h⟩).val, by omega⟩
    else ⟨a + (σB.symm ⟨k.val - a, by omega⟩).val, by omega⟩
  left_inv k := by
    by_cases h : k.val < a
    · simp only [dite_eq_left h]
      have h' : (σA ⟨k.val, h⟩).val < a := (σA ⟨k.val, h⟩).isLt
      simp only [dite_eq_left h']
      exact Fin.ext (by simp)
    · simp only [dite_eq_right h]
      have h' : ¬ (a + (σB ⟨k.val - a, by omega⟩).val < a) := by omega
      simp only [dite_eq_right h']
      apply Fin.ext; dsimp
      have hsub : (⟨a + (σB ⟨k.val - a, by omega⟩).val - a, by omega⟩ : Fin b) = σB ⟨k.val - a,
        by omega⟩ := by
        ext; dsimp; omega
      have heq : (σB.symm ⟨a + (σB ⟨k.val - a, by omega⟩).val - a, by omega⟩).val = k.val - a := by
        rw [hsub, Equiv.symm_apply_apply]
      omega
  right_inv k := by
    by_cases h : k.val < a
    · simp only [dite_eq_left h]
      have h' : (σA.symm ⟨k.val, h⟩).val < a := (σA.symm ⟨k.val, h⟩).isLt
      simp only [dite_eq_left h']
      exact Fin.ext (by simp)
    · simp only [dite_eq_right h]
      have h' : ¬ (a + (σB.symm ⟨k.val - a, by omega⟩).val < a) := by omega
      simp only [dite_eq_right h']
      apply Fin.ext; dsimp
      have hsub : (⟨a + (σB.symm ⟨k.val - a, by omega⟩).val - a,
        by omega⟩ : Fin b) = σB.symm ⟨k.val - a, by omega⟩ := by
        ext; dsimp; omega
      have heq : (σB ⟨a + (σB.symm ⟨k.val - a, by omega⟩).val - a, by omega⟩).val = k.val - a := by
        rw [hsub, Equiv.apply_symm_apply]
      omega

lemma isSplitPerm_splitPerm {a b : ℕ} (hab : a + b = 6) (σA : Perm (Fin a)) (σB : Perm (Fin b)) :
    IsSplitPerm a (splitPerm hab σA σB) := by
  intro k
  by_cases h : k.val < a
  · simp [splitPerm, h, (σA ⟨k.val, h⟩).isLt]
  · simp only [splitPerm, Equiv.coe_fn_mk, dite_eq_right h]
    constructor <;> intro h' <;> omega

lemma splitPerm_symm {a b : ℕ} (hab : a + b = 6) (σA : Perm (Fin a)) (σB : Perm (Fin b)) :
    (splitPerm hab σA σB).symm = splitPerm hab σA.symm σB.symm := rfl

lemma splitPerm_injective {a b : ℕ} (hab : a + b = 6) :
    Function.Injective (fun p : Perm (Fin a) × Perm (Fin b) => splitPerm hab p.1 p.2) := by
  rintro ⟨σA, σB⟩ ⟨τA, τB⟩ hEq
  have hA : σA = τA := by
    refine Equiv.ext fun x => ?_
    have h := congr_arg (fun π : Perm (Fin 6) => (π ⟨x.val, by omega⟩).val) hEq
    exact Fin.ext (by simpa [splitPerm, x.isLt] using h)
  have hB : σB = τB := by
    refine Equiv.ext fun y => ?_
    have h := congr_arg (fun π : Perm (Fin 6) => (π ⟨a + y.val, by omega⟩).val) hEq
    have hnot : ¬ (a + y.val < a) := by omega
    simp only [splitPerm, Equiv.coe_fn_mk, dite_eq_right hnot] at h
    have hsub : (⟨a + y.val - a, by omega⟩ : Fin b) = y := Fin.ext (by dsimp; omega)
    rw [hsub] at h
    exact Fin.ext (by omega)
  exact Prod.ext hA hB

/-- Bitmask identifying the image of the bent indices `{j | a ≤ j}` under `π ∈ Perm (Fin 6)`. -/
def bentMask (a : ℕ) (π : Perm (Fin 6)) : ℕ :=
  ∑ j : Fin 6, if a ≤ j.val then 2 ^ (π j).val else 0

lemma bentMask_mul_splitPerm {a : ℕ} (π σ : Perm (Fin 6)) (hσ : IsSplitPerm a σ) :
    bentMask a (π * σ) = bentMask a π := by
  unfold bentMask
  have hiff : ∀ j : Fin 6, a ≤ j.val ↔ a ≤ (σ j).val := fun j => by
    have := hσ j; omega
  trans (∑ j : Fin 6, if a ≤ (σ j).val then 2 ^ (π (σ j)).val else 0)
  · refine Finset.sum_congr rfl fun j _ => by simp only [Perm.mul_apply, hiff j]
  exact Equiv.sum_comp σ (fun j => if a ≤ j.val then 2 ^ (π j).val else 0)

lemma subset51_bentMask_inj : ∀ k l : Fin 6,
    (sum6 fun j => if 5 ≤ j.val then 2 ^ (subset51Fn k j).val else 0) =
    (sum6 fun j => if 5 ≤ j.val then 2 ^ (subset51Fn l j).val else 0) → k = l := by
  decide

lemma subset42_bentMask_inj : ∀ k l : Fin 15,
    (sum6 fun j => if 4 ≤ j.val then 2 ^ (subset42Fn k j).val else 0) =
    (sum6 fun j => if 4 ≤ j.val then 2 ^ (subset42Fn l j).val else 0) → k = l := by
  decide

lemma subset33_bentMask_inj : ∀ k l : Fin 20,
    (sum6 fun j => if 3 ≤ j.val then 2 ^ (subset33Fn k j).val else 0) =
    (sum6 fun j => if 3 ≤ j.val then 2 ^ (subset33Fn l j).val else 0) → k = l := by
  decide

/-- Auxiliary def `perm6Decomp51`. -/
noncomputable def perm6Decomp51 : (Perm (Fin 5) × Perm (Fin 1)) × Fin 6 ≃ Perm (Fin 6) :=
  Equiv.ofBijective
    (fun p => subset51 p.2 * splitPerm (by omega : 5 + 1 = 6) p.1.1 p.1.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨p1, k⟩ ⟨p2, l⟩ hEq
      have hm := congr_arg (bentMask 5) hEq
      rw [bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _),
          bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _)] at hm
      simp only [bentMask, ← sum6_eq] at hm
      have hkl : k = l := subset51_bentMask_inj k l hm
      subst hkl
      exact Prod.ext (splitPerm_injective _ (mul_left_cancel hEq)) rfl, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide⟩)

/-- Auxiliary def `perm6Decomp42`. -/
noncomputable def perm6Decomp42 : (Perm (Fin 4) × Perm (Fin 2)) × Fin 15 ≃ Perm (Fin 6) :=
  Equiv.ofBijective
    (fun p => subset42 p.2 * splitPerm (by omega : 4 + 2 = 6) p.1.1 p.1.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨p1, k⟩ ⟨p2, l⟩ hEq
      have hm := congr_arg (bentMask 4) hEq
      rw [bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _),
          bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _)] at hm
      simp only [bentMask, ← sum6_eq] at hm
      have hkl : k = l := subset42_bentMask_inj k l hm
      subst hkl
      exact Prod.ext (splitPerm_injective _ (mul_left_cancel hEq)) rfl, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide⟩)

/-- Auxiliary def `perm6Decomp33`. -/
noncomputable def perm6Decomp33 : (Perm (Fin 3) × Perm (Fin 3)) × Fin 20 ≃ Perm (Fin 6) :=
  Equiv.ofBijective
    (fun p => subset33 p.2 * splitPerm (by omega : 3 + 3 = 6) p.1.1 p.1.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨p1, k⟩ ⟨p2, l⟩ hEq
      have hm := congr_arg (bentMask 3) hEq
      rw [bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _),
          bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _)] at hm
      simp only [bentMask, ← sum6_eq] at hm
      have hkl : k = l := subset33_bentMask_inj k l hm
      subst hkl
      exact Prod.ext (splitPerm_injective _ (mul_left_cancel hEq)) rfl, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide⟩)

/-- Weighted 41-subset sum `10 * ∑_6 q51 + 4 * ∑_15 q42 + 3 * ∑_20 q33` (`= avgS6 M / 12`). -/
def avg41 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  10 * (∑ k : Fin 6, q51 (conjPerm (subset51 k) M)) +
  4 * (∑ k : Fin 15, q42 (conjPerm (subset42 k) M)) +
  3 * (∑ k : Fin 20, q33 (conjPerm (subset33 k) M))

/-- Full 720-element pure `S_6`-conjugation sum `∑_{π ∈ S_6} (q51 + q42 + q33)(P_π M P_πᵀ)`. -/
def avgS6 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  ∑ π : Perm (Fin 6), (q51 (conjPerm π M) + q42 (conjPerm π M) + q33 (conjPerm π M))

lemma sumS6_q51_eq (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (∑ π : Perm (Fin 6), q51 (conjPerm π M)) = 120 * ∑ k : Fin 6,
      q51 (conjPerm (subset51 k) M) := by
  rw [← Equiv.sum_comp perm6Decomp51, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ p : Perm (Fin 5) × Perm (Fin 1),
      q51 (conjPerm (perm6Decomp51 (p, k)) M) = q51 (conjPerm (subset51 k) M) := by
    rintro ⟨σA, σB⟩
    change q51 (conjPerm (subset51 k * splitPerm (by omega : 5 + 1 = 6) σA σB) M) = _
    rw [← conjPerm_mul]
    exact q51_inv _ (isSplitPerm_splitPerm _ _ _) (isSplitPerm_splitPerm _ _ _)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Perm (Fin 5) × Perm (Fin 1)) = 120 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hc, nsmul_eq_mul]; norm_num

lemma sumS6_q42_eq (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (∑ π : Perm (Fin 6), q42 (conjPerm π M)) = 48 * ∑ k : Fin 15,
      q42 (conjPerm (subset42 k) M) := by
  rw [← Equiv.sum_comp perm6Decomp42, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ p : Perm (Fin 4) × Perm (Fin 2),
      q42 (conjPerm (perm6Decomp42 (p, k)) M) = q42 (conjPerm (subset42 k) M) := by
    rintro ⟨σA, σB⟩
    change q42 (conjPerm (subset42 k * splitPerm (by omega : 4 + 2 = 6) σA σB) M) = _
    rw [← conjPerm_mul]
    exact q42_inv _ (isSplitPerm_splitPerm _ _ _) (isSplitPerm_splitPerm _ _ _)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Perm (Fin 4) × Perm (Fin 2)) = 48 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hc, nsmul_eq_mul]; norm_num

lemma sumS6_q33_eq (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (∑ π : Perm (Fin 6), q33 (conjPerm π M)) = 36 * ∑ k : Fin 20,
      q33 (conjPerm (subset33 k) M) := by
  rw [← Equiv.sum_comp perm6Decomp33, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ p : Perm (Fin 3) × Perm (Fin 3),
      q33 (conjPerm (perm6Decomp33 (p, k)) M) = q33 (conjPerm (subset33 k) M) := by
    rintro ⟨σA, σB⟩
    change q33 (conjPerm (subset33 k * splitPerm (by omega : 3 + 3 = 6) σA σB) M) = _
    rw [← conjPerm_mul]
    exact q33_inv _ (isSplitPerm_splitPerm _ _ _) (isSplitPerm_splitPerm _ _ _)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Perm (Fin 3) × Perm (Fin 3)) = 36 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hc, nsmul_eq_mul]; norm_num

/-- Exact coset relation: `avgS6 M = 12 * avg41 M`. -/
theorem avgS6_eq_twelve_mul_avg41 (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avgS6 M = 12 * avg41 M := by
  unfold avgS6 avg41
  simp only [Finset.sum_add_distrib, sumS6_q51_eq, sumS6_q42_eq, sumS6_q33_eq]
  ring

theorem avgS6_conjPerm (τ : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avgS6 (conjPerm τ M) = avgS6 M := by
  unfold avgS6
  simp_rw [conjPerm_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun π => q51 (conjPerm π M) + q42 (conjPerm π M) + q33 (conjPerm π M))

theorem avg41_conjPerm (τ : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avg41 (conjPerm τ M) = avg41 M := by
  have h := avgS6_conjPerm τ M
  rw [avgS6_eq_twelve_mul_avg41, avgS6_eq_twelve_mul_avg41] at h
  omega

theorem avg41_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avg41 Mᵀ = avg41 M := by
  unfold avg41
  have h51 : ∀ k : Fin 6, q51 (conjPerm (subset51 k) Mᵀ) =
    q51 (conjPerm (subset51 k) M) := fun k => by
    rw [← conjPerm_transpose, q51_transpose]
  have h42 : ∀ k : Fin 15, q42 (conjPerm (subset42 k) Mᵀ) =
    q42 (conjPerm (subset42 k) M) := fun k => by
    rw [← conjPerm_transpose, q42_transpose]
  have h33 : ∀ k : Fin 20, q33 (conjPerm (subset33 k) Mᵀ) =
    q33 (conjPerm (subset33 k) M) := fun k => by
    rw [← conjPerm_transpose, q33_transpose]
  simp_rw [h51, h42, h33]

/-! ## Section 4: Fast Flat-`ℕ` Kernel Evaluator (`avg41Fast`) & All 387 Orbit Representatives -/

/-- Flat 6-vector of naturals for O(1) memoized kernel reduction (zero `Fin` proof overhead). -/
structure V6 where
  /-- Field `x0`. -/
  x0 : ℕ
  /-- Field `x1`. -/
  x1 : ℕ
  /-- Field `x2`. -/
  x2 : ℕ
  /-- Field `x3`. -/
  x3 : ℕ
  /-- Field `x4`. -/
  x4 : ℕ
  /-- Field `x5`. -/
  x5 : ℕ
/-- Flat 6×6 matrix of naturals. -/
structure M6 where
  /-- Field `r0`. -/
  r0 : V6
  /-- Field `r1`. -/
  r1 : V6
  /-- Field `r2`. -/
  r2 : V6
  /-- Field `r3`. -/
  r3 : V6
  /-- Field `r4`. -/
  r4 : V6
  /-- Field `r5`. -/
  r5 : V6
/-- Construct a 6-tuple `V6` from a 21-row index table entry. -/
@[inline] def V6.ofRow21 (r : Fin 21) : V6 :=
  match r.val with
  | 0 => ⟨2,0,0,0,0,0⟩ | 1 => ⟨0,2,0,0,0,0⟩ | 2 => ⟨0,0,2,0,0,0⟩
  | 3 => ⟨0,0,0,2,0,0⟩ | 4 => ⟨0,0,0,0,2,0⟩ | 5 => ⟨0,0,0,0,0,2⟩
  | 6 => ⟨1,1,0,0,0,0⟩ | 7 => ⟨1,0,1,0,0,0⟩ | 8 => ⟨1,0,0,1,0,0⟩
  | 9 => ⟨1,0,0,0,1,0⟩ | 10 => ⟨1,0,0,0,0,1⟩
  | 11 => ⟨0,1,1,0,0,0⟩ | 12 => ⟨0,1,0,1,0,0⟩ | 13 => ⟨0,1,0,0,1,0⟩ | 14 => ⟨0,1,0,0,0,1⟩
  | 15 => ⟨0,0,1,1,0,0⟩ | 16 => ⟨0,0,1,0,1,0⟩ | 17 => ⟨0,0,1,0,0,1⟩
  | 18 => ⟨0,0,0,1,1,0⟩ | 19 => ⟨0,0,0,1,0,1⟩ | _ => ⟨0,0,0,0,1,1⟩
/-- Read the `i`-th entry of a 6-tuple `V6`. -/
@[inline] def V6.get (v : V6) (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | 4 => v.x4 | _ => v.x5

/-- Read the `(i, j)` entry of a 6x6 matrix `M6`. -/
@[inline] def M6.get (M : M6) (i j : Fin 6) : ℕ :=
  match i.val with
  | 0 => M.r0.get j | 1 => M.r1.get j | 2 => M.r2.get j
  | 3 => M.r3.get j | 4 => M.r4.get j | _ => M.r5.get j

/-- Construct a 6x6 matrix `M6` from a `Row6` tuple of six row indices. -/
@[inline] def M6.ofRows6 (r0 r1 r2 r3 r4 r5 : Fin 21) : M6 :=
  ⟨V6.ofRow21 r0, V6.ofRow21 r1, V6.ofRow21 r2, V6.ofRow21 r3, V6.ofRow21 r4, V6.ofRow21 r5⟩

lemma V6_ofRow21_get (r : Fin 21) (j : Fin 6) : (V6.ofRow21 r).get j = row21 r j := by
  revert r j; decide

lemma M6_ofRows6_get (r0 r1 r2 r3 r4 r5 : Fin 21) (i j : Fin 6) :
    (M6.ofRows6 r0 r1 r2 r3 r4 r5).get i j = matOfRows6 r0 r1 r2 r3 r4 r5 i j := by
  fin_cases i <;> simp [M6.ofRows6, M6.get, matOfRows6, V6_ofRow21_get]

/-- Transpose of a 6x6 matrix `M6`. -/
@[inline] def M6.transp (M : M6) : M6 :=
  ⟨⟨M.r0.x0, M.r1.x0, M.r2.x0, M.r3.x0, M.r4.x0, M.r5.x0⟩,
   ⟨M.r0.x1, M.r1.x1, M.r2.x1, M.r3.x1, M.r4.x1, M.r5.x1⟩,
   ⟨M.r0.x2, M.r1.x2, M.r2.x2, M.r3.x2, M.r4.x2, M.r5.x2⟩,
   ⟨M.r0.x3, M.r1.x3, M.r2.x3, M.r3.x3, M.r4.x3, M.r5.x3⟩,
   ⟨M.r0.x4, M.r1.x4, M.r2.x4, M.r3.x4, M.r4.x4, M.r5.x4⟩,
   ⟨M.r0.x5, M.r1.x5, M.r2.x5, M.r3.x5, M.r4.x5, M.r5.x5⟩⟩

/-- Extract the `i`-th row of a 6x6 matrix `M6`. -/
@[inline] def M6.row (M : M6) (i : Fin 6) : V6 :=
  match i.val with
  | 0 => M.r0 | 1 => M.r1 | 2 => M.r2 | 3 => M.r3 | 4 => M.r4 | _ => M.r5

lemma M6_row_get (M : M6) (i j : Fin 6) : (M.row i).get j = M.get i j := by
  fin_cases i <;> rfl

/-- Conjugate a 6x6 matrix `M6` by a permutation function on `Fin 6`. -/
@[inline] def M6.conjFn (p : Fin 6 → Fin 6) (M : M6) : M6 :=
  let row := fun i =>
    let r := M.row (p i)
    V6.mk (r.get (p 0)) (r.get (p 1)) (r.get (p 2)) (r.get (p 3)) (r.get (p 4)) (r.get (p 5))
  ⟨row 0, row 1, row 2, row 3, row 4, row 5⟩

lemma M6_transp_get (M : M6) (i j : Fin 6) : M.transp.get i j = M.get j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma M6_conjFn_get (p : Fin 6 → Fin 6) (M : M6) (i j : Fin 6) :
    (M.conjFn p).get i j = M.get (p i) (p j) := by
  rw [← M6_row_get, ← M6_row_get]
  fin_cases i <;> fin_cases j <;> rfl

/-- Fast flat `crossCap` directly on `M6` for `a ∈ {5, 4, 3}`. -/
def crossCapFast (a : ℕ) (M : M6) : ℕ :=
  match a with
  | 5 => (M.r0.x5 + M.r1.x5 + M.r2.x5 + M.r3.x5 + M.r4.x5) +
         (M.r5.x0 + M.r5.x1 + M.r5.x2 + M.r5.x3 + M.r5.x4)
  | 4 => (M.r0.x4 + M.r0.x5 + M.r1.x4 + M.r1.x5 + M.r2.x4 + M.r2.x5 + M.r3.x4 + M.r3.x5) +
         (M.r4.x0 + M.r4.x1 + M.r4.x2 + M.r4.x3 + M.r5.x0 + M.r5.x1 + M.r5.x2 + M.r5.x3)
  | 3 => (M.r0.x3 + M.r0.x4 + M.r0.x5 + M.r1.x3 + M.r1.x4 + M.r1.x5 + M.r2.x3 + M.r2.x4 + M.r2.x5) +
         (M.r3.x0 + M.r3.x1 + M.r3.x2 + M.r4.x0 + M.r4.x1 + M.r4.x2 + M.r5.x0 + M.r5.x1 + M.r5.x2)
  | _ => 0

lemma crossCapFast_eq_5 (M : M6) : crossCapFast 5 M = crossCap 5 M.get := by
  rcases M with ⟨⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩,
  ⟨_,_,_,_,_,_⟩⟩
  simp [crossCapFast, crossCap, sum6, M6.get, V6.get]

lemma crossCapFast_eq_4 (M : M6) : crossCapFast 4 M = crossCap 4 M.get := by
  rcases M with ⟨⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩,
  ⟨_,_,_,_,_,_⟩⟩
  simp [crossCapFast, crossCap, sum6, M6.get, V6.get]; ring

lemma crossCapFast_eq_3 (M : M6) : crossCapFast 3 M = crossCap 3 M.get := by
  rcases M with ⟨⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩,
  ⟨_,_,_,_,_,_⟩⟩
  simp [crossCapFast, crossCap, sum6, M6.get, V6.get]; ring

/-- Memoized flat `halfKey` on `M6` using symmetric Gram entries `g00..g55` and 56-term `Tr(G^3)`
    for `a = 4`. -/
def halfKeyFast (a : ℕ) (M : M6) : ℕ :=
  let c0 := if 0 < a then 1 else 3
  let c1 := if 1 < a then 1 else 3
  let c2 := if 2 < a then 1 else 3
  let c3 := if 3 < a then 1 else 3
  let c4 := if 4 < a then 1 else 3
  let c5 := if 5 < a then 1 else 3
  let vOf := fun (ci : ℕ) (r : V6) =>
    ci + 5 * (r.x0 * (c0 + 7 * r.x0) + r.x1 * (c1 + 7 * r.x1) + r.x2 * (c2 + 7 * r.x2) +
              r.x3 * (c3 + 7 * r.x3) + r.x4 * (c4 + 7 * r.x4) + r.x5 * (c5 + 7 * r.x5))
  let v0 := vOf c0 M.r0; let v1 := vOf c1 M.r1; let v2 := vOf c2 M.r2
  let v3 := vOf c3 M.r3; let v4 := vOf c4 M.r4; let v5 := vOf c5 M.r5
  let wOf := fun (ci : ℕ) (r : V6) =>
    V6.mk (r.x0 * (ci * c0 + 2 * r.x0)) (r.x1 * (ci * c1 + 2 * r.x1)) (r.x2 * (ci * c2 + 2 * r.x2))
          (r.x3 * (ci * c3 + 2 * r.x3)) (r.x4 * (ci * c4 + 2 * r.x4)) (r.x5 * (ci * c5 + 2 * r.x5))
  let w0 := wOf c0 M.r0; let w1 := wOf c1 M.r1; let w2 := wOf c2 M.r2
  let w3 := wOf c3 M.r3; let w4 := wOf c4 M.r4; let w5 := wOf c5 M.r5
  let dot := fun (u v : V6) =>
    u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 + u.x4 * v.x4 + u.x5 * v.x5
  let g00 := dot w0 w0; let g01 := dot w0 w1; let g02 := dot w0 w2
  let g03 := dot w0 w3; let g04 := dot w0 w4; let g05 := dot w0 w5
  let g11 := dot w1 w1; let g12 := dot w1 w2; let g13 := dot w1 w3
  let g14 := dot w1 w4; let g15 := dot w1 w5
  let g22 := dot w2 w2; let g23 := dot w2 w3; let g24 := dot w2 w4; let g25 := dot w2 w5
  let g33 := dot w3 w3; let g34 := dot w3 w4; let g35 := dot w3 w5
  let g44 := dot w4 w4; let g45 := dot w4 w5; let g55 := dot w5 w5
  let g1_0 := c0*g00 + c1*g01 + c2*g02 + c3*g03 + c4*g04 + c5*g05
  let g1_1 := c0*g01 + c1*g11 + c2*g12 + c3*g13 + c4*g14 + c5*g15
  let g1_2 := c0*g02 + c1*g12 + c2*g22 + c3*g23 + c4*g24 + c5*g25
  let g1_3 := c0*g03 + c1*g13 + c2*g23 + c3*g33 + c4*g34 + c5*g35
  let g1_4 := c0*g04 + c1*g14 + c2*g24 + c3*g34 + c4*g44 + c5*g45
  let g1_5 := c0*g05 + c1*g15 + c2*g25 + c3*g35 + c4*g45 + c5*g55
  let g2_0 := v0*g00 + v1*g01 + v2*g02 + v3*g03 + v4*g04 + v5*g05
  let g2_1 := v0*g01 + v1*g11 + v2*g12 + v3*g13 + v4*g14 + v5*g15
  let g2_2 := v0*g02 + v1*g12 + v2*g22 + v3*g23 + v4*g24 + v5*g25
  let g2_3 := v0*g03 + v1*g13 + v2*g23 + v3*g33 + v4*g34 + v5*g35
  let g2_4 := v0*g04 + v1*g14 + v2*g24 + v3*g34 + v4*g44 + v5*g45
  let g2_5 := v0*g05 + v1*g15 + v2*g25 + v3*g35 + v4*g45 + v5*g55
  let f1 := (c0*v0*v0 + c1*v1*v1 + c2*v2*v2 + c3*v3*v3 + c4*v4*v4 + c5*v5*v5) % keyMod
  let f2 := (g1_0*g1_0 + g1_1*g1_1 + g1_2*g1_2 + g1_3*g1_3 + g1_4*g1_4 + g1_5*g1_5) % keyMod
  let f3 := (c0*g2_0 + c1*g2_1 + c2*g2_2 + c3*g2_3 + c4*g2_4 + c5*g2_5) % keyMod
  let f4 := (g2_0*g2_0 + g2_1*g2_1 + g2_2*g2_2 + g2_3*g2_3 + g2_4*g2_4 + g2_5*g2_5) % keyMod
  let f5 := (g00*g00 + g11*g11 + g22*g22 + g33*g33 + g44*g44 + g55*g55 +
             2 * (g01*g01 + g02*g02 + g03*g03 + g04*g04 + g05*g05 +
                  g12*g12 + g13*g13 + g14*g14 + g15*g15 +
                  g23*g23 + g24*g24 + g25*g25 +
                  g34*g34 + g35*g35 + g45*g45)) % keyMod
  let f6 := (c0*c0*g00*g00 + c1*c1*g11*g11 + c2*c2*g22*g22 +
             c3*c3*g33*g33 + c4*c4*g44*g44 + c5*c5*g55*g55 +
             2 * (c0*c1*g01*g01 + c0*c2*g02*g02 + c0*c3*g03*g03 + c0*c4*g04*g04 + c0*c5*g05*g05 +
                  c1*c2*g12*g12 + c1*c3*g13*g13 + c1*c4*g14*g14 + c1*c5*g15*g15 +
                  c2*c3*g23*g23 + c2*c4*g24*g24 + c2*c5*g25*g25 +
                  c3*c4*g34*g34 + c3*c5*g35*g35 + c4*c5*g45*g45)) % keyMod
  let tr3 :=
    if a == 4 then
      let d3 := g00*g00*g00 + g11*g11*g11 + g22*g22*g22 + g33*g33*g33 + g44*g44*g44 + g55*g55*g55
      let p2 :=
        g00*(g01*g01 + g02*g02 + g03*g03 + g04*g04 + g05*g05) +
        g11*(g01*g01 + g12*g12 + g13*g13 + g14*g14 + g15*g15) +
        g22*(g02*g02 + g12*g12 + g23*g23 + g24*g24 + g25*g25) +
        g33*(g03*g03 + g13*g13 + g23*g23 + g34*g34 + g35*g35) +
        g44*(g04*g04 + g14*g14 + g24*g24 + g34*g34 + g45*g45) +
        g55*(g05*g05 + g15*g15 + g25*g25 + g35*g35 + g45*g45)
      let t3 :=
        g01*g12*g02 + g01*g13*g03 + g01*g14*g04 + g01*g15*g05 +
        g02*g23*g03 + g02*g24*g04 + g02*g25*g05 +
        g03*g34*g04 + g03*g35*g05 + g04*g45*g05 +
        g12*g23*g13 + g12*g24*g14 + g12*g25*g15 +
        g13*g34*g14 + g13*g35*g15 + g14*g45*g15 +
        g23*g34*g24 + g23*g35*g25 + g24*g45*g25 + g34*g45*g35
      (d3 + 3 * p2 + 6 * t3) % keyMod
    else 0
  (f1 + 1000003 * f2 + 1000033 * f3 + 1000037 * f4 + 1000039 * f5 + 1000081 * f6 + 1000099 * tr3) %
  keyMod

lemma symm_tr3_eq (g : Fin 6 → Fin 6 → ℕ) (hsym : ∀ i j, g j i = g i j) :
    (sum6 fun i => sum6 fun j => sum6 fun k => g i j * g j k * g k i) =
    (g 0 0*g 0 0*g 0 0 + g 1 1*g 1 1*g 1 1 + g 2 2*g 2 2*g 2 2 +
     g 3 3*g 3 3*g 3 3 + g 4 4*g 4 4*g 4 4 + g 5 5*g 5 5*g 5 5) +
    3 * (g 0 0*(g 0 1*g 0 1 + g 0 2*g 0 2 + g 0 3*g 0 3 + g 0 4*g 0 4 + g 0 5*g 0 5) +
         g 1 1*(g 0 1*g 0 1 + g 1 2*g 1 2 + g 1 3*g 1 3 + g 1 4*g 1 4 + g 1 5*g 1 5) +
         g 2 2*(g 0 2*g 0 2 + g 1 2*g 1 2 + g 2 3*g 2 3 + g 2 4*g 2 4 + g 2 5*g 2 5) +
         g 3 3*(g 0 3*g 0 3 + g 1 3*g 1 3 + g 2 3*g 2 3 + g 3 4*g 3 4 + g 3 5*g 3 5) +
         g 4 4*(g 0 4*g 0 4 + g 1 4*g 1 4 + g 2 4*g 2 4 + g 3 4*g 3 4 + g 4 5*g 4 5) +
         g 5 5*(g 0 5*g 0 5 + g 1 5*g 1 5 + g 2 5*g 2 5 + g 3 5*g 3 5 + g 4 5*g 4 5)) +
    6 * (g 0 1*g 1 2*g 0 2 + g 0 1*g 1 3*g 0 3 + g 0 1*g 1 4*g 0 4 + g 0 1*g 1 5*g 0 5 +
         g 0 2*g 2 3*g 0 3 + g 0 2*g 2 4*g 0 4 + g 0 2*g 2 5*g 0 5 +
         g 0 3*g 3 4*g 0 4 + g 0 3*g 3 5*g 0 5 + g 0 4*g 4 5*g 0 5 +
         g 1 2*g 2 3*g 1 3 + g 1 2*g 2 4*g 1 4 + g 1 2*g 2 5*g 1 5 +
         g 1 3*g 3 4*g 1 4 + g 1 3*g 3 5*g 1 5 + g 1 4*g 4 5*g 1 5 +
         g 2 3*g 3 4*g 2 4 + g 2 3*g 3 5*g 2 5 + g 2 4*g 4 5*g 2 5 + g 3 4*g 4 5*g 3 5) := by
  simp only [sum6]
  have h10 := hsym 0 1; have h20 := hsym 0 2; have h30 := hsym 0 3
  have h40 := hsym 0 4; have h50 := hsym 0 5
  have h21 := hsym 1 2; have h31 := hsym 1 3; have h41 := hsym 1 4; have h51 := hsym 1 5
  have h32 := hsym 2 3; have h42 := hsym 2 4; have h52 := hsym 2 5
  have h43 := hsym 3 4; have h53 := hsym 3 5; have h54 := hsym 4 5
  rw [h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54]
  ring

lemma hk_G_symm (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i j : Fin 6) :
    hkG a M j i = hkG a M i j := by
  simp only [hkG, sum6_eq]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma halfKeyFast_eq (a : ℕ) (M : M6) : halfKeyFast a M = halfKey a M.get := by
  unfold halfKeyFast halfKey
  have hsym := hk_G_symm a M.get
  have hv : ∀ i : Fin 6, hkV a M.get i =
      colorA a i + 5 * (M.get i 0 * (colorA a 0 + 7 * M.get i 0) +
        M.get i 1 * (colorA a 1 + 7 * M.get i 1) + M.get i 2 * (colorA a 2 + 7 * M.get i 2) +
        M.get i 3 * (colorA a 3 + 7 * M.get i 3) + M.get i 4 * (colorA a 4 + 7 * M.get i 4) +
        M.get i 5 * (colorA a 5 + 7 * M.get i 5)) := fun _ => rfl
  have hG : ∀ i j : Fin 6, hkG a M.get i j =
      hkW a M.get i 0 * hkW a M.get j 0 + hkW a M.get i 1 * hkW a M.get j 1 +
      hkW a M.get i 2 * hkW a M.get j 2 + hkW a M.get i 3 * hkW a M.get j 3 +
      hkW a M.get i 4 * hkW a M.get j 4 + hkW a M.get i 5 * hkW a M.get j 5 := fun _ _ => rfl
  -- Abstract out `g i j = hkG a M.get i j`, `v i = hkV a M.get i`, `c i = colorA a i`
  have hg1_eq : ∀ i : Fin 6, hkG1 a M.get i =
      colorA a 0 * hkG a M.get i 0 + colorA a 1 * hkG a M.get i 1 +
      colorA a 2 * hkG a M.get i 2 + colorA a 3 * hkG a M.get i 3 +
      colorA a 4 * hkG a M.get i 4 + colorA a 5 * hkG a M.get i 5 := fun _ => rfl
  have hg2_eq : ∀ i : Fin 6, hkG2 a M.get i =
      hkV a M.get 0 * hkG a M.get i 0 + hkV a M.get 1 * hkG a M.get i 1 +
      hkV a M.get 2 * hkG a M.get i 2 + hkV a M.get 3 * hkG a M.get i 3 +
      hkV a M.get 4 * hkG a M.get i 4 + hkV a M.get 5 * hkG a M.get i 5 := fun _ => rfl
  -- Prove each of the 7 pieces matches!
  have htr3 := symm_tr3_eq (hkG a M.get) hsym
  have hf5 : (sum6 fun i => sum6 fun j => hkG a M.get i j * hkG a M.get i j) =
      hkG a M.get 0 0 * hkG a M.get 0 0 + hkG a M.get 1 1 * hkG a M.get 1 1 +
      hkG a M.get 2 2 * hkG a M.get 2 2 + hkG a M.get 3 3 * hkG a M.get 3 3 +
      hkG a M.get 4 4 * hkG a M.get 4 4 + hkG a M.get 5 5 * hkG a M.get 5 5 +
      2 * (hkG a M.get 0 1 * hkG a M.get 0 1 + hkG a M.get 0 2 * hkG a M.get 0 2 +
           hkG a M.get 0 3 * hkG a M.get 0 3 + hkG a M.get 0 4 * hkG a M.get 0 4 +
           hkG a M.get 0 5 * hkG a M.get 0 5 + hkG a M.get 1 2 * hkG a M.get 1 2 +
           hkG a M.get 1 3 * hkG a M.get 1 3 + hkG a M.get 1 4 * hkG a M.get 1 4 +
           hkG a M.get 1 5 * hkG a M.get 1 5 + hkG a M.get 2 3 * hkG a M.get 2 3 +
           hkG a M.get 2 4 * hkG a M.get 2 4 + hkG a M.get 2 5 * hkG a M.get 2 5 +
           hkG a M.get 3 4 * hkG a M.get 3 4 + hkG a M.get 3 5 * hkG a M.get 3 5 +
           hkG a M.get 4 5 * hkG a M.get 4 5) := by
    simp only [sum6]
    rw [hsym 0 1, hsym 0 2, hsym 0 3, hsym 0 4, hsym 0 5, hsym 1 2, hsym 1 3, hsym 1 4, hsym 1 5,
        hsym 2 3, hsym 2 4, hsym 2 5, hsym 3 4, hsym 3 5, hsym 4 5]
    ring
  have hf6 : (sum6 fun i => sum6 fun j => colorA a i * colorA a j * hkG a M.get i j *
    hkG a M.get i j) =
      colorA a 0*colorA a 0*hkG a M.get 0 0*hkG a M.get 0 0 +
      colorA a 1*colorA a 1*hkG a M.get 1 1*hkG a M.get 1 1 +
      colorA a 2*colorA a 2*hkG a M.get 2 2*hkG a M.get 2 2 +
      colorA a 3*colorA a 3*hkG a M.get 3 3*hkG a M.get 3 3 +
      colorA a 4*colorA a 4*hkG a M.get 4 4*hkG a M.get 4 4 +
      colorA a 5*colorA a 5*hkG a M.get 5 5*hkG a M.get 5 5 +
      2 * (colorA a 0*colorA a 1*hkG a M.get 0 1*hkG a M.get 0 1 +
           colorA a 0*colorA a 2*hkG a M.get 0 2*hkG a M.get 0 2 +
           colorA a 0*colorA a 3*hkG a M.get 0 3*hkG a M.get 0 3 +
           colorA a 0*colorA a 4*hkG a M.get 0 4*hkG a M.get 0 4 +
           colorA a 0*colorA a 5*hkG a M.get 0 5*hkG a M.get 0 5 +
           colorA a 1*colorA a 2*hkG a M.get 1 2*hkG a M.get 1 2 +
           colorA a 1*colorA a 3*hkG a M.get 1 3*hkG a M.get 1 3 +
           colorA a 1*colorA a 4*hkG a M.get 1 4*hkG a M.get 1 4 +
           colorA a 1*colorA a 5*hkG a M.get 1 5*hkG a M.get 1 5 +
           colorA a 2*colorA a 3*hkG a M.get 2 3*hkG a M.get 2 3 +
           colorA a 2*colorA a 4*hkG a M.get 2 4*hkG a M.get 2 4 +
           colorA a 2*colorA a 5*hkG a M.get 2 5*hkG a M.get 2 5 +
           colorA a 3*colorA a 4*hkG a M.get 3 4*hkG a M.get 3 4 +
           colorA a 3*colorA a 5*hkG a M.get 3 5*hkG a M.get 3 5 +
           colorA a 4*colorA a 5*hkG a M.get 4 5*hkG a M.get 4 5) := by
    simp only [sum6]
    rw [hsym 0 1, hsym 0 2, hsym 0 3, hsym 0 4, hsym 0 5, hsym 1 2, hsym 1 3, hsym 1 4, hsym 1 5,
        hsym 2 3, hsym 2 4, hsym 2 5, hsym 3 4, hsym 3 5, hsym 4 5]
    ring
  rw [hf5, hf6, htr3]
  simp only [sum6, hg1_eq, hg2_eq,
    hsym 0 1, hsym 0 2, hsym 0 3, hsym 0 4, hsym 0 5, hsym 1 2, hsym 1 3, hsym 1 4, hsym 1 5,
    hsym 2 3, hsym 2 4, hsym 2 5, hsym 3 4, hsym 3 5, hsym 4 5]
  rfl

/-- Auxiliary def `orbitKeyFast`. -/
def orbitKeyFast (a : ℕ) (M : M6) : ℕ :=
  let x := halfKeyFast a M
  let y := halfKeyFast a M.transp
  ((x + y) + 1000117 * ((x * y) % keyMod)) % keyMod

lemma orbitKeyFast_eq (a : ℕ) (M : M6) : orbitKeyFast a M = orbitKey a M.get := by
  have ht : M.transp.get = M.getᵀ := by ext i j; exact M6_transp_get M i j
  simp only [orbitKeyFast, orbitKey, halfKeyFast_eq, ht]

/-- Auxiliary def `q51Fast`. -/
def q51Fast (M : M6) : ℤ :=
  if crossCapFast 5 M = 0 then 0 else q51BST.lookup (orbitKeyFast 5 M)

/-- Auxiliary def `q42Fast`. -/
def q42Fast (M : M6) : ℤ :=
  if crossCapFast 4 M = 0 then 0 else q42BST.lookup (orbitKeyFast 4 M)

/-- Auxiliary def `q33Fast`. -/
def q33Fast (M : M6) : ℤ :=
  if crossCapFast 3 M = 0 then 0 else q33BST.lookup (orbitKeyFast 3 M)

lemma q51Fast_eq (M : M6) : q51Fast M = q51 M.get := by
  simp only [q51Fast, q51, crossCapFast_eq_5, orbitKeyFast_eq]

lemma q42Fast_eq (M : M6) : q42Fast M = q42 M.get := by
  simp only [q42Fast, q42, crossCapFast_eq_4, orbitKeyFast_eq]

lemma q33Fast_eq (M : M6) : q33Fast M = q33 M.get := by
  simp only [q33Fast, q33, crossCapFast_eq_3, orbitKeyFast_eq]

/-- Fast flat-`ℕ` evaluator of `avg41` on `M6` (unrolled over all 6 + 15 + 20 = 41 subsets). -/
def avg41Fast (M : M6) : ℤ :=
  let s51 : ℤ :=
    ((List.finRange 6).map fun k => q51Fast (M.conjFn (subset51Fn k))).sum
  let s42 : ℤ :=
    ((List.finRange 15).map fun k => q42Fast (M.conjFn (subset42Fn k))).sum
  let s33 : ℤ :=
    ((List.finRange 20).map fun k => q33Fast (M.conjFn (subset33Fn k))).sum
  10 * s51 + 4 * s42 + 3 * s33

lemma list_sum_finRange_int {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  rw [Fin.sum_univ_def]

lemma avg41Fast_eq_avg41 (M : M6) : avg41Fast M = avg41 M.get := by
  unfold avg41Fast avg41
  rw [list_sum_finRange_int, list_sum_finRange_int, list_sum_finRange_int]
  have h51 : ∀ k : Fin 6, q51Fast (M.conjFn (subset51Fn k)) =
    q51 (conjPerm (subset51 k) M.get) := fun k => by
    rw [q51Fast_eq]; congr 1; ext i j; exact M6_conjFn_get (subset51Fn k) M i j
  have h42 : ∀ k : Fin 15, q42Fast (M.conjFn (subset42Fn k)) =
    q42 (conjPerm (subset42 k) M.get) := fun k => by
    rw [q42Fast_eq]; congr 1; ext i j; exact M6_conjFn_get (subset42Fn k) M i j
  have h33 : ∀ k : Fin 20, q33Fast (M.conjFn (subset33Fn k)) =
    q33 (conjPerm (subset33 k) M.get) := fun k => by
    rw [q33Fast_eq]; congr 1; ext i j; exact M6_conjFn_get (subset33Fn k) M i j
  simp_rw [h51, h42, h33]

/-! ### Pure-Kernel Verification of All `387 = 45 + 142 + 200` Orbit Representatives & `26/26`
Zero-Cap Orbits -/

/-- List of canonical `(5+1)` channel orbit representatives with zero constant term. -/
def orbitReps51C0 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 1, 2, 3, 4, 5, 0),
  (0, 1, 2, 3, 5, 4, (-416760)),
  (0, 1, 2, 3, 20, 20, 1803432),
  (0, 1, 2, 5, 18, 18, 1129446),
  (0, 1, 2, 18, 18, 5, 0),
  (0, 1, 2, 18, 19, 20, 1083036),
  (0, 1, 2, 19, 20, 18, 1220952),
  (0, 1, 5, 15, 15, 4, 607488),
  (0, 1, 5, 15, 16, 18, 1104180),
  (0, 1, 15, 15, 20, 20, 1188162),
  (0, 1, 15, 16, 18, 5, 0),
  (0, 1, 15, 16, 19, 20, 1016268),
  (0, 1, 15, 17, 20, 18, 1191564),
  (0, 1, 15, 20, 20, 15, 1164672),
  (0, 5, 11, 11, 18, 18, 1095408),
  (0, 5, 11, 12, 15, 4, 836052),
  (0, 5, 11, 12, 16, 18, 1052832),
  (0, 11, 11, 18, 18, 5, 0),
  (0, 11, 11, 18, 19, 20, 992424),
  (0, 11, 11, 19, 20, 18, 1132344),
  (0, 11, 12, 15, 20, 20, 1034808),
  (0, 11, 12, 16, 18, 5, 0),
  (0, 11, 12, 16, 19, 20, 999936),
  (0, 11, 12, 17, 20, 18, 1203012),
  (0, 11, 12, 20, 20, 15, 1207056),
  (0, 11, 14, 18, 19, 16, 1199160),
  (5, 6, 6, 15, 15, 4, 917736),
  (5, 6, 6, 15, 16, 18, 1076664),
  (5, 6, 7, 11, 18, 18, 1093680),
  (5, 6, 7, 12, 15, 4, 958176),
  (5, 6, 7, 12, 16, 18, 1050954),
  (6, 6, 15, 15, 20, 20, 965784),
  (6, 6, 15, 16, 18, 5, 0),
  (6, 6, 15, 16, 19, 20, 953952),
  (6, 6, 15, 17, 20, 18, 1196184),
  (6, 6, 15, 20, 20, 15, 1213752),
  (6, 7, 11, 18, 19, 20, 951024),
  (6, 7, 11, 19, 20, 18, 1175136),
  (6, 7, 12, 15, 20, 20, 939120),
  (6, 7, 12, 16, 18, 5, 0),
  (6, 7, 12, 16, 19, 20, 961854),
  (6, 7, 12, 17, 20, 18, 1195602),
  (6, 7, 12, 20, 20, 15, 1208520),
  (6, 7, 14, 18, 19, 16, 1199142),
  (6, 7, 18, 19, 20, 11, 1206660)
]

private theorem orbitReps51_c0_ok :
    orbitReps51C0.length = 45 ∧
    (orbitReps51C0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q51Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps51C0.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 5 M = 0)).length = 7 ∧
    (orbitReps51C0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 5 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps51`. -/
def orbitReps51 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) :=
  orbitReps51C0

theorem orbitReps51_verified :
    orbitReps51.length = 45 ∧
    (orbitReps51.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q51Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps51.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 5 M = 0)).length = 7 ∧
    (orbitReps51.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 5 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  exact orbitReps51_c0_ok

/-- Auxiliary def `orbitReps42C0`. -/
def orbitReps42C0 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 1, 2, 3, 4, 5, 0),
  (0, 1, 2, 3, 20, 20, 0),
  (0, 1, 2, 4, 3, 5, 40650),
  (0, 1, 2, 4, 19, 19, 295065),
  (0, 1, 2, 18, 5, 18, 511170),
  (0, 1, 2, 18, 19, 20, 313410),
  (0, 1, 2, 20, 18, 19, 788790),
  (0, 1, 4, 5, 2, 3, 223800),
  (0, 1, 4, 5, 15, 15, (-10680)),
  (0, 1, 4, 15, 5, 15, 152280),
  (0, 1, 4, 15, 17, 19, 67440),
  (0, 1, 4, 17, 3, 17, (-20160)),
  (0, 1, 4, 17, 15, 19, 34560),
  (0, 1, 15, 15, 4, 5, 0),
  (0, 1, 15, 15, 20, 20, 0),
  (0, 1, 15, 16, 5, 18, 322500),
  (0, 1, 15, 16, 19, 20, 290640),
  (0, 1, 15, 20, 15, 20, 123075),
  (0, 1, 15, 20, 16, 19, 281490),
  (0, 1, 16, 18, 5, 15, 168900),
  (0, 1, 16, 18, 17, 19, 23280),
  (0, 1, 16, 19, 16, 19, 208020),
  (0, 1, 16, 19, 17, 18, 37620),
  (0, 1, 16, 20, 15, 19, 129900),
  (0, 1, 20, 20, 15, 15, (-172680)),
  (0, 4, 5, 11, 3, 11, (-4560)),
  (0, 4, 5, 11, 12, 15, (-144960)),
  (0, 4, 11, 11, 3, 5, 106590),
  (0, 4, 11, 11, 19, 19, 99750),
  (0, 4, 11, 12, 5, 15, 117960),
  (0, 4, 11, 12, 17, 19, 61440),
  (0, 4, 11, 14, 3, 17, (-56760)),
  (0, 4, 11, 14, 15, 19, 91560),
  (0, 4, 11, 19, 11, 19, (-18120)),
  (0, 4, 11, 19, 12, 17, 58440),
  (0, 4, 14, 14, 15, 15, (-8880)),
  (0, 4, 14, 17, 3, 11, (-238800)),
  (0, 4, 14, 17, 12, 15, (-115920)),
  (0, 11, 11, 18, 5, 18, 243795),
  (0, 11, 11, 18, 19, 20, 176700),
  (0, 11, 11, 20, 18, 19, 133260),
  (0, 11, 12, 15, 4, 5, 0),
  (0, 11, 12, 15, 20, 20, 0),
  (0, 11, 12, 16, 5, 18, 259020),
  (0, 11, 12, 16, 19, 20, 203070)
]

private theorem orbitReps42_c0_ok :
    orbitReps42C0.length = 45 ∧
    (orbitReps42C0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42C0.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 6 ∧
    (orbitReps42C0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps42C1`. -/
def orbitReps42C1 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 11, 12, 20, 15, 20, 91920),
  (0, 11, 12, 20, 16, 19, 162765),
  (0, 11, 13, 18, 5, 15, 171120),
  (0, 11, 13, 18, 17, 19, 22800),
  (0, 11, 13, 19, 16, 19, 162420),
  (0, 11, 13, 19, 17, 18, 89520),
  (0, 11, 13, 20, 15, 19, 124710),
  (0, 11, 18, 18, 5, 11, 167760),
  (0, 11, 18, 18, 14, 17, 52770),
  (0, 11, 18, 19, 13, 17, 161310),
  (0, 11, 18, 20, 11, 19, 44490),
  (0, 11, 18, 20, 12, 17, 94560),
  (0, 11, 20, 20, 12, 15, (-165600)),
  (0, 13, 16, 19, 11, 19, 215760),
  (0, 13, 16, 19, 12, 17, 74520),
  (0, 13, 17, 20, 12, 15, (-151080)),
  (4, 5, 6, 6, 2, 3, 260160),
  (4, 5, 6, 6, 15, 15, (-82320)),
  (4, 5, 6, 7, 3, 11, (-39840)),
  (4, 5, 6, 7, 12, 15, (-35040)),
  (4, 5, 6, 15, 6, 15, (-131520)),
  (4, 5, 6, 15, 7, 12, (-175560)),
  (4, 6, 6, 15, 5, 15, 98040),
  (4, 6, 6, 15, 17, 19, 55560),
  (4, 6, 6, 17, 3, 17, (-60600)),
  (4, 6, 6, 17, 15, 19, 73920),
  (4, 6, 7, 11, 3, 5, 105240),
  (4, 6, 7, 11, 19, 19, 75240),
  (4, 6, 7, 12, 5, 15, 92880),
  (4, 6, 7, 12, 17, 19, 53280),
  (4, 6, 7, 14, 3, 17, (-54720)),
  (4, 6, 7, 14, 15, 19, 83160),
  (4, 6, 7, 19, 11, 19, 18840),
  (4, 6, 7, 19, 12, 17, (-1080)),
  (4, 6, 10, 14, 15, 15, (-114480)),
  (4, 6, 10, 15, 11, 19, 10200),
  (4, 6, 10, 15, 14, 15, (-240)),
  (4, 6, 10, 17, 3, 11, (-59280)),
  (4, 6, 10, 17, 12, 15, (-71280)),
  (4, 6, 17, 17, 3, 6, (-32640)),
  (4, 6, 17, 17, 8, 12, (-26520)),
  (4, 6, 17, 19, 6, 15, 8640),
  (4, 6, 17, 19, 7, 12, (-62760)),
  (6, 6, 15, 15, 4, 5, 0),
  (6, 6, 15, 15, 20, 20, 0)
]

private theorem orbitReps42_c1_ok :
    orbitReps42C1.length = 45 ∧
    (orbitReps42C1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42C1.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 2 ∧
    (orbitReps42C1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps42C2`. -/
def orbitReps42C2 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (6, 6, 15, 16, 5, 18, 196440),
  (6, 6, 15, 16, 19, 20, 141300),
  (6, 6, 15, 20, 15, 20, 44745),
  (6, 6, 15, 20, 16, 19, 134820),
  (6, 6, 16, 18, 5, 15, 94440),
  (6, 6, 16, 18, 17, 19, (-9900)),
  (6, 6, 16, 19, 16, 19, 133680),
  (6, 6, 16, 19, 17, 18, 69900),
  (6, 6, 16, 20, 15, 19, 213360),
  (6, 6, 20, 20, 15, 15, (-247680)),
  (6, 7, 11, 18, 5, 18, 185880),
  (6, 7, 11, 18, 19, 20, 146430),
  (6, 7, 11, 20, 18, 19, 163950),
  (6, 7, 12, 15, 4, 5, 0),
  (6, 7, 12, 15, 20, 20, 0),
  (6, 7, 12, 16, 5, 18, 209520),
  (6, 7, 12, 16, 19, 20, 145215),
  (6, 7, 12, 20, 15, 20, 64320),
  (6, 7, 12, 20, 16, 19, 124830),
  (6, 7, 13, 18, 5, 15, 123600),
  (6, 7, 13, 18, 17, 19, 6225),
  (6, 7, 13, 19, 16, 19, 125760),
  (6, 7, 13, 19, 17, 18, 85425),
  (6, 7, 13, 20, 15, 19, 140595),
  (6, 7, 18, 18, 5, 11, 137880),
  (6, 7, 18, 18, 14, 17, 25920),
  (6, 7, 18, 19, 11, 20, 36360),
  (6, 7, 18, 19, 13, 17, 123450),
  (6, 7, 18, 20, 11, 19, 68520),
  (6, 7, 18, 20, 12, 17, 94440),
  (6, 7, 20, 20, 12, 15, (-186720)),
  (6, 9, 15, 16, 5, 12, 153840),
  (6, 9, 15, 16, 14, 19, 29880),
  (6, 9, 15, 17, 13, 19, 121320),
  (6, 9, 15, 17, 14, 18, 120690),
  (6, 9, 15, 20, 11, 19, 63120),
  (6, 9, 15, 20, 14, 15, 47280),
  (6, 9, 16, 19, 11, 19, 87360),
  (6, 9, 16, 19, 12, 17, 27720),
  (6, 9, 16, 19, 14, 15, 36360),
  (6, 9, 17, 19, 13, 15, 26280),
  (6, 9, 17, 20, 12, 15, (-108480)),
  (6, 15, 20, 20, 6, 15, (-229440)),
  (6, 15, 20, 20, 7, 12, (-306240)),
  (6, 16, 16, 19, 6, 19, 26040)
]

private theorem orbitReps42_c2_ok :
    orbitReps42C2.length = 45 ∧
    (orbitReps42C2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42C2.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 2 ∧
    (orbitReps42C2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps42C3`. -/
def orbitReps42C3 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (6, 16, 16, 19, 8, 14, (-6600)),
  (6, 16, 17, 18, 8, 14, 12480),
  (6, 16, 17, 20, 8, 12, (-69360)),
  (6, 16, 19, 20, 6, 15, (-85800)),
  (6, 16, 19, 20, 7, 12, (-113160)),
  (9, 13, 17, 19, 6, 15, (-44640)),
  (9, 13, 17, 19, 7, 12, 10080)
]

private theorem orbitReps42_c3_ok :
    orbitReps42C3.length = 7 ∧
    (orbitReps42C3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42C3.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 0 ∧
    (orbitReps42C3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps42`. -/
def orbitReps42 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) :=
  orbitReps42C0 ++ orbitReps42C1 ++ orbitReps42C2 ++ orbitReps42C3

theorem orbitReps42_verified :
    orbitReps42.length = 142 ∧
    (orbitReps42.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 10 ∧
    (orbitReps42.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  obtain ⟨hL0, hQ0, hZ0, hZV0⟩ := orbitReps42_c0_ok
  obtain ⟨hL1, hQ1, hZ1, hZV1⟩ := orbitReps42_c1_ok
  obtain ⟨hL2, hQ2, hZ2, hZV2⟩ := orbitReps42_c2_ok
  obtain ⟨hL3, hQ3, hZ3, hZV3⟩ := orbitReps42_c3_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [orbitReps42, List.length_append, hL0, hL1, hL2, hL3]
  · simp only [orbitReps42, List.all_append, hQ0, hQ1, hQ2, hQ3, Bool.and_self]
  · simp only [orbitReps42, List.filter_append, List.length_append, hZ0, hZ1, hZ2, hZ3]
  · simp only [orbitReps42, List.all_append, hZV0, hZV1, hZV2, hZV3, Bool.and_self]

/-- Auxiliary def `orbitReps33C0`. -/
def orbitReps33C0 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 1, 2, 3, 4, 5, 0),
  (0, 1, 2, 3, 20, 20, 0),
  (0, 1, 2, 18, 19, 20, 0),
  (0, 1, 3, 2, 4, 5, 195400),
  (0, 1, 3, 2, 20, 20, 172800),
  (0, 1, 3, 4, 17, 17, 190560),
  (0, 1, 3, 16, 17, 20, 205540),
  (0, 1, 15, 4, 5, 15, 543720),
  (0, 1, 15, 4, 17, 19, 442680),
  (0, 1, 15, 15, 20, 20, 263340),
  (0, 1, 15, 16, 19, 20, 310920),
  (0, 1, 18, 5, 15, 16, 340560),
  (0, 1, 18, 15, 17, 20, 286680),
  (0, 1, 18, 17, 17, 18, 225840),
  (0, 3, 4, 1, 2, 5, 295800),
  (0, 3, 4, 1, 17, 17, (-49320)),
  (0, 3, 4, 5, 11, 11, 312240),
  (0, 3, 4, 11, 14, 17, (-63720)),
  (0, 3, 11, 4, 5, 11, 220320),
  (0, 3, 11, 4, 14, 17, 169320),
  (0, 3, 11, 11, 20, 20, 127080),
  (0, 3, 11, 13, 17, 20, 155400),
  (0, 3, 13, 2, 5, 13, 242040),
  (0, 3, 13, 2, 14, 20, 181320),
  (0, 3, 13, 5, 11, 16, 218640),
  (0, 3, 13, 11, 17, 20, 87240),
  (0, 3, 13, 13, 17, 17, 25440),
  (0, 3, 13, 14, 16, 17, 41880),
  (0, 3, 20, 1, 16, 17, (-6360)),
  (0, 3, 20, 11, 11, 20, 50640),
  (0, 3, 20, 11, 13, 17, 24720),
  (0, 11, 11, 3, 4, 5, 0),
  (0, 11, 11, 3, 20, 20, 0),
  (0, 11, 11, 18, 19, 20, 0),
  (0, 11, 12, 4, 5, 15, 451320),
  (0, 11, 12, 4, 17, 19, 371040),
  (0, 11, 12, 15, 20, 20, 216960),
  (0, 11, 12, 16, 19, 20, 257280),
  (0, 11, 18, 5, 11, 18, 202170),
  (0, 11, 18, 5, 12, 16, 220560),
  (0, 11, 18, 11, 19, 20, 168480),
  (0, 11, 18, 12, 17, 20, 185760),
  (0, 11, 18, 14, 17, 18, 147840),
  (0, 12, 15, 4, 5, 11, 393720),
  (0, 12, 15, 4, 14, 17, 219360)
]

private theorem orbitReps33_c0_ok :
    orbitReps33C0.length = 45 ∧
    (orbitReps33C0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33C0.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 6 ∧
    (orbitReps33C0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps33C1`. -/
def orbitReps33C1 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 12, 15, 11, 20, 20, 136200),
  (0, 12, 15, 13, 17, 20, 168900),
  (0, 12, 16, 5, 12, 16, 285240),
  (0, 12, 16, 5, 13, 15, 135960),
  (0, 12, 16, 12, 17, 20, 218520),
  (0, 12, 16, 13, 17, 19, 142920),
  (0, 12, 16, 14, 17, 18, 164160),
  (0, 12, 18, 5, 11, 16, 312720),
  (0, 12, 18, 11, 17, 20, 61560),
  (0, 12, 18, 13, 17, 17, 58320),
  (0, 12, 18, 14, 16, 17, 93120),
  (0, 12, 20, 12, 16, 17, 122280),
  (0, 12, 20, 13, 15, 17, 960),
  (0, 18, 18, 5, 11, 11, 404160),
  (0, 18, 18, 11, 14, 17, (-84240)),
  (0, 18, 19, 11, 13, 17, 83760),
  (3, 4, 5, 0, 1, 2, 301200),
  (3, 4, 5, 0, 11, 11, 352680),
  (3, 4, 5, 6, 7, 11, 299400),
  (3, 4, 6, 2, 5, 6, 241680),
  (3, 4, 6, 2, 10, 14, (-61320)),
  (3, 4, 6, 5, 7, 11, 159240),
  (3, 4, 6, 6, 17, 17, (-84960)),
  (3, 4, 6, 7, 14, 17, (-57240)),
  (3, 4, 10, 1, 2, 10, (-90960)),
  (3, 4, 10, 1, 7, 17, 6960),
  (3, 4, 10, 6, 11, 17, 960),
  (3, 4, 10, 10, 11, 11, (-33720)),
  (3, 6, 6, 2, 4, 5, 141600),
  (3, 6, 6, 2, 20, 20, 86640),
  (3, 6, 6, 4, 17, 17, 87840),
  (3, 6, 6, 16, 17, 20, 74760),
  (3, 6, 7, 4, 5, 11, 205320),
  (3, 6, 7, 4, 14, 17, 135120),
  (3, 6, 7, 11, 20, 20, 80640),
  (3, 6, 7, 13, 17, 20, 112200),
  (3, 6, 9, 2, 5, 13, 242640),
  (3, 6, 9, 2, 14, 20, 190680),
  (3, 6, 9, 5, 11, 16, 184440),
  (3, 6, 9, 11, 17, 20, 64200),
  (3, 6, 9, 13, 17, 17, 32640),
  (3, 6, 9, 14, 16, 17, 48600),
  (3, 6, 16, 5, 6, 16, 78960),
  (3, 6, 16, 5, 7, 13, 102480),
  (3, 6, 16, 6, 17, 20, 10080)
]

private theorem orbitReps33_c1_ok :
    orbitReps33C1.length = 45 ∧
    (orbitReps33C1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33C1.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 0 ∧
    (orbitReps33C1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps33C2`. -/
def orbitReps33C2 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (3, 6, 16, 7, 14, 20, 29040),
  (3, 6, 16, 9, 14, 17, (-15720)),
  (3, 6, 16, 10, 14, 16, (-11880)),
  (3, 6, 20, 2, 6, 20, (-24960)),
  (3, 6, 20, 2, 9, 14, (-147480)),
  (3, 6, 20, 6, 16, 17, (-57600)),
  (3, 6, 20, 7, 11, 20, (-55320)),
  (3, 6, 20, 7, 13, 17, (-58680)),
  (3, 9, 9, 5, 11, 11, 344280),
  (3, 9, 9, 11, 14, 17, (-54480)),
  (3, 9, 10, 11, 11, 20, 55440),
  (3, 9, 10, 11, 13, 17, (-44040)),
  (3, 9, 13, 2, 5, 6, 308520),
  (3, 9, 13, 2, 10, 14, (-48120)),
  (3, 9, 13, 5, 7, 11, 200640),
  (3, 9, 13, 6, 17, 17, (-96960)),
  (3, 9, 13, 7, 14, 17, (-31440)),
  (3, 9, 14, 2, 9, 14, (-117000)),
  (3, 9, 14, 2, 10, 13, (-263640)),
  (3, 9, 14, 6, 16, 17, (-149520)),
  (3, 9, 14, 7, 11, 20, 23400),
  (3, 9, 14, 7, 13, 17, (-124080)),
  (3, 9, 14, 7, 14, 16, (-126960)),
  (3, 9, 20, 1, 7, 17, 21240),
  (3, 9, 20, 6, 11, 17, 5160),
  (3, 9, 20, 10, 11, 11, (-9120)),
  (3, 20, 20, 0, 11, 11, 213480),
  (3, 20, 20, 6, 7, 11, (-75840)),
  (6, 6, 15, 4, 5, 15, 278160),
  (6, 6, 15, 4, 17, 19, 228960),
  (6, 6, 15, 15, 20, 20, 126840),
  (6, 6, 15, 16, 19, 20, 150840),
  (6, 6, 18, 5, 15, 16, 112440),
  (6, 6, 18, 15, 17, 20, 46920),
  (6, 6, 18, 17, 17, 18, (-9960)),
  (6, 7, 11, 3, 4, 5, 0),
  (6, 7, 11, 3, 20, 20, 0),
  (6, 7, 11, 18, 19, 20, 0),
  (6, 7, 12, 4, 5, 15, 320160),
  (6, 7, 12, 4, 17, 19, 264480),
  (6, 7, 12, 15, 20, 20, 149400),
  (6, 7, 12, 16, 19, 20, 177240),
  (6, 7, 18, 5, 11, 18, 127320),
  (6, 7, 18, 5, 12, 16, 151440),
  (6, 7, 18, 11, 19, 20, 85520)
]

private theorem orbitReps33_c2_ok :
    orbitReps33C2.length = 45 ∧
    (orbitReps33C2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33C2.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 3 ∧
    (orbitReps33C2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps33C3`. -/
def orbitReps33C3 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (6, 7, 18, 12, 17, 20, 102000),
  (6, 7, 18, 14, 17, 18, 65400),
  (6, 8, 15, 4, 5, 11, 325440),
  (6, 8, 15, 4, 14, 17, 179400),
  (6, 8, 15, 11, 20, 20, 58200),
  (6, 8, 15, 13, 17, 20, 116160),
  (6, 8, 16, 5, 12, 16, 206760),
  (6, 8, 16, 5, 13, 15, 132720),
  (6, 8, 16, 12, 17, 20, 130680),
  (6, 8, 16, 13, 17, 19, 111900),
  (6, 8, 16, 14, 16, 19, 168360),
  (6, 8, 16, 14, 17, 18, 114720),
  (6, 8, 18, 5, 11, 16, 213360),
  (6, 8, 18, 11, 17, 20, (-11280)),
  (6, 8, 18, 13, 17, 17, 18000),
  (6, 8, 18, 14, 16, 17, 54120),
  (6, 8, 20, 12, 16, 17, 71160),
  (6, 8, 20, 13, 15, 17, 19440),
  (6, 15, 15, 4, 5, 6, 307680),
  (6, 15, 15, 4, 10, 14, 181080),
  (6, 15, 15, 6, 20, 20, 45840),
  (6, 15, 15, 9, 14, 20, 118800),
  (6, 15, 16, 5, 8, 13, 173640),
  (6, 15, 16, 8, 14, 20, 136920),
  (6, 15, 16, 10, 14, 18, 124440),
  (6, 15, 18, 5, 6, 16, 135240),
  (6, 15, 18, 5, 7, 13, 172320),
  (6, 15, 18, 6, 17, 20, (-16440)),
  (6, 15, 18, 7, 14, 20, 14760),
  (6, 15, 18, 9, 14, 17, 16920),
  (6, 15, 18, 10, 14, 16, 20160),
  (6, 15, 20, 6, 15, 20, 61680),
  (6, 15, 20, 6, 16, 19, 82320),
  (6, 15, 20, 7, 12, 20, 89160),
  (6, 15, 20, 7, 13, 19, 104640),
  (6, 15, 20, 8, 13, 17, 34320),
  (6, 15, 20, 9, 14, 15, 69120),
  (6, 18, 18, 5, 7, 11, 188280),
  (6, 18, 18, 6, 17, 17, (-60360)),
  (6, 18, 18, 7, 14, 17, (-33840)),
  (6, 18, 19, 6, 16, 17, (-42840)),
  (6, 18, 19, 7, 11, 20, (-68280)),
  (6, 18, 19, 7, 13, 17, (-39720)),
  (8, 12, 16, 5, 6, 16, 194280),
  (8, 12, 16, 5, 7, 13, 83640)
]

private theorem orbitReps33_c3_ok :
    orbitReps33C3.length = 45 ∧
    (orbitReps33C3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33C3.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 0 ∧
    (orbitReps33C3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps33C4`. -/
def orbitReps33C4 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (8, 12, 16, 6, 17, 20, 60120),
  (8, 12, 16, 7, 14, 20, 10320),
  (8, 12, 16, 9, 14, 17, 51000),
  (8, 12, 16, 10, 14, 16, 76920),
  (8, 12, 20, 6, 16, 17, (-15480)),
  (8, 12, 20, 7, 11, 20, (-125280)),
  (8, 12, 20, 7, 13, 17, (-105000)),
  (8, 13, 17, 8, 13, 17, 127920),
  (8, 13, 17, 8, 14, 16, 47640),
  (8, 13, 17, 9, 14, 15, 14400),
  (8, 13, 18, 5, 7, 11, 162480),
  (8, 13, 18, 7, 14, 17, (-51600)),
  (8, 13, 19, 7, 13, 17, (-134640)),
  (8, 13, 19, 7, 14, 16, (-114840)),
  (8, 13, 19, 9, 11, 17, (-118920)),
  (8, 13, 19, 10, 11, 16, (-100200)),
  (8, 18, 20, 6, 11, 17, 11760),
  (8, 18, 20, 10, 11, 11, 14400),
  (8, 20, 20, 8, 11, 11, (-29760)),
  (18, 19, 20, 6, 7, 11, 42720)
]

private theorem orbitReps33_c4_ok :
    orbitReps33C4.length = 20 ∧
    (orbitReps33C4.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33C4.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 0 ∧
    (orbitReps33C4.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

/-- Auxiliary def `orbitReps33`. -/
def orbitReps33 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) :=
  orbitReps33C0 ++ orbitReps33C1 ++ orbitReps33C2 ++ orbitReps33C3 ++ orbitReps33C4

theorem orbitReps33_verified :
    orbitReps33.length = 200 ∧
    (orbitReps33.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 9 ∧
    (orbitReps33.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  obtain ⟨hL0, hQ0, hZ0, hZV0⟩ := orbitReps33_c0_ok
  obtain ⟨hL1, hQ1, hZ1, hZV1⟩ := orbitReps33_c1_ok
  obtain ⟨hL2, hQ2, hZ2, hZV2⟩ := orbitReps33_c2_ok
  obtain ⟨hL3, hQ3, hZ3, hZV3⟩ := orbitReps33_c3_ok
  obtain ⟨hL4, hQ4, hZ4, hZV4⟩ := orbitReps33_c4_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [orbitReps33, List.length_append, hL0, hL1, hL2, hL3, hL4]
  · simp only [orbitReps33, List.all_append, hQ0, hQ1, hQ2, hQ3, hQ4, Bool.and_self]
  · simp only [orbitReps33, List.filter_append, List.length_append, hZ0, hZ1, hZ2, hZ3, hZ4]
  · simp only [orbitReps33, List.all_append, hZV0, hZV1, hZV2, hZV3, hZV4, Bool.and_self]


end Marcus62

end

end Papers.marcus_m6k2_all_rank
