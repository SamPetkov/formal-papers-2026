module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Complete 3 x 3 Three-Outcome POVM Minor Polytope, All (r_1, r_2, r_3) x (N
- 3, 1, 1, 1)
Complex Normal Marcus-de Oliveira Conjecture, and Universal m-Way Projection-DPP Dominance",
Hexagon 2612.01995v1 (2026), https://hexagonmath.org/2612.01995v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-de-oliveira-3eig-povm-lean/tree/567b8a38ae443b364d07a65a067eb681b2d32572
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under
Papers.marcus_de_oliveira_3eig_povm,
removed set_option directives, and split large modules to satisfy the 1,500-line file limit.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integer Fourier–Motzkin engine and intermediate polyhedral tables for `P_POVM(3, 3)`

Pure-integer vector operations, balanced `RowTree` lookup, backward Fourier–Motzkin lifting
soundness (`fm_step_lift`), and exact integer constraint matrices `B2Matrix` and `R0`..`R7`.
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped BigOperators

namespace POVM3.FM94


/-! ### Section 1: Pure Integer Vector Operations & Balanced RowTree Lookup -/

/-- Default zero vector of length `d`. -/
def zeroVec (d : Nat) : List Int := List.replicate d 0

/-- Scalar multiplication of an integer vector by `c : Int`. -/
def scaleVec (c : Int) (v : List Int) : List Int := v.map (c * ·)

/-- Elementwise addition of two integer vectors of equal length. -/
def addVec : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | _, _ => []

/-- Linear combination `c1 • v1 + c2 • v2`. -/
def combVec (c1 : Int) (v1 : List Int) (c2 : Int) (v2 : List Int) : List Int :=
  addVec (scaleVec c1 v1) (scaleVec c2 v2)

/-- Drop element at index `k` from a list. -/
def dropAt : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

/-- Insert scalar `t : ℝ` at index `k` into `x : Nat → ℝ`. -/
def insertAt (k : Nat) (t : ℝ) (x : Nat → ℝ) (i : Nat) : ℝ :=
  if i < k then x i else if i = k then t else x (i - 1)

/-- Real dot product of an integer list with `x : Nat → ℝ` starting at offset `off`. -/
def dotIntAux : Nat → List Int → (Nat → ℝ) → ℝ
  | _, [], _ => 0
  | off, a :: as, x => (a : ℝ) * x off + dotIntAux (off + 1) as x

/-- Real dot product `∑_i row[i] * x i`. -/
def dotInt (row : List Int) (x : Nat → ℝ) : ℝ := dotIntAux 0 row x

/-- Embed `v : Fin m → ℝ` into `Nat → ℝ` (zero-padded). -/
def padFin {m : Nat} (v : Fin m → ℝ) (i : Nat) : ℝ :=
  if h : i < m then v ⟨i, h⟩ else 0

lemma getD_eq_getElem_of_lt {α : Type*} :
    ∀ (l : List α) (i : Nat) (d : α) (h : i < l.length), l.getD i d = l[i]
  | [], _, _, h => by simp at h
  | a :: _, 0, _, _ => rfl
  | _ :: as, i + 1, d, h => by
      have h' : i < as.length := by simpa using h
      simpa using getD_eq_getElem_of_lt as i d h'

lemma dotIntAux_zeroVec (x : Nat → ℝ) : ∀ (d off : Nat), dotIntAux off (zeroVec d) x = 0
  | 0, _ => rfl
  | d + 1, off => by
      change dotIntAux off (0 :: zeroVec d) x = 0
      simp only [dotIntAux, Int.cast_zero, zero_mul, zero_add]
      exact dotIntAux_zeroVec x d (off + 1)

lemma dotInt_zeroVec (d : Nat) (x : Nat → ℝ) : dotInt (zeroVec d) x = 0 :=
  dotIntAux_zeroVec x d 0

lemma dotIntAux_scaleVec (c : Int) (x : Nat → ℝ) :
    ∀ (v : List Int) (off : Nat), dotIntAux off (scaleVec c v) x = (c : ℝ) * dotIntAux off v x
  | [], _ => by simp [scaleVec, dotIntAux]
  | a :: as, off => by
      change ((c * a : Int) : ℝ) * x off + dotIntAux (off + 1) (scaleVec c as) x =
        (c : ℝ) * ((a : ℝ) * x off + dotIntAux (off + 1) as x)
      rw [Int.cast_mul, dotIntAux_scaleVec c x as (off + 1)]
      ring

lemma dotInt_scaleVec (c : Int) (v : List Int) (x : Nat → ℝ) :
    dotInt (scaleVec c v) x = (c : ℝ) * dotInt v x :=
  dotIntAux_scaleVec c x v 0

lemma dotIntAux_addVec (x : Nat → ℝ) :
    ∀ (u v : List Int) (off : Nat), u.length = v.length →
      dotIntAux off (addVec u v) x = dotIntAux off u x + dotIntAux off v x
  | [], [], _, _ => by simp [addVec, dotIntAux]
  | a :: as, b :: bs, off, h => by
      have h' : as.length = bs.length := by simpa using h
      simp only [addVec, dotIntAux, Int.cast_add]
      rw [dotIntAux_addVec x as bs (off + 1) h']
      ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

lemma dotInt_addVec {u v : List Int} (h : u.length = v.length) (x : Nat → ℝ) :
    dotInt (addVec u v) x = dotInt u x + dotInt v x :=
  dotIntAux_addVec x u v 0 h

lemma length_scaleVec (c : Int) (v : List Int) : (scaleVec c v).length = v.length := by
  simp [scaleVec]

lemma length_addVec : ∀ (u v : List Int), u.length = v.length → (addVec u v).length = u.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
      have h' : as.length = bs.length := by simpa using h
      simp [addVec, length_addVec as bs h']
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma dotInt_combVec {u v : List Int} (h : u.length = v.length) (c1 c2 : Int) (x : Nat → ℝ) :
    dotInt (combVec c1 u c2 v) x = (c1 : ℝ) * dotInt u x + (c2 : ℝ) * dotInt v x := by
  unfold combVec
  have hlen : (scaleVec c1 u).length = (scaleVec c2 v).length := by
    rw [length_scaleVec, length_scaleVec, h]
  rw [dotInt_addVec hlen, dotInt_scaleVec, dotInt_scaleVec]

lemma dotIntAux_insertAt_shift (k : Nat) (t : ℝ) (x : Nat → ℝ) :
    ∀ (v : List Int) (off : Nat), k ≤ off →
      dotIntAux (off + 1) v (insertAt k t x) = dotIntAux off v x
  | [], _, _ => rfl
  | a :: as, off, h => by
      simp only [dotIntAux, insertAt]
      have h1 : ¬ (off + 1 < k) := by omega
      have h2 : ¬ (off + 1 = k) := by omega
      simp only [h1, ↓reduceIte, h2, Nat.add_sub_cancel]
      rw [dotIntAux_insertAt_shift k t x as (off + 1) (by omega)]

lemma dotIntAux_insertAt_dropAt (t : ℝ) (x : Nat → ℝ) :
    ∀ (k off : Nat) (v : List Int), k < v.length →
      dotIntAux off v (insertAt (off + k) t x) =
        dotIntAux off (dropAt k v) x + ((v.getD k 0 : Int) : ℝ) * t
  | 0, off, a :: as, _ => by
      simp only [Nat.add_zero, dotIntAux, dropAt, List.getD_cons_zero]
      have h0 : insertAt off t x off = t := by simp [insertAt]
      rw [h0, dotIntAux_insertAt_shift off t x as off (le_refl _)]
      ring
  | k + 1, off, a :: as, hk => by
      have hk' : k < as.length := by simpa using hk
      simp only [dotIntAux, dropAt, List.getD_cons_succ]
      have h0 : insertAt (off + (k + 1)) t x off = x off := by
        simp only [insertAt]
        have : off < off + (k + 1) := by omega
        simp [this]
      have heq : off + (k + 1) = (off + 1) + k := by omega
      rw [h0, heq, dotIntAux_insertAt_dropAt t x k (off + 1) as hk']
      ring
  | _, _, [], hk => by simp at hk

lemma dotInt_insertAt_dropAt {k : Nat} {v : List Int} (hk : k < v.length) (t : ℝ) (x : Nat → ℝ) :
    dotInt v (insertAt k t x) = dotInt (dropAt k v) x + ((v.getD k 0 : Int) : ℝ) * t := by
  have h := dotIntAux_insertAt_dropAt t x k 0 v hk
  simpa [dotInt] using h

/-! ### Balanced Binary Tree for O(log n) Kernel Certificate Lookup -/

/-- Balanced binary tree storing integer rows of fixed length. -/
inductive RowTree where
  | leaf (v : List Int)
  | branch (l r : RowTree)

/-- Split a list into even-indexed `(0, 2, ...)` and odd-indexed `(1, 3, ...)` elements. -/
def splitEvenOdd : List (List Int) → List (List Int) × List (List Int)
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
      let (es, os) := splitEvenOdd rest
      (a :: es, b :: os)

/-- Build a balanced binary tree of depth `≤ fuel` with default `zeroVec d`. -/
def RowTree.fromListAux (d : Nat) : Nat → List (List Int) → RowTree
  | 0, l => .leaf (l.headD (zeroVec d))
  | _ + 1, [] => .leaf (zeroVec d)
  | _ + 1, [v] => .leaf v
  | k + 1, l =>
      let (es, os) := splitEvenOdd l
      .branch (RowTree.fromListAux d k es) (RowTree.fromListAux d k os)

/-- Build a balanced binary tree for up to `2^7 = 128` rows of length `d`. -/
def RowTree.fromList (d : Nat) (l : List (List Int)) : RowTree :=
  RowTree.fromListAux d 7 l

/-- Binary-bit lookup in `RowTree`: list index `n` maps directly to `n`. -/
def RowTree.lookup : RowTree → Nat → List Int
  | .leaf v, _ => v
  | .branch l r, n => if n % 2 = 0 then l.lookup (n / 2) else r.lookup (n / 2)

/-- Predicate holding on every leaf of a `RowTree`. -/
def RowTree.All (P : List Int → Prop) : RowTree → Prop
  | .leaf v => P v
  | .branch l r => l.All P ∧ r.All P

lemma RowTree.all_lookup {P : List Int → Prop} :
    ∀ (t : RowTree), t.All P → ∀ n, P (t.lookup n)
  | .leaf _, h, _ => h
  | .branch l r, ⟨hl, hr⟩, n => by
      simp only [RowTree.lookup]
      split_ifs
      · exact l.all_lookup hl _
      · exact r.all_lookup hr _

lemma mem_splitEvenOdd_fst : ∀ (l : List (List Int)) (x : List Int),
    x ∈ (splitEvenOdd l).1 → x ∈ l
  | [], _, hx => by simp [splitEvenOdd] at hx
  | [a], _, hx => by simpa [splitEvenOdd] using hx
  | a :: b :: rest, x, hx => by
      simp only [splitEvenOdd, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_splitEvenOdd_fst rest x hrest))

lemma mem_splitEvenOdd_snd : ∀ (l : List (List Int)) (x : List Int),
    x ∈ (splitEvenOdd l).2 → x ∈ l
  | [], _, hx => by simp [splitEvenOdd] at hx
  | [_], _, hx => by simp [splitEvenOdd] at hx
  | a :: b :: rest, x, hx => by
      simp only [splitEvenOdd, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_splitEvenOdd_snd rest x hrest))

lemma RowTree.all_fromListAux {P : List Int → Prop} {d : Nat} (h0 : P (zeroVec d)) :
    ∀ (k : Nat) (l : List (List Int)), (∀ r ∈ l, P r) → (RowTree.fromListAux d k l).All P
  | 0, [], _ => by simpa [RowTree.fromListAux, RowTree.All] using h0
  | 0, a :: _, hl => by simpa [RowTree.fromListAux, RowTree.All] using hl a (by simp)
  | _ + 1, [], _ => by simpa [RowTree.fromListAux, RowTree.All] using h0
  | _ + 1, [a], hl => by simpa [RowTree.fromListAux, RowTree.All] using hl a (by simp)
  | k + 1, a :: b :: rest, hl => by
      simp only [RowTree.fromListAux, RowTree.All]
      refine ⟨RowTree.all_fromListAux h0 k _ fun r hr =>
                hl r (mem_splitEvenOdd_fst (a :: b :: rest) r hr),
              RowTree.all_fromListAux h0 k _ fun r hr =>
                hl r (mem_splitEvenOdd_snd (a :: b :: rest) r hr)⟩

lemma RowTree.all_fromList {P : List Int → Prop} {d : Nat} (h0 : P (zeroVec d))
    {l : List (List Int)} (hl : ∀ r ∈ l, P r) : (RowTree.fromList d l).All P :=
  RowTree.all_fromListAux h0 7 l hl

/-! ### Section 2: Certificate Checker and Backward FM Lifting Soundness -/

/-- Sum of scaled rows `∑ (j, c) ∈ terms, c • tree.lookup j`. -/
def sumScaled (tree : RowTree) (d : Nat) : List (Nat × Nat) → List Int
  | [] => zeroVec d
  | (j, c) :: rest => addVec (scaleVec (c : Int) (tree.lookup j)) (sumScaled tree d rest)

lemma length_sumScaled {tree : RowTree} {d : Nat}
    (hlen : tree.All (fun r => r.length = d)) :
    ∀ (terms : List (Nat × Nat)), (sumScaled tree d terms).length = d
  | [] => by simp [sumScaled, zeroVec]
  | (j, c) :: rest => by
      simp only [sumScaled]
      have hj : (scaleVec (c : Int) (tree.lookup j)).length = d := by
        rw [length_scaleVec]; exact tree.all_lookup hlen j
      have hr : (sumScaled tree d rest).length = d := length_sumScaled hlen rest
      rw [length_addVec _ _ (hj.trans hr.symm), hj]

lemma dotInt_sumScaled_nonneg {tree : RowTree} {d : Nat} {x : Nat → ℝ}
    (hlen : tree.All (fun r => r.length = d))
    (hnonneg : tree.All (fun r => 0 ≤ dotInt r x)) :
    ∀ (terms : List (Nat × Nat)), 0 ≤ dotInt (sumScaled tree d terms) x
  | [] => by simp [sumScaled, dotInt_zeroVec]
  | (j, c) :: rest => by
      simp only [sumScaled]
      have hj : (scaleVec (c : Int) (tree.lookup j)).length = d := by
        rw [length_scaleVec]; exact tree.all_lookup hlen j
      have hr : (sumScaled tree d rest).length = d := length_sumScaled hlen rest
      rw [dotInt_addVec (hj.trans hr.symm), dotInt_scaleVec]
      have hc : (0 : ℝ) ≤ ((c : Int) : ℝ) := by positivity
      have hv : 0 ≤ dotInt (tree.lookup j) x := tree.all_lookup hnonneg j
      have hrest : 0 ≤ dotInt (sumScaled tree d rest) x := dotInt_sumScaled_nonneg hlen hnonneg rest
      nlinarith

/-- Check a single integer-cleared cone certificate: `den > 0 ∧ den • target = ∑ c_j • tree[j]`. -/
def checkOneCert (tree : RowTree) (d : Nat) (target : List Int)
    (cert : Nat × List (Nat × Nat)) : Bool :=
  (cert.1 > 0) && (scaleVec (cert.1 : Int) target == sumScaled tree d cert.2)

lemma checkOneCert_sound {tree : RowTree} {d : Nat} {x : Nat → ℝ}
    (hlen : tree.All (fun r => r.length = d))
    (hnonneg : tree.All (fun r => 0 ≤ dotInt r x))
    {target : List Int} {cert : Nat × List (Nat × Nat)}
    (hok : checkOneCert tree d target cert = true) :
    0 ≤ dotInt target x := by
  simp only [checkOneCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨hden_pos, heq⟩
  have hsum : 0 ≤ dotInt (sumScaled tree d cert.2) x := dotInt_sumScaled_nonneg hlen hnonneg cert.2
  rw [← heq, dotInt_scaleVec] at hsum
  have hd : (0 : ℝ) < ((cert.1 : Int) : ℝ) := by exact_mod_cast hden_pos
  nlinarith

/-- Check that every `(target, cert)` in parallel lists satisfies `checkOneCert`. -/
def checkCertList (tree : RowTree) (d : Nat) :
    List (List Int) → List (Nat × List (Nat × Nat)) → Bool
  | [], [] => true
  | t :: ts, c :: cs => checkOneCert tree d t c && checkCertList tree d ts cs
  | _, _ => false

lemma checkCertList_sound {tree : RowTree} {d : Nat} {x : Nat → ℝ}
    (hlen : tree.All (fun r => r.length = d))
    (hnonneg : tree.All (fun r => 0 ≤ dotInt r x)) :
    ∀ (targets : List (List Int)) (certs : List (Nat × List (Nat × Nat))),
      checkCertList tree d targets certs = true → ∀ target ∈ targets, 0 ≤ dotInt target x
  | [], [], _, _, ht => by simp at ht
  | t :: ts, c :: cs, hok, target, ht => by
      simp only [checkCertList, Bool.and_eq_true] at hok
      simp only [List.mem_cons] at ht
      rcases ht with rfl | hmem
      · exact checkOneCert_sound hlen hnonneg hok.1
      · exact checkCertList_sound hlen hnonneg ts cs hok.2 target hmem
  | [], _ :: _, hok, _, _ => by simp [checkCertList] at hok
  | _ :: _, [], hok, _, _ => by simp [checkCertList] at hok

/-- Raw Fourier–Motzkin projected rows from `prev` eliminating coordinate `elimIdx`. -/
def fmRawTargets (elimIdx : Nat) (prev : List (List Int)) : List (List Int) :=
  let zer := prev.filter (fun r => r.getD elimIdx 0 == 0)
  let pos := prev.filter (fun r => r.getD elimIdx 0 > 0)
  let neg := prev.filter (fun r => r.getD elimIdx 0 < 0)
  let zTargets := zer.map (dropAt elimIdx)
  let pnTargets := pos.flatMap fun rp =>
    let cp := rp.getD elimIdx 0
    neg.map fun rn =>
      let cn := -(rn.getD elimIdx 0)
      combVec cn (dropAt elimIdx rp) cp (dropAt elimIdx rn)
  zTargets ++ pnTargets

/-- Full boolean verifier for one Fourier–Motzkin elimination step. -/
def verifyFMStep (elimIdx dimNext : Nat) (prev next : List (List Int))
    (certs : List (Nat × List (Nat × Nat))) : Bool :=
  (elimIdx <= dimNext) &&
  (prev.all (fun r => r.length == dimNext + 1)) &&
  (next.all (fun r => r.length == dimNext)) &&
  checkCertList (RowTree.fromList dimNext next) dimNext (fmRawTargets elimIdx prev) certs

/-- Elementary real-line Helly / Fourier–Motzkin existence lemma for finite lists of bounds. -/
lemma exists_between_lists (L U : List ℝ) (h : ∀ a ∈ L, ∀ b ∈ U, a ≤ b) :
    ∃ t : ℝ, (∀ a ∈ L, a ≤ t) ∧ (∀ b ∈ U, t ≤ b) := by
  induction L with
  | nil =>
      induction U with
      | nil => exact ⟨0, by simp, by simp⟩
      | cons b bs ih =>
          obtain ⟨t, _, ht⟩ := ih (by simp)
          exact ⟨min b t, by simp, fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ht x hx)⟩
  | cons a as ih =>
      obtain ⟨t, htL, htU⟩ := ih (fun x hx b hb => h x (List.mem_cons_of_mem a hx) b hb)
      refine ⟨max a t, fun x hx => ?_, fun b hb => ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact le_trans (htL x hx) (le_max_right _ _)
      · exact max_le (h a (List.mem_cons_self ..) b hb) (htU b hb)

lemma length_dropAt {k : Nat} : ∀ (v : List Int), k < v.length → (dropAt k v).length = v.length - 1
  | [], hk => by simp at hk
  | _ :: xs, hk => by
      cases k with
      | zero => simp [dropAt]
      | succ k' =>
          have hk' : k' < xs.length := by simpa using hk
          simp only [dropAt, List.length_cons, Nat.add_sub_cancel]
          have ih := length_dropAt xs hk'
          omega

/-- **Constructive Backward Fourier–Motzkin Lifting Lemma (Single Step).** -/
theorem fm_step_lift {elimIdx dimNext : Nat} {prev next : List (List Int)}
    {certs : List (Nat × List (Nat × Nat))}
    (hver : verifyFMStep elimIdx dimNext prev next certs = true)
    {x : Nat → ℝ} (hx : ∀ r ∈ next, 0 ≤ dotInt r x) :
    ∃ t : ℝ, ∀ r ∈ prev, 0 ≤ dotInt r (insertAt elimIdx t x) := by
  simp only [verifyFMStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hver
  rcases hver with ⟨⟨⟨helim, hprev_len⟩, hnext_len⟩, hcerts⟩
  have htree_len : (RowTree.fromList dimNext next).All (fun r => r.length = dimNext) :=
    RowTree.all_fromList (by simp [zeroVec]) hnext_len
  have htree_nn : (RowTree.fromList dimNext next).All (fun r => 0 ≤ dotInt r x) :=
    RowTree.all_fromList (by simp [dotInt_zeroVec]) hx
  have hraw : ∀ target ∈ fmRawTargets elimIdx prev, 0 ≤ dotInt target x :=
    checkCertList_sound htree_len htree_nn _ _ hcerts
  set pos := prev.filter (fun r => r.getD elimIdx 0 > 0)
  set neg := prev.filter (fun r => r.getD elimIdx 0 < 0)
  let L : List ℝ := pos.map fun rp =>
    -(dotInt (dropAt elimIdx rp) x) / ((rp.getD elimIdx 0 : Int) : ℝ)
  let U : List ℝ := neg.map fun rn =>
    (dotInt (dropAt elimIdx rn) x) / ((-(rn.getD elimIdx 0) : Int) : ℝ)
  have hLU : ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
    intro a ha b hb
    simp only [L, U, List.mem_map] at ha hb
    rcases ha with ⟨rp, hrp, rfl⟩
    rcases hb with ⟨rn, hrn, rfl⟩
    have hrp_mem : rp ∈ prev := (List.mem_filter.mp hrp).1
    have hrn_mem : rn ∈ prev := (List.mem_filter.mp hrn).1
    have hcp_int : 0 < rp.getD elimIdx 0 := by simpa using (List.mem_filter.mp hrp).2
    have hcn_int : 0 < -(rn.getD elimIdx 0) := by
      have hlt : rn.getD elimIdx 0 < 0 := by simpa using (List.mem_filter.mp hrn).2
      omega
    have hcp : (0 : ℝ) < ((rp.getD elimIdx 0 : Int) : ℝ) := by exact_mod_cast hcp_int
    have hcn : (0 : ℝ) < ((-(rn.getD elimIdx 0) : Int) : ℝ) := by exact_mod_cast hcn_int
    have hcomb_mem : combVec (-(rn.getD elimIdx 0)) (dropAt elimIdx rp)
        (rp.getD elimIdx 0) (dropAt elimIdx rn)
        ∈ fmRawTargets elimIdx prev := by
      simp only [fmRawTargets, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨rp, hrp, rn, hrn, rfl⟩
    have hcomb_nn : 0 ≤ dotInt
        (combVec (-(rn.getD elimIdx 0)) (dropAt elimIdx rp)
          (rp.getD elimIdx 0) (dropAt elimIdx rn)) x :=
      hraw _ hcomb_mem
    have hdp : (dropAt elimIdx rp).length = dimNext := by
      rw [length_dropAt rp (by rw [hprev_len rp hrp_mem]; omega), hprev_len rp hrp_mem]; omega
    have hdn : (dropAt elimIdx rn).length = dimNext := by
      rw [length_dropAt rn (by rw [hprev_len rn hrn_mem]; omega), hprev_len rn hrn_mem]; omega
    rw [dotInt_combVec (hdp.trans hdn.symm)] at hcomb_nn
    rw [div_le_div_iff₀ hcp hcn]
    linarith
  obtain ⟨t, htL, htU⟩ := exists_between_lists L U hLU
  refine ⟨t, fun r hr => ?_⟩
  have hr_len : elimIdx < r.length := by rw [hprev_len r hr]; omega
  rw [dotInt_insertAt_dropAt hr_len t x]
  rcases lt_trichotomy (r.getD elimIdx 0) 0 with hneg | hzero | hpos
  · have hrn : r ∈ neg := List.mem_filter.mpr ⟨hr, by simpa using hneg⟩
    have hle : t ≤ dotInt (dropAt elimIdx r) x / ((-(r.getD elimIdx 0) : Int) : ℝ) :=
      htU _ (List.mem_map.mpr ⟨r, hrn, rfl⟩)
    have hcn_pos : (0 : ℝ) < ((-(r.getD elimIdx 0) : Int) : ℝ) := by
      have : 0 < -(r.getD elimIdx 0) := by omega
      exact_mod_cast this
    have hmul : t * ((-(r.getD elimIdx 0) : Int) : ℝ) ≤ dotInt (dropAt elimIdx r) x :=
      (le_div_iff₀ hcn_pos).mp hle
    have hcast : ((-(r.getD elimIdx 0) : Int) : ℝ) = -((r.getD elimIdx 0 : Int) : ℝ) := by
      push_cast; ring
    rw [hcast] at hmul
    linarith
  · have hrz : r ∈ prev.filter (fun r => r.getD elimIdx 0 == 0) :=
      List.mem_filter.mpr ⟨hr, by rw [hzero]; rfl⟩
    have hmem : dropAt elimIdx r ∈ fmRawTargets elimIdx prev := by
      simp only [fmRawTargets, List.mem_append, List.mem_map]
      exact Or.inl ⟨r, hrz, rfl⟩
    have hnn := hraw _ hmem
    simp only [hzero, Int.cast_zero, zero_mul, add_zero]
    exact hnn
  · have hrp : r ∈ pos := List.mem_filter.mpr ⟨hr, by simpa using hpos⟩
    have hle : -(dotInt (dropAt elimIdx r) x) / ((r.getD elimIdx 0 : Int) : ℝ) ≤ t :=
      htL _ (List.mem_map.mpr ⟨r, hrp, rfl⟩)
    have hcp_pos : (0 : ℝ) < ((r.getD elimIdx 0 : Int) : ℝ) := by exact_mod_cast hpos
    have hmul : -(dotInt (dropAt elimIdx r) x) ≤ t * ((r.getD elimIdx 0 : Int) : ℝ) :=
      (div_le_iff₀ hcp_pos).mp hle
    linarith

lemma insertAt_lt {k : Nat} (t : ℝ) (x : Nat → ℝ) {i : Nat} (hi : i < k) :
    insertAt k t x i = x i := by
  simp [insertAt, hi]

/-! ### Section 3: Exact Integer Tables (`B2`, `R0..R7`, and Flattened FM Certificates) -/

/-- Internal table chunk for Fourier–Motzkin certificate. -/
abbrev z0 : Int := 0

/-- Internal table chunk for Fourier–Motzkin certificate. -/
abbrev p1 : Int := 1
/-- Internal table chunk for Fourier–Motzkin certificate. -/
abbrev m1 : Int := -1
/-- Internal table chunk for Fourier–Motzkin certificate. -/
abbrev p2 : Int := 2
/-- Internal table chunk for Fourier–Motzkin certificate. -/
abbrev m2 : Int := -2
/-- Internal table chunk for Fourier–Motzkin certificate. -/
abbrev p3 : Int := 3
/-- Internal table chunk for Fourier–Motzkin certificate. -/
abbrev m3 : Int := -3

/-- Exact `20 × 27` binary moment matrix `B2` (columns lexicographic over `{0,1,2}³`). -/
def B2Matrix : List (List Int) := [
  [p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,p1,p1,p1,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,p1,p1,p1,p1,p1,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0],
  [p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0],
  [p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,p1,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,p1,z0,z0,p1,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0],
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0]
]

/-- Initial 27 positivity rows `W_c(v, t) ≥ 0` in canonical coloring order `c = 0..26`. -/
def R0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,m1,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,z0,m1,z0,z0,m1,p1,z0,p1,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p1,z0,z0,p2,p1,z0,m2,m1,z0,z0,p1,z0,z0,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,m1,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,m1,z0,z0,p1,p1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,z0,z0,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,z0,p1,m1,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,z0,p1,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,m1,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,z0,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,z0,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0,z0,z0,z0]
]

/-- Active inequality table after FM Step 1 (30 rows in `ℝ^26`). -/
def R1 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,z0,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,p1,m1,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,p1,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,m1,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,m1,z0,m1,m1,z0,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m2,m1,z0,p2,p1,z0,m1,z0,p1,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,m1,m1,z0,p1,p1,z0,m2,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,z0,z0,p1,p1,z0,m1]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R2p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m2,m1,z0,p2,p1,z0,m1,p1,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,m1,m1,z0,p1,p1,z0,m2,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,z0,p1,p1,z0,m1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,m1,z0,z0,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,m1,z0,m1,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,z0,p1,p1,z0,p3,p2,z0,m3,m3,m2,z0,m1,m1,m1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m1,m1,z0,z0,m1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,z0,m1,z0,z0]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R2p1 : List (List Int) := [
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,m1,z0,p1]
]

/-- Active inequality table after FM Step 2 (33 rows in `ℝ^25`). -/
def R2 : List (List Int) := R2p0 ++ R2p1

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R3p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,m1,m1],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,p1,p1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m1,m1,z0,m1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,p1,z0,p1,p1,z0,m1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p1,z0,z0,m2,m1,z0,z0,p1,z0,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,z0,p1,p1,z0,p2,p1,z0,m2,m2,m1,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R3p1 : List (List Int) := [
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,z0,z0,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,z0,p1,p1,z0,p3,p2,z0,m3,m3,m2,z0,m1,m1,p1,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,z0,z0,p1,z0,m1,m1,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,p1,p1,z0,p1,p1,z0,m1,m2,m2,m1,m1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m2,p1,p1,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,p1,z0,z0,p1,p1,z0,z0,m2,m1,m1,m2,p1,z0,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,p1,p1,p1,p1,p2,p1,z0,m2,m2,m2,m2,z0,z0,p1,p1]
]

/-- Active inequality table after FM Step 3 (43 rows in `ℝ^24`). -/
def R3 : List (List Int) := R3p0 ++ R3p1

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R4p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p1,z0,z0,m2,m1,z0,z0,p1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,z0,z0,p1],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,z0,z0,p1,z0,m1,m1,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m2,p1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,p1,z0,z0,p1,p1,z0,z0,m2,m1,m1,m2,p1,z0,p1],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1,z0,z0,z0],
  [z0,z0,p1,m1,z0,z0,p1,p1,z0,m1,z0,m1,m2,p1,z0,m1,m1,z0,p1,p2,z0,z0,p1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,m1,z0,z0,p1,z0,z0,p1,z0,p1,z0]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R4p1 : List (List Int) := [
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,p1,p1,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,z0,m1,m1,z0,p1,z0,z0,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,p1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,p1,z0,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m2,z0,z0,p2,z0,m1,z0,m1,p1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,m1,z0,z0,p1,z0,m1,m1,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0,m1,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1,m1,m1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0,m1,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p1,z0,m1,m1,m1,z0,p1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,p1,m1,m1,z0,z0,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,p1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,p1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,m1,m1,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p2,p1,m1,m2,m2,m1,p1,m1,m1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0,m1,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,p1,p1,z0,m1,m2,m2,m1,z0,z0,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p2,p2,z0,m2,m3,m2,z0,m1,m1,p1],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1,m1,z0,m1]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R4p2 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m2,z0,z0,p2,m1,m2,m1,m1,p1,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,p1,z0,z0,z0,p1,z0,m1,m1,m1,m1,m1,z0,z0,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,p1,p2,z0,z0,z0,z0,m1,m2,m3,p1,p1,p1]
]

/-- Active inequality table after FM Step 4 (69 rows in `ℝ^23`). -/
def R4 : List (List Int) := R4p0 ++ R4p1 ++ R4p2

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R5p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p1,z0,z0,m2,m1,z0,z0,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,z0,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,p1,z0,z0,p1,p1,z0,z0,m2,m1,m1,m2,p1,p1],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1,z0,z0],
  [z0,z0,p1,m1,z0,z0,p1,p1,z0,m1,z0,m1,m2,p1,z0,m1,m1,z0,p1,p2,z0,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,z0,m1,m1,z0,p1,z0,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,m1],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0,m1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R5p1 : List (List Int) := [
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p1,z0,m1,m1,m1,z0,p1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,p1,p1,z0,m1,m2,m2,m1,z0,p1],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2,z0,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,p1,z0,z0,z0,p1,z0,m1,m1,m1,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,z0,p1],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p2,p1,m1,m2,m2,m1,p1,m1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p2,p2,z0,m2,m3,m2,z0,m1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,z0,p1,p1,z0,z0,m1,z0,m1,m2,p1,p1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,p1,z0,m1,z0,z0,z0,m2,m1,z0,p1,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0,m1,z0],
  [z0,z0,p1,m1,z0,z0,z0,p2,p1,m1,z0,z0,m1,p1,p1,z0,m2,m2,m1,p1,z0,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p2,z0,m1,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,z0,p1],
  [z0,z0,p1,m2,z0,z0,z0,p3,p1,m1,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,p1,p2]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R5p2 : List (List Int) := [
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,p1,z0,z0,m1,z0,p1,p1,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p2,z0,m1,p1,z0,m1,p1,z0,z0,m3,m1,p1,p1,p1,p1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,z0,p1,p2,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,m1,z0,p1,p1,z0,m1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,p1,m1,m1,z0,m1,z0,z0,m1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,p1,z0,m1,m2,z0,z0],
  [z0,z0,z0,m1,z0,p1,z0,p2,p1,z0,m1,z0,p1,z0,z0,z0,m1,m1,m1,m1,p1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,m1,z0,p1,p1,p1,z0,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,m1,z0,p1,z0,p1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,m1,z0,m1,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,p1,p1,p1,m1,m2,m1,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m2,m2,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,p1,z0,z0,m1,m1,m1,m1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p1,z0,z0,m1,m1,z0,z0,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p1,p1,z0,m1,m2,m1,z0,z0,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m1,z0,z0,p1,m1,m2,m1,m1,m1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,p1,p2,p1,z0,z0,m1,m1,m2,m3,p1,p1]
]

/-- Active inequality table after FM Step 5 (87 rows in `ℝ^22`). -/
def R5 : List (List Int) := R5p0 ++ R5p1 ++ R5p2

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R6p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,m1,m1,m1]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R6p1 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,p1,z0,m1,z0,z0,z0,m2,m1,z0,p1,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,m1,z0,p1,p1,z0,m1,p1],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,p1,m1,m1,z0,m1,z0,z0,m1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,p1,z0,m1,m2,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,m1,z0,p1,p1,p1,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,m1,z0,p1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m2,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0,m1],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1,m1],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,z0,p1,p2,z0,m1,m1,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,m1,z0,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,p1,p1,p1,m1,m2,m1,m2],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m1,z0,z0,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,z0,z0,m1,m1,m1,z0,p1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m2,m1,z0,m1,m1,z0,p1,p1,p1,z0,p1]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R6p2 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m2,m2,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,m1,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,p2,p1,z0,z0,z0,z0,m1,m1,z0,m2,m1,z0,z0,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,p1,z0,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m2,m2,m1],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,m1,z0,m1,z0,z0,p2,p1,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,z0,p1,z0,m1,z0,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,z0,z0,p1,z0,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,z0,z0,p1,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,m1,m1,z0,z0,m1,p1],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,p1,m2,m1,p1,m1,m1,z0,p1,p1,z0,m2,p1],
  [z0,z0,p1,z0,p1,z0,p1,z0,m1,m2,z0,m1,m2,z0,m1,m2,z0,p1,p2,p3,z0],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,z0,m1,m2,z0,z0,m1,z0,z0,p1,p2,m1],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,p1,z0,m2,z0,z0,m1,m1,m1,z0,p2,m1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,m1,z0,z0,m1,z0,z0,p1,p2,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,z0,z0,m1,z0,p1,m1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,p1,z0,m1,m2,m1,p1,m1],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,z0,m1,m2,z0,z0,p1,p2,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,z0,z0,m1,z0,m1,z0,p1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,p1,p1,m1,z0,z0,m1,m1,m2,m1,p1,m1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,p1,z0,z0,m1,z0,m1,m1,z0,z0],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,z0,p1,m1,z0,z0,p2,z0,m1,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,p1,p1,z0,p1,z0,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,z0,p1,z0,m1,m2,m1,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m2,m2,m1,z0,m1],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,p1,z0,m2,m1,m1,z0,p2,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,p1,p1,m1,m1,m2,m1,p1,m2]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R6p3 : List (List Int) := [
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,p1,p1,m1,m1,m2,m1,p1,m1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,m1,z0,m1,m1,z0,p2,p2,p1,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,m1,z0,p1,p1,z0,z0,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,p1,z0,m1,m1,z0,p1,z0,m1,p1],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,p1,m2,m1,p1,m1,m1,z0,p2,p2,z0,m2,p1],
  [z0,z0,p1,z0,p1,z0,z0,p1,z0,m2,z0,z0,m1,z0,z0,m1,m1,m1,z0,p2,z0],
  [z0,z0,p1,z0,z0,z0,z0,p1,p1,m1,z0,z0,m1,z0,p1,z0,m1,m2,m1,p1,m1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,p1],
  [z0,z0,p1,z0,p1,z0,z0,p1,m1,m2,p1,z0,z0,z0,m1,m1,m2,z0,p1,p1,p1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,p2,z0,z0,p1,m1,m3,z0,z0,z0,z0,m1,m2,m1,z0,p1,p2,p1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,m1,z0,m1,m1,z0,p1,p2,p2,p1],
  [z0,z0,p1,z0,p1,z0,z0,p1,m1,m2,p1,z0,m1,z0,m1,m1,m2,z0,p2,p2,p1],
  [z0,z0,z0,z0,p1,p1,z0,p1,z0,m1,m1,z0,p1,m1,m1,m1,z0,z0,z0,z0,p1],
  [z0,p1,z0,z0,z0,p2,z0,z0,z0,z0,m3,m1,p1,m2,m1,z0,p2,p1,z0,m1,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,z0,m1,m1,z0,z0,p1,p1,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,m1,z0,p1,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,p1,p2,z0,m1,m1,z0,z0,m1,m2,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m1,m2,m2,z0]
]

/-- Active inequality table after FM Step 6 (118 rows in `ℝ^21`). -/
def R6 : List (List Int) := R6p0 ++ R6p1 ++ R6p2 ++ R6p3

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R7p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,p1,z0,m1,z0,z0,z0,m2,m1,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,z0,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,p1,z0,m1,m2],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,z0,z0]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R7p1 : List (List Int) := [
  [z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m2,m2,m1,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,z0,p1],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,m1,z0,m1,z0,z0,p2,p1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,z0,z0,p1,z0,m1,z0],
  [z0,z0,p1,z0,p1,z0,p1,z0,m1,m2,z0,m1,m2,z0,m1,m2,z0,p1,p2,p3],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,m1,z0,z0,m1,z0,z0,p1,p2],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,z0,m1,m2,z0,z0,p1,p2],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,p1,z0,z0,m1,z0,m1,m1,z0],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,z0,p1,m1,z0,z0,p2,z0,m1,m1],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,z0,p1,z0,m1,m2,m1,z0,p1],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,p1,z0,z0,p1,z0,m2,z0,z0,m1,z0,z0,m1,m1,m1,z0,p2],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m1,m2,m2],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m2,m2]
]

/-- Internal table chunk for Fourier–Motzkin certificate. -/
def R7p2 : List (List Int) := [
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,z0,p1,p2,z0,m1,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,m1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,p1,p1,p1,m1,m2,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m1,z0,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,p1,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m2,m2],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,z0,p1,z0,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,z0,z0,p1,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,p1,m1,m2,m1],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,z0,m1,m2,z0,z0,m1,z0,z0,p1,p2],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,p1,z0,m2,z0,z0,m1,m1,m1,z0,p2],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,z0,z0,m1,z0,p1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,p1,z0,m1,m2,m1,p1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,z0,z0,m1,z0,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,p1,p1,m1,z0,z0,m1,m1,m2,m1,p1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,p1,p1,z0,p1,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m2,m2,m1,z0],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,p1,z0,m2,m1,m1,z0,p2],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,p1,p1,m1,m1,m2,m1,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,p1,p1,m1,m1,m2,m1,p1],
  [z0,z0,p1,z0,z0,z0,z0,p1,p1,m1,z0,z0,m1,z0,p1,z0,m1,m2,m1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,p1,p1,m1,z0,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,p1,z0,z0,p1,p1,m1,z0,p1,z0,z0,z0,m1,m1,m2,m1,p1]
]

/-- Final 94 irredundant facets of `P_POVM(3, 3)` in `ℝ²⁰`. -/
def R7 : List (List Int) := R7p0 ++ R7p1 ++ R7p2


end POVM3.FM94

end

end Papers.marcus_de_oliveira_3eig_povm
