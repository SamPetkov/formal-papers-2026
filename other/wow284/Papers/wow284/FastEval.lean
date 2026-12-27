module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Balanced-tree finite evaluation and exact Bareiss LDL verification

This helper module provides structurally recursive divide-and-conquer boolean
quantifiers, balanced integer/natural sums over `Fin n`, balanced binary tree
lookup tables, bitmask graph reflection lemmas, and an exact fraction-free
Bareiss `LDLᵀ` certificate verifier. All evaluators are structurally recursive
with depth well below Lean's default `maxRecDepth`, avoiding any `set_option`
overrides.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.FastEval

open scoped BigOperators
open Matrix

/-- Structurally recursive divide-and-conquer conjunction over `[lo, lo + len)`. -/
def allRangeFuel (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => p lo
  | fuel + 1, lo, len =>
    let half := len / 2
    allRangeFuel p fuel lo half && allRangeFuel p fuel (lo + half) (len - half)

/-- Balanced divide-and-conquer conjunction over `[lo, lo + len)` (supports `len ≤ 64`). -/
def allRange (p : ℕ → Bool) (lo len : ℕ) : Bool :=
  allRangeFuel p 7 lo len

lemma allRangeFuel_eq_true (p : ℕ → Bool) :
    ∀ (fuel lo len : ℕ), allRangeFuel p fuel lo len = true →
      ∀ k, lo ≤ k → k < lo + len → p k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len h
    simp [allRangeFuel] at h
  | succ fuel ih =>
    intro lo len h k hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      simp only [allRangeFuel] at h
      have hk : k = lo := by omega
      subst hk
      exact h
    | n + 2 =>
      simp only [allRangeFuel, Bool.and_eq_true] at h
      set half := (n + 2) / 2
      by_cases hk : k < lo + half
      · exact ih lo half h.1 k hlo hk
      · exact ih (lo + half) (n + 2 - half) h.2 k (by omega) (by omega)

lemma allRange_eq_true (p : ℕ → Bool) (len lo : ℕ) (h : allRange p lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → p k = true :=
  allRangeFuel_eq_true p 7 lo len h

/-- Lift a balanced-tree boolean check over `[0, n)` to `∀ i : Fin n, P i`. -/
theorem forall_fin_of_allRange {n : ℕ} (p : ℕ → Bool) (P : Fin n → Prop)
    (hp : ∀ i : Fin n, p i.val = true → P i)
    (h : allRange p 0 n = true) : ∀ i : Fin n, P i := by
  intro i
  exact hp i (allRange_eq_true p n 0 h i.val (Nat.zero_le _) (by simp))

/-- Lift a 2D balanced-tree boolean check over `[0, m) × [0, n)` to `Fin m × Fin n`. -/
theorem forall_fin2_of_allRange {m n : ℕ} (p : ℕ → ℕ → Bool) (P : Fin m → Fin n → Prop)
    (hp : ∀ i : Fin m, ∀ j : Fin n, p i.val j.val = true → P i j)
    (h : allRange (fun i => allRange (fun j => p i j) 0 n) 0 m = true) :
    ∀ i : Fin m, ∀ j : Fin n, P i j := by
  intro i j
  have hi := allRange_eq_true (fun i => allRange (fun j => p i j) 0 n) m 0 h
    i.val (Nat.zero_le _) (by simp)
  have hj := allRange_eq_true (fun j => p i.val j) n 0 hi
    j.val (Nat.zero_le _) (by simp)
  exact hp i j hj

/-- Structurally recursive divide-and-conquer sum of `f : ℕ → ℤ` over `[lo, lo + len)`. -/
def sumRangeIntFuel (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | _, _, 0 => 0
  | _, lo, 1 => f lo
  | 0, _, _ => 0
  | fuel + 1, lo, len =>
    let half := len / 2
    sumRangeIntFuel f fuel lo half + sumRangeIntFuel f fuel (lo + half) (len - half)

/-- Balanced divide-and-conquer sum of `f : ℕ → ℤ` over `[lo, lo + len)` (for `len ≤ 64`). -/
def sumRangeInt (f : ℕ → ℤ) (lo len : ℕ) : ℤ :=
  sumRangeIntFuel f 7 lo len

lemma sumRangeIntFuel_eq_sum_Ico (f : ℕ → ℤ) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
      sumRangeIntFuel f fuel lo len = ∑ k ∈ Finset.Ico lo (lo + len), f k := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen
    match len with
    | 0 => simp [sumRangeIntFuel]
    | 1 => simp [sumRangeIntFuel]
    | _ + 2 => omega
  | succ fuel ih =>
    intro lo len hlen
    match len with
    | 0 => simp [sumRangeIntFuel]
    | 1 => simp [sumRangeIntFuel]
    | n + 2 =>
      simp only [sumRangeIntFuel]
      set half := (n + 2) / 2
      have hpow : n + 2 ≤ 2 * 2 ^ fuel := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hlen
      have h1 : half ≤ 2 ^ fuel := by omega
      have h2 : n + 2 - half ≤ 2 ^ fuel := by omega
      rw [ih lo half h1, ih (lo + half) (n + 2 - half) h2]
      have heq : lo + half + (n + 2 - half) = lo + (n + 2) := by omega
      rw [heq]
      exact Finset.sum_Ico_consecutive f (by omega) (by omega)

/-- Balanced `sumRangeInt` matches `∑ k : Fin n, f k.val` for `n ≤ 64`. -/
theorem sum_fin_eq_sumRangeInt {n : ℕ} (f : ℕ → ℤ) (hn : n ≤ 64 := by omega) :
    (∑ k : Fin n, f k.val) = sumRangeInt f 0 n := by
  have hlen : n ≤ 2 ^ 7 := by omega
  rw [sumRangeInt, sumRangeIntFuel_eq_sum_Ico f 7 0 n hlen, Nat.zero_add,
    ← Finset.range_eq_Ico, Fin.sum_univ_eq_sum_range]

/-- Structurally recursive divide-and-conquer sum of `f : ℕ → ℕ` over `[lo, lo + len)`. -/
def sumRangeNatFuel (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, lo, 1 => f lo
  | 0, _, _ => 0
  | fuel + 1, lo, len =>
    let half := len / 2
    sumRangeNatFuel f fuel lo half + sumRangeNatFuel f fuel (lo + half) (len - half)

/-- Balanced divide-and-conquer sum of `f : ℕ → ℕ` over `[lo, lo + len)` (for `len ≤ 64`). -/
def sumRangeNat (f : ℕ → ℕ) (lo len : ℕ) : ℕ :=
  sumRangeNatFuel f 7 lo len

lemma sumRangeNatFuel_eq_sum_Ico (f : ℕ → ℕ) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
      sumRangeNatFuel f fuel lo len = ∑ k ∈ Finset.Ico lo (lo + len), f k := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen
    match len with
    | 0 => simp [sumRangeNatFuel]
    | 1 => simp [sumRangeNatFuel]
    | _ + 2 => omega
  | succ fuel ih =>
    intro lo len hlen
    match len with
    | 0 => simp [sumRangeNatFuel]
    | 1 => simp [sumRangeNatFuel]
    | n + 2 =>
      simp only [sumRangeNatFuel]
      set half := (n + 2) / 2
      have hpow : n + 2 ≤ 2 * 2 ^ fuel := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hlen
      have h1 : half ≤ 2 ^ fuel := by omega
      have h2 : n + 2 - half ≤ 2 ^ fuel := by omega
      rw [ih lo half h1, ih (lo + half) (n + 2 - half) h2]
      have heq : lo + half + (n + 2 - half) = lo + (n + 2) := by omega
      rw [heq]
      exact Finset.sum_Ico_consecutive f (by omega) (by omega)

/-- Balanced `sumRangeNat` matches `∑ k : Fin n, f k.val` for `n ≤ 64`. -/
theorem sum_fin_eq_sumRangeNat {n : ℕ} (f : ℕ → ℕ) (hn : n ≤ 64 := by omega) :
    (∑ k : Fin n, f k.val) = sumRangeNat f 0 n := by
  have hlen : n ≤ 2 ^ 7 := by omega
  rw [sumRangeNat, sumRangeNatFuel_eq_sum_Ico f 7 0 n hlen, Nat.zero_add,
    ← Finset.range_eq_Ico, Fin.sum_univ_eq_sum_range]

/-- Express `(Finset.univ.filter P).card` via `sumRangeNat` and a boolean test. -/
theorem card_filter_fin_eq_sumRangeNat {n : ℕ}
    (P : Fin n → Prop) [DecidablePred P]
    (b : ℕ → Bool) (hb : ∀ i : Fin n, P i ↔ b i.val = true) (hn : n ≤ 64 := by omega) :
    (Finset.univ.filter P).card = sumRangeNat (fun k => if b k then 1 else 0) 0 n := by
  rw [← sum_fin_eq_sumRangeNat _ hn, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P i
  · have hbi : b i.val = true := (hb i).mp h
    simp [h, hbi]
  · have hbi : b i.val = false := by
      cases hc : b i.val
      · rfl
      · exact False.elim (h ((hb i).mpr hc))
    simp [h, hbi]

/-- Construct a `Matrix (Fin n) (Fin n) ℤ` from a pure `ℕ → ℕ → ℤ` function. -/
def ofNatFun {n : ℕ} (f : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => f i.val j.val

/-- Matrix product entry via `sumRangeInt` (for `n ≤ 64`). -/
theorem mul_apply_ofNatFun {n : ℕ}
    (A B : ℕ → ℕ → ℤ) (i j : Fin n) (hn : n ≤ 64 := by omega) :
    (ofNatFun (n := n) A * ofNatFun (n := n) B) i j =
      sumRangeInt (fun k => A i.val k * B k j.val) 0 n := by
  simp only [Matrix.mul_apply, ofNatFun]
  exact sum_fin_eq_sumRangeInt (fun k => A i.val k * B k j.val) hn

/-- Prove a row-slice of `ofNatFun A * ofNatFun B = ofNatFun C` by `allRange`. -/
theorem matrix_mul_rows_of_allRange {n : ℕ}
    (A B C : ℕ → ℕ → ℤ) (lo len : ℕ)
    (h : allRange (fun i => allRange (fun j =>
      decide (sumRangeInt (fun k => A i k * B k j) 0 n = C i j)) 0 n) lo len = true)
    (hn : n ≤ 64 := by omega) :
    ∀ (i j : Fin n), lo ≤ i.val → i.val < lo + len →
      (ofNatFun (n := n) A * ofNatFun (n := n) B) i j = ofNatFun (n := n) C i j := by
  intro i j hlo hhi
  have hi := allRange_eq_true _ len lo h i.val hlo hhi
  have hj := allRange_eq_true _ n 0 hi j.val (Nat.zero_le _) (by simp)
  rw [mul_apply_ofNatFun A B i j hn, ofNatFun]
  exact of_decide_eq_true hj

/-- Prove `ofNatFun A * ofNatFun B = ofNatFun C` by `allRange`. -/
theorem matrix_mul_eq_of_allRange {n : ℕ}
    (A B C : ℕ → ℕ → ℤ)
    (h : allRange (fun i => allRange (fun j =>
      decide (sumRangeInt (fun k => A i k * B k j) 0 n = C i j)) 0 n) 0 n = true)
    (hn : n ≤ 64 := by omega) :
    ofNatFun (n := n) A * ofNatFun (n := n) B = ofNatFun (n := n) C := by
  ext i j
  exact matrix_mul_rows_of_allRange A B C 0 n h hn i j (Nat.zero_le _) (by simp)

/-! ### Exact fraction-free Bareiss LDLᵀ verification -/

/-- Unit lower-triangular rational factor `L_{i,j} = B_{i,j} / d_{j+1}` from Bareiss data. -/
def bareissL {n : ℕ} (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (B i.val j.val : ℚ) / (d (j.val + 1) : ℚ)

/-- Rational diagonal pivots `pivot_k = d_{k+1} / d_k` from Bareiss leading minors. -/
def bareissPivot {n : ℕ} (d : ℕ → ℤ) : Fin n → ℚ :=
  fun k => (d (k.val + 1) : ℚ) / (d k.val : ℚ)

/-- Diagonal pivot matrix `Delta = diag(bareissPivot d)`. -/
def bareissDelta {n : ℕ} (d : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal (bareissPivot d)

/-- Strict positivity of Bareiss rational pivots from positive leading minors. -/
theorem bareissPivot_pos {n : ℕ} (d : ℕ → ℤ) (hd0 : d 0 = 1)
    (hd : ∀ k : Fin n, 0 < d (k.val + 1)) (k : Fin n) :
    0 < bareissPivot d k := by
  unfold bareissPivot
  have hnum : (0 : ℚ) < (d (k.val + 1) : ℚ) := by exact_mod_cast hd k
  have hden : (0 : ℚ) < (d k.val : ℚ) := by
    cases hk : k.val with
    | zero =>
      rw [hd0]
      norm_num
    | succ m =>
      have hm : m < n := by omega
      have hpos := hd ⟨m, hm⟩
      exact_mod_cast hpos
  exact div_pos hnum hden

/-- A Bareiss factor with `B i j = 0` for `i < j` and `B i i = d (i + 1) > 0` has det `1`. -/
theorem bareissL_det_eq_one {n : ℕ} (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ)
    (hlow : ∀ i j : Fin n, i < j → B i.val j.val = 0)
    (hdiag : ∀ i : Fin n, B i.val i.val = d (i.val + 1))
    (hd : ∀ i : Fin n, 0 < d (i.val + 1)) :
    (bareissL (n := n) B d).det = 1 := by
  have htri : (bareissL (n := n) B d).IsLowerTriangular := by
    intro i j hij
    simp only [bareissL, hlow i j hij, Int.cast_zero, zero_div]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp only [bareissL, hdiag i]
  have hne : (d (i.val + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (hd i))
  exact div_self hne

/-- Left inverse `L⁻¹ * L = 1` for unit lower-triangular Bareiss `L`. -/
theorem bareissL_left_inv {n : ℕ} (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ)
    (hlow : ∀ i j : Fin n, i < j → B i.val j.val = 0)
    (hdiag : ∀ i : Fin n, B i.val i.val = d (i.val + 1))
    (hd : ∀ i : Fin n, 0 < d (i.val + 1)) :
    (bareissL (n := n) B d)⁻¹ * bareissL (n := n) B d = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [bareissL_det_eq_one B d hlow hdiag hd]
  exact isUnit_one

/-- Right inverse `L * L⁻¹ = 1` for unit lower-triangular Bareiss `L`. -/
theorem bareissL_right_inv {n : ℕ} (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ)
    (hlow : ∀ i j : Fin n, i < j → B i.val j.val = 0)
    (hdiag : ∀ i : Fin n, B i.val i.val = d (i.val + 1))
    (hd : ∀ i : Fin n, 0 < d (i.val + 1)) :
    bareissL (n := n) B d * (bareissL (n := n) B d)⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  rw [bareissL_det_eq_one B d hlow hdiag hd]
  exact isUnit_one

/-- Tail-recursive integer Bareiss remainder check for entry `(i, j)`. -/
def bareissCheckLoop (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (i j : ℕ) : ℕ → ℕ → ℤ → Bool
  | _, 0, r => decide (r = 0)
  | k, steps + 1, r =>
    let num := d (k + 1) * r - B i k * B j k
    let dk := d k
    decide (num % dk = 0) && bareissCheckLoop B d i j (k + 1) steps (num / dk)

lemma bareissCheckLoop_sound (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (i j : ℕ) :
    ∀ (steps k : ℕ) (r : ℤ),
      (∀ t, k ≤ t → t ≤ k + steps → d t ≠ 0) →
      bareissCheckLoop B d i j k steps r = true →
      ∑ t ∈ Finset.Ico k (k + steps),
        ((B i t : ℚ) * (B j t : ℚ)) / ((d t : ℚ) * (d (t + 1) : ℚ)) =
        (r : ℚ) / (d k : ℚ) := by
  intro steps
  induction steps with
  | zero =>
    intro k r _ hchk
    simp only [bareissCheckLoop] at hchk
    have hr : r = 0 := of_decide_eq_true hchk
    simp [hr]
  | succ steps ih =>
    intro k r hd hchk
    simp only [bareissCheckLoop, Bool.and_eq_true] at hchk
    set num : ℤ := d (k + 1) * r - B i k * B j k
    set dk : ℤ := d k
    have hmod : num % dk = 0 := of_decide_eq_true hchk.1
    have hdiv : dk * (num / dk) = num := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
    have hdk_ne : (dk : ℚ) ≠ 0 := by exact_mod_cast hd k le_rfl (by omega)
    have hdk1_ne : (d (k + 1) : ℚ) ≠ 0 := by exact_mod_cast hd (k + 1) (by omega) (by omega)
    have htail := ih (k + 1) (num / dk) (fun t ht1 ht2 => hd t (by omega) (by omega)) hchk.2
    have hsplit : Finset.Ico k (k + (steps + 1)) =
        insert k (Finset.Ico (k + 1) (k + 1 + steps)) := by
      have hle : k < k + (steps + 1) := by omega
      have hico := Finset.insert_Ico_succ_left_eq_Ico hle
      have heq : k + 1 + steps = k + (steps + 1) := by omega
      rw [heq]
      simpa [Nat.succ_eq_add_one] using hico.symm
    rw [hsplit, Finset.sum_insert (by simp), htail]
    have hdivQ : (dk : ℚ) * ((num / dk : ℤ) : ℚ) =
        (d (k + 1) : ℚ) * (r : ℚ) - (B i k : ℚ) * (B j k : ℚ) := by
      exact_mod_cast hdiv
    change ((B i k : ℚ) * (B j k : ℚ)) / ((dk : ℚ) * (d (k + 1) : ℚ)) +
        ((num / dk : ℤ) : ℚ) / (d (k + 1) : ℚ) = (r : ℚ) / (dk : ℚ)
    field_simp [hdk_ne, hdk1_ne]
    linarith [hdivQ]

/-- Single-entry Bareiss `LDLᵀ` check: `bareissCheckEntry M B d i j`. -/
def bareissCheckEntry (M B : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (i j : ℕ) : Bool :=
  bareissCheckLoop B d i j 0 (min i j + 1) (M i j)

/-- Verify `(L * Delta * Lᵀ) i j = M i j` for a single entry `(i, j)`. -/
theorem bareiss_ldl_entry {n : ℕ} (M B : ℕ → ℕ → ℤ) (d : ℕ → ℤ)
    (hd0 : d 0 = 1)
    (hd : ∀ k : Fin n, 0 < d (k.val + 1))
    (hlow : ∀ i j : Fin n, i < j → B i.val j.val = 0)
    (i j : Fin n)
    (hchk : bareissCheckEntry M B d i.val j.val = true) :
    (bareissL (n := n) B d * bareissDelta (n := n) d *
      (bareissL (n := n) B d).transpose) i j = (M i.val j.val : ℚ) := by
  have hd_ne : ∀ t, 0 ≤ t → t ≤ 0 + (min i.val j.val + 1) → d t ≠ 0 := by
    intro t _ ht
    cases t with
    | zero =>
      rw [hd0]
      omega
    | succ m =>
      have hm : m < n := by omega
      exact ne_of_gt (hd ⟨m, hm⟩)
  have hsum := bareissCheckLoop_sound B d i.val j.val (min i.val j.val + 1) 0 (M i.val j.val)
    hd_ne hchk
  simp only [Nat.zero_add, hd0, Int.cast_one, div_one] at hsum
  rw [← hsum]
  simp only [Matrix.mul_apply, bareissDelta, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hterm : ∀ k : Fin n,
      (∑ x : Fin n, bareissL (n := n) B d i x * (if x = k then bareissPivot d x else 0)) *
        bareissL (n := n) B d j k =
      ((B i.val k.val : ℚ) * (B j.val k.val : ℚ)) / ((d k.val : ℚ) * (d (k.val + 1) : ℚ)) := by
    intro k
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      bareissL, bareissPivot]
    have hdk1 : (d (k.val + 1) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hd k)
    field_simp [hdk1]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun t =>
    ((B i.val t : ℚ) * (B j.val t : ℚ)) / ((d t : ℚ) * (d (t + 1) : ℚ)))]
  rw [Finset.range_eq_Ico]
  have hsub : Finset.Ico 0 (min i.val j.val + 1) ⊆ Finset.Ico 0 n := by
    intro t ht
    simp only [Finset.mem_Ico] at ht ⊢
    omega
  symm
  apply Finset.sum_subset hsub
  intro t ht hnot
  simp only [Finset.mem_Ico] at ht hnot
  have hgt : min i.val j.val < t := by omega
  have ht_lt : t < n := ht.2
  by_cases hi : i.val < t
  · have hzero : B i.val t = 0 := hlow i ⟨t, ht_lt⟩ hi
    simp [hzero]
  · have hj : j.val < t := by omega
    have hzero : B j.val t = 0 := hlow j ⟨t, ht_lt⟩ hj
    simp [hzero]

/-- Verify `(L * Delta * Lᵀ) i j = M i j` for rows `[lo, lo + len)` and `j ≤ i`. -/
theorem bareiss_ldl_rows_le {n : ℕ} (M B : ℕ → ℕ → ℤ) (d : ℕ → ℤ)
    (hd0 : d 0 = 1)
    (hd : ∀ k : Fin n, 0 < d (k.val + 1))
    (hlow : ∀ i j : Fin n, i < j → B i.val j.val = 0)
    (lo len : ℕ)
    (h : allRange (fun i => allRange (fun j =>
      bareissCheckEntry M B d i j) 0 (i + 1)) lo len = true) :
    ∀ (i j : Fin n), lo ≤ i.val → i.val < lo + len → j.val ≤ i.val →
      (bareissL (n := n) B d * bareissDelta (n := n) d *
        (bareissL (n := n) B d).transpose) i j = (M i.val j.val : ℚ) := by
  intro i j hlo hhi hji
  have hi := allRange_eq_true _ len lo h i.val hlo hhi
  have hj := allRange_eq_true _ (i.val + 1) 0 hi j.val (Nat.zero_le _) (by omega)
  exact bareiss_ldl_entry M B d hd0 hd hlow i j hj

/-- Combine symmetric `j ≤ i` verification into full matrix identity `L * Delta * Lᵀ = M`. -/
theorem bareiss_ldl_eq_of_le {n : ℕ} (M B : ℕ → ℕ → ℤ) (d : ℕ → ℤ)
    (hsym : ∀ i j : Fin n, M i.val j.val = M j.val i.val)
    (hle : ∀ i j : Fin n, j.val ≤ i.val →
      (bareissL (n := n) B d * bareissDelta (n := n) d *
        (bareissL (n := n) B d).transpose) i j = (M i.val j.val : ℚ)) :
    bareissL (n := n) B d * bareissDelta (n := n) d *
      (bareissL (n := n) B d).transpose =
      (ofNatFun (n := n) M).map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.map_apply, Int.coe_castRingHom, ofNatFun]
  by_cases hji : j.val ≤ i.val
  · exact hle i j hji
  · have hij : i.val ≤ j.val := by omega
    have hsymL :
        (bareissL (n := n) B d * bareissDelta (n := n) d *
          (bareissL (n := n) B d).transpose) i j =
        (bareissL (n := n) B d * bareissDelta (n := n) d *
          (bareissL (n := n) B d).transpose) j i := by
      have htr : (bareissL (n := n) B d * bareissDelta (n := n) d *
          (bareissL (n := n) B d).transpose).transpose =
        bareissL (n := n) B d * bareissDelta (n := n) d *
          (bareissL (n := n) B d).transpose := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          bareissDelta, Matrix.diagonal_transpose, Matrix.mul_assoc]
      calc (bareissL (n := n) B d * bareissDelta (n := n) d *
              (bareissL (n := n) B d).transpose) i j
          = (bareissL (n := n) B d * bareissDelta (n := n) d *
              (bareissL (n := n) B d).transpose).transpose i j := by rw [htr]
        _ = (bareissL (n := n) B d * bareissDelta (n := n) d *
              (bareissL (n := n) B d).transpose) j i := rfl
    rw [hsymL, hle j i hij, hsym i j]

/-! ### Balanced binary tree lookup tables and bitmask graph helpers -/

/-- Balanced binary decision tree for `O(log n)` kernel lookup on `ℕ`. -/
inductive BTree (α : Type) : Type
  | leaf (val : α) : BTree α
  | node (mid : ℕ) (left right : BTree α) : BTree α

/-- Compact 2-element balanced tree helper. -/
def BTree.b2 {α : Type} (lo : ℕ) (a b : α) : BTree α :=
  .node (lo + 1) (.leaf a) (.leaf b)

/-- Compact 4-element balanced tree helper. -/
def BTree.b4 {α : Type} (lo : ℕ) (a b c d : α) : BTree α :=
  .node (lo + 2) (.b2 lo a b) (.b2 (lo + 2) c d)

/-- Compact 8-element balanced tree helper. -/
def BTree.b8 {α : Type} (lo : ℕ) (a b c d e f g h : α) : BTree α :=
  .node (lo + 4) (.b4 lo a b c d) (.b4 (lo + 4) e f g h)

/-- Look up index `i` in a balanced binary decision tree. -/
def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf x, _ => x
  | .node mid l r, i => if i < mid then l.get i else r.get i

/-- Look up entry `(i, j)` in a 2D balanced binary tree matrix. -/
def BTree.get2 {α : Type} (M : BTree (BTree α)) (i j : ℕ) : α :=
  (M.get i).get j

/-- Look up entry `(i, j)` in a lower-triangular 2D balanced tree (`0` for `i < j`). -/
def BTree.getLower (M : BTree (BTree ℤ)) (i j : ℕ) : ℤ :=
  if j ≤ i then (M.get i).get j else 0

lemma BTree.getLower_eq_zero_of_lt (M : BTree (BTree ℤ)) {i j : ℕ} (h : i < j) :
    M.getLower i j = 0 := by
  simp [BTree.getLower, Nat.not_le.mpr h]

/-- Bitwise AND of two `n`-bit masks is nonzero iff they share a bit `< n`. -/
theorem bitwise_and_ne_zero_iff {n a b : ℕ} (ha : a < 2 ^ n) :
    (a &&& b) ≠ 0 ↔ ∃ w : Fin n, a.testBit w.val = true ∧ b.testBit w.val = true := by
  constructor
  · intro hne
    by_contra hnone
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < n
    · cases hak : a.testBit k with
      | false => simp
      | true =>
        cases hbk : b.testBit k with
        | false => simp
        | true => exact False.elim (hnone ⟨⟨k, hk⟩, hak, hbk⟩)
    · have hlt : a < 2 ^ k :=
        lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk))
      rw [Nat.testBit_lt_two_pow hlt]
      simp
  · rintro ⟨w, haw, hbw⟩ hzero
    have hbit := congrArg (fun x => x.testBit w.val) hzero
    rw [Nat.testBit_and, Nat.zero_testBit, haw, hbw] at hbit
    exact Bool.noConfusion hbit

/-- Boolean version of `bitwise_and_ne_zero_iff`. -/
theorem bitwise_and_bne_zero_iff {n a b : ℕ} (ha : a < 2 ^ n) :
    ((a &&& b) != 0) = true ↔
      ∃ w : Fin n, a.testBit w.val = true ∧ b.testBit w.val = true := by
  rw [bne_iff_ne]
  exact bitwise_and_ne_zero_iff ha

/-- If `a &&& b = 0`, no index satisfies both bitmask predicates. -/
theorem card_filter_eq_zero_of_and_eq_zero {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a b : ℕ} (hp : ∀ w : Fin n, P w ↔ a.testBit w.val = true ∧ b.testBit w.val = true)
    (hzero : a &&& b = 0) :
    (Finset.univ.filter P).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hpw
  rcases (hp w).mp hpw with ⟨haw, hbw⟩
  have hbit := congrArg (fun x => x.testBit w.val) hzero
  rw [Nat.testBit_and, Nat.zero_testBit, haw, hbw] at hbit
  exact Bool.noConfusion hbit

/-- If `a &&& b = 2 ^ k` with `k < n`, the matching filter has cardinality `1`. -/
theorem card_filter_eq_one_of_and_eq_two_pow {n k : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a b : ℕ} (hk : k < n)
    (hp : ∀ w : Fin n, P w ↔ a.testBit w.val = true ∧ b.testBit w.val = true)
    (hpow : a &&& b = 2 ^ k) :
    (Finset.univ.filter P).card = 1 := by
  have hset : Finset.univ.filter P = {⟨k, hk⟩} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [hp w]
    have hbit : (a &&& b).testBit w.val = (2 ^ k).testBit w.val :=
      congrArg (fun x => x.testBit w.val) hpow
    rw [Nat.testBit_and, Nat.testBit_two_pow] at hbit
    constructor
    · rintro ⟨haw, hbw⟩
      rw [haw, hbw] at hbit
      simpa [eq_comm] using hbit.symm
    · intro hwk
      subst hwk
      simpa [Bool.and_eq_true] using hbit
  rw [hset, Finset.card_singleton]

end Wow284.FastEval

end

end Papers.wow284
