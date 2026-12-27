module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join
Classifications and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q",
Hexagon 2612.01054v1 (9 December 2026), https://hexagonmath.org/2612.01054v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/bhunia-good-slopes-lean/tree/2da45f83e8fbb7cee53b56520a127a8d45643c07
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 1)

Part 1 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes

open Finset Polynomial

/-! ## Core Definitions -/

/-- Euler's totient function `φ(n) = #{a < n | gcd(n, a) = 1}`. -/
def totient (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun a => n.Coprime a)).card

/-- The set of good slopes of a permutation `f` of `ZMod n`:
    `D_n(f) = {m ∈ ZMod n | x ↦ f x + m * x is bijective}`. -/
noncomputable def GoodSlopes (n : ℕ) [NeZero n] (f : Equiv.Perm (ZMod n)) : Finset (ZMod n) :=
  letI := Classical.decPred (fun m : ZMod n => Function.Bijective (fun x : ZMod n => f x + m * x))
  Finset.univ.filter (fun m : ZMod n => Function.Bijective (fun x : ZMod n => f x + m * x))

@[simp]
lemma mem_GoodSlopes {n : ℕ} [NeZero n] {f : Equiv.Perm (ZMod n)} {m : ZMod n} :
    m ∈ GoodSlopes n f ↔ Function.Bijective (fun x : ZMod n => f x + m * x) := by
  classical
  simp [GoodSlopes]

/-- The set of extremal permutations of `ZMod n`, i.e. permutations with `|D_n(f)| = φ(n)`. -/
noncomputable def ExtremalPerms (n : ℕ) [NeZero n] : Finset (Equiv.Perm (ZMod n)) :=
  letI := Classical.decPred (fun f : Equiv.Perm (ZMod n) => (GoodSlopes n f).card = totient n)
  Finset.univ.filter (fun f : Equiv.Perm (ZMod n) => (GoodSlopes n f).card = totient n)

@[simp]
lemma mem_ExtremalPerms {n : ℕ} [NeZero n] {f : Equiv.Perm (ZMod n)} :
    f ∈ ExtremalPerms n ↔ (GoodSlopes n f).card = totient n := by
  classical
  simp [ExtremalPerms]

/-- Bhunia's Lemma 6.1 function class `L_n`:
    `g : ZMod n → ZMod n` such that `gcd((g x - g y).val, n) ≠ gcd((x - y).val, n)` for all `x ≠
    y`. -/
def IsLemma61 (n : ℕ) (g : ZMod n → ZMod n) : Prop :=
  ∀ x y : ZMod n, x ≠ y → Nat.gcd (g x - g y).val n ≠ Nat.gcd (x - y).val n

/-- The finite set of all Lemma 6.1 maps on `ZMod n`. -/
noncomputable def Lemma61Set (n : ℕ) [NeZero n] : Finset (ZMod n → ZMod n) :=
  letI := Classical.decPred (IsLemma61 n)
  Finset.univ.filter (IsLemma61 n)

@[simp]
lemma mem_Lemma61Set {n : ℕ} [NeZero n] {g : ZMod n → ZMod n} :
    g ∈ Lemma61Set n ↔ IsLemma61 n g := by
  classical
  simp [Lemma61Set]

/-- The radical `rad(n)`: product of the distinct prime divisors of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma rad_pos {n : ℕ} (hn : n ≠ 0) : 0 < rad n :=
  Nat.pos_of_dvd_of_pos (rad_dvd n) (Nat.pos_of_ne_zero hn)

lemma rad_ne_zero {n : ℕ} (hn : n ≠ 0) : rad n ≠ 0 := (rad_pos hn).ne'

/-- Projective directions `P¹(F_p) = F_p ⊔ {∞}` (`none` is `∞`, `some d` is finite slope `d`). -/
def DeterminesDir {p : ℕ} (S : Finset (ZMod p × ZMod p)) : Option (ZMod p) → Prop
  | none => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a.1 = b.1
  | some d => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a.2 - b.2 = d * (a.1 - b.1)

/-- The finite set of directions in `P¹(F_p)` determined by `S ⊆ F_p²`. -/
noncomputable def determinedDirs {p : ℕ} [NeZero p] (S : Finset (ZMod p × ZMod p)) :
    Finset (Option (ZMod p)) :=
  letI := Classical.decPred (DeterminesDir S)
  Finset.univ.filter (DeterminesDir S)

@[simp]
lemma mem_determinedDirs {p : ℕ} [NeZero p] {S : Finset (ZMod p × ZMod p)} {δ : Option (ZMod p)} :
    δ ∈ determinedDirs S ↔ DeterminesDir S δ := by
  classical
  simp [determinedDirs]

/-- `S ⊆ F_p²` is collinear if it lies inside a single affine line (vertical or non-vertical). -/
def IsCollinear {p : ℕ} (S : Finset (ZMod p × ZMod p)) : Prop :=
  (∃ c : ZMod p, ∀ a ∈ S, a.1 = c) ∨ (∃ d c : ZMod p, ∀ a ∈ S, a.2 = d * a.1 + c)

/-- The fibre-join relation on `ZMod m × ZMod q` induced by `g₁ : ZMod m × ZMod q → ZMod m`. -/
def FibreJoinRel {m q : ℕ} (g₁ : ZMod m × ZMod q → ZMod m) (x y : ZMod m × ZMod q) : Prop :=
  ∃ v : (ZMod m)ˣ, g₁ x + (v : ZMod m) * x.1 = g₁ y + (v : ZMod m) * y.1

/-- The Fibre-Join structural conditions on `(g₁, g₂)` for `n = m * q`. -/
def SatisfiesFibreJoin {m q : ℕ}
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) : Prop :=
  (∀ t : ZMod q, IsLemma61 m (fun s => g₁ (s, t))) ∧
  (∀ x y : ZMod m × ZMod q, FibreJoinRel g₁ x y → g₂ x = g₂ y)

/-! ## Elementary Helpers: `Field (ZMod p)`, `totient`, CRT, and Polynomial Root Divisibility -/

lemma zmod_mul_inv_cancel (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a]
  apply ZMod.coe_mul_inv_eq_one
  apply Nat.Coprime.symm
  rw [hp.out.coprime_iff_not_dvd]
  intro hd
  apply ha
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
  exact hd

/-- Auxiliary definition `zmodField`. -/
scoped instance zmodField (p : ℕ) [hp : Fact p.Prime] : Field (ZMod p) where
  mul_inv_cancel := zmod_mul_inv_cancel p
  inv_zero := ZMod.inv_zero p
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

lemma card_units_zmod (n : ℕ) [NeZero n] : Fintype.card (ZMod n)ˣ = totient n := by
  rw [Fintype.card_congr (ZMod.unitsEquivCoprime (n := n)), totient]
  have e : { x : ZMod n // Nat.Coprime x.val n } ≃ { a ∈ Finset.range n | n.Coprime a } :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt x.val), x.property.symm⟩⟩
      invFun := fun a => ⟨(a.val : ZMod n), by
        have ha := Finset.mem_filter.mp a.property
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha.1)]
        exact ha.2.symm⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.val)
      right_inv := fun a => by
        apply Subtype.ext
        have ha := Finset.mem_filter.mp a.property
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha.1)] }
  rw [Fintype.card_congr e, Fintype.card_coe]

lemma totient_prime {p : ℕ} (hp : p.Prime) : totient p = p - 1 := by
  rw [totient]
  have hsub : (Finset.range p).filter (fun a => p.Coprime a) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hcop⟩
      refine ⟨?_, ha⟩
      rintro rfl
      rw [Nat.coprime_zero_right] at hcop
      exact hp.ne_one hcop
    · rintro ⟨ha0, ha⟩
      refine ⟨ha, hp.coprime_iff_not_dvd.mpr ?_⟩
      intro hd
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd
      omega
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range]

lemma totient_mul {m n : ℕ} (h : m.Coprime n) : totient (m * n) = totient m * totient n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [totient]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [totient]
  have : NeZero m := ⟨hm0⟩
  have : NeZero n := ⟨hn0⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm0 hn0⟩
  rw [← card_units_zmod (m * n), ← card_units_zmod m, ← card_units_zmod n, ← Fintype.card_prod]
  let e1 : (ZMod (m * n))ˣ ≃* (ZMod m × ZMod n)ˣ :=
    Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv
  let e2 : (ZMod m × ZMod n)ˣ ≃ (ZMod m)ˣ × (ZMod n)ˣ := MulEquiv.prodUnits.toEquiv
  exact Fintype.card_congr (e1.toEquiv.trans e2)

lemma totient_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    totient (p ^ e) = p ^ (e - 1) * (p - 1) := by
  rw [totient]
  have hcomp : (Finset.range (p ^ e)).filter (fun a => (p ^ e).Coprime a) =
      (Finset.range (p ^ e)) \ ((Finset.range (p ^ (e - 1))).image (fun k => p * k)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨ha, hcop⟩
      refine ⟨ha, ?_⟩
      rintro ⟨k, _, rfl⟩
      have h1 : p.Coprime (p * k) := (Nat.coprime_pow_left_iff (by omega) p (p * k)).mp hcop
      exact (hp.coprime_iff_not_dvd.mp h1) (dvd_mul_right p k)
    · rintro ⟨ha, hnot⟩
      refine ⟨ha, (Nat.coprime_pow_left_iff (by omega) p a).mpr (hp.coprime_iff_not_dvd.mpr ?_)⟩
      intro ⟨k, hk⟩
      apply hnot
      refine ⟨k, ?_, hk.symm⟩
      have hpe : p ^ e = p * p ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ, mul_comm]
      rw [hk, hpe] at ha
      exact Nat.lt_of_mul_lt_mul_left ha
  have hsub : (Finset.range (p ^ (e - 1))).image (fun k => p * k) ⊆ Finset.range (p ^ e) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    have hpe : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ, mul_comm]
    rw [hpe]
    exact Nat.mul_lt_mul_of_pos_left hk hp.pos
  rw [hcomp, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range,
    Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    Finset.card_range]
  have hpe : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
  rw [hpe, Nat.mul_sub_left_distrib, mul_one]

lemma zmod_pow_prime_sub_one {p : ℕ} [hp : Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    x ^ (p - 1) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let u : (ZMod p)ˣ := Units.mk0 x hx
  have h1 : u ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
  rw [card_units_zmod p, totient_prime hp.out] at h1
  have h2 := congr_arg Units.val h1
  simpa [u] using h2

lemma zmod_pow_prime {p : ℕ} [hp : Fact p.Prime] (x : ZMod p) : x ^ p = x := by
  by_cases hx : x = 0
  · subst hx; exact zero_pow hp.out.ne_zero
  · have h1 := zmod_pow_prime_sub_one hx
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
    calc x ^ p = x ^ ((p - 1) + 1) := congr_arg (x ^ ·) hp1
      _ = x ^ (p - 1) * x := pow_succ x (p - 1)
      _ = x := by rw [h1, one_mul]

/-- CRT over a finite set of pairwise coprime natural moduli. -/
lemma crt_finset_nat (s : Finset ℕ) (hcop : (s : Set ℕ).Pairwise Nat.Coprime) (r : ℕ → ℕ) :
    ∃ c : ℕ, ∀ m ∈ s, c ≡ r m [MOD m] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (by simp)
    obtain ⟨c₀, hc₀⟩ := ih hcop_s
    have hcop_a_prod : Nat.Coprime a (∏ m ∈ s, m) := by
      refine Nat.Coprime.prod_right (fun m hm => ?_)
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm) (fun h => ha (h ▸ hm))
    let c := Nat.chineseRemainder hcop_a_prod (r a) c₀
    refine ⟨c.val, fun m hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact c.property.1
    · have hdiv : m ∣ ∏ k ∈ s, k := Finset.dvd_prod_of_mem id hms
      exact (c.property.2.of_dvd hdiv).trans (hc₀ m hms)

/-- Self-contained polynomial root-divisibility over any `CommRing R`:
    `(X - C a) ∣ P ↔ P.eval a = 0`. -/
lemma poly_dvd_iff_isRoot {R : Type*} [CommRing R] (P : R[X]) (a : R) :
    (X - C a) ∣ P ↔ P.eval a = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    simp
  · intro hroot
    have hpow : ∀ n : ℕ, (X - C a) ∣ (X ^ n - C (a ^ n)) := by
      intro n
      refine ⟨∑ i ∈ Finset.range n, X ^ i * C (a ^ (n - 1 - i)), ?_⟩
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, map_one, mul_one]
        have hshift : ∑ i ∈ Finset.range n, X ^ i * C (a ^ (n - i)) =
            (∑ i ∈ Finset.range n, X ^ i * C (a ^ (n - 1 - i))) * C a := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mem_range] at hi
          have hexp : n - i = (n - 1 - i) + 1 := by omega
          rw [mul_assoc, ← map_mul, ← pow_succ, ← hexp]
        rw [mul_add, hshift, ← mul_assoc, ← ih, pow_succ, pow_succ, map_mul]
        ring
    have hdiff : ∀ Q : R[X], (X - C a) ∣ (Q - C (Q.eval a)) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [eval_add, map_add]
        have heq : p + q - (C (p.eval a) + C (q.eval a)) =
          (p - C (p.eval a)) + (q - C (q.eval a)) := by
          ring
        rw [heq]
        exact dvd_add hp hq
      | monomial n b =>
        rw [eval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ← mul_sub]
        exact dvd_mul_of_dvd_right (hpow n) (C b)
    have hP := hdiff P
    rwa [hroot, map_zero, sub_zero] at hP

/-! ## Part I: Universal Foundations (All `n ≥ 2`) -/

/-- Helper: rewrite a sum over `ZMod N` as a sum over `Finset.range N`. -/
lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (f : ZMod N → M) :
    ∑ x : ZMod N, f x = ∑ k ∈ Finset.range N, f (k : ZMod N) := by
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ hxy
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hxy]
  · intro k hk
    refine ⟨(k : ZMod N), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
  · intro x _; rw [ZMod.natCast_zmod_val]

/-- Lemma 1.1: Prime-power power-sum identity over `ZMod (p^e)`. -/
lemma sum_pow_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, 1 ≤ e →
      haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      ∑ x : ZMod (p ^ e), x ^ (p - 1) = -((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) := by
  intro e he
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · simp only [Nat.reduceSub, pow_one]
    rw [sum_zmod_eq_sum_range, ← Nat.cast_sum, Finset.sum_range_id]
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ, mul_comm]
    have hdiv : 2 ^ e * (2 ^ e - 1) / 2 = 2 ^ (e - 1) * (2 ^ e - 1) := by
      rw [h2e, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow e 2 (by omega)), Nat.cast_one]
    simp only [ZMod.natCast_self, zero_sub, mul_neg, mul_one]
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    induction k with
    | zero =>
      simp only [zero_add, Nat.sub_self, pow_zero, Nat.cast_one]
      have : Fact p.Prime := ⟨hp⟩
      have hsplit : ∑ x : ZMod p, x ^ (p - 1) =
          (0 : ZMod p) ^ (p - 1) + ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have heq_sum : ∑ x : ZMod (p ^ 1), x ^ (p - 1) = -((1 : ℕ) : ZMod (p ^ 1)) := by
        let e1 : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
        apply e1.injective
        rw [map_sum, map_neg, map_natCast, Nat.cast_one]
        have h2 : ∑ x : ZMod (p ^ 1), e1 (x ^ (p - 1)) = ∑ y : ZMod p, y ^ (p - 1) := by
          simp_rw [map_pow]
          exact Fintype.sum_equiv e1.toEquiv _ _ (fun _ => rfl)
        rw [h2, hsplit, zero_pow (by omega : p - 1 ≠ 0), zero_add]
        have hall : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) = 1 :=
          fun x hx => zmod_pow_prime_sub_one (Finset.mem_erase.mp hx).1
        rw [Finset.sum_congr rfl hall, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_one,
          Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
      simpa using heq_sum
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      set m := k + 1
      have hm_pos : 1 ≤ m := hk1
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have ih' : ∑ x : ZMod (p ^ m), x ^ (p - 1) = -((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) :=
        ih hk1 inferInstance
      have hsum_m : (∑ a ∈ Finset.range (p ^ m), a ^ (p - 1) + p ^ (m - 1)) % p ^ m = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
        rw [Nat.cast_add, Nat.cast_sum]
        have hconv : (∑ a ∈ Finset.range (p ^ m), ((a ^ (p - 1) : ℕ) : ZMod (p ^ m))) =
            ∑ x : ZMod (p ^ m), x ^ (p - 1) := by
          simp_rw [Nat.cast_pow]
          exact (sum_zmod_eq_sum_range (fun x : ZMod (p ^ m) => x ^ (p - 1))).symm
        rw [hconv, ih', neg_add_cancel]
      rw [sum_zmod_eq_sum_range (fun x : ZMod (p ^ (m + 1)) => x ^ (p - 1))]
      have hdouble :
          ∑ x ∈ Finset.range (p ^ (m + 1)), (x : ZMod (p ^ (m + 1))) ^ (p - 1) =
          ∑ a ∈ Finset.range (p ^ m), ∑ b ∈ Finset.range p,
            (((a + p ^ m * b : ℕ) : ZMod (p ^ (m + 1))) ^ (p - 1)) := by
        have hbij : (∑ x ∈ Finset.range (p ^ (m + 1)), (x : ZMod (p ^ (m + 1))) ^ (p - 1)) =
            ∑ ab ∈ Finset.range (p ^ m) ×ˢ Finset.range p,
              (((ab.1 + p ^ m * ab.2 : ℕ) : ZMod (p ^ (m + 1))) ^ (p - 1)) := by
          symm
          refine Finset.sum_bij (fun ab _ => ab.1 + p ^ m * ab.2) ?_ ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
            rw [Finset.mem_range] at ha hb ⊢
            dsimp only
            calc a + p ^ m * b < p ^ m + p ^ m * b := by omega
              _ = p ^ m * (b + 1) := by ring
              _ ≤ p ^ m * p := Nat.mul_le_mul_left _ hb
              _ = p ^ (m + 1) := (pow_succ p m).symm
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            dsimp only at heq
            rcases Finset.mem_product.mp h₁ with ⟨ha₁, _⟩
            rcases Finset.mem_product.mp h₂ with ⟨ha₂, _⟩
            rw [Finset.mem_range] at ha₁ ha₂
            have hpm : 0 < p ^ m := pow_pos hp.pos m
            have hb : b₁ = b₂ := by
              have h1 : (a₁ + p ^ m * b₁) / p ^ m = b₁ := by
                rw [Nat.add_mul_div_left _ _ hpm, Nat.div_eq_of_lt ha₁, zero_add]
              have h2 : (a₂ + p ^ m * b₂) / p ^ m = b₂ := by
                rw [Nat.add_mul_div_left _ _ hpm, Nat.div_eq_of_lt ha₂, zero_add]
              rw [heq] at h1
              exact h1.symm.trans h2
            subst hb
            ext <;> omega
          · intro x hx
            rw [Finset.mem_range, pow_succ] at hx
            have hpm : 0 < p ^ m := pow_pos hp.pos m
            refine ⟨(x % p ^ m, x / p ^ m), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
            · exact Finset.mem_range.mpr (Nat.mod_lt x hpm)
            · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hpm).mpr (by
                simpa [mul_comm] using hx))
            · dsimp; rw [Nat.mod_add_div]
          · intro _ _; rfl
        rw [hbij, Finset.sum_product]
      rw [hdouble]
      have hterm : ∀ a b : ℕ,
          (((a + p ^ m * b : ℕ) : ZMod (p ^ (m + 1))) ^ (p - 1)) =
          (a : ZMod (p ^ (m + 1))) ^ (p - 1) +
            ((p - 1 : ℕ) : ZMod (p ^ (m + 1))) * (a : ZMod (p ^ (m + 1))) ^ (p - 2) *
              ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * (b : ZMod (p ^ (m + 1))) := by
        intro a b
        push_cast
        rw [add_comm (a : ZMod (p ^ (m + 1))), add_pow]
        have hzero : ∀ j ∈ Finset.range p, 2 ≤ j →
            ((p : ZMod (p ^ (m + 1))) ^ m * (b : ZMod (p ^ (m + 1)))) ^ j *
              (a : ZMod (p ^ (m + 1))) ^ (p - 1 - j) *
              ((p - 1).choose j : ZMod (p ^ (m + 1))) = 0 := by
          intro j _ hj2
          have hpow0 : ((p : ZMod (p ^ (m + 1))) ^ m) ^ j = 0 := by
            rw [← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow p (by nlinarith)
          rw [mul_pow, hpow0, zero_mul, zero_mul, zero_mul]
        have hrange : Finset.range (p - 1 + 1) = Finset.range p := by congr 1; omega
        rw [hrange]
        have hsum2 : ∑ j ∈ Finset.range p,
            ((p : ZMod (p ^ (m + 1))) ^ m * (b : ZMod (p ^ (m + 1)))) ^ j *
              (a : ZMod (p ^ (m + 1))) ^ (p - 1 - j) *
              ((p - 1).choose j : ZMod (p ^ (m + 1))) =
            ∑ j ∈ Finset.range 2,
              ((p : ZMod (p ^ (m + 1))) ^ m * (b : ZMod (p ^ (m + 1)))) ^ j *
                (a : ZMod (p ^ (m + 1))) ^ (p - 1 - j) *
                ((p - 1).choose j : ZMod (p ^ (m + 1))) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega : 2 ≤ p)) ?_
          intro j hj hnot
          rw [Finset.mem_range] at hnot
          exact hzero j hj (by omega)
        rw [hsum2, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
          pow_one, Nat.choose_one_right]
        have hsub : p - 1 - 1 = p - 2 := by omega
        rw [hsub]
        ring
      have hb_sum : ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) *
          ∑ b ∈ Finset.range p, (b : ZMod (p ^ (m + 1))) = 0 := by
        rw [← Nat.cast_sum, Finset.sum_range_id, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        obtain ⟨r, hr⟩ := hp_odd
        have hd : p * (p - 1) / 2 = p * r := by
          have h1 : p - 1 = 2 * r := by omega
          rw [h1, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
        rw [hd, ← mul_assoc, ← pow_succ]
        exact dvd_mul_right _ _
      have hinner : ∀ a : ℕ,
          ∑ b ∈ Finset.range p, (((a + p ^ m * b : ℕ) : ZMod (p ^ (m + 1))) ^ (p - 1)) =
            (p : ZMod (p ^ (m + 1))) * (a : ZMod (p ^ (m + 1))) ^ (p - 1) := by
        intro a
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have h2 : ((p - 1 : ℕ) : ZMod (p ^ (m + 1))) * (a : ZMod (p ^ (m + 1))) ^ (p - 2) *
            ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * ∑ b ∈ Finset.range p,
              (b : ZMod (p ^ (m + 1))) = 0 := by
          calc _ = ((p - 1 : ℕ) : ZMod (p ^ (m + 1))) * (a : ZMod (p ^ (m + 1))) ^ (p - 2) *
                (((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * ∑ b ∈ Finset.range p,
                  (b : ZMod (p ^ (m + 1)))) := by ring
            _ = 0 := by rw [hb_sum, mul_zero]
        rw [h2, add_zero]
      simp_rw [hinner, ← Finset.mul_sum]
      have hdvd : p ^ m ∣ ∑ a ∈ Finset.range (p ^ m), a ^ (p - 1) + p ^ (m - 1) :=
        Nat.dvd_of_mod_eq_zero hsum_m
      have hdvd' : p ^ (m + 1) ∣ p * (∑ a ∈ Finset.range (p ^ m), a ^ (p - 1) + p ^ (m - 1)) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_dvd_mul_left p hdvd
      have hzero' : ((p * (∑ a ∈ Finset.range (p ^ m), a ^ (p - 1) + p ^ (m - 1)) : ℕ) :
          ZMod (p ^ (m + 1))) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd'
      have hpow_eq : p * p ^ (m - 1) = p ^ m := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm_pos]
      rw [Nat.mul_add, hpow_eq] at hzero'
      push_cast at hzero'
      have hsub_m : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub_m, Nat.cast_pow]
      exact eq_neg_of_add_eq_zero_left hzero'

/-- Unit-difference root-factoring lemma over any commutative ring `R`. -/
lemma prod_X_sub_C_dvd_of_isUnit_sub {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (r : Fin k → R) (P : R[X]),
      (∀ i j : Fin k, i ≠ j → IsUnit (r i - r j)) →
      (∀ i : Fin k, P.eval (r i) = 0) →
      (∏ i : Fin k, (X - C (r i))) ∣ P := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp
  | succ k ih =>
    intro r P hunit hroot
    have hdiv1 : (∏ i : Fin k, (X - C (r i.castSucc))) ∣ P :=
      ih (fun i => r i.castSucc) P
        (fun i j hij => hunit _ _ (by simpa using hij))
        (fun i => hroot i.castSucc)
    obtain ⟨Q, hQ⟩ := hdiv1
    have hQroot : Q.eval (r (Fin.last k)) = 0 := by
      have h0 : P.eval (r (Fin.last k)) = 0 := hroot (Fin.last k)
      rw [hQ, eval_mul, eval_prod] at h0
      have hu : IsUnit (∏ i : Fin k, (X - C (r i.castSucc)).eval (r (Fin.last k))) := by
        refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one ?_
        intro i _
        simp only [eval_sub, eval_X, eval_C]
        exact hunit (Fin.last k) i.castSucc (Fin.castSucc_lt_last i).ne'
      exact hu.mul_right_eq_zero.mp h0
    obtain ⟨Q', hQ'⟩ := (poly_dvd_iff_isRoot Q (r (Fin.last k))).mpr hQroot
    rw [Fin.prod_univ_castSucc, hQ, hQ']
    refine ⟨Q', ?_⟩
    ring

lemma natDegree_C_add_C_mul_X_pow_le {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    ((C a + C b * X) ^ m).natDegree ≤ m := by
  have h1 : (C a + C b * X).natDegree ≤ 1 := by
    calc (C a + C b * X).natDegree ≤ max (C a).natDegree (C b * X).natDegree := natDegree_add_le _ _
      _ ≤ max 0 ((C b).natDegree + X.natDegree) := max_le_max (by simp) (natDegree_mul_le)
      _ ≤ 1 := by simp [natDegree_X_le]
  calc ((C a + C b * X) ^ m).natDegree ≤ m * (C a + C b * X).natDegree := natDegree_pow_le
    _ ≤ m * 1 := Nat.mul_le_mul_left m h1
    _ = m := mul_one m

lemma coeff_C_add_C_mul_X_pow {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    ((C a + C b * X) ^ m).coeff m = b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_C]
    have hzero : ((C a + C b * X) ^ m).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (natDegree_C_add_C_mul_X_pow_le a b m))
    rw [hzero, zero_mul, zero_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, ih, pow_succ]

/-- Every prime divisor `p ∣ n` has a residue class mod `p` avoided by `GoodSlopes n f`. -/
lemma exists_avoided_mod_prime {n : ℕ} [NeZero n] (f : Equiv.Perm (ZMod n))
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    ∃ r : ZMod p, ∀ m ∈ GoodSlopes n f, (m.val : ZMod p) ≠ r := by
  by_contra h
  push Not at h
  choose ms hms_mem hms_mod using h
  set e := n.factorization p
  have hn0 : n ≠ 0 := NeZero.ne n
  have he : 1 ≤ e := by
    have h0 : n.factorization p ≠ 0 :=
      Nat.one_le_iff_ne_zero.mp ((hp.dvd_iff_one_le_factorization hn0).mp hpn)
    omega
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  obtain ⟨t, ht⟩ := hpe_dvd
  have hcop : Nat.Coprime p t := by
    rw [hp.coprime_iff_not_dvd]
    intro hpt
    have : p ^ (e + 1) ∣ n := by
      rw [ht, pow_succ]
      obtain ⟨u, rfl⟩ := hpt
      exact ⟨u, by ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hn0).mp this
    omega
  have hcop_pe : Nat.Coprime (p ^ e) t := hcop.pow_left e
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero t := ⟨fun ht0 => hn0 (by rw [ht, ht0, mul_zero])⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let π : ZMod n →+* ZMod (p ^ e) := ZMod.castHom ⟨t, ht⟩ (ZMod (p ^ e))
  have hfibre_sum : ∀ (g : ZMod (p ^ e) → ZMod (p ^ e)),
      ∑ x : ZMod n, g (π x) = (t : ZMod (p ^ e)) * ∑ z : ZMod (p ^ e), g z := by
    intro g
    let eCRT : ZMod n ≃+* ZMod (p ^ e) × ZMod t :=
      (ZMod.ringEquivCongr ht).trans (ZMod.chineseRemainder hcop_pe)
    have hπ_eq : ∀ x : ZMod n, π x = (eCRT x).1 := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      conv_rhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast, map_natCast]
      rfl
    calc ∑ x : ZMod n, g (π x)
        = ∑ x : ZMod n, g (eCRT x).1 := by simp_rw [hπ_eq]
      _ = ∑ z : ZMod (p ^ e) × ZMod t, g z.1 := Fintype.sum_equiv eCRT.toEquiv _ _ (fun _ => rfl)
      _ = ∑ z₁ : ZMod (p ^ e), ∑ _z₂ : ZMod t, g z₁ := Fintype.sum_prod_type _
      _ = ∑ z₁ : ZMod (p ^ e), (t : ZMod (p ^ e)) * g z₁ := by
          congr 1; ext z₁; simp [ZMod.card t]
      _ = (t : ZMod (p ^ e)) * ∑ z : ZMod (p ^ e), g z := (Finset.mul_sum _ _ _).symm
  set S : ZMod (p ^ e) := (t : ZMod (p ^ e)) * ∑ z : ZMod (p ^ e), z ^ (p - 1)
  let P : (ZMod (p ^ e))[X] :=
    (∑ x : ZMod n, (C (π (f x)) + C (π x) * X) ^ (p - 1)) - C S
  have hProot : ∀ r : ZMod p, P.eval (π (ms r)) = 0 := by
    intro r
    have hbij : Function.Bijective (fun x : ZMod n => f x + ms r * x) :=
      mem_GoodSlopes.mp (hms_mem r)
    dsimp only [P]
    rw [eval_sub, eval_C, eval_finsetSum]
    have h1 : ∑ x : ZMod n, ((C (π (f x)) + C (π x) * X) ^ (p - 1)).eval (π (ms r)) =
        ∑ x : ZMod n, (π (f x + ms r * x)) ^ (p - 1) := by
      congr 1; ext x
      simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, map_add, map_mul]
      ring
    rw [h1]
    let eqv := Equiv.ofBijective _ hbij
    have h2 : ∑ x : ZMod n, (π (f x + ms r * x)) ^ (p - 1) =
        ∑ y : ZMod n, (π y) ^ (p - 1) := Fintype.sum_equiv eqv _ _ (fun _ => rfl)
    rw [h2, hfibre_sum (fun z => z ^ (p - 1)), sub_self]
  have hPunit : ∀ i j : Fin p, i ≠ j →
      IsUnit (π (ms (i : ZMod p)) - π (ms (j : ZMod p))) := by
    intro i j hij
    have hcast : ∀ z : ZMod n, ((π z).val : ZMod p) = (z.val : ZMod p) := by
      intro z
      have hpdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
      have h1 : ZMod.castHom hpdvd (ZMod p) (π z) =
        ZMod.castHom (dvd_trans hpdvd ⟨t, ht⟩) (ZMod p) z := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [← ZMod.natCast_zmod_val (π z)] at h1
      rw [← ZMod.natCast_zmod_val z] at h1
      simpa using h1
    have hnotdvd : ¬ p ∣ (π (ms (i : ZMod p)) - π (ms (j : ZMod p))).val := by
      intro hd
      have h0 : ((π (ms (i : ZMod p)) - π (ms (j : ZMod p))).val : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have hsub : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
          (π (ms (i : ZMod p)) - π (ms (j : ZMod p))) = 0 := by
        rw [← ZMod.natCast_zmod_val (π (ms (i : ZMod p)) - π (ms (j : ZMod p))), map_natCast]
        exact h0
      rw [map_sub] at hsub
      have h2 : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (π (ms (i : ZMod p))) =
          ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (π (ms (j : ZMod p))) :=
        sub_eq_zero.mp hsub
      rw [← ZMod.natCast_zmod_val (π (ms (i : ZMod p))), map_natCast, hcast,
        ← ZMod.natCast_zmod_val (π (ms (j : ZMod p))), map_natCast, hcast,
        hms_mod, hms_mod] at h2
      have : i.val = j.val := by
        have h3 := congr_arg ZMod.val h2
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
          Nat.mod_eq_of_lt j.isLt] at h3
        exact h3
      exact hij (Fin.ext this)
    rw [← ZMod.natCast_zmod_val (π (ms (i : ZMod p)) - π (ms (j : ZMod p))),
      ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr hnotdvd).symm.pow_right e
  let D : (ZMod (p ^ e))[X] := ∏ i : Fin p, (X - C (π (ms (i : ZMod p))))
  have hD_dvd : D ∣ P := prod_X_sub_C_dvd_of_isUnit_sub p (fun i => π (ms (i : ZMod p))) P
    hPunit (fun i => hProot (i : ZMod p))
  have hD_monic : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have : Nontrivial (ZMod (p ^ e)) := ZMod.nontrivial_iff.mpr (by
    have h2 : 2 ≤ p := hp.two_le
    have h3 : p ≤ p ^ e := Nat.le_self_pow (by omega) p
    omega)
  have hD_deg : D.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have hP_deg : P.natDegree ≤ p - 1 := by
    dsimp only [P]
    calc ((∑ x : ZMod n, (C (π (f x)) + C (π x) * X) ^ (p - 1)) - C S).natDegree
        ≤ max (∑ x : ZMod n, (C (π (f x)) + C (π x) * X) ^ (p - 1)).natDegree (C S).natDegree :=
          natDegree_sub_le _ _
      _ ≤ max (p - 1) 0 := max_le_max
          (natDegree_sum_le_of_forall_le _ _ (fun x _ => natDegree_C_add_C_mul_X_pow_le _ _ _))
          (by simp)
      _ = p - 1 := max_eq_left (Nat.zero_le _)
  have hP_zero : P = 0 := by
    by_contra hPne
    obtain ⟨Q, hQ⟩ := hD_dvd
    have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQ, h0, mul_zero])
    have hdeg_le : D.natDegree ≤ P.natDegree := by
      rw [hQ, hD_monic.natDegree_mul' hQne]
      exact Nat.le_add_right _ _
    have := hp.two_le
    omega
  have hcoeff : P.coeff (p - 1) = 0 := by rw [hP_zero, coeff_zero]
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hcoeff_eq : P.coeff (p - 1) = S := by
    dsimp only [P]
    rw [coeff_sub, coeff_C, ite_eq_right hp1_ne, sub_zero, finsetSum_coeff]
    simp_rw [coeff_C_add_C_mul_X_pow]
    exact hfibre_sum (fun z => z ^ (p - 1))
  rw [hcoeff_eq] at hcoeff
  dsimp only [S] at hcoeff
  rw [sum_pow_prime_pow p hp e he, mul_neg, neg_eq_zero, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at hcoeff
  have hpe_eq : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
  rw [hpe_eq, mul_comm t (p ^ (e - 1))] at hcoeff
  have hpt : p ∣ t := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (e - 1))).mp hcoeff
  exact (hp.coprime_iff_not_dvd.mp hcop) hpt

/-- Theorem 1.2 (Bhunia Theorem 3.1, Strong Coset Form):
    For every `n ≥ 2` and every permutation `f` of `ZMod n`, there exists `a ∈ (ZMod n)ˣ`
    such that `D_n(f) ⊆ -a + (ZMod n)ˣ`, hence `|D_n(f)| ≤ φ(n)`. -/
theorem theorem_3_1 {n : ℕ} (hn : 2 ≤ n) (f : Equiv.Perm (ZMod n)) :
    haveI : NeZero n := ⟨by omega⟩
    ∃ a : (ZMod n)ˣ, (∀ m ∈ GoodSlopes n f, IsUnit (m + (a : ZMod n))) ∧
      (GoodSlopes n f).card ≤ totient n := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : n ≠ 0 := by omega
  have hex : ∀ p : ℕ, ∃ r : ℕ, p ∈ n.primeFactors →
    ∀ m ∈ GoodSlopes n f, (m.val : ZMod p) ≠ (r : ZMod p) := by
    intro p
    by_cases hp : p ∈ n.primeFactors
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have : NeZero p := ⟨hpr.ne_zero⟩
      obtain ⟨r, hr⟩ := exists_avoided_mod_prime f hpr hpn
      exact ⟨r.val, fun _ m hm => by simpa [ZMod.natCast_zmod_val] using hr m hm⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  choose rs hrs using hex
  have hpw : (n.primeFactors : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  obtain ⟨c_nat, hc_mod⟩ := crt_finset_nat n.primeFactors hpw rs
  let c : ZMod n := (c_nat : ZMod n)
  have hunit : ∀ m ∈ GoodSlopes n f, IsUnit (m - c) := by
    intro m hm
    rw [← ZMod.natCast_zmod_val (m - c), ZMod.isUnit_iff_coprime]
    apply Nat.coprime_of_dvd
    intro p hp hdvd_mc hdvd_n
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd_n, hn0⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hmc0 : ((m - c).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_mc
    have hmc_cast : ZMod.castHom hdvd_n (ZMod p) (m - c) = 0 := by
      rw [← ZMod.natCast_zmod_val (m - c), map_natCast]; exact hmc0
    rw [map_sub] at hmc_cast
    have hm_eq_c : ZMod.castHom hdvd_n (ZMod p) m = ZMod.castHom hdvd_n (ZMod p) c :=
      sub_eq_zero.mp hmc_cast
    have hc_eq : ZMod.castHom hdvd_n (ZMod p) c = (rs p : ZMod p) := by
      change ZMod.castHom hdvd_n (ZMod p) (c_nat : ZMod n) = (rs p : ZMod p)
      rw [map_natCast, ZMod.natCast_eq_natCast_iff]
      exact hc_mod p hpmem
    rw [hc_eq, ← ZMod.natCast_zmod_val m, map_natCast] at hm_eq_c
    exact hrs p hpmem m hm hm_eq_c
  have h0_mem : (0 : ZMod n) ∈ GoodSlopes n f := by
    rw [mem_GoodSlopes]; simp
  have hac : IsUnit (-c) := by
    have := hunit 0 h0_mem
    rwa [zero_sub] at this
  refine ⟨hac.unit, ?_, ?_⟩
  · intro m hm
    have hmc := hunit m hm
    simpa [sub_eq_add_neg] using hmc
  · have hcard : (GoodSlopes n f).card ≤ Fintype.card (ZMod n)ˣ := by
      let g : { m // m ∈ GoodSlopes n f } → (ZMod n)ˣ :=
        fun m => (by
          have := hunit m.val m.property
          simpa [sub_eq_add_neg] using this : IsUnit (m.val + (hac.unit : ZMod n))).unit
      have hginj : Function.Injective g := by
        intro x y hxy
        have h1 : (g x : ZMod n) = (g y : ZMod n) := congr_arg Units.val hxy
        simp only [g, IsUnit.unit_spec] at h1
        exact Subtype.ext (add_right_cancel h1)
      calc (GoodSlopes n f).card = Fintype.card { m // m ∈ GoodSlopes n f } :=
            (Fintype.card_coe _).symm
        _ ≤ Fintype.card (ZMod n)ˣ := Fintype.card_le_of_injective g hginj
    rwa [card_units_zmod n] at hcard

/-- Self-contained lifting of a coprime residue mod `m` to a coprime residue mod `n` (when `m ∣
n`). -/
lemma lift_coprime_of_dvd {m n : ℕ} (hn : n ≠ 0) {x : ℕ} (hx : x.Coprime m) :
    ∃ u : ℕ, u.Coprime n ∧ u ≡ x [MOD m] := by
  let ps : Finset ℕ := n.primeFactors.filter (fun p => ¬ p ∣ x)
  let k : ℕ := ∏ p ∈ ps, p
  refine ⟨x + k * m, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpxk hpn
    by_cases hpx : p ∣ x
    · have h1 : p ∣ k * m := (Nat.dvd_add_right hpx).mp hpxk
      rcases hp.dvd_mul.mp h1 with hpk | hpm
      · have hprime_dvd_prod : ∀ (s : Finset ℕ), p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
          intro s
          induction s using Finset.induction with
          | empty =>
            intro h0
            simp only [Finset.prod_empty] at h0
            exact absurd (Nat.dvd_one.mp h0) hp.ne_one
          | @insert q s hqs ih =>
            intro h0
            rw [Finset.prod_insert hqs] at h0
            rcases hp.dvd_mul.mp h0 with hpq | hps
            · exact ⟨q, Finset.mem_insert_self q s, hpq⟩
            · obtain ⟨q', hq', hpq'⟩ := ih hps
              exact ⟨q', Finset.mem_insert_of_mem hq', hpq'⟩
        obtain ⟨q, hq, hpq⟩ := hprime_dvd_prod ps hpk
        have hq' := Finset.mem_filter.mp hq
        have hqp : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq'.1)).mp hpq
        subst hqp
        exact hq'.2 hpx
      · exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hpm hx.symm)) hpx
    · have hpmem : p ∈ ps := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpx⟩
      have hpk : p ∣ k := Finset.dvd_prod_of_mem id hpmem
      have hpx' : p ∣ x := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpk m)).mp hpxk
      exact hpx hpx'
  · rw [Nat.ModEq, Nat.add_mul_mod_self_right]

/-- Theorem 1.3(1): Unit-associate criterion in `ZMod n`. -/
lemma exists_unit_mul_iff_gcd_eq {n : ℕ} [NeZero n] (x y : ZMod n) :
    (∃ u : (ZMod n)ˣ, y = (u : ZMod n) * x) ↔ Nat.gcd x.val n = Nat.gcd y.val n := by
  have hunit_gcd : ∀ (u : (ZMod n)ˣ) (z : ZMod n),
    Nat.gcd ((u : ZMod n) * z).val n = Nat.gcd z.val n := by
    intro u z
    rw [ZMod.val_mul]
    have hmod : Nat.gcd ((u : ZMod n).val * z.val % n) n = Nat.gcd ((u : ZMod n).val * z.val) n :=
      by
      rw [← Nat.gcd_rec, Nat.gcd_comm]
    rw [hmod]
    exact (ZMod.val_coe_unit_coprime u).gcd_mul_left_cancel z.val
  constructor
  · rintro ⟨u, rfl⟩
    exact (hunit_gcd u x).symm
  · intro hgcd
    set d := Nat.gcd x.val n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right x.val (NeZero.pos n)
    have hdx : d ∣ x.val := Nat.gcd_dvd_left x.val n
    have hdy : d ∣ y.val := hgcd ▸ Nat.gcd_dvd_left y.val n
    have hdn : d ∣ n := Nat.gcd_dvd_right x.val n
    set n₀ := n / d
    set x₀ := x.val / d
    set y₀ := y.val / d
    have hn_eq : d * n₀ = n := Nat.mul_div_cancel' hdn
    have hx_eq : d * x₀ = x.val := Nat.mul_div_cancel' hdx
    have hy_eq : d * y₀ = y.val := Nat.mul_div_cancel' hdy
    have hx_cop : x₀.Coprime n₀ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : d * Nat.gcd x₀ n₀ = d * 1 := by
        rw [← Nat.gcd_mul_left, hx_eq, hn_eq, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    have hy_cop : y₀.Coprime n₀ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : d * Nat.gcd y₀ n₀ = d * 1 := by
        rw [← Nat.gcd_mul_left, hy_eq, hn_eq, mul_one]
        exact hgcd.symm
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    have hn₀_pos : 0 < n₀ :=
      Nat.pos_of_ne_zero (fun h0 => NeZero.ne n (by rw [← hn_eq, h0, mul_zero]))
    have : NeZero n₀ := ⟨hn₀_pos.ne'⟩
    let ux : (ZMod n₀)ˣ := ZMod.unitOfCoprime x₀ hx_cop
    let uy : (ZMod n₀)ˣ := ZMod.unitOfCoprime y₀ hy_cop
    let v0 : (ZMod n₀)ˣ := uy * ux⁻¹
    have hv_cop : (v0 : ZMod n₀).val.Coprime n₀ := ZMod.val_coe_unit_coprime v0
    obtain ⟨u_nat, hu_cop, hu_mod⟩ :=
      lift_coprime_of_dvd (NeZero.ne n) hv_cop
    refine ⟨ZMod.unitOfCoprime u_nat hu_cop, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y,
      ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    rw [← hx_eq, ← hy_eq, ← hn_eq]
    have hmul : u_nat * x₀ ≡ y₀ [MOD n₀] := by
      have h1 : ((u_nat * x₀ : ℕ) : ZMod n₀) = (y₀ : ZMod n₀) := by
        push_cast
        have hu_zmod : (u_nat : ZMod n₀) = (v0 : ZMod n₀) := by
          rw [← ZMod.natCast_zmod_val (v0 : ZMod n₀), ZMod.natCast_eq_natCast_iff]
          exact hu_mod
        rw [hu_zmod]
        have hx_zmod : (x₀ : ZMod n₀) = (ux : ZMod n₀) := rfl
        have hy_zmod : (y₀ : ZMod n₀) = (uy : ZMod n₀) := rfl
        rw [hx_zmod, hy_zmod]
        simp [v0]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have hmul' : u_nat * (d * x₀) ≡ d * y₀ [MOD d * n₀] := by
      rw [mul_left_comm, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congr_arg (d * ·) hmul
    exact hmul'.symm

/-- Characterization of `IsLemma61 n g` via bijectivity of `x ↦ g x + u * x` for all units `u`. -/
lemma isLemma61_iff_forall_unit_bijective {n : ℕ} [NeZero n] (g : ZMod n → ZMod n) :
    IsLemma61 n g ↔
      ∀ u : (ZMod n)ˣ, Function.Bijective (fun x : ZMod n => g x + (u : ZMod n) * x) := by
  constructor
  · intro hg u
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    by_contra hne
    have hsub : g x - g y = ((-u : (ZMod n)ˣ) : ZMod n) * (x - y) := by
      simp only [Units.val_neg]
      linear_combination hxy
    have hgcd := (exists_unit_mul_iff_gcd_eq (x - y) (g x - g y)).mp ⟨-u, hsub⟩
    exact hg x y hne hgcd.symm
  · intro hbij x y hne hgcd
    obtain ⟨u, hu⟩ := (exists_unit_mul_iff_gcd_eq (x - y) (g x - g y)).mpr hgcd.symm
    have hinj := (hbij (-u)).1
    apply hne
    apply hinj
    simp only [Units.val_neg]
    linear_combination hu

/-- Theorem 1.3(2): Bhunia's Lemma 6.1 iff characterization of extremal permutations. -/
theorem lemma_6_1_iff {n : ℕ} (hn : 2 ≤ n) (f : Equiv.Perm (ZMod n)) :
    haveI : NeZero n := ⟨by omega⟩
    f ∈ ExtremalPerms n ↔ ∃ a : (ZMod n)ˣ, IsLemma61 n (fun x => f x - (a : ZMod n) * x) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hf
    rw [mem_ExtremalPerms] at hf
    obtain ⟨a, ha_sub, _⟩ := theorem_3_1 hn f
    refine ⟨a, (isLemma61_iff_forall_unit_bijective _).mpr ?_⟩
    let S : Finset (ZMod n) := Finset.univ.image (fun u : (ZMod n)ˣ => (u : ZMod n) - (a : ZMod n))
    have hsub : GoodSlopes n f ⊆ S := by
      intro m hm
      obtain ⟨u, hu⟩ := ha_sub m hm
      rw [Finset.mem_image]
      refine ⟨u, Finset.mem_univ u, ?_⟩
      rw [hu]; ring
    have hScard : S.card = totient n := by
      rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => Units.ext (sub_left_inj.mp h)),
        Finset.card_univ, card_units_zmod n]
    have heq : GoodSlopes n f = S := Finset.eq_of_subset_of_card_le hsub (by rw [hf, hScard])
    intro u
    have hu_mem : (u : ZMod n) - (a : ZMod n) ∈ GoodSlopes n f := by
      rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hbij := mem_GoodSlopes.mp hu_mem
    convert hbij using 1
    ext x; ring
  · rintro ⟨a, ha⟩
    rw [mem_ExtremalPerms]
    have hbij := (isLemma61_iff_forall_unit_bijective _).mp ha
    have hle := (theorem_3_1 hn f).choose_spec.2
    have hge : totient n ≤ (GoodSlopes n f).card := by
      let S : Finset (ZMod n) :=
        Finset.univ.image (fun u : (ZMod n)ˣ => (u : ZMod n) - (a : ZMod n))
      have hsub : S ⊆ GoodSlopes n f := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨u, _, rfl⟩
        rw [mem_GoodSlopes]
        convert hbij u using 1
        ext x; ring
      have hScard : S.card = totient n := by
        rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => Units.ext (sub_left_inj.mp h)),
          Finset.card_univ, card_units_zmod n]
      calc totient n = S.card := hScard.symm
        _ ≤ (GoodSlopes n f).card := Finset.card_le_card hsub
    omega

/-- Theorem 1.3(3): Additive stabilizer of `(ZMod n)ˣ` is `rad(n) * ZMod n`. -/
lemma add_units_stabilizer_iff {n : ℕ} (hn : 2 ≤ n) (d : ZMod n) :
    haveI : NeZero n := ⟨by omega⟩
    (∀ u : (ZMod n)ˣ, IsUnit (d + (u : ZMod n))) ↔ rad n ∣ d.val := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : n ≠ 0 := by omega
  have hprod_dvd_of_coprime : ∀ (s : Finset ℕ) (k : ℕ),
      (s : Set ℕ).Pairwise Nat.Coprime → (∀ m ∈ s, m ∣ k) → (∏ m ∈ s, m) ∣ k := by
    intro s k
    induction s using Finset.induction with
    | empty => intro _ _; simp
    | @insert a s ha ih =>
      intro hpw hdvd
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime a (∏ m ∈ s, m) :=
        Nat.Coprime.prod_right (fun m hm => hpw (Finset.mem_insert_self a s)
          (Finset.mem_insert_of_mem hm) (fun h => ha (h ▸ hm)))
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih (hpw.mono (by simp)) (fun m hm => hdvd m (Finset.mem_insert_of_mem hm)))
  constructor
  · intro hstab
    rw [rad]
    have hpw : (n.primeFactors : Set ℕ).Pairwise Nat.Coprime := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    refine hprod_dvd_of_coprime n.primeFactors d.val hpw ?_
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    by_contra hnotdvd
    -- Construct u_nat via CRT: u_nat ≡ p - (d.val % p) (mod p) and u_nat ≡ 1 (mod q) for q ∈
    -- primeFactors \ {p}
    let r : ℕ → ℕ := fun q => if q = p then p - d.val % p else 1
    obtain ⟨u_nat, hu_mod⟩ := crt_finset_nat n.primeFactors hpw r
    have hu_cop : u_nat.Coprime n := by
      apply Nat.coprime_of_dvd
      intro q hq hqu hqn
      have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
      have hmod := hu_mod q hqmem
      have hr0 : q ∣ r q :=
        Nat.dvd_of_mod_eq_zero ((hmod.symm).trans (Nat.modEq_zero_iff_dvd.mpr hqu))
      dsimp [r] at hr0
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left rfl] at hr0
        have hlt : d.val % q < q := Nat.mod_lt _ hq.pos
        have hpos : 0 < d.val % q := by
          by_contra h0
          exact hnotdvd (Nat.dvd_of_mod_eq_zero (by omega))
        have hlt2 : q - d.val % q < q := by omega
        have hpos2 : 0 < q - d.val % q := by omega
        have hle := Nat.le_of_dvd hpos2 hr0
        omega
      · rw [ite_eq_right hqp] at hr0
        exact hq.ne_one (Nat.dvd_one.mp hr0)
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime u_nat hu_cop
    have hdu := hstab u
    rw [← ZMod.natCast_zmod_val (d + (u : ZMod n)), ZMod.isUnit_iff_coprime] at hdu
    have : NeZero p := ⟨hpr.ne_zero⟩
    have hp_dvd_du : p ∣ (d + (u : ZMod n)).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1 : ZMod.castHom hpn (ZMod p) (d + (u : ZMod n)) = ((d + (u : ZMod n)).val : ZMod p) :=
        by
        conv_lhs => rw [← ZMod.natCast_zmod_val (d + (u : ZMod n))]
        simp
      rw [← h1, map_add, ← ZMod.natCast_zmod_val d, map_natCast]
      have hu_p : ZMod.castHom hpn (ZMod p) (u : ZMod n) = ((p - d.val % p : ℕ) : ZMod p) := by
        change ZMod.castHom hpn (ZMod p) (u_nat : ZMod n) = _
        rw [map_natCast, ZMod.natCast_eq_natCast_iff]
        have hmp := hu_mod p hp
        simpa [r] using hmp
      rw [hu_p, ← Nat.cast_add]
      have hmod_add : d.val + (p - d.val % p) ≡ 0 [MOD p] := by
        have hlt : d.val % p ≤ p := (Nat.mod_lt _ hpr.pos).le
        have h1 : d.val + (p - d.val % p) ≡ d.val % p + (p - d.val % p) [MOD p] :=
          (Nat.mod_modEq d.val p).symm.add_right _
        rw [Nat.add_sub_of_le hlt] at h1
        exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hmod_add
    exact (hpr.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hpn hdu.symm)) hp_dvd_du
  · intro hd u
    rw [← ZMod.natCast_zmod_val (d + (u : ZMod n)), ZMod.isUnit_iff_coprime]
    apply Nat.coprime_of_dvd
    intro p hp hpdu hpn
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    have hpd : p ∣ d.val := dvd_trans (Finset.dvd_prod_of_mem id hpmem) hd
    have hpu : p ∣ (u : ZMod n).val := by
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have h0 : ((d + (u : ZMod n)).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpdu
      have h1 : ZMod.castHom hpn (ZMod p) (d + (u : ZMod n)) = 0 := by
        rw [← ZMod.natCast_zmod_val (d + (u : ZMod n)), map_natCast]; exact h0
      rw [map_add, ← ZMod.natCast_zmod_val d, ← ZMod.natCast_zmod_val (u : ZMod n),
        map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hpd, zero_add] at h1
      exact h1
    exact (hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.coprime_dvd_left hpn (ZMod.val_coe_unit_coprime u).symm)) hpu


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
