module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier
Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel
Verification",
Hexagon 2612.01605v1 (2026), https://hexagonmath.org/2612.01605v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Localized Second Weyl Algebra Base (`WeylA2InvXParam`)

Sections 1-2a of `CanonicalWeylA2`: falling factorials, Chu-Vandermonde, and additive and
multiplicative PBW structure of `A_2(R; hbar)[x^{-1}]`.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 1: Falling Factorials and Chu–Vandermonde Identity -/

/-- Falling factorial `a (a - 1) ⋯ (a - k + 1)` for `a : ℤ`, `k : ℕ`. -/
def fallingFact (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => (a - (k : ℤ)) * fallingFact a k

@[simp] lemma fallingFact_zero (a : ℤ) : fallingFact a 0 = 1 := rfl

lemma fallingFact_succ (a : ℤ) (k : ℕ) :
    fallingFact a (k + 1) = (a - (k : ℤ)) * fallingFact a k := rfl

lemma fallingFact_zero_base : ∀ k : ℕ, 0 < k → fallingFact 0 k = 0
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp [fallingFact]
  | k + 2, _ => by
      rw [fallingFact_succ, fallingFact_zero_base (k + 1) (Nat.succ_pos k), mul_zero]

lemma fallingFact_add (a : ℤ) (m : ℕ) :
    ∀ n : ℕ, fallingFact a (m + n) = fallingFact a m * fallingFact (a - (m : ℤ)) n
  | 0 => by simp [fallingFact]
  | n + 1 => by
      rw [← Nat.add_assoc, fallingFact_succ, fallingFact_succ, fallingFact_add a m n]
      push_cast
      ring

lemma fallingFact_nat_eq_zero_of_lt : ∀ (n k : ℕ), n < k → fallingFact (n : ℤ) k = 0
  | n, 0, h => absurd h (Nat.not_lt_zero n)
  | n, k + 1, h => by
      rw [fallingFact_succ]
      by_cases hnk : n = k
      · subst hnk; simp
      · have hlt : n < k := by omega
        rw [fallingFact_nat_eq_zero_of_lt n k hlt, mul_zero]

lemma fallingFact_nat_self : ∀ n : ℕ, fallingFact (n : ℤ) n = (Nat.factorial n : ℤ)
  | 0 => rfl
  | n + 1 => by
      have h := fallingFact_add ((n + 1 : ℕ) : ℤ) 1 n
      rw [Nat.add_comm 1 n] at h
      rw [h]
      have h1 : fallingFact ((n + 1 : ℕ) : ℤ) 1 = ((n + 1 : ℕ) : ℤ) := by simp [fallingFact]
      have h2 : ((n + 1 : ℕ) : ℤ) - (1 : ℕ) = (n : ℤ) := by push_cast; ring
      rw [h1, h2, fallingFact_nat_self n, Nat.factorial_succ]
      push_cast
      ring

lemma fallingFact_nat_self_ne_zero (n : ℕ) : fallingFact (n : ℤ) n ≠ 0 := by
  rw [fallingFact_nat_self]
  exact_mod_cast Nat.factorial_ne_zero n

/-- Falling-factorial Chu–Vandermonde identity:
    `∑_{k=0}^c C(c, k) (a)_k (b)_{c-k} = (a + b)_c`. -/
theorem fallingFact_chu_vandermonde (a b : ℤ) :
    ∀ c : ℕ,
      ∑ k ∈ Finset.range (c + 1),
        (Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k) =
      fallingFact (a + b) c
  | 0 => by simp [fallingFact]
  | c + 1 => by
      rw [fallingFact_succ, ← fallingFact_chu_vandermonde a b c, Finset.mul_sum]
      have hsplit :
          ∑ k ∈ Finset.range (c + 1),
            (a + b - (c : ℤ)) *
              ((Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k)) =
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) +
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcast : ((c - k : ℕ) : ℤ) = (c : ℤ) - (k : ℤ) := Nat.cast_sub hkc
        rw [fallingFact_succ a k, fallingFact_succ b (c - k), hcast]
        ring
      rw [hsplit, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, Nat.sub_zero]
      have hpascal :
          ∑ k ∈ Finset.range (c + 1),
            (Nat.choose (c + 1) (k + 1) : ℤ) * fallingFact a (k + 1) *
              fallingFact b (c + 1 - (k + 1)) =
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) +
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
        push_cast
        ring
      rw [hpascal]
      have hreindex :
          (∑ k ∈ Finset.range (c + 1),
            (Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) * fallingFact b (c - k)) +
          fallingFact b (c + 1) =
          ∑ k ∈ Finset.range (c + 1),
            (Nat.choose c k : ℤ) * fallingFact a k * fallingFact b (c - k + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self c)]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkc : k < c := Finset.mem_range.mp hk
        have hsub : c - (k + 1) + 1 = c - k := by omega
        rw [hsub]
      linarith

/-! ### Section 2: Localized Second Weyl Algebra `WeylA2InvXParam R ħ := A₂(R; ħ)[x⁻¹]` -/

/-- PBW basis monomial `x^a q^b p^c z^d` in `A₂(R; ħ)[x⁻¹]` (`a ∈ ℤ`, `b, c, d ∈ ℕ`). -/
@[ext]
structure Monom4 where
  /-- Definition `ax` in the DC₂ minimal-quadratic construction. -/
  ax : ℤ
  /-- Definition `bq` in the DC₂ minimal-quadratic construction. -/
  bq : ℕ
  /-- Definition `cp` in the DC₂ minimal-quadratic construction. -/
  cp : ℕ
  /-- Definition `dz` in the DC₂ minimal-quadratic construction. -/
  dz : ℕ
  deriving DecidableEq, Repr

namespace Monom4

/-- Definition `one` in the DC₂ minimal-quadratic construction. -/
def one : Monom4 := ⟨0, 0, 0, 0⟩

/-- Definition `shift` in the DC₂ minimal-quadratic construction. -/
def shift (m₁ m₂ : Monom4) (k l : ℕ) : Monom4 :=
  { ax := m₁.ax + m₂.ax - (k : ℤ)
    bq := m₁.bq + (m₂.bq - l)
    cp := m₁.cp - k + m₂.cp
    dz := m₁.dz - l + m₂.dz }

end Monom4

/-- Parameterized single-variable Ore localization `A₂(R; ħ)[x⁻¹]` with `[P, X] = ħ`,
`[Z, Q] = ħ`. -/
structure WeylA2InvXParam (R : Type*) [CommRing R] (ħ : R) where
  /-- Definition `toFinsupp` in the DC₂ minimal-quadratic construction. -/
  toFinsupp : Monom4 →₀ R

namespace WeylA2InvXParam

noncomputable section

section Additive

variable {R : Type*} [CommRing R] {ħ : R}

@[ext]
theorem ext {A B : WeylA2InvXParam R ħ} (h : ∀ m, A.toFinsupp m = B.toFinsupp m) : A = B := by
  cases A; cases B; congr 1; ext m; exact h m

/-- Definition `coeff` in the DC₂ minimal-quadratic construction. -/
def coeff (A : WeylA2InvXParam R ħ) (m : Monom4) : R := A.toFinsupp m

/-- Definition `single` in the DC₂ minimal-quadratic construction. -/
def single (m : Monom4) (r : R) : WeylA2InvXParam R ħ := ⟨Finsupp.single m r⟩

@[simp] lemma toFinsupp_single (m : Monom4) (r : R) :
    (single (ħ := ħ) m r).toFinsupp = Finsupp.single m r := rfl

@[simp] lemma coeff_single (m m' : Monom4) (r : R) :
    (single (ħ := ħ) m r).coeff m' = if m = m' then r else 0 := by
  unfold coeff single; simp [Finsupp.single_apply, eq_comm]

lemma coeff_single_self (m : Monom4) (r : R) :
    (single (ħ := ħ) m r).coeff m = r := by
  simp [coeff_single]

instance : Zero (WeylA2InvXParam R ħ) := ⟨⟨0⟩⟩
instance : Add (WeylA2InvXParam R ħ) := ⟨fun A B => ⟨A.toFinsupp + B.toFinsupp⟩⟩
instance : Neg (WeylA2InvXParam R ħ) := ⟨fun A => ⟨-A.toFinsupp⟩⟩
instance : Sub (WeylA2InvXParam R ħ) := ⟨fun A B => ⟨A.toFinsupp - B.toFinsupp⟩⟩

instance : AddCommGroup (WeylA2InvXParam R ħ) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc a b c := by ext m; exact add_assoc _ _ _
  zero_add a := by ext m; exact zero_add _
  add_zero a := by ext m; exact add_zero _
  neg_add_cancel a := by ext m; exact neg_add_cancel _
  add_comm a b := by ext m; exact add_comm _ _
  sub_eq_add_neg a b := by ext m; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (WeylA2InvXParam R ħ) where
  smul r A := ⟨r • A.toFinsupp⟩
  one_smul a := by ext m; change ((1 : R) • a.toFinsupp) m = a.toFinsupp m; simp
  mul_smul r s a := by
    ext m; change ((r * s) • a.toFinsupp) m = (r • (s • a.toFinsupp)) m; simp [mul_smul]
  smul_zero r := by ext m; change (r • (0 : Monom4 →₀ R)) m = (0 : Monom4 →₀ R) m; simp
  smul_add r a b := by
    ext m; change (r • (a.toFinsupp + b.toFinsupp)) m = (r • a.toFinsupp + r • b.toFinsupp) m
    simp [smul_add]
  add_smul r s a := by
    ext m; change ((r + s) • a.toFinsupp) m = (r • a.toFinsupp + s • a.toFinsupp) m
    simp [add_smul]
  zero_smul a := by ext m; change ((0 : R) • a.toFinsupp) m = (0 : Monom4 →₀ R) m; simp

@[simp] lemma toFinsupp_zero : (0 : WeylA2InvXParam R ħ).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (A B : WeylA2InvXParam R ħ) :
    (A + B).toFinsupp = A.toFinsupp + B.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (A : WeylA2InvXParam R ħ) : (-A).toFinsupp = -A.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (A B : WeylA2InvXParam R ħ) :
    (A - B).toFinsupp = A.toFinsupp - B.toFinsupp := rfl
@[simp] lemma toFinsupp_smul (r : R) (A : WeylA2InvXParam R ħ) :
    (r • A).toFinsupp = r • A.toFinsupp := rfl

@[simp] lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2InvXParam R ħ) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma coeff_zero (m : Monom4) : (0 : WeylA2InvXParam R ħ).coeff m = 0 := rfl
@[simp] lemma coeff_add (A B : WeylA2InvXParam R ħ) (m : Monom4) :
    (A + B).coeff m = A.coeff m + B.coeff m := rfl
@[simp] lemma coeff_neg (A : WeylA2InvXParam R ħ) (m : Monom4) :
    (-A).coeff m = -A.coeff m := rfl
@[simp] lemma coeff_sub (A B : WeylA2InvXParam R ħ) (m : Monom4) :
    (A - B).coeff m = A.coeff m - B.coeff m := rfl
@[simp] lemma coeff_smul (r : R) (A : WeylA2InvXParam R ħ) (m : Monom4) :
    (r • A).coeff m = r * A.coeff m := by
  unfold coeff; simp
@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2InvXParam R ħ) (m : Monom4) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  unfold coeff; rw [toFinsupp_sum, sum_apply]

@[simp] lemma single_zero (m : Monom4) : single (ħ := ħ) m (0 : R) = 0 := by
  ext m'; simp [single]

lemma single_add (m : Monom4) (r s : R) :
    single (ħ := ħ) m (r + s) = single m r + single m s := by
  ext m'; simp [single, Finsupp.single_add]

lemma smul_single (r s : R) (m : Monom4) :
    r • single (ħ := ħ) m s = single m (r * s) := by
  ext m'; simp [single, Finsupp.smul_single]

lemma eq_sum_single (A : WeylA2InvXParam R ħ) :
    A = A.toFinsupp.sum fun m r => single m r := by
  ext m
  unfold Finsupp.sum
  rw [toFinsupp_sum, sum_apply]
  change A.toFinsupp m = ∑ x ∈ A.toFinsupp.support, (Finsupp.single x (A.toFinsupp x)) m
  rw [← sum_apply]
  exact congrArg (fun f => f m) (Finsupp.sum_single A.toFinsupp).symm

end Additive

section Multiplication

variable {R : Type*} [CommRing R] {ħ : R}

/-- Integer PBW commutator coefficient `C(c₁, k) (a₂)_k C(d₁, l) (b₂)_l`. -/
def pbwCoeff (m₁ m₂ : Monom4) (k l : ℕ) : ℤ :=
  (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
  ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)

lemma pbwCoeff_eq_zero_of_lt (m₁ m₂ : Monom4) (k l : ℕ) (h : m₂.bq < l) :
    pbwCoeff m₁ m₂ k l = 0 := by
  unfold pbwCoeff
  rw [fallingFact_nat_eq_zero_of_lt m₂.bq l h, mul_zero, mul_zero]

/-- PBW normal-ordered product of two basis monomials in `A₂(R; ħ)[x⁻¹]`. -/
def mulMonom (ħ : R) (m₁ m₂ : Monom4) : WeylA2InvXParam R ħ :=
  ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
    single (Monom4.shift m₁ m₂ k l) ((pbwCoeff m₁ m₂ k l : R) * ħ ^ (k + l))

/-- Full PBW multiplication on `WeylA2InvXParam R ħ`. -/
def weylMul (A B : WeylA2InvXParam R ħ) : WeylA2InvXParam R ħ :=
  A.toFinsupp.sum fun m₁ r₁ =>
    B.toFinsupp.sum fun m₂ r₂ =>
      (r₁ * r₂) • mulMonom ħ m₁ m₂

/-- Definition `weylOne` in the DC₂ minimal-quadratic construction. -/
def weylOne (ħ : R) : WeylA2InvXParam R ħ := single Monom4.one 1

lemma weylMul_single_single (m₁ m₂ : Monom4) (r₁ r₂ : R) :
    weylMul (single (ħ := ħ) m₁ r₁) (single m₂ r₂) = (r₁ * r₂) • mulMonom ħ m₁ m₂ := by
  rw [weylMul, toFinsupp_single, toFinsupp_single, Finsupp.sum_single_index,
      Finsupp.sum_single_index]
  · simp
  · simp [Finsupp.sum]

lemma weylMul_zero_left (A : WeylA2InvXParam R ħ) : weylMul 0 A = 0 := by
  simp [weylMul, Finsupp.sum]

lemma weylMul_zero_right (A : WeylA2InvXParam R ħ) : weylMul A 0 = 0 := by
  simp [weylMul, Finsupp.sum]

lemma weylMul_add_left (A B C : WeylA2InvXParam R ħ) :
    weylMul (A + B) C = weylMul A C + weylMul B C := by
  rw [weylMul, weylMul, weylMul, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ => by simp [Finsupp.sum]) (fun m₁ r₁ s₁ => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₂ _ => ?_
  rw [add_mul, add_smul]

lemma weylMul_add_right (A B C : WeylA2InvXParam R ħ) :
    weylMul A (B + C) = weylMul A B + weylMul A C := by
  rw [weylMul, weylMul, weylMul, toFinsupp_add, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₁ _ => ?_
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m₂ r₂ s₂ => ?_)
  rw [mul_add, add_smul]

lemma weylMul_smul_left (r : R) (A B : WeylA2InvXParam R ħ) :
    weylMul (r • A) B = r • weylMul A B := by
  rw [weylMul, weylMul, toFinsupp_smul]
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum])]
  unfold Finsupp.sum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  dsimp only
  rw [smul_eq_mul, mul_assoc, mul_smul]

lemma weylMul_smul_right (r : R) (A B : WeylA2InvXParam R ħ) :
    weylMul A (r • B) = r • weylMul A B := by
  rw [weylMul, weylMul, toFinsupp_smul]
  have hinner : ∀ (m₁ : Monom4) (r₁ : R),
      (r • B.toFinsupp).sum (fun m₂ r₂ => (r₁ * r₂) • mulMonom ħ m₁ m₂) =
      r • B.toFinsupp.sum (fun m₂ r₂ => (r₁ * r₂) • mulMonom ħ m₁ m₂) := by
    intro m₁ r₁
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    dsimp only
    rw [smul_eq_mul, mul_left_comm, mul_smul]
  simp_rw [hinner]
  unfold Finsupp.sum
  rw [Finset.smul_sum]

lemma weylMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → WeylA2InvXParam R ħ)
    (B : WeylA2InvXParam R ħ) :
    weylMul (∑ i ∈ s, f i) B = ∑ i ∈ s, weylMul (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylMul_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, weylMul_add_left, ih]

lemma weylMul_sum_right {ι : Type*} (A : WeylA2InvXParam R ħ) (s : Finset ι)
    (f : ι → WeylA2InvXParam R ħ) :
    weylMul A (∑ i ∈ s, f i) = ∑ i ∈ s, weylMul A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylMul_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, weylMul_add_right, ih]

lemma mulMonom_one_left (m : Monom4) : mulMonom ħ Monom4.one m = single m 1 := by
  unfold mulMonom Monom4.one pbwCoeff Monom4.shift
  simp

lemma mulMonom_one_right (m : Monom4) : mulMonom ħ m Monom4.one = single m 1 := by
  unfold mulMonom
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · unfold Monom4.one pbwCoeff Monom4.shift; simp
    · intro l _ hl
      unfold pbwCoeff Monom4.one
      simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    unfold pbwCoeff Monom4.one
    simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma weylMul_one_left (A : WeylA2InvXParam R ħ) : weylMul (weylOne ħ) A = A := by
  rw [weylOne, weylMul, toFinsupp_single, Finsupp.sum_single_index (by simp [Finsupp.sum])]
  conv_rhs => rw [eq_sum_single A]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [one_mul, mulMonom_one_left, smul_single, mul_one]

lemma weylMul_one_right (A : WeylA2InvXParam R ħ) : weylMul A (weylOne ħ) = A := by
  rw [weylOne, weylMul, toFinsupp_single]
  conv_rhs => rw [eq_sum_single A]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.sum_single_index (by simp), mul_one, mulMonom_one_right, smul_single, mul_one]

/-- Coefficient-ring transfer map `WeylA2InvXParam R ħ₁ → WeylA2InvXParam S ħ₂`. -/
def mapBaseInvX {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (A : WeylA2InvXParam R ħ₁) : WeylA2InvXParam S ħ₂ :=
  ⟨A.toFinsupp.mapRange f f.map_zero⟩

@[simp] lemma mapBaseInvX_single {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (m : Monom4) (r : R) :
    mapBaseInvX (ħ₂ := ħ₂) f (single (ħ := ħ₁) m r) = single m (f r) := by
  ext m'; simp [mapBaseInvX, single, Finsupp.mapRange_single]

lemma mapBaseInvX_zero {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S) :
    mapBaseInvX (ħ₁ := ħ₁) (ħ₂ := ħ₂) f 0 = 0 := by
  ext m; simp [mapBaseInvX]

lemma mapBaseInvX_add {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (A B : WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (A + B) = mapBaseInvX f A + mapBaseInvX f B := by
  ext m; simp [mapBaseInvX]

lemma mapBaseInvX_smul {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (r : R) (A : WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (r • A) = f r • mapBaseInvX f A := by
  ext m; simp [mapBaseInvX]

lemma mapBaseInvX_sum {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    {ι : Type*} (s : Finset ι) (g : ι → WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (∑ i ∈ s, g i) = ∑ i ∈ s, mapBaseInvX f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapBaseInvX_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mapBaseInvX_add, ih]

lemma mapBaseInvX_mulMonom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (hf : f ħ₁ = ħ₂) (m₁ m₂ : Monom4) :
    mapBaseInvX (ħ₂ := ħ₂) f (mulMonom ħ₁ m₁ m₂) = mulMonom ħ₂ m₁ m₂ := by
  unfold mulMonom
  rw [mapBaseInvX_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mapBaseInvX_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mapBaseInvX_single, map_mul, map_intCast, map_pow, hf]

lemma mapBaseInvX_weylMul {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S)
    (hf : f ħ₁ = ħ₂) (A B : WeylA2InvXParam R ħ₁) :
    mapBaseInvX (ħ₂ := ħ₂) f (weylMul A B) =
    weylMul (mapBaseInvX f A) (mapBaseInvX f B) := by
  conv_lhs => rw [eq_sum_single A, eq_sum_single B]
  conv_rhs => rw [eq_sum_single A, eq_sum_single B]
  unfold Finsupp.sum
  rw [weylMul_sum_left, mapBaseInvX_sum, mapBaseInvX_sum, weylMul_sum_left]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [weylMul_sum_right, mapBaseInvX_sum, mapBaseInvX_sum, weylMul_sum_right]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [weylMul_single_single, mapBaseInvX_smul, mapBaseInvX_mulMonom f hf,
      mapBaseInvX_single, mapBaseInvX_single, weylMul_single_single, map_mul]

/-! #### Faithful Differential-Operator Representation for `WeylA2InvXParam (Polynomial ℤ) X` -/

/-- Definition `TestMod` in the DC₂ minimal-quadratic construction. -/
abbrev TestMod := (ℤ × ℤ) →₀ Polynomial ℤ

/-- Definition `actMonom` in the DC₂ minimal-quadratic construction. -/
def actMonom (m : Monom4) (t : ℤ × ℤ) : TestMod :=
  Finsupp.single (t.1 + m.ax - (m.cp : ℤ), t.2 + (m.bq : ℤ) - (m.dz : ℤ))
    (Polynomial.C (fallingFact t.1 m.cp * fallingFact t.2 m.dz) * Polynomial.X ^ (m.cp + m.dz))

/-- Definition `act` in the DC₂ minimal-quadratic construction. -/
def act (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) : TestMod :=
  A.toFinsupp.sum fun m r => v.sum fun t s => (r * s) • actMonom m t

lemma act_zero_left (v : TestMod) : act 0 v = 0 := by simp [act, Finsupp.sum]
lemma act_zero_right (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) : act A 0 = 0 := by
  simp [act, Finsupp.sum]

lemma act_add_left (A B : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) :
    act (A + B) v = act A v + act B v := by
  rw [act, act, act, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ => by simp [Finsupp.sum]) (fun m r₁ r₂ => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun t _ => ?_
  rw [add_mul, add_smul]

lemma act_add_right (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v w : TestMod) :
    act A (v + w) = act A v + act A w := by
  rw [act, act, act, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ => ?_
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun t s₁ s₂ => ?_)
  rw [mul_add, add_smul]

lemma act_smul_left (c : Polynomial ℤ) (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
    (v : TestMod) : act (c • A) v = c • act A v := by
  rw [act, act, toFinsupp_smul, Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum])]
  unfold Finsupp.sum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only; rw [smul_eq_mul, mul_assoc, mul_smul]

lemma act_smul_right (c : Polynomial ℤ) (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
    (v : TestMod) : act A (c • v) = c • act A v := by
  rw [act, act]
  have hinner : ∀ (m : Monom4) (r : Polynomial ℤ),
      (c • v).sum (fun t s => (r * s) • actMonom m t) =
      c • v.sum (fun t s => (r * s) • actMonom m t) := by
    intro m r
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only; rw [smul_eq_mul, mul_left_comm, mul_smul]
  simp_rw [hinner]
  unfold Finsupp.sum; rw [Finset.smul_sum]

lemma act_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) :
    act (∑ i ∈ s, f i) v = ∑ i ∈ s, act (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, act_add_left, ih]

lemma act_single_single (m : Monom4) (r : Polynomial ℤ) (t : ℤ × ℤ) (s : Polynomial ℤ) :
    act (single m r) (Finsupp.single t s) = (r * s) • actMonom m t := by
  rw [act, toFinsupp_single, Finsupp.sum_single_index (by simp [Finsupp.sum]),
      Finsupp.sum_single_index (by simp)]

lemma act_mulMonom_single (m₁ m₂ : Monom4) (t : ℤ × ℤ) :
    act (mulMonom Polynomial.X m₁ m₂) (Finsupp.single t 1) =
    act (single m₁ 1) (act (single m₂ 1) (Finsupp.single t 1)) := by
  rw [act_single_single, one_mul, one_smul]
  unfold actMonom
  rw [act_single_single, one_mul]
  unfold mulMonom
  rw [act_sum_left]
  simp_rw [act_sum_left, act_single_single, mul_one]
  set tOut : ℤ × ℤ :=
    (t.1 + m₁.ax + m₂.ax - (m₁.cp : ℤ) - (m₂.cp : ℤ),
     t.2 + (m₁.bq : ℤ) + (m₂.bq : ℤ) - (m₁.dz : ℤ) - (m₂.dz : ℤ))
  have hterm :
      ∀ k ∈ Finset.range (m₁.cp + 1), ∀ l ∈ Finset.range (m₁.dz + 1),
        (((pbwCoeff m₁ m₂ k l : ℤ) : Polynomial ℤ) * Polynomial.X ^ (k + l)) •
          actMonom (Monom4.shift m₁ m₂ k l) t =
        Finsupp.single tOut
          (Polynomial.C
            (((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                fallingFact t.1 (m₁.cp - k + m₂.cp)) *
             ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                fallingFact t.2 (m₁.dz - l + m₂.dz))) *
            Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz)) := by
    intro k hk l hl
    have hk' : k ≤ m₁.cp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hl' : l ≤ m₁.dz := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hbl : m₂.bq < l
    · have hp0 : pbwCoeff m₁ m₂ k l = 0 := pbwCoeff_eq_zero_of_lt m₁ m₂ k l hbl
      have hf0 : fallingFact (m₂.bq : ℤ) l = 0 := fallingFact_nat_eq_zero_of_lt m₂.bq l hbl
      simp [hp0, hf0]
    · have hlb : l ≤ m₂.bq := Nat.le_of_not_lt hbl
      unfold actMonom pbwCoeff Monom4.shift
      rw [Finsupp.smul_single]
      have htOut_eq :
          (t.1 + (m₁.ax + m₂.ax - (k : ℤ)) - ((m₁.cp - k + m₂.cp : ℕ) : ℤ),
           t.2 + ((m₁.bq + (m₂.bq - l) : ℕ) : ℤ) - ((m₁.dz - l + m₂.dz : ℕ) : ℤ)) = tOut := by
        have hck : ((m₁.cp - k + m₂.cp : ℕ) : ℤ) = (m₁.cp : ℤ) - (k : ℤ) + (m₂.cp : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub hk']
        have hdl : ((m₁.dz - l + m₂.dz : ℕ) : ℤ) = (m₁.dz : ℤ) - (l : ℤ) + (m₂.dz : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub hl']
        have hblc : ((m₁.bq + (m₂.bq - l) : ℕ) : ℤ) = (m₁.bq : ℤ) + ((m₂.bq : ℤ) - (l : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_sub hlb]
        dsimp only [tOut]
        refine Prod.ext ?_ ?_
        · simp only; rw [hck]; ring
        · simp only; rw [hdl, hblc]; ring
      rw [htOut_eq]
      congr 1
      have hexp : k + l + ((m₁.cp - k + m₂.cp) + (m₁.dz - l + m₂.dz)) =
          m₁.cp + m₂.cp + m₁.dz + m₂.dz := by omega
      simp only [smul_eq_mul, ← Polynomial.C_eq_intCast]
      calc
        Polynomial.C
            ((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
              ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)) *
          Polynomial.X ^ (k + l) *
          (Polynomial.C (fallingFact t.1 (m₁.cp - k + m₂.cp) *
              fallingFact t.2 (m₁.dz - l + m₂.dz)) *
            Polynomial.X ^ (m₁.cp - k + m₂.cp + (m₁.dz - l + m₂.dz)))
          = (Polynomial.C
              ((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)) *
             Polynomial.C (fallingFact t.1 (m₁.cp - k + m₂.cp) *
                fallingFact t.2 (m₁.dz - l + m₂.dz))) *
            (Polynomial.X ^ (k + l) *
             Polynomial.X ^ (m₁.cp - k + m₂.cp + (m₁.dz - l + m₂.dz))) := by ring
        _ = Polynomial.C
              (((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                  fallingFact t.1 (m₁.cp - k + m₂.cp)) *
               ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                  fallingFact t.2 (m₁.dz - l + m₂.dz))) *
            Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz) := by
          rw [← map_mul, ← pow_add, hexp]; congr 2; ring
  have hlhs :
      (∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
        (((pbwCoeff m₁ m₂ k l : ℤ) : Polynomial ℤ) * Polynomial.X ^ (k + l)) •
          actMonom (Monom4.shift m₁ m₂ k l) t) =
      Finsupp.single tOut
        (Polynomial.C
          ((∑ k ∈ Finset.range (m₁.cp + 1),
              (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                fallingFact t.1 (m₁.cp - k + m₂.cp)) *
           (∑ l ∈ Finset.range (m₁.dz + 1),
              (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                fallingFact t.2 (m₁.dz - l + m₂.dz))) *
          Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz)) := by
    apply Finsupp.ext
    intro u
    rw [sum_apply]
    simp_rw [sum_apply]
    have hcongr :
        ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
          ((((pbwCoeff m₁ m₂ k l : ℤ) : Polynomial ℤ) * Polynomial.X ^ (k + l)) •
            actMonom (Monom4.shift m₁ m₂ k l) t) u =
        ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
          (Finsupp.single tOut
            (Polynomial.C
              (((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
                  fallingFact t.1 (m₁.cp - k + m₂.cp)) *
               ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
                  fallingFact t.2 (m₁.dz - l + m₂.dz))) *
              Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz))) u := by
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
      rw [hterm k hk l hl]
    rw [hcongr]
    by_cases hu : tOut = u
    · subst hu
      simp only [Finsupp.single_eq_same]
      simp_rw [← Finset.sum_mul, ← map_sum]
      congr 2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hu), Finset.sum_const_zero]
  rw [hlhs]
  have hxsum :
      ∑ k ∈ Finset.range (m₁.cp + 1),
        (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
          fallingFact t.1 (m₁.cp - k + m₂.cp) =
      fallingFact t.1 m₂.cp * fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp := by
    have hrew :
        ∑ k ∈ Finset.range (m₁.cp + 1),
          (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
            fallingFact t.1 (m₁.cp - k + m₂.cp) =
        fallingFact t.1 m₂.cp *
          ∑ k ∈ Finset.range (m₁.cp + 1),
            (Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
              fallingFact (t.1 - (m₂.cp : ℤ)) (m₁.cp - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_comm (m₁.cp - k) m₂.cp, fallingFact_add]; ring
    rw [hrew, fallingFact_chu_vandermonde]
    have heq : m₂.ax + (t.1 - (m₂.cp : ℤ)) = t.1 + m₂.ax - (m₂.cp : ℤ) := by ring
    rw [heq]
  have hqsum :
      ∑ l ∈ Finset.range (m₁.dz + 1),
        (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
          fallingFact t.2 (m₁.dz - l + m₂.dz) =
      fallingFact t.2 m₂.dz * fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz := by
    have hrew :
        ∑ l ∈ Finset.range (m₁.dz + 1),
          (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
            fallingFact t.2 (m₁.dz - l + m₂.dz) =
        fallingFact t.2 m₂.dz *
          ∑ l ∈ Finset.range (m₁.dz + 1),
            (Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l *
              fallingFact (t.2 - (m₂.dz : ℤ)) (m₁.dz - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.add_comm (m₁.dz - l) m₂.dz, fallingFact_add]; ring
    rw [hrew, fallingFact_chu_vandermonde]
    have heq : (m₂.bq : ℤ) + (t.2 - (m₂.dz : ℤ)) = t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ) := by ring
    rw [heq]
  rw [hxsum, hqsum]
  unfold actMonom
  rw [Finsupp.smul_single]
  have hrhs_t :
      (t.1 + m₂.ax - (m₂.cp : ℤ) + m₁.ax - (m₁.cp : ℤ),
       t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ) + (m₁.bq : ℤ) - (m₁.dz : ℤ)) = tOut := by
    dsimp only [tOut]; refine Prod.ext ?_ ?_ <;> (simp only; ring)
  rw [hrhs_t]
  congr 1
  simp only [smul_eq_mul]
  have hexp : m₂.cp + m₂.dz + (m₁.cp + m₁.dz) = m₁.cp + m₂.cp + m₁.dz + m₂.dz := by omega
  calc
    Polynomial.C
        (fallingFact t.1 m₂.cp * fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp *
         (fallingFact t.2 m₂.dz * fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz)) *
      Polynomial.X ^ (m₁.cp + m₂.cp + m₁.dz + m₂.dz)
      = Polynomial.C
          ((fallingFact t.1 m₂.cp * fallingFact t.2 m₂.dz) *
           (fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp *
            fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz)) *
        Polynomial.X ^ (m₂.cp + m₂.dz + (m₁.cp + m₁.dz)) := by rw [hexp]; congr 2; ring
    _ = Polynomial.C (fallingFact t.1 m₂.cp * fallingFact t.2 m₂.dz) *
        Polynomial.X ^ (m₂.cp + m₂.dz) *
        (Polynomial.C (fallingFact (t.1 + m₂.ax - (m₂.cp : ℤ)) m₁.cp *
            fallingFact (t.2 + (m₂.bq : ℤ) - (m₂.dz : ℤ)) m₁.dz) *
          Polynomial.X ^ (m₁.cp + m₁.dz)) := by rw [map_mul, pow_add]; ring

lemma act_mul (A B : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (v : TestMod) :
    act (weylMul A B) v = act A (act B v) := by
  have hbase : ∀ (A B : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) (t : ℤ × ℤ),
      act (weylMul A B) (Finsupp.single t 1) = act A (act B (Finsupp.single t 1)) := by
    intro A B t
    conv_lhs => rw [eq_sum_single A, eq_sum_single B]
    conv_rhs => rw [eq_sum_single A, eq_sum_single B]
    unfold Finsupp.sum
    rw [weylMul_sum_left, act_sum_left, act_sum_left]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [weylMul_sum_right, act_sum_left, act_sum_left]
    have hact_sum_r : ∀ (s : Finset Monom4) (g : Monom4 → TestMod),
        act (single m₁ (A.toFinsupp m₁)) (∑ m₂ ∈ s, g m₂) =
        ∑ m₂ ∈ s, act (single m₁ (A.toFinsupp m₁)) (g m₂) := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp [act_zero_right]
      | insert a s ha ih => simp [Finset.sum_insert ha, act_add_right, ih]
    rw [hact_sum_r]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    dsimp only
    rw [weylMul_single_single, act_smul_left, act_mulMonom_single]
    have h1 : single (ħ := Polynomial.X) m₁ (A.toFinsupp m₁) = A.toFinsupp m₁ • single m₁ 1 := by
      rw [smul_single, mul_one]
    have h2 : single (ħ := Polynomial.X) m₂ (B.toFinsupp m₂) = B.toFinsupp m₂ • single m₂ 1 := by
      rw [smul_single, mul_one]
    rw [h1, h2, act_smul_left, act_smul_left, act_smul_right, mul_smul]
  have hv_eq : v = ∑ t ∈ v.support, (v t) • Finsupp.single t (1 : Polynomial ℤ) := by
    apply Finsupp.ext
    intro u
    rw [sum_apply]
    by_cases hu : u ∈ v.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro t _ htu
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne htu.symm]
      · intro h; exact absurd hu h
    · rw [Finsupp.notMem_support_iff.mp hu]
      refine (Finset.sum_eq_zero fun t ht => ?_).symm
      have htu : t ≠ u := fun h => hu (h ▸ ht)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne htu.symm]
  have hlin : ∀ (X : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
      (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → TestMod),
      act X (∑ t ∈ s, f t) = ∑ t ∈ s, act X (f t) := by
    intro X s f; classical
    induction s using Finset.induction_on with
    | empty => simp [act_zero_right]
    | insert a s ha ih => simp [Finset.sum_insert ha, act_add_right, ih]
  conv_lhs => rw [hv_eq]
  conv_rhs => rw [hv_eq]
  rw [hlin, hlin, hlin]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [act_smul_right, act_smul_right, act_smul_right, hbase]

theorem act_faithful (A : WeylA2InvXParam (Polynomial ℤ) Polynomial.X)
    (h : ∀ t : ℤ × ℤ, act A (Finsupp.single t 1) = 0) : A = 0 := by
  have hstrong : ∀ N : ℕ, ∀ m : Monom4, m.cp + m.dz = N → A.coeff m = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro m hN
      set t₀ : ℤ × ℤ := ((m.cp : ℤ), (m.dz : ℤ))
      set u₀ : ℤ × ℤ := (m.ax, (m.bq : ℤ))
      have heval :
          ∑ m' ∈ A.toFinsupp.support,
            ((Finsupp.single t₀ (1 : Polynomial ℤ)).sum
              fun t s => (A.toFinsupp m' * s) • actMonom m' t) u₀ = 0 := by
        have h0 : (act A (Finsupp.single t₀ 1)) u₀ = 0 := by rw [h t₀]; rfl
        rw [act] at h0
        change (∑ m' ∈ A.toFinsupp.support,
          (Finsupp.single t₀ (1 : Polynomial ℤ)).sum
            fun t s => (A.toFinsupp m' * s) • actMonom m' t) u₀ = 0 at h0
        rwa [sum_apply] at h0
      have hterm_zero : ∀ m' ∈ A.toFinsupp.support, m' ≠ m →
          ((Finsupp.single t₀ (1 : Polynomial ℤ)).sum
            fun t s => (A.toFinsupp m' * s) • actMonom m' t) u₀ = 0 := by
        intro m' _ hne
        rw [Finsupp.sum_single_index (by simp), mul_one]
        unfold actMonom
        rw [Finsupp.smul_single, Finsupp.single_apply]
        split_ifs with heq
        · simp only [t₀, u₀, Prod.mk.injEq] at heq
          rcases heq with ⟨hax, hbq⟩
          by_cases hc : m.cp < m'.cp
          · rw [fallingFact_nat_eq_zero_of_lt m.cp m'.cp hc]; simp
          · by_cases hd : m.dz < m'.dz
            · rw [fallingFact_nat_eq_zero_of_lt m.dz m'.dz hd]; simp
            · by_cases hlt : m'.cp + m'.dz < N
              · have hz : A.coeff m' = 0 := ih (m'.cp + m'.dz) hlt m' rfl
                change A.toFinsupp m' * _ = 0
                change A.toFinsupp m' = 0 at hz
                rw [hz, zero_mul]
              · exfalso
                have hcp_eq : m'.cp = m.cp := by omega
                have hdz_eq : m'.dz = m.dz := by omega
                have hax_eq : m'.ax = m.ax := by omega
                have hbq_eq : m'.bq = m.bq := by omega
                exact hne (Monom4.ext hax_eq hbq_eq hcp_eq hdz_eq)
        · rfl
      by_cases hm : m ∈ A.toFinsupp.support
      · rw [Finset.sum_eq_single m hterm_zero (fun hnot => absurd hm hnot)] at heval
        rw [Finsupp.sum_single_index (by simp), mul_one] at heval
        unfold actMonom at heval
        rw [Finsupp.smul_single] at heval
        have hcoord :
            ((m.cp : ℤ) + m.ax - (m.cp : ℤ), (m.dz : ℤ) + (m.bq : ℤ) - (m.dz : ℤ)) = u₀ := by
          dsimp only [u₀]; refine Prod.ext ?_ ?_ <;> (simp only; omega)
        rw [hcoord, Finsupp.single_eq_same] at heval
        simp only [smul_eq_mul] at heval
        have hnz1 :
            Polynomial.C (fallingFact (m.cp : ℤ) m.cp * fallingFact (m.dz : ℤ) m.dz) ≠ 0 := by
          rw [Polynomial.C_ne_zero]
          exact mul_ne_zero (fallingFact_nat_self_ne_zero m.cp) (fallingFact_nat_self_ne_zero m.dz)
        have hnz2 : (Polynomial.X : Polynomial ℤ) ^ (m.cp + m.dz) ≠ 0 :=
          pow_ne_zero _ Polynomial.X_ne_zero
        exact (mul_eq_zero.mp heval).resolve_right (mul_ne_zero hnz1 hnz2)
      · exact Finsupp.notMem_support_iff.mp hm
  apply ext
  intro m
  exact hstrong (m.cp + m.dz) m rfl

theorem weylMul_assoc_polyZ (A B C : WeylA2InvXParam (Polynomial ℤ) Polynomial.X) :
    weylMul (weylMul A B) C = weylMul A (weylMul B C) := by
  have hdiff : weylMul (weylMul A B) C - weylMul A (weylMul B C) = 0 := by
    apply act_faithful
    intro t
    have hsub : ∀ X Y : WeylA2InvXParam (Polynomial ℤ) Polynomial.X,
        act (X - Y) (Finsupp.single t 1) =
        act X (Finsupp.single t 1) - act Y (Finsupp.single t 1) := by
      intro X Y
      have : X - Y = X + (-1 : Polynomial ℤ) • Y := by ext m; simp [sub_eq_add_neg]
      rw [this, act_add_left, act_smul_left, neg_one_smul, sub_eq_add_neg]
    rw [hsub, act_mul, act_mul, act_mul, act_mul, sub_self]
  exact sub_eq_zero.mp hdiff

theorem weylMul_assoc (A B C : WeylA2InvXParam R ħ) :
    weylMul (weylMul A B) C = weylMul A (weylMul B C) := by
  have hbasis : ∀ m₁ m₂ m₃ : Monom4,
      weylMul (weylMul (single (ħ := ħ) m₁ 1) (single m₂ 1)) (single m₃ 1) =
      weylMul (single (ħ := ħ) m₁ 1) (weylMul (single m₂ 1) (single m₃ 1)) := by
    intro m₁ m₂ m₃
    let ev : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) ħ
    have hevX : ev Polynomial.X = ħ := by simp [ev]
    have h := congrArg (mapBaseInvX (ħ₂ := ħ) ev)
      (weylMul_assoc_polyZ (single m₁ 1) (single m₂ 1) (single m₃ 1))
    simpa only [mapBaseInvX_weylMul ev hevX, mapBaseInvX_single, map_one] using h
  conv_lhs => rw [eq_sum_single A, eq_sum_single B, eq_sum_single C]
  conv_rhs => rw [eq_sum_single A, eq_sum_single B, eq_sum_single C]
  unfold Finsupp.sum
  dsimp only
  rw [weylMul_sum_left, weylMul_sum_left, weylMul_sum_left]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  conv_lhs => arg 1; rw [weylMul_sum_right]
  rw [weylMul_sum_left]
  conv_rhs => arg 2; rw [weylMul_sum_left]
  rw [weylMul_sum_right]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [weylMul_sum_right]
  conv_rhs => arg 2; rw [weylMul_sum_right]
  rw [weylMul_sum_right]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  have h1 : single (ħ := ħ) m₁ (A.toFinsupp m₁) = A.toFinsupp m₁ • single m₁ 1 := by
    rw [smul_single, mul_one]
  have h2 : single (ħ := ħ) m₂ (B.toFinsupp m₂) = B.toFinsupp m₂ • single m₂ 1 := by
    rw [smul_single, mul_one]
  have h3 : single (ħ := ħ) m₃ (C.toFinsupp m₃) = C.toFinsupp m₃ • single m₃ 1 := by
    rw [smul_single, mul_one]
  rw [h1, h2, h3]
  simp only [weylMul_smul_left, weylMul_smul_right, hbasis]

instance instRing : Ring (WeylA2InvXParam R ħ) where
  mul := weylMul
  one := weylOne ħ
  mul_assoc := weylMul_assoc
  one_mul := weylMul_one_left
  mul_one := weylMul_one_right
  left_distrib := weylMul_add_right
  right_distrib := weylMul_add_left
  zero_mul := weylMul_zero_left
  mul_zero := weylMul_zero_right

lemma one_def : (1 : WeylA2InvXParam R ħ) = single Monom4.one 1 := rfl
lemma single_mul_single (m₁ m₂ : Monom4) (r₁ r₂ : R) :
    (single (ħ := ħ) m₁ r₁) * (single m₂ r₂) = (r₁ * r₂) • mulMonom ħ m₁ m₂ :=
  weylMul_single_single m₁ m₂ r₁ r₂

instance instAlgebra : Algebra R (WeylA2InvXParam R ħ) where
  algebraMap :=
    { toFun := fun r => single Monom4.one r
      map_one' := rfl
      map_mul' := fun r s => by
        rw [single_mul_single, mulMonom_one_left, smul_single, mul_one]
      map_zero' := single_zero _
      map_add' := fun r s => single_add _ r s }
  commutes' := fun r A => by
    have h1 : single (ħ := ħ) Monom4.one r = r • weylOne ħ := by
      rw [weylOne, smul_single, mul_one]
    have hL : weylMul (single (ħ := ħ) Monom4.one r) A = r • A := by
      rw [h1, weylMul_smul_left, weylMul_one_left]
    have hR : weylMul A (single (ħ := ħ) Monom4.one r) = r • A := by
      rw [h1, weylMul_smul_right, weylMul_one_right]
    exact hL.trans hR.symm
  smul_def' := fun r A => by
    have h1 : single (ħ := ħ) Monom4.one r = r • weylOne ħ := by
      rw [weylOne, smul_single, mul_one]
    change r • A = weylMul (single (ħ := ħ) Monom4.one r) A
    rw [h1, weylMul_smul_left, weylMul_one_left]

/-- Base-change ring homomorphism `WeylA2InvXParam R ħ₁ →+* WeylA2InvXParam S ħ₂`. -/
def mapBaseInvXHom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S) (hf : f ħ₁ = ħ₂) :
    WeylA2InvXParam R ħ₁ →+* WeylA2InvXParam S ħ₂ where
  toFun := mapBaseInvX f
  map_one' := by simp [one_def]
  map_mul' := mapBaseInvX_weylMul f hf
  map_zero' := mapBaseInvX_zero f
  map_add' := mapBaseInvX_add f

@[simp] lemma mapBaseInvXHom_single {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S}
    (f : R →+* S) (hf : f ħ₁ = ħ₂) (m : Monom4) (r : R) :
    mapBaseInvXHom f hf (single m r) = single m (f r) :=
  mapBaseInvX_single f m r

end Multiplication

end

end WeylA2InvXParam

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
