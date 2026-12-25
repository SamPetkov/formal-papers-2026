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

public import Papers.dc2_minimal_quadratic.WeylInvXBase

/-!
# Universal Property of the Localized Second Weyl Algebra

Section 2b of `CanonicalWeylA2`: generators and universal property of `WeylA2InvXParam`.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

namespace WeylA2InvXParam

noncomputable section

section GeneratorsAndUniversalProperty

variable {R : Type*} [CommRing R] {ħ : R}

/-- Definition `X` in the DC₂ minimal-quadratic construction. -/
def X : WeylA2InvXParam R ħ := single ⟨1, 0, 0, 0⟩ 1
/-- Definition `Xinv` in the DC₂ minimal-quadratic construction. -/
def Xinv : WeylA2InvXParam R ħ := single ⟨-1, 0, 0, 0⟩ 1
/-- Definition `Q` in the DC₂ minimal-quadratic construction. -/
def Q : WeylA2InvXParam R ħ := single ⟨0, 1, 0, 0⟩ 1
/-- Definition `P` in the DC₂ minimal-quadratic construction. -/
def P : WeylA2InvXParam R ħ := single ⟨0, 0, 1, 0⟩ 1
/-- Definition `Z` in the DC₂ minimal-quadratic construction. -/
def Z : WeylA2InvXParam R ħ := single ⟨0, 0, 0, 1⟩ 1

lemma X_mul_Xinv : (X : WeylA2InvXParam R ħ) * Xinv = 1 := by
  rw [X, Xinv, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [one_def, Monom4.one]

lemma Xinv_mul_X : (Xinv : WeylA2InvXParam R ħ) * X = 1 := by
  rw [X, Xinv, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [one_def, Monom4.one]

lemma isUnit_X : IsUnit (X : WeylA2InvXParam R ħ) :=
  ⟨⟨X, Xinv, X_mul_Xinv, Xinv_mul_X⟩, rfl⟩

lemma X_mul_single (m : Monom4) (r : R) :
    (X : WeylA2InvXParam R ħ) * single m r = single ⟨m.ax + 1, m.bq, m.cp, m.dz⟩ r := by
  rw [X, single_mul_single, one_mul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [smul_single, add_comm]

lemma Xinv_mul_single (m : Monom4) (r : R) :
    (Xinv : WeylA2InvXParam R ħ) * single m r = single ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ r := by
  rw [Xinv, single_mul_single, one_mul]
  unfold mulMonom pbwCoeff Monom4.shift
  have h1 : (-1 : ℤ) + m.ax = m.ax - 1 := by ring
  simp [smul_single, h1]

lemma Q_mul_single (m : Monom4) (r : R) :
    (Q : WeylA2InvXParam R ħ) * single m r = single ⟨m.ax, m.bq + 1, m.cp, m.dz⟩ r := by
  rw [Q, single_mul_single, one_mul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [smul_single, Nat.add_comm]

lemma single_mul_P (m : Monom4) (r : R) :
    single (ħ := ħ) m r * P = single ⟨m.ax, m.bq, m.cp + 1, m.dz⟩ r := by
  rw [P, single_mul_single, mul_one]
  unfold mulMonom
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · unfold pbwCoeff Monom4.shift; simp [smul_single]
    · intro l _ hl; unfold pbwCoeff; simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    unfold pbwCoeff; simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma single_mul_Z (m : Monom4) (r : R) :
    single (ħ := ħ) m r * Z = single ⟨m.ax, m.bq, m.cp, m.dz + 1⟩ r := by
  rw [Z, single_mul_single, mul_one]
  unfold mulMonom
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · unfold pbwCoeff Monom4.shift; simp [smul_single]
    · intro l _ hl; unfold pbwCoeff; simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    unfold pbwCoeff; simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma bracket_P_X : (P : WeylA2InvXParam R ħ) * X - X * P = algebraMap R _ ħ := by
  rw [P, X, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom
  simp [Finset.sum_range_succ, pbwCoeff, Monom4.shift, fallingFact, Algebra.algebraMap_eq_smul_one,
        one_def, Monom4.one, smul_single]

lemma bracket_Z_Q : (Z : WeylA2InvXParam R ħ) * Q - Q * Z = algebraMap R _ ħ := by
  rw [Z, Q, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom
  simp [Finset.sum_range_succ, pbwCoeff, Monom4.shift, fallingFact, Algebra.algebraMap_eq_smul_one,
        one_def, Monom4.one, smul_single]

lemma comm_X_Q : (X : WeylA2InvXParam R ħ) * Q = Q * X := by
  rw [X, Q, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift; simp

lemma comm_P_Z : (P : WeylA2InvXParam R ħ) * Z = Z * P := by
  rw [P, Z, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [Finset.sum_range_succ, fallingFact]

lemma comm_P_Q : (P : WeylA2InvXParam R ħ) * Q = Q * P := by
  rw [P, Q, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [Finset.sum_range_succ, fallingFact]

lemma comm_Z_X : (Z : WeylA2InvXParam R ħ) * X = X * Z := by
  rw [Z, X, single_mul_single, single_mul_single, mul_one, one_smul]
  unfold mulMonom pbwCoeff Monom4.shift
  simp [Finset.sum_range_succ, fallingFact]

/-- Integer power `u^a` in an associative ring given `u` and its two-sided inverse `uInv`. -/
def zpowWithInv {A : Type*} [Ring A] (u uInv : A) : ℤ → A
  | Int.ofNat n => u ^ n
  | Int.negSucc n => uInv ^ (n + 1)

@[simp] lemma zpowWithInv_zero {A : Type*} [Ring A] (u uInv : A) :
    zpowWithInv u uInv 0 = 1 := pow_zero u
@[simp] lemma zpowWithInv_one {A : Type*} [Ring A] (u uInv : A) :
    zpowWithInv u uInv 1 = u := pow_one u
@[simp] lemma zpowWithInv_neg_one {A : Type*} [Ring A] (u uInv : A) :
    zpowWithInv u uInv (-1) = uInv := pow_one uInv

lemma zpowWithInv_add {A : Type*} [Ring A] {u uInv : A}
    (h1 : u * uInv = 1) (h2 : uInv * u = 1) :
    ∀ a b : ℤ, zpowWithInv u uInv (a + b) = zpowWithInv u uInv a * zpowWithInv u uInv b := by
  have hu_step_r : ∀ n : ℕ, u ^ (n + 1) * uInv = u ^ n := by
    intro n; rw [pow_succ, mul_assoc, h1, mul_one]
  have hinv_step_r : ∀ n : ℕ, uInv ^ (n + 1) * u = uInv ^ n := by
    intro n; rw [pow_succ, mul_assoc, h2, mul_one]
  have hstep_pos : ∀ a : ℤ, zpowWithInv u uInv (a + 1) = zpowWithInv u uInv a * u := by
    intro a
    cases a with
    | ofNat n =>
      have h : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
      rw [h]; exact pow_succ u n
    | negSucc n =>
      cases n with
      | zero =>
        have h : Int.negSucc 0 + 1 = 0 := rfl
        rw [h, zpowWithInv_zero]; change 1 = uInv ^ 1 * u; rw [pow_one, h2]
      | succ k =>
        have h : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        rw [h]; exact (hinv_step_r (k + 1)).symm
  have hstep_neg : ∀ a : ℤ, zpowWithInv u uInv (a - 1) = zpowWithInv u uInv a * uInv := by
    intro a
    cases a with
    | ofNat n =>
      cases n with
      | zero =>
        have h : (Int.ofNat 0 : ℤ) - 1 = -1 := rfl
        rw [h, zpowWithInv_neg_one]; change uInv = u ^ 0 * uInv; rw [pow_zero, one_mul]
      | succ k =>
        have h : (Int.ofNat (k + 1) : ℤ) - 1 = Int.ofNat k := by
          change ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ); omega
        rw [h]; exact (hu_step_r k).symm
    | negSucc n =>
      have h : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [h]; exact pow_succ uInv (n + 1)
  intro a b
  induction b using Int.induction_on with
  | zero => simp [zpowWithInv]
  | succ k ih =>
    have : a + ((k : ℤ) + 1) = (a + (k : ℤ)) + 1 := by omega
    rw [this, hstep_pos, ih, mul_assoc, ← hstep_pos]
  | pred k ih =>
    have : a + (-(k : ℤ) - 1) = (a + -(k : ℤ)) - 1 := by omega
    rw [this, hstep_neg, ih, mul_assoc, ← hstep_neg]

lemma zpowWithInv_comm {A : Type*} [Ring A] {u uInv v : A}
    (h1 : u * uInv = 1) (h2 : uInv * u = 1) (hc : u * v = v * u) :
    ∀ a : ℤ, zpowWithInv u uInv a * v = v * zpowWithInv u uInv a := by
  have hci : uInv * v = v * uInv := by
    calc uInv * v = uInv * (v * (u * uInv)) := by rw [h1, mul_one]
      _ = uInv * ((v * u) * uInv) := by rw [mul_assoc]
      _ = uInv * ((u * v) * uInv) := by rw [hc]
      _ = (uInv * u) * (v * uInv) := by simp only [mul_assoc]
      _ = v * uInv := by rw [h2, one_mul]
  intro a
  cases a with
  | ofNat n =>
    change u ^ n * v = v * u ^ n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc]
  | negSucc n =>
    change uInv ^ (n + 1) * v = v * uInv ^ (n + 1)
    induction (n + 1) with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hci, ← mul_assoc, ih, mul_assoc]

lemma single_eq_gen_prod (m : Monom4) (r : R) :
    single (ħ := ħ) m r =
    algebraMap R _ r * zpowWithInv X Xinv m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz := by
  have hX : ∀ a : ℤ, zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a = single ⟨a, 0, 0, 0⟩ 1 := by
    intro a
    cases a with
    | ofNat n =>
      change (X : WeylA2InvXParam R ħ) ^ n = single ⟨(n : ℤ), 0, 0, 0⟩ 1
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', ih, X_mul_single]; rfl
    | negSucc n =>
      change (Xinv : WeylA2InvXParam R ħ) ^ (n + 1) = single ⟨Int.negSucc n, 0, 0, 0⟩ 1
      induction n with
      | zero => simp [Xinv]
      | succ k ih =>
        rw [pow_succ', ih, Xinv_mul_single]; rfl
  have hXQ : ∀ (a : ℤ) (b : ℕ),
      zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a * Q ^ b = single ⟨a, b, 0, 0⟩ 1 := by
    intro a b
    induction b with
    | zero => simpa using hX a
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih]
      have hcomm : single (ħ := ħ) ⟨a, k, 0, 0⟩ 1 * Q = Q * single ⟨a, k, 0, 0⟩ 1 := by
        rw [← ih, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc,
            zpowWithInv_comm X_mul_Xinv Xinv_mul_X comm_X_Q a, mul_assoc]
      rw [hcomm, Q_mul_single]
  have hXQP : ∀ (a : ℤ) (b c : ℕ),
      zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a * Q ^ b * P ^ c = single ⟨a, b, c, 0⟩ 1 := by
    intro a b c
    induction c with
    | zero => simpa using hXQ a b
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, single_mul_P]
  have hXQPZ : ∀ (a : ℤ) (b c d : ℕ),
      zpowWithInv (X : WeylA2InvXParam R ħ) Xinv a * Q ^ b * P ^ c * Z ^ d =
      single ⟨a, b, c, d⟩ 1 := by
    intro a b c d
    induction d with
    | zero => simpa using hXQP a b c
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, single_mul_Z]
  calc single (ħ := ħ) m r
      = r • single m 1 := by rw [smul_single, mul_one]
    _ = algebraMap R _ r * (zpowWithInv X Xinv m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz) := by
        rw [hXQPZ, Algebra.smul_def]
    _ = algebraMap R _ r * zpowWithInv X Xinv m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz := by
        simp only [mul_assoc]

/-- The six canonical parameterized Weyl commutation relations in an `R`-algebra `A`. -/
structure WeylRelationsParam {A : Type*} [Ring A] [Algebra R A] (ħ : R)
    (X' Q' P' Z' : A) : Prop where
  bracket_P_X : P' * X' - X' * P' = algebraMap R A ħ
  bracket_Z_Q : Z' * Q' - Q' * Z' = algebraMap R A ħ
  comm_X_Q : X' * Q' = Q' * X'
  comm_P_Z : P' * Z' = Z' * P'
  comm_P_Q : P' * Q' = Q' * P'
  comm_Z_X : Z' * X' = X' * Z'

/-- Helper: `P'^c * X'^a = ∑_{k=0}^c C(c, k) (a)_k ħ^k X'^(a-k) P'^(c-k)` for all `a : ℤ`, `c : ℕ`
    when `X'` has two-sided inverse `Xinv'`. -/
lemma pow_P_mul_zpow_X {A : Type*} [Ring A] [Algebra R A]
    {X' Xinv' P' : A} (hX1 : X' * Xinv' = 1) (hX2 : Xinv' * X' = 1)
    (hPX : P' * X' - X' * P' = algebraMap R A ħ) :
    ∀ (c : ℕ) (a : ℤ),
      P' ^ c * zpowWithInv X' Xinv' a =
      ∑ k ∈ Finset.range (c + 1),
        algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
          zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k) := by
  have hP_X : P' * X' = X' * P' + algebraMap R A ħ := sub_eq_iff_eq_add'.mp hPX
  have hP_Xinv : P' * Xinv' = Xinv' * P' - algebraMap R A ħ * (Xinv' * Xinv') := by
    have h := congrArg (fun t => Xinv' * t * Xinv') hPX
    simp only [mul_sub, sub_mul, mul_assoc] at h
    rw [hX1, mul_one, ← mul_assoc Xinv' X', hX2, one_mul] at h
    have hcomm : Xinv' * (algebraMap R A ħ * Xinv') = algebraMap R A ħ * (Xinv' * Xinv') := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
    rw [hcomm] at h
    exact eq_sub_of_add_eq (by
      calc P' * Xinv' + algebraMap R A ħ * (Xinv' * Xinv')
          = P' * Xinv' + (Xinv' * P' - P' * Xinv') := by rw [← h]
        _ = Xinv' * P' := by abel)
  have hP_zpow : ∀ a : ℤ,
      P' * zpowWithInv X' Xinv' a =
      zpowWithInv X' Xinv' a * P' +
      algebraMap R A ((a : R) * ħ) * zpowWithInv X' Xinv' (a - 1) := by
    intro a
    induction a using Int.induction_on with
    | zero => simp [zpowWithInv]
    | succ n ih =>
      have h1 : zpowWithInv X' Xinv' ((n : ℤ) + 1) = zpowWithInv X' Xinv' (n : ℤ) * X' := by
        rw [zpowWithInv_add hX1 hX2, zpowWithInv_one]
      rw [h1, ← mul_assoc, ih, add_mul, mul_assoc, hP_X, mul_add]
      have h2 : zpowWithInv X' Xinv' ((n : ℤ) - 1) * X' = zpowWithInv X' Xinv' (n : ℤ) := by
        have := (zpowWithInv_add hX1 hX2 ((n : ℤ) - 1) 1).symm
        simpa [zpowWithInv_one, sub_add_cancel] using this
      have h3 : ((n : ℤ) + 1) - 1 = (n : ℤ) := by omega
      rw [h3, mul_assoc _ (zpowWithInv X' Xinv' _), h2]
      have h4 : zpowWithInv X' Xinv' (n : ℤ) * algebraMap R A ħ =
          algebraMap R A ħ * zpowWithInv X' Xinv' (n : ℤ) := (Algebra.commutes _ _).symm
      have h5 : algebraMap R A (((((n : ℤ) + 1) : ℤ) : R) * ħ) =
          algebraMap R A (((n : ℤ) : R) * ħ) + algebraMap R A ħ := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [h4, h5, add_mul, ← mul_assoc]; abel
    | pred n ih =>
      have h1 : zpowWithInv X' Xinv' (-(n : ℤ) - 1) = zpowWithInv X' Xinv' (-(n : ℤ)) * Xinv' := by
        have := zpowWithInv_add hX1 hX2 (-(n : ℤ)) (-1)
        simpa [zpowWithInv_neg_one, sub_eq_add_neg] using this
      rw [h1, ← mul_assoc, ih, add_mul, mul_assoc, hP_Xinv, mul_sub]
      have h2 : zpowWithInv X' Xinv' (-(n : ℤ) - 1) * Xinv' =
          zpowWithInv X' Xinv' (-(n : ℤ) - 1 - 1) := by
        have := (zpowWithInv_add hX1 hX2 (-(n : ℤ) - 1) (-1)).symm
        simpa [zpowWithInv_neg_one, sub_eq_add_neg] using this
      have h3 : zpowWithInv X' Xinv' (-(n : ℤ)) * (algebraMap R A ħ * (Xinv' * Xinv')) =
          algebraMap R A ħ * zpowWithInv X' Xinv' (-(n : ℤ) - 1 - 1) := by
        rw [← mul_assoc, ← Algebra.commutes, mul_assoc, ← mul_assoc (zpowWithInv X' Xinv' _),
          ← h1, h2]
      rw [h3, mul_assoc _ (zpowWithInv X' Xinv' _), h2]
      have h5 : algebraMap R A ((((-(n : ℤ) - 1) : ℤ) : R) * ħ) =
          algebraMap R A (((-(n : ℤ) : ℤ) : R) * ħ) - algebraMap R A ħ := by
        rw [← map_sub]; congr 1; push_cast; ring
      rw [h5, sub_mul, ← mul_assoc]; abel
  intro c
  induction c with
  | zero => intro a; simp [fallingFact]
  | succ c ih =>
    intro a
    rw [pow_succ', mul_assoc, ih a, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (c + 1),
        P' * (algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
              zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k)) =
        algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
          zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k + 1) +
        algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) *
          zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k) := by
      intro k _
      set coeff := algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k)
      calc P' * (coeff * zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k))
          = coeff * ((P' * zpowWithInv X' Xinv' (a - (k : ℤ))) * P' ^ (c - k)) := by
            rw [← mul_assoc, ← mul_assoc]
            have hc : P' * coeff = coeff * P' := (Algebra.commutes _ _).symm
            rw [hc]; simp only [mul_assoc]
        _ = coeff * ((zpowWithInv X' Xinv' (a - (k : ℤ)) * P' +
              algebraMap R A (((a - (k : ℤ)) : R) * ħ) *
                zpowWithInv X' Xinv' (a - (k : ℤ) - 1)) * P' ^ (c - k)) := by
            rw [hP_zpow]; push_cast; rfl
        _ = coeff * zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k + 1) +
            (coeff * algebraMap R A (((a - (k : ℤ)) : R) * ħ)) *
              zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k) := by
            rw [add_mul, mul_add, mul_assoc (zpowWithInv X' Xinv' _), ← pow_succ']
            have hsub : a - (k : ℤ) - 1 = a - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsub]; simp only [mul_assoc]
        _ = _ := by
            congr 1
            congr 2
            simp only [coeff, ← map_mul]
            congr 1
            rw [fallingFact_succ, pow_succ]
            push_cast
            ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, pow_zero,
               Nat.cast_zero, sub_zero, Nat.sub_zero]
    have hsplit :
        ∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose (c + 1) (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) *
            ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k)) +
        (∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) *
            ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      have hadd :
          algebraMap R A (((((c.choose k + c.choose (k + 1) : ℕ) : ℤ) *
              fallingFact a (k + 1) : ℤ) : R) * ħ ^ (k + 1)) =
          algebraMap R A (((c.choose k : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) +
          algebraMap R A (((c.choose (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) * ħ ^ (k + 1)) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [hadd, add_mul, add_mul]
    rw [hsplit]
    have hshift :
        ∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c k : ℤ) * fallingFact a k : ℤ) * ħ ^ k) *
            zpowWithInv X' Xinv' (a - (k : ℤ)) * P' ^ (c - k + 1) =
        algebraMap R A (1 : R) * zpowWithInv X' Xinv' a * P' ^ (c + 1) +
        ∑ k ∈ Finset.range (c + 1),
          algebraMap R A (((Nat.choose c (k + 1) : ℤ) * fallingFact a (k + 1) : ℤ) *
            ħ ^ (k + 1)) *
            zpowWithInv X' Xinv' (a - ((k + 1 : ℕ) : ℤ)) * P' ^ (c - k) := by
      conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self c)]
      simp only [Nat.cast_zero, zero_mul, Int.cast_zero, map_zero, add_zero]
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, fallingFact_zero, pow_zero,
                 Nat.cast_zero, sub_zero, Nat.sub_zero, Int.cast_one, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkc : k < c := Finset.mem_range.mp hk
      have hsub : c - (k + 1) + 1 = c - k := by omega
      rw [hsub]
    rw [hshift]
    simp only [Int.cast_one, mul_one]
    abel

/-- Helper: `Z'^d * Q'^b = ∑_{l=0}^d C(d, l) (b)_l ħ^l Q'^(b-l) Z'^(d-l)` for all `b, d : ℕ`
    (no inverse of `Q'` needed!). -/
lemma pow_Z_mul_pow_Q {A : Type*} [Ring A] [Algebra R A]
    {Q' Z' : A} (hZQ : Z' * Q' - Q' * Z' = algebraMap R A ħ) :
    ∀ (d b : ℕ),
      Z' ^ d * Q' ^ b =
      ∑ l ∈ Finset.range (d + 1),
        algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
          Q' ^ (b - l) * Z' ^ (d - l) := by
  have hZ_Q : Z' * Q' = Q' * Z' + algebraMap R A ħ := sub_eq_iff_eq_add'.mp hZQ
  have hZ_pow : ∀ b : ℕ,
      Z' * Q' ^ b =
      Q' ^ b * Z' + algebraMap R A ((b : R) * ħ) * Q' ^ (b - 1) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, hZ_Q, mul_add]
      have hcomm : Q' ^ b * algebraMap R A ħ = algebraMap R A ħ * Q' ^ b :=
        (Algebra.commutes _ _).symm
      rw [hcomm, Nat.add_sub_cancel]
      cases b with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, mul_assoc _ (Q' ^ k), ← pow_succ]
        have hadd : algebraMap R A (((k + 1 + 1 : ℕ) : R) * ħ) =
            algebraMap R A (((k + 1 : ℕ) : R) * ħ) + algebraMap R A ħ := by
          rw [← map_add]; congr 1; push_cast; ring
        rw [hadd, add_mul, ← mul_assoc]; abel
  intro d
  induction d with
  | zero => intro b; simp [fallingFact]
  | succ d ih =>
    intro b
    rw [pow_succ', mul_assoc, ih b, Finset.mul_sum]
    have hterm : ∀ l ∈ Finset.range (d + 1),
        Z' * (algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
              Q' ^ (b - l) * Z' ^ (d - l)) =
        algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
          Q' ^ (b - l) * Z' ^ (d - l + 1) +
        algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) *
          Q' ^ (b - (l + 1)) * Z' ^ (d - l) := by
      intro l _
      set coeff := algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l)
      calc Z' * (coeff * Q' ^ (b - l) * Z' ^ (d - l))
          = coeff * ((Z' * Q' ^ (b - l)) * Z' ^ (d - l)) := by
            rw [← mul_assoc, ← mul_assoc]
            have hc : Z' * coeff = coeff * Z' := (Algebra.commutes _ _).symm
            rw [hc]; simp only [mul_assoc]
        _ = coeff * ((Q' ^ (b - l) * Z' +
              algebraMap R A (((b - l : ℕ) : R) * ħ) * Q' ^ (b - l - 1)) * Z' ^ (d - l)) := by
            rw [hZ_pow]
        _ = coeff * Q' ^ (b - l) * Z' ^ (d - l + 1) +
            (coeff * algebraMap R A (((b - l : ℕ) : R) * ħ)) *
              Q' ^ (b - (l + 1)) * Z' ^ (d - l) := by
            rw [add_mul, mul_add, mul_assoc (Q' ^ (b - l)), ← pow_succ', Nat.sub_sub]
            simp only [mul_assoc]
        _ = _ := by
            congr 1
            by_cases hbl : b < l
            · have hf1 : fallingFact (b : ℤ) l = 0 := fallingFact_nat_eq_zero_of_lt b l hbl
              have hf2 : fallingFact (b : ℤ) (l + 1) = 0 :=
                fallingFact_nat_eq_zero_of_lt b (l + 1) (by omega)
              simp [coeff, hf1, hf2]
            · have hlb : l ≤ b := Nat.le_of_not_lt hbl
              congr 2
              simp only [coeff, ← map_mul]
              congr 1
              rw [fallingFact_succ, pow_succ, Nat.cast_sub hlb]
              push_cast
              ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, pow_zero,
               Nat.sub_zero]
    have hsplit :
        ∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose (d + 1) (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) *
            ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d + 1 - (l + 1)) =
        (∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d - l)) +
        (∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) *
            ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d - l)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      have hadd :
          algebraMap R A (((((d.choose l + d.choose (l + 1) : ℕ) : ℤ) *
              fallingFact (b : ℤ) (l + 1) : ℤ) : R) * ħ ^ (l + 1)) =
          algebraMap R A (((d.choose l : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) +
          algebraMap R A
            (((d.choose (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) * ħ ^ (l + 1)) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [hadd, add_mul, add_mul]
    rw [hsplit]
    have hshift :
        ∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d l : ℤ) * fallingFact (b : ℤ) l : ℤ) * ħ ^ l) *
            Q' ^ (b - l) * Z' ^ (d - l + 1) =
        algebraMap R A (1 : R) * Q' ^ b * Z' ^ (d + 1) +
        ∑ l ∈ Finset.range (d + 1),
          algebraMap R A (((Nat.choose d (l + 1) : ℤ) * fallingFact (b : ℤ) (l + 1) : ℤ) *
            ħ ^ (l + 1)) *
            Q' ^ (b - (l + 1)) * Z' ^ (d - l) := by
      conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
      simp only [Nat.cast_zero, zero_mul, Int.cast_zero, map_zero, add_zero]
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, fallingFact_zero, pow_zero,
                 Nat.sub_zero, Int.cast_one, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hld : l < d := Finset.mem_range.mp hl
      have hsub : d - (l + 1) + 1 = d - l := by omega
      rw [hsub]
    rw [hshift]
    simp only [Int.cast_one, mul_one]
    abel

/-- Universal property of `WeylA2InvXParam R ħ = A₂(R; ħ)[x⁻¹]`. -/
noncomputable def liftWeylA2InvXParam {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A)
    (hX1 : X' * Xinv' = 1) (hX2 : Xinv' * X' = 1)
    (hrel : WeylRelationsParam ħ X' Q' P' Z') :
    WeylA2InvXParam R ħ →ₐ[R] A := by
  let evalM : Monom4 → A := fun m =>
    zpowWithInv X' Xinv' m.ax * Q' ^ m.bq * P' ^ m.cp * Z' ^ m.dz
  let f : WeylA2InvXParam R ħ → A := fun F =>
    F.toFinsupp.sum fun m r => algebraMap R A r * evalM m
  have hf_zero : f 0 = 0 := by simp [f, Finsupp.sum]
  have hf_add : ∀ F G, f (F + G) = f F + f G := by
    intro F G; simp only [f, toFinsupp_add]
    refine Finsupp.sum_add_index' (fun _ => by simp) (fun m r₁ r₂ => ?_)
    rw [map_add, add_mul]
  have hf_smul : ∀ r F, f (r • F) = algebraMap R A r * f F := by
    intro r F; simp only [f, toFinsupp_smul]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only; rw [smul_eq_mul, map_mul, mul_assoc]
  have hf_single : ∀ m r, f (single m r) = algebraMap R A r * evalM m := by
    intro m r; simp [f, Finsupp.sum_single_index]
  have hf_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → WeylA2InvXParam R ħ),
      f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
    intro ι s g; classical
    induction s using Finset.induction_on with
    | empty => simp [hf_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, hf_add, ih]
  have hcomm_pow : ∀ {u v : A} (_ : u * v = v * u) (n : ℕ), u * v ^ n = v ^ n * u := by
    intro u v hc n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc]
  have hcomm_pows : ∀ {u v : A} (_ : u * v = v * u) (m n : ℕ), u ^ m * v ^ n = v ^ n * u ^ m := by
    intro u v hc m n
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hcomm_pow hc n, ← mul_assoc, ih, mul_assoc]
  have heval_mul : ∀ m₁ m₂ : Monom4,
      f (mulMonom ħ m₁ m₂) = evalM m₁ * evalM m₂ := by
    intro m₁ m₂
    have hZ_X : ∀ a : ℤ, Z' ^ m₁.dz * zpowWithInv X' Xinv' a =
        zpowWithInv X' Xinv' a * Z' ^ m₁.dz := by
      intro a
      exact (zpowWithInv_comm hX1 hX2 (hcomm_pow hrel.comm_Z_X.symm m₁.dz) a).symm
    have hP_Q : P' ^ m₁.cp * Q' ^ m₂.bq = Q' ^ m₂.bq * P' ^ m₁.cp :=
      hcomm_pows hrel.comm_P_Q m₁.cp m₂.bq
    have hP_Z : ∀ (c d : ℕ), P' ^ c * Z' ^ d = Z' ^ d * P' ^ c :=
      fun c d => hcomm_pows hrel.comm_P_Z c d
    have hX_Q : ∀ (a : ℤ) (b : ℕ), zpowWithInv X' Xinv' a * Q' ^ b =
        Q' ^ b * zpowWithInv X' Xinv' a := by
      intro a b
      exact zpowWithInv_comm hX1 hX2 (hcomm_pow hrel.comm_X_Q b) a
    -- Reorder evalM m₁ * evalM m₂ into normal order:
    have hreord :
        evalM m₁ * evalM m₂ =
        zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq *
          (P' ^ m₁.cp * zpowWithInv X' Xinv' m₂.ax) *
          (Z' ^ m₁.dz * Q' ^ m₂.bq) * P' ^ m₂.cp * Z' ^ m₂.dz := by
      simp only [evalM]
      calc zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * Z' ^ m₁.dz *
            (zpowWithInv X' Xinv' m₂.ax * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz)
          = zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp *
            (Z' ^ m₁.dz * zpowWithInv X' Xinv' m₂.ax) * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by
              simp only [mul_assoc]
        _ = zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp *
            (zpowWithInv X' Xinv' m₂.ax * Z' ^ m₁.dz) * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by
              rw [hZ_X]
        _ = _ := by simp only [mul_assoc]
    rw [hreord, pow_P_mul_zpow_X hX1 hX2 hrel.bracket_P_X,
        pow_Z_mul_pow_Q hrel.bracket_Z_Q]
    unfold mulMonom
    rw [hf_sum]
    simp_rw [hf_sum, hf_single]
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.cp + 1)), Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.dz + 1)), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [evalM, Monom4.shift, pbwCoeff]
    set ck : R := ((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k : ℤ) * ħ ^ k
    set cl : R := ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l : ℤ) * ħ ^ l
    have hcoeff :
        algebraMap R A ((((Nat.choose m₁.cp k : ℤ) * fallingFact m₂.ax k *
          ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l) : ℤ) : R) * ħ ^ (k + l)) =
        algebraMap R A ck * algebraMap R A cl := by
      rw [← map_mul]; congr 1; simp only [ck, cl, pow_add]; push_cast; ring
    rw [hcoeff]
    have hXa : zpowWithInv X' Xinv' (m₁.ax + m₂.ax - (k : ℤ)) =
        zpowWithInv X' Xinv' m₁.ax * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) := by
      have : m₁.ax + m₂.ax - (k : ℤ) = m₁.ax + (m₂.ax - (k : ℤ)) := by ring
      rw [this, zpowWithInv_add hX1 hX2]
    have hQb : Q' ^ (m₁.bq + (m₂.bq - l)) = Q' ^ m₁.bq * Q' ^ (m₂.bq - l) := pow_add _ _ _
    have hPc : P' ^ (m₁.cp - k + m₂.cp) = P' ^ (m₁.cp - k) * P' ^ m₂.cp := pow_add _ _ _
    have hZd : Z' ^ (m₁.dz - l + m₂.dz) = Z' ^ (m₁.dz - l) * Z' ^ m₂.dz := pow_add _ _ _
    rw [hXa, hQb, hPc, hZd]
    have hQ_X : Q' ^ m₁.bq * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) =
        zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) * Q' ^ m₁.bq := (hX_Q _ _).symm
    have hP_Q' : P' ^ (m₁.cp - k) * Q' ^ (m₂.bq - l) = Q' ^ (m₂.bq - l) * P' ^ (m₁.cp - k) :=
      hcomm_pows hrel.comm_P_Q _ _
    have hZ_P' : Z' ^ (m₁.dz - l) * P' ^ m₂.cp = P' ^ m₂.cp * Z' ^ (m₁.dz - l) :=
      (hP_Z _ _).symm
    -- Pull central algebraMap scalars to the front on RHS and reorder commuting powers:
    symm
    calc zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq *
          (algebraMap R A ck * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) * P' ^ (m₁.cp - k)) *
          (algebraMap R A cl * Q' ^ (m₂.bq - l) * Z' ^ (m₁.dz - l)) * P' ^ m₂.cp * Z' ^ m₂.dz
        = algebraMap R A ck * algebraMap R A cl *
          (zpowWithInv X' Xinv' m₁.ax * (Q' ^ m₁.bq * zpowWithInv X' Xinv' (m₂.ax - (k : ℤ))) *
            (P' ^ (m₁.cp - k) * Q' ^ (m₂.bq - l)) *
              (Z' ^ (m₁.dz - l) * P' ^ m₂.cp) * Z' ^ m₂.dz) := by
          have hc1 : ∀ t : A, t * algebraMap R A ck = algebraMap R A ck * t :=
            fun t => (Algebra.commutes _ _).symm
          have hc2 : ∀ t : A, t * algebraMap R A cl = algebraMap R A cl * t :=
            fun t => (Algebra.commutes _ _).symm
          have hpull : ∀ u v : A, u * (algebraMap R A cl * v) = algebraMap R A cl * (u * v) := by
            intro u v; rw [← mul_assoc, hc2 u, mul_assoc]
          simp only [← mul_assoc]
          rw [hc1 (zpowWithInv X' Xinv' m₁.ax * Q' ^ m₁.bq)]
          simp only [mul_assoc, hpull]
      _ = algebraMap R A ck * algebraMap R A cl *
          (zpowWithInv X' Xinv' m₁.ax * (zpowWithInv X' Xinv' (m₂.ax - (k : ℤ)) * Q' ^ m₁.bq) *
            (Q' ^ (m₂.bq - l) * P' ^ (m₁.cp - k)) *
              (P' ^ m₂.cp * Z' ^ (m₁.dz - l)) * Z' ^ m₂.dz) := by
          rw [hQ_X, hP_Q', hZ_P']
      _ = _ := by simp only [mul_assoc]
  exact
    { toFun := f
      map_one' := by simp [one_def, hf_single, evalM, Monom4.one, zpowWithInv]
      map_zero' := hf_zero
      map_add' := hf_add
      map_mul' := fun F G => by
        conv_lhs => rw [eq_sum_single F, eq_sum_single G]
        conv_rhs => rw [eq_sum_single F, eq_sum_single G]
        unfold Finsupp.sum
        dsimp only
        rw [Finset.sum_mul, hf_sum, hf_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, hf_sum, hf_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [single_mul_single, hf_smul, heval_mul, hf_single, hf_single, map_mul]
        have hc : evalM m₁ * algebraMap R A (G.toFinsupp m₂) =
            algebraMap R A (G.toFinsupp m₂) * evalM m₁ := (Algebra.commutes _ _).symm
        calc algebraMap R A (F.toFinsupp m₁) * algebraMap R A (G.toFinsupp m₂) *
              (evalM m₁ * evalM m₂)
            = algebraMap R A (F.toFinsupp m₁) * (algebraMap R A (G.toFinsupp m₂) * evalM m₁) *
              evalM m₂ := by simp only [mul_assoc]
          _ = algebraMap R A (F.toFinsupp m₁) * (evalM m₁ * algebraMap R A (G.toFinsupp m₂)) *
              evalM m₂ := by rw [hc]
          _ = _ := by simp only [mul_assoc]
      commutes' := fun r => by
        change f (single Monom4.one r) = algebraMap R A r
        simp [hf_single, evalM, Monom4.one, zpowWithInv] }

@[simp] lemma liftWeylA2InvXParam_X {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel X = X' := by
  simp [liftWeylA2InvXParam, X, Finsupp.sum_single_index, zpowWithInv]

@[simp] lemma liftWeylA2InvXParam_Xinv {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel Xinv = Xinv' := by
  simp [liftWeylA2InvXParam, Xinv, Finsupp.sum_single_index, zpowWithInv_neg_one]

@[simp] lemma liftWeylA2InvXParam_Q {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel Q = Q' := by
  simp [liftWeylA2InvXParam, Q, Finsupp.sum_single_index, zpowWithInv]

@[simp] lemma liftWeylA2InvXParam_P {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel P = P' := by
  simp [liftWeylA2InvXParam, P, Finsupp.sum_single_index, zpowWithInv]

@[simp] lemma liftWeylA2InvXParam_Z {A : Type*} [Ring A] [Algebra R A]
    (X' Xinv' Q' P' Z' : A) (hX1 hX2 hrel) :
    liftWeylA2InvXParam (ħ := ħ) X' Xinv' Q' P' Z' hX1 hX2 hrel Z = Z' := by
  simp [liftWeylA2InvXParam, Z, Finsupp.sum_single_index, zpowWithInv]

/-- Two `R`-algebra homomorphisms from `WeylA2InvXParam R ħ` agreeing on `X, Q, P, Z` are equal. -/
theorem algHom_ext_gens {A : Type*} [Ring A] [Algebra R A]
    (f g : WeylA2InvXParam R ħ →ₐ[R] A)
    (hX : f X = g X) (hQ : f Q = g Q) (hP : f P = g P) (hZ : f Z = g Z) : f = g := by
  have hXinv : f Xinv = g Xinv := by
    have h1 : f X * f Xinv = 1 := by rw [← map_mul, X_mul_Xinv, map_one]
    have h2 : g Xinv * g X = 1 := by rw [← map_mul, Xinv_mul_X, map_one]
    calc f Xinv = 1 * f Xinv := (one_mul _).symm
      _ = (g Xinv * g X) * f Xinv := by rw [h2]
      _ = g Xinv * (f X * f Xinv) := by rw [mul_assoc, hX]
      _ = g Xinv := by rw [h1, mul_one]
  have hzpow : ∀ a : ℤ, f (zpowWithInv X Xinv a) = g (zpowWithInv X Xinv a) := by
    intro a; cases a with
    | ofNat n => simp [zpowWithInv, map_pow, hX]
    | negSucc n => simp [zpowWithInv, map_pow, hXinv]
  ext F
  conv_lhs => rw [eq_sum_single F]
  conv_rhs => rw [eq_sum_single F]
  unfold Finsupp.sum
  dsimp only
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [single_eq_gen_prod]
  simp only [map_mul, map_pow, AlgHom.commutes, hzpow, hQ, hP, hZ]

end GeneratorsAndUniversalProperty

end

end WeylA2InvXParam

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
