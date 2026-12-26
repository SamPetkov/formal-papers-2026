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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp


/-!
# Definitions
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
# Definitions, Elementary Gram Factorization, and Permanent Reality for Marcus (m = 6, k = 2)

This module establishes the canonical formal statement of Marcus's Block-Permanent
Conjecture (Minc Conjecture 9, 1965) at `(m = 6, k = 2)` for arbitrary-rank complex
Hermitian positive semidefinite `12 × 12` matrices `A : Matrix (Fin 12) (Fin 12) ℂ`,
together with its stronger "no zero row" equality clause, and proves unconditionally:
1. Elementary Gram factorization `A.PosSemidef → ∃ X, A = Xᴴ * X` (via Schur complement).
2. Exact equivalences for `NoZeroRow12 A` on PSD matrices:
   `NoZeroRow12 A ↔ (∀ a : Fin 6, 0 < (blockPerm6x2 A a a).re)`, and `DiagBlocksPosDef6x2 A →
   NoZeroRow12 A`.
3. Reality and nonnegativity of `A.permanent` for any complex PSD matrix `A`.
4. Positive semidefiniteness of the `6 × 6` block-permanent matrix `blockPerm6x2 A`
   (and hence reality and nonnegativity of `(blockPerm6x2 A).permanent`).
5. The `←` direction of the equality clause: block-diagonal `A` implies
   `A.permanent = (blockPerm6x2 A).permanent`.
-/


open scoped BigOperators Matrix ComplexOrder
open Equiv Finset Matrix

namespace Marcus62

/-! ## Section 1: Block Partition `Fin 6 × Fin 2 ≃ Fin 12` and Canonical Statements -/

/-- Canonical bijection between `(block : Fin 6, slot : Fin 2)` and `Fin 12`. -/
def blockIdx : Fin 6 × Fin 2 ≃ Fin 12 where
  toFun p := ⟨2 * p.1.val + p.2.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt (2 * p.1.val))
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt p.1.isLt))⟩
  invFun i := (⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % 2,
    Nat.mod_lt i.val Nat.zero_lt_two⟩)
  left_inv p := Prod.ext
    (Fin.ext (by
      change (2 * p.1.val + p.2.val) / 2 = p.1.val
      rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]))
    (Fin.ext (by
      change (2 * p.1.val + p.2.val) % 2 = p.2.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]))
  right_inv i := Fin.ext (Nat.div_add_mod i.val 2)

@[simp]
lemma blockIdx_apply_val (a : Fin 6) (p : Fin 2) :
    (blockIdx (a, p)).val = 2 * a.val + p.val := rfl

@[simp]
lemma blockIdx_symm_fst_val (i : Fin 12) :
    (blockIdx.symm i).1.val = i.val / 2 := rfl

@[simp]
lemma blockIdx_symm_snd_val (i : Fin 12) :
    (blockIdx.symm i).2.val = i.val % 2 := rfl

/-- The `(a, b)`-th `2 × 2` block of a `12 × 12` complex matrix `A`. -/
def block2 (A : Matrix (Fin 12) (Fin 12) ℂ) (a b : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun p q => A (blockIdx (a, p)) (blockIdx (b, q))

/-- The `6 × 6` block-permanent matrix `G_{ab} = per(A_{ab})`. -/
def blockPerm6x2 (A : Matrix (Fin 12) (Fin 12) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun a b => (block2 A a b).permanent

/-- `A` is block-diagonal with respect to the `6 × (2 × 2)` partition. -/
def IsBlockDiag6x2 (A : Matrix (Fin 12) (Fin 12) ℂ) : Prop :=
  ∀ a b : Fin 6, a ≠ b → block2 A a b = 0

/-- `A` has no identically zero row. -/
def NoZeroRow12 (A : Matrix (Fin 12) (Fin 12) ℂ) : Prop :=
  ∀ i : Fin 12, ∃ j : Fin 12, A i j ≠ 0

/-- Every `2 × 2` diagonal block `A_{aa}` is strictly positive definite. -/
def DiagBlocksPosDef6x2 (A : Matrix (Fin 12) (Fin 12) ℂ) : Prop :=
  ∀ a : Fin 6, (block2 A a a).PosDef

/-- Canonical statement of Marcus's Block-Permanent Conjecture at `(m = 6, k = 2)`. -/
def MarcusConjecture6x2Statement : Prop :=
  ∀ A : Matrix (Fin 12) (Fin 12) ℂ, A.PosSemidef →
    (blockPerm6x2 A).permanent.re ≤ A.permanent.re

/-- Canonical stronger "no zero row" equality clause of Marcus's Conjecture at `(m = 6, k = 2)`. -/
def MarcusEquality6x2NoZeroRowStatement : Prop :=
  ∀ A : Matrix (Fin 12) (Fin 12) ℂ, A.PosSemidef → NoZeroRow12 A →
    (A.permanent = (blockPerm6x2 A).permanent ↔ IsBlockDiag6x2 A)

/-- Explicit formula for the permanent of any `2 × 2` matrix over a commutative semiring. -/
theorem permanent_fin2 {R : Type*} [CommSemiring R] (B : Matrix (Fin 2) (Fin 2) R) :
    B.permanent = B 0 0 * B 1 1 + B 0 1 * B 1 0 := by
  unfold Matrix.permanent
  have huniv : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

lemma blockPerm6x2_apply (A : Matrix (Fin 12) (Fin 12) ℂ) (a b : Fin 6) :
    blockPerm6x2 A a b =
      A (blockIdx (a, 0)) (blockIdx (b, 0)) * A (blockIdx (a, 1)) (blockIdx (b, 1)) +
      A (blockIdx (a, 0)) (blockIdx (b, 1)) * A (blockIdx (a, 1)) (blockIdx (b, 0)) := by
  simp [blockPerm6x2, block2, permanent_fin2]

/-! ## Section 2: Elementary Gram Factorization `A = Xᴴ * X` for Complex PSD Matrices -/

lemma complex_star_mul_self_eq_normSq (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp; ring

lemma complex_nonneg_iff_re_im (z : ℂ) : (0 : ℂ) ≤ z ↔ 0 ≤ z.re ∧ z.im = 0 := by
  constructor
  · intro h
    rw [Complex.le_def] at h
    exact ⟨by simpa using h.1, by simpa using h.2.symm⟩
  · rintro ⟨hre, him⟩
    rw [Complex.le_def]
    exact ⟨by simpa using hre, by simpa using him.symm⟩

lemma complex_pos_iff_re_im (z : ℂ) : (0 : ℂ) < z ↔ 0 < z.re ∧ z.im = 0 := by
  constructor
  · intro h
    rw [Complex.lt_def] at h
    exact ⟨by simpa using h.1, by simpa using h.2.symm⟩
  · rintro ⟨hre, him⟩
    rw [Complex.lt_def]
    exact ⟨by simpa using hre, by simpa using him.symm⟩

lemma posSemidef_row_zero_of_diag_zero_at {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {i : Fin n} (h0 : A i i = 0) (j : Fin n) : A i j = 0 := by
  by_cases hj : j = i
  · subst hj; exact h0
  · by_contra hne
    have hnsq_pos : 0 < Complex.normSq (A i j) := Complex.normSq_pos.mpr hne
    have hjj := (complex_nonneg_iff_re_im (A j j)).mp (hA.diag_nonneg (i := j))
    set t : ℝ := -(A j j).re / Complex.normSq (A i j) - 1
    let x : Fin n → ℂ := fun k =>
      if k = i then (t : ℂ) * A i j else if k = j then 1 else 0
    have hquad_nn := (complex_nonneg_iff_re_im _).mp (hA.dotProduct_mulVec_nonneg x)
    have hAji : A j i = star (A i j) := by
      have hh := congr_fun (congr_fun hA.isHermitian.eq j) i
      simpa [conjTranspose_apply] using hh.symm
    have hx_sum : ∀ f : Fin n → ℂ,
        (∑ k : Fin n, x k * f k) = x i * f i + x j * f j := by
      intro f
      rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (Ne.symm hj)]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [x, hk.1, hk.2]
    have hstar_sum : ∀ f : Fin n → ℂ,
        (∑ k : Fin n, star (x k) * f k) = star (x i) * f i + star (x j) * f j := by
      intro f
      rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (Ne.symm hj)]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [x, hk.1, hk.2]
    have hmv : ∀ r : Fin n, (A *ᵥ x) r = A r i * x i + A r j * x j := by
      intro r
      simp only [mulVec, dotProduct]
      have h1 : (∑ k : Fin n, A r k * x k) = ∑ k : Fin n, x k * A r k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [h1, hx_sum (fun k => A r k)]
      ring
    have hcalc : star x ⬝ᵥ (A *ᵥ x) =
        ((2 * t * Complex.normSq (A i j) + (A j j).re : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      rw [hstar_sum (A *ᵥ x), hmv i, hmv j]
      have hxi : x i = (t : ℂ) * A i j := by simp [x]
      have hxj : x j = 1 := by simp [x, hj]
      rw [hxi, hxj, h0, hAji]
      apply Complex.ext
      · simp [Complex.normSq_apply]; ring
      · simp [hjj.2]; ring
    rw [hcalc] at hquad_nn
    have hre_nn : 0 ≤ 2 * t * Complex.normSq (A i j) + (A j j).re := by
      simpa using hquad_nn.1
    have hneg : 2 * t * Complex.normSq (A i j) + (A j j).re < 0 := by
      dsimp [t]
      have hne0 : Complex.normSq (A i j) ≠ 0 := ne_of_gt hnsq_pos
      have hsimp : 2 * (-(A j j).re / Complex.normSq (A i j) - 1) * Complex.normSq (A i j) +
        (A j j).re
          = -(A j j).re - 2 * Complex.normSq (A i j) := by
        field_simp [hne0]; ring
      linarith [hjj.1]
    linarith

/-- Elementary Gram factorization via Schur complement induction:
    every complex Hermitian positive semidefinite `n × n` matrix `A` factors as `A = Xᴴ * X`. -/
theorem posSemidef_exists_gram :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef →
      ∃ X : Matrix (Fin n) (Fin n) ℂ, A = Xᴴ * X
  | 0, A, _ => ⟨0, by ext i; exact Fin.elim0 i⟩
  | n + 1, A, hA => by
    have h00 := (complex_nonneg_iff_re_im (A 0 0)).mp (hA.diag_nonneg (i := 0))
    rcases eq_or_lt_of_le h00.1 with hzero | hpos
    · have hA00 : A 0 0 = 0 := Complex.ext (by simp [hzero.symm]) (by simp [h00.2])
      have hrow0 : ∀ j, A 0 j = 0 := posSemidef_row_zero_of_diag_zero_at hA hA00
      have hcol0 : ∀ i, A i 0 = 0 := fun i => by
        have hh := congr_fun (congr_fun hA.isHermitian.eq i) 0
        rw [conjTranspose_apply] at hh
        rw [← hh, hrow0 i, star_zero]
      have hsub : (A.submatrix Fin.succ Fin.succ).PosSemidef := hA.submatrix Fin.succ
      obtain ⟨Y, hY⟩ := posSemidef_exists_gram (A.submatrix Fin.succ Fin.succ) hsub
      let X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (fun j => Y i j))
      refine ⟨X, ?_⟩
      ext p q
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply]
      refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun j => ?_) q
      · simp [Fin.sum_univ_succ, X, hA00]
      · simp [Fin.sum_univ_succ, X, hrow0]
      · simp [Fin.sum_univ_succ, X, hcol0]
      · have hYij := congr_fun (congr_fun hY i) j
        rw [Matrix.mul_apply] at hYij
        simpa [conjTranspose_apply, Fin.sum_univ_succ, X, submatrix_apply] using hYij
    · set s : ℝ := Real.sqrt (A 0 0).re
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      have hss : (s : ℂ) * (s : ℂ) = A 0 0 := by
        apply Complex.ext
        · simp [s, Real.mul_self_sqrt (le_of_lt hpos)]
        · simp [h00.2]
      let v : Fin n → ℂ := fun j => A 0 j.succ / (s : ℂ)
      let S : Matrix (Fin n) (Fin n) ℂ := fun i j => A i.succ j.succ - star (v i) * v j
      have hS_herm : S.IsHermitian := by
        ext i j
        have hh := congr_fun (congr_fun hA.isHermitian.eq i.succ) j.succ
        simp only [conjTranspose_apply] at hh ⊢
        dsimp only [S]
        rw [star_sub, StarMul.star_mul, star_star, hh]
      have hS_psd : S.PosSemidef := by
        refine PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun x => ?_
        set α : ℂ := ∑ j : Fin n, v j * x j
        let y : Fin (n + 1) → ℂ := Fin.cases (-α / (s : ℂ)) x
        have hy_nn := hA.dotProduct_mulVec_nonneg y
        have hcol0_eq : ∀ i : Fin n, A i.succ 0 = (s : ℂ) * star (v i) := fun i => by
          have hh := congr_fun (congr_fun hA.isHermitian.eq i.succ) 0
          simp only [conjTranspose_apply] at hh
          rw [← hh]
          have hvs : (s : ℂ) * v i = A 0 i.succ := mul_div_cancel₀ _ hs_ne
          rw [← hvs, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
        have hrow0_eq : ∀ j : Fin n, A 0 j.succ = (s : ℂ) * v j := fun j =>
          (mul_div_cancel₀ _ hs_ne).symm
        have hEq : star y ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ (S *ᵥ x) := by
          simp only [dotProduct, mulVec, Fin.sum_univ_succ, y, Fin.cases_zero, Fin.cases_succ]
          have h0_mv : A 0 0 * (-α / (s : ℂ)) + ∑ j : Fin n, A 0 j.succ * x j = 0 := by
            rw [← hss]
            have hsum_v : ∑ j : Fin n, A 0 j.succ * x j = (s : ℂ) * α := by
              simp only [α, Finset.mul_sum, hrow0_eq, mul_assoc]
            rw [hsum_v]
            field_simp [hs_ne]
            ring
          rw [h0_mv, mul_zero, zero_add]
          have hsub_eq :
              ∑ i : Fin n, star (x i) * (A i.succ 0 * (-α / (s : ℂ)) + ∑ j : Fin n, A i.succ j.succ
              * x j)
              = ∑ i : Fin n, star (x i) * ∑ j : Fin n,
                (A i.succ j.succ - star (v i) * v j) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [hcol0_eq i]
            have hterm : (s : ℂ) * star (v i) * (-α / (s : ℂ)) = -(star (v i) * α) := by
              field_simp [hs_ne]
            rw [hterm]
            simp only [α, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
            ring
          simpa [S] using hsub_eq
        rwa [← hEq]
      obtain ⟨Y, hY⟩ := posSemidef_exists_gram S hS_psd
      let X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        Fin.cases (Fin.cases (s : ℂ) v) (fun i => Fin.cases 0 (fun j => Y i j))
      refine ⟨X, ?_⟩
      ext p q
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply]
      refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun j => ?_) q
      · simp only [Fin.sum_univ_succ, X,
          Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Complex.star_def, Complex.conj_ofReal, hss]
      · simp only [Fin.sum_univ_succ, X,
          Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Complex.star_def, Complex.conj_ofReal]
        exact (mul_div_cancel₀ _ hs_ne).symm
      · simp only [Fin.sum_univ_succ, X,
          Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero]
        have hh := congr_fun (congr_fun hA.isHermitian.eq i.succ) 0
        simp only [conjTranspose_apply] at hh
        rw [← hh]
        have hvs : (s : ℂ) * v i = A 0 i.succ := mul_div_cancel₀ _ hs_ne
        rw [← hvs, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      · have hYij := congr_fun (congr_fun hY i) j
        rw [Matrix.mul_apply] at hYij
        simp only [conjTranspose_apply] at hYij
        simp only [Fin.sum_univ_succ, X, Fin.cases_zero, Fin.cases_succ]
        rw [← hYij]
        dsimp [S]
        ring

/-- Specialized Gram factorization for `12 × 12` complex PSD matrices. -/
theorem posSemidef_exists_gram12 (A : Matrix (Fin 12) (Fin 12) ℂ) (hA : A.PosSemidef) :
    ∃ X : Matrix (Fin 12) (Fin 12) ℂ, A = Xᴴ * X :=
  posSemidef_exists_gram A hA

/-- If `A = Xᴴ * X` has no zero row (`NoZeroRow12 A`), then every Gram column `fun r => X r i` is
    nonzero. -/
theorem gram_col_ne_zero_of_noZeroRow12 {A X : Matrix (Fin 12) (Fin 12) ℂ}
    (hAX : A = Xᴴ * X) (hNoZero : NoZeroRow12 A) (i : Fin 12) :
    (fun r : Fin 12 => X r i) ≠ 0 := by
  intro hzero
  obtain ⟨j, hj⟩ := hNoZero i
  apply hj
  rw [hAX, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hr : X r i = 0 := congr_fun hzero r
  simp [conjTranspose_apply, hr]

/-- If every `2 × 2` diagonal block of `A` is strictly positive definite, then `A` has no zero row.
-/
theorem diagBlocksPosDef6x2_imp_noZeroRow12 {A : Matrix (Fin 12) (Fin 12) ℂ}
    (hDiag : DiagBlocksPosDef6x2 A) : NoZeroRow12 A := by
  intro i
  refine ⟨i, ?_⟩
  set a := (blockIdx.symm i).1
  set p := (blockIdx.symm i).2
  have hpos : (0 : ℂ) < (block2 A a a) p p := (hDiag a).diag_pos (i := p)
  have hre : 0 < ((block2 A a a) p p).re := ((complex_pos_iff_re_im _).mp hpos).1
  have hidx : blockIdx (a, p) = i := blockIdx.apply_symm_apply i
  intro hAi
  have hzero_re : ((block2 A a a) p p).re = 0 := by simp [block2, hidx, hAi]
  linarith

/-- For any complex PSD `12 × 12` matrix `A`, `NoZeroRow12 A` is equivalent to `0 < (per A_{aa}).re`
    for all six diagonal blocks `a : Fin 6`. -/
theorem noZeroRow12_iff_diagBlockPerm_pos {A : Matrix (Fin 12) (Fin 12) ℂ} (hA : A.PosSemidef) :
    NoZeroRow12 A ↔ ∀ a : Fin 6, 0 < (blockPerm6x2 A a a).re := by
  have hdiag_pos_iff : ∀ i : Fin 12, (∃ j : Fin 12, A i j ≠ 0) ↔ 0 < (A i i).re := by
    intro i
    have hii := (complex_nonneg_iff_re_im (A i i)).mp (hA.diag_nonneg (i := i))
    constructor
    · rintro ⟨j, hj⟩
      rcases eq_or_lt_of_le hii.1 with h0 | hpos
      · exfalso
        have hAii : A i i = 0 := Complex.ext (by simp [h0.symm]) (by simp [hii.2])
        exact hj (posSemidef_row_zero_of_diag_zero_at hA hAii j)
      · exact hpos
    · intro hpos
      refine ⟨i, fun h0 => ?_⟩
      rw [h0, Complex.zero_re] at hpos
      linarith
  have hper_re : ∀ a : Fin 6,
      (blockPerm6x2 A a a).re =
        (A (blockIdx (a, 0)) (blockIdx (a, 0))).re * (A (blockIdx (a, 1)) (blockIdx (a, 1))).re +
        Complex.normSq (A (blockIdx (a, 0)) (blockIdx (a, 1))) := by
    intro a
    rw [blockPerm6x2_apply]
    have h0 := (complex_nonneg_iff_re_im (A (blockIdx (a, 0)) (blockIdx (a,
      0)))).mp (hA.diag_nonneg)
    have h1 := (complex_nonneg_iff_re_im (A (blockIdx (a, 1)) (blockIdx (a,
      1)))).mp (hA.diag_nonneg)
    have hh : A (blockIdx (a, 1)) (blockIdx (a, 0)) = star (A (blockIdx (a, 0)) (blockIdx (a,
      1))) := by
      have := congr_fun (congr_fun hA.isHermitian.eq (blockIdx (a, 1))) (blockIdx (a, 0))
      simpa [conjTranspose_apply] using this.symm
    rw [hh, mul_comm (A (blockIdx (a, 0)) (blockIdx (a, 1))), complex_star_mul_self_eq_normSq]
    simp [Complex.add_re, Complex.mul_re, h0.2, h1.2]
  constructor
  · intro hNoZero a
    have h0 : 0 < (A (blockIdx (a, 0)) (blockIdx (a, 0))).re := (hdiag_pos_iff _).mp (hNoZero _)
    have h1 : 0 < (A (blockIdx (a, 1)) (blockIdx (a, 1))).re := (hdiag_pos_iff _).mp (hNoZero _)
    rw [hper_re a]
    have hnsq : 0 ≤ Complex.normSq (A (blockIdx (a, 0)) (blockIdx (a,
      1))) := Complex.normSq_nonneg _
    nlinarith
  · intro hPer i
    rw [hdiag_pos_iff i]
    set a := (blockIdx.symm i).1
    set p := (blockIdx.symm i).2
    have hidx : blockIdx (a, p) = i := blockIdx.apply_symm_apply i
    have hii := (complex_nonneg_iff_re_im (A i i)).mp (hA.diag_nonneg (i := i))
    rcases eq_or_lt_of_le hii.1 with h0 | hpos
    · exfalso
      have hAii : A i i = 0 := Complex.ext (by simp [h0.symm]) (by simp [hii.2])
      have hrow : ∀ j, A i j = 0 := posSemidef_row_zero_of_diag_zero_at hA hAii
      have hcol : ∀ j, A j i = 0 := fun j => by
        have hh := congr_fun (congr_fun hA.isHermitian.eq j) i
        rw [conjTranspose_apply] at hh
        rw [← hh, hrow j, star_zero]
      have hpa := hPer a
      rw [hper_re a] at hpa
      have hcases : p = 0 ∨ p = 1 := by
        have hlt : p.val < 2 := p.isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext h1
      rcases hcases with hp0 | hp1
      · have hidx0 : blockIdx (a, 0) = i := by rw [← hp0]; exact hidx
        have h00 : A (blockIdx (a, 0)) (blockIdx (a, 0)) = 0 := by rw [hidx0]; exact hAii
        have h01 : A (blockIdx (a, 0)) (blockIdx (a,
          1)) = 0 := by rw [hidx0]; exact hrow (blockIdx (a, 1))
        simp [h00, h01] at hpa
      · have hidx1 : blockIdx (a, 1) = i := by rw [← hp1]; exact hidx
        have h11 : A (blockIdx (a, 1)) (blockIdx (a, 1)) = 0 := by rw [hidx1]; exact hAii
        have h01 : A (blockIdx (a, 0)) (blockIdx (a,
          1)) = 0 := by rw [hidx1]; exact hcol (blockIdx (a, 0))
        simp [h11, h01] at hpa
    · exact hpos

/-! ## Section 3: Reality and Nonnegativity of Permanents of Complex PSD Matrices -/

/-- Exact norm-squared expansion of `n! * per(Xᴴ * X)` for any rectangular complex matrix `X`. -/
theorem factorial_mul_permanent_gram {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℂ) :
    (n.factorial : ℂ) * (Xᴴ * X).permanent =
      ∑ f : Fin n → Fin d,
        ((Complex.normSq (∑ σ : Perm (Fin n), ∏ i : Fin n, X (f i) (σ i)) : ℝ) : ℂ) := by
  have hcard : (Fintype.card (Perm (Fin n)) : ℂ) = (n.factorial : ℂ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  have hstep1 :
      (Fintype.card (Perm (Fin n)) : ℂ) * (Xᴴ * X).permanent =
        ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), ∏ i : Fin n, (Xᴴ * X) (σ i) (τ i) := by
    rw [Finset.card_univ.symm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold Matrix.permanent
    rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun π => ∏ i : Fin n, (Xᴴ * X) (π i) (τ i))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (Equiv.prod_comp τ (fun j => (Xᴴ * X) (σ j) j)).symm
  rw [hstep1]
  have hstep2 :
      ∀ τ σ : Perm (Fin n),
        (∏ i : Fin n, (Xᴴ * X) (σ i) (τ i)) =
          ∑ f : Fin n → Fin d, ∏ i : Fin n, (star (X (f i) (σ i)) * X (f i) (τ i)) := by
    intro τ σ
    simp only [Matrix.mul_apply, conjTranspose_apply]
    exact Fintype.prod_sum (fun i r => star (X r (σ i)) * X r (τ i))
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  trans (∑ σ : Perm (Fin n), ∑ f : Fin n → Fin d, ∑ τ : Perm (Fin n),
      ∏ i : Fin n, (star (X (f i) (σ i)) * X (f i) (τ i)))
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← complex_star_mul_self_eq_normSq]
  simp only [star_sum, star_prod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- The permanent of any complex Hermitian PSD matrix is real (`im = 0`). -/
theorem permanent_posSemidef_im_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : A.permanent.im = 0 := by
  obtain ⟨X, rfl⟩ := posSemidef_exists_gram A hA
  have h := congr_arg Complex.im (factorial_mul_permanent_gram X)
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hfac

/-- The permanent of any complex Hermitian PSD matrix is nonnegative (`0 ≤ re`). -/
theorem permanent_posSemidef_re_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.permanent.re := by
  obtain ⟨X, rfl⟩ := posSemidef_exists_gram A hA
  have h := congr_arg Complex.re (factorial_mul_permanent_gram X)
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.ofReal_re] at h
  have hsum : 0 ≤ ∑ f : Fin n → Fin n,
      Complex.normSq (∑ σ : Perm (Fin n), ∏ i : Fin n, X (f i) (σ i)) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  nlinarith

/-! ## Section 4: Quadratic Matrix Packets & PSD Property of `blockPerm6x2 A` -/

/-- The `a`-th symmetrized quadratic matrix packet `F_a = (u_a ⊗ v_a + v_a ⊗ u_a) / 2`
    as an element of `ℂ^{12 × 12}` indexed by `Fin 12 × Fin 12`. -/
noncomputable def quadPacket (X : Matrix (Fin 12) (Fin 12) ℂ) (a : Fin 6) : Fin 12 × Fin 12 → ℂ :=
  fun rs =>
    (X rs.1 (blockIdx (a, 0)) * X rs.2 (blockIdx (a, 1)) +
     X rs.1 (blockIdx (a, 1)) * X rs.2 (blockIdx (a, 0))) / 2

/-- `blockPerm6x2 (Xᴴ * X)` is `2` times the Gram matrix of the six quadratic matrix packets. -/
theorem blockPerm6x2_gram_eq (X : Matrix (Fin 12) (Fin 12) ℂ) (a b : Fin 6) :
    blockPerm6x2 (Xᴴ * X) a b =
      2 * ∑ rs : Fin 12 × Fin 12, star (quadPacket X a rs) * quadPacket X b rs := by
  rw [blockPerm6x2_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, quadPacket, Fintype.sum_prod_type]
  have hsplit : ∀ r s : Fin 12,
      2 * (star ((X r (blockIdx (a, 0)) * X s (blockIdx (a, 1)) +
                  X r (blockIdx (a, 1)) * X s (blockIdx (a, 0))) / 2) *
                ((X r (blockIdx (b, 0)) * X s (blockIdx (b, 1)) +
                  X r (blockIdx (b, 1)) * X s (blockIdx (b, 0))) / 2)) =
      (star (X r (blockIdx (a, 0))) * X r (blockIdx (b, 0))) *
        (star (X s (blockIdx (a, 1))) * X s (blockIdx (b, 1))) / 2 +
      (star (X r (blockIdx (a, 1))) * X r (blockIdx (b, 1))) *
        (star (X s (blockIdx (a, 0))) * X s (blockIdx (b, 0))) / 2 +
      (star (X r (blockIdx (a, 0))) * X r (blockIdx (b, 1))) *
        (star (X s (blockIdx (a, 1))) * X s (blockIdx (b, 0))) / 2 +
      (star (X r (blockIdx (a, 1))) * X r (blockIdx (b, 0))) *
        (star (X s (blockIdx (a, 0))) * X s (blockIdx (b, 1))) / 2 := by
    intro r s
    simp only [star_div₀, star_add, StarMul.star_mul, Complex.star_def, map_ofNat]
    ring
  have hfactor : ∀ (f g : Fin 12 → ℂ),
      (∑ r : Fin 12, ∑ s : Fin 12, f r * g s / 2) =
        (∑ r : Fin 12, f r) * (∑ s : Fin 12, g s) / 2 := by
    intro f g
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hL :
      2 * ∑ r : Fin 12, ∑ s : Fin 12,
        star ((X r (blockIdx (a, 0)) * X s (blockIdx (a, 1)) +
               X r (blockIdx (a, 1)) * X s (blockIdx (a, 0))) / 2) *
             ((X r (blockIdx (b, 0)) * X s (blockIdx (b, 1)) +
               X r (blockIdx (b, 1)) * X s (blockIdx (b, 0))) / 2) =
      (∑ r : Fin 12, ∑ s : Fin 12,
        (star (X r (blockIdx (a, 0))) * X r (blockIdx (b, 0))) *
          (star (X s (blockIdx (a, 1))) * X s (blockIdx (b, 1))) / 2) +
      (∑ r : Fin 12, ∑ s : Fin 12,
        (star (X r (blockIdx (a, 1))) * X r (blockIdx (b, 1))) *
          (star (X s (blockIdx (a, 0))) * X s (blockIdx (b, 0))) / 2) +
      (∑ r : Fin 12, ∑ s : Fin 12,
        (star (X r (blockIdx (a, 0))) * X r (blockIdx (b, 1))) *
          (star (X s (blockIdx (a, 1))) * X s (blockIdx (b, 0))) / 2) +
      (∑ r : Fin 12, ∑ s : Fin 12,
        (star (X r (blockIdx (a, 1))) * X r (blockIdx (b, 0))) *
          (star (X s (blockIdx (a, 0))) * X s (blockIdx (b, 1))) / 2) := by
    rw [Finset.mul_sum]
    trans (∑ r : Fin 12, ∑ s : Fin 12,
      2 * (star ((X r (blockIdx (a, 0)) * X s (blockIdx (a, 1)) +
                  X r (blockIdx (a, 1)) * X s (blockIdx (a, 0))) / 2) *
                ((X r (blockIdx (b, 0)) * X s (blockIdx (b, 1)) +
                  X r (blockIdx (b, 1)) * X s (blockIdx (b, 0))) / 2)))
    · refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    simp_rw [hsplit, Finset.sum_add_distrib]
  symm
  rw [hL, hfactor, hfactor, hfactor, hfactor]
  ring

/-- Direct proof that `Pᴴ * P` is positive semidefinite for any finite complex matrix `P`. -/
theorem posSemidef_conjTranspose_mul_self_complex {m n : Type*} [Fintype m] [Finite n]
    (P : Matrix m n ℂ) : (Pᴴ * P).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_conjTranspose_mul_self P) fun x => ?_
  have hEq : star x ⬝ᵥ ((Pᴴ * P) *ᵥ x) = ∑ i : m, ((Complex.normSq ((P *ᵥ x) i) : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp only [dotProduct, Pi.star_apply, complex_star_mul_self_eq_normSq]
  rw [hEq, complex_nonneg_iff_re_im]
  constructor
  · simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  · simp

/-- For any complex PSD matrix `A`, its `6 × 6` block-permanent matrix `blockPerm6x2 A`
    is itself positive semidefinite. -/
theorem blockPerm6x2_posSemidef {A : Matrix (Fin 12) (Fin 12) ℂ} (hA : A.PosSemidef) :
    (blockPerm6x2 A).PosSemidef := by
  obtain ⟨X, rfl⟩ := posSemidef_exists_gram12 A hA
  let P : Matrix (Fin 12 × Fin 12) (Fin 6) ℂ := fun rs a => quadPacket X a rs
  have hEq : blockPerm6x2 (Xᴴ * X) = Pᴴ * P + Pᴴ * P := by
    ext a b
    rw [blockPerm6x2_gram_eq, Matrix.add_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply]
    simp [P, two_mul]
  rw [hEq]
  have hP := posSemidef_conjTranspose_mul_self_complex P
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hP.isHermitian.add hP.isHermitian) fun x => ?_
  have h1 := (complex_nonneg_iff_re_im _).mp (hP.dotProduct_mulVec_nonneg x)
  have hadd : star x ⬝ᵥ ((Pᴴ * P + Pᴴ * P) *ᵥ x) =
      star x ⬝ᵥ ((Pᴴ * P) *ᵥ x) + star x ⬝ᵥ ((Pᴴ * P) *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hadd, complex_nonneg_iff_re_im]
  exact ⟨by simp; linarith [h1.1], by simp [h1.2]⟩

theorem blockPerm6x2_permanent_im_eq_zero {A : Matrix (Fin 12) (Fin 12) ℂ} (hA : A.PosSemidef) :
    (blockPerm6x2 A).permanent.im = 0 :=
  permanent_posSemidef_im_eq_zero (blockPerm6x2_posSemidef hA)

theorem blockPerm6x2_permanent_re_nonneg {A : Matrix (Fin 12) (Fin 12) ℂ} (hA : A.PosSemidef) :
    0 ≤ (blockPerm6x2 A).permanent.re :=
  permanent_posSemidef_re_nonneg (blockPerm6x2_posSemidef hA)

/-! ## Section 5: Block-Diagonal Equality (`IsBlockDiag6x2 A → per A = per G`) -/

/-- Direct embedding `(Fin 6 → Perm (Fin 2)) ↪ Perm (Fin 12)` acting inside each `2 × 2` block. -/
def blockLocalPerm (τ : Fin 6 → Perm (Fin 2)) : Perm (Fin 12) where
  toFun i := blockIdx ((blockIdx.symm i).1, τ (blockIdx.symm i).1 (blockIdx.symm i).2)
  invFun i := blockIdx ((blockIdx.symm i).1, (τ (blockIdx.symm i).1).symm (blockIdx.symm i).2)
  left_inv i := by simp
  right_inv i := by simp

lemma blockLocalPerm_apply (τ : Fin 6 → Perm (Fin 2)) (a : Fin 6) (p : Fin 2) :
    blockLocalPerm τ (blockIdx (a, p)) = blockIdx (a, τ a p) := by
  simp [blockLocalPerm]

lemma blockLocalPerm_injective : Function.Injective blockLocalPerm := by
  intro τ₁ τ₂ h
  funext a
  refine Equiv.ext fun p => ?_
  have h1 := congr_arg (fun σ => blockIdx.symm (σ (blockIdx (a, p)))) h
  simpa [blockLocalPerm_apply] using congr_arg Prod.snd h1

/-- A permutation `σ ∈ Perm (Fin 12)` preserves every block iff it lies in the image of
    `blockLocalPerm`. -/
lemma mem_range_blockLocalPerm_iff (σ : Perm (Fin 12)) :
    (∃ τ : Fin 6 → Perm (Fin 2), blockLocalPerm τ = σ) ↔
      ∀ a : Fin 6, ∀ p : Fin 2, (blockIdx.symm (σ (blockIdx (a, p)))).1 = a := by
  constructor
  · rintro ⟨τ, rfl⟩ a p
    simp [blockLocalPerm_apply]
  · intro hpres
    have hinj : ∀ a : Fin 6, Function.Injective (fun p : Fin 2 => (blockIdx.symm (σ (blockIdx (a,
      p)))).2) := by
      intro a p₁ p₂ hEq
      have hpair : blockIdx.symm (σ (blockIdx (a, p₁))) = blockIdx.symm (σ (blockIdx (a, p₂))) :=
        Prod.ext ((hpres a p₁).trans (hpres a p₂).symm) hEq
      have h1 : blockIdx (a, p₁) = blockIdx (a, p₂) := σ.injective (blockIdx.symm.injective hpair)
      exact congr_arg Prod.snd (blockIdx.injective h1)
    refine ⟨fun a => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj a)), ?_⟩
    refine Equiv.ext fun i => ?_
    obtain ⟨⟨a, p⟩, rfl⟩ := blockIdx.surjective i
    rw [blockLocalPerm_apply]
    have hEq : blockIdx (a, (blockIdx.symm (σ (blockIdx (a, p)))).2) = σ (blockIdx (a, p)) := by
      conv_rhs => rw [← blockIdx.apply_symm_apply (σ (blockIdx (a, p)))]
      congr 1
      exact Prod.ext (hpres a p).symm rfl
    exact hEq

/-- If `A` is block-diagonal (`A_{ab} = 0` for `a ≠ b`), then `per(A) = per(blockPerm6x2 A)`. -/
theorem permanent_eq_blockPerm6x2_of_isBlockDiag {A : Matrix (Fin 12) (Fin 12) ℂ}
    (hdiag : IsBlockDiag6x2 A) :
    A.permanent = (blockPerm6x2 A).permanent := by
  have hGdiag : blockPerm6x2 A = Matrix.diagonal (fun a => (block2 A a a).permanent) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [blockPerm6x2]
    · simp [blockPerm6x2, Matrix.diagonal_apply_ne _ hab, hdiag a b hab]
  rw [hGdiag, Matrix.permanent_diagonal]
  have hProd :
      (∏ a : Fin 6, (block2 A a a).permanent) =
        ∑ τ : Fin 6 → Perm (Fin 2), ∏ i : Fin 12, A (blockLocalPerm τ i) i := by
    simp only [Matrix.permanent]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.prod_comp blockIdx (fun i => A (blockLocalPerm τ i) i), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun p _ => ?_
    simp [block2, blockLocalPerm_apply]
  rw [hProd]
  unfold Matrix.permanent
  rw [← Finset.sum_image (f := fun σ => ∏ i : Fin 12, A (σ i) i)
    (fun _ _ _ _ h => blockLocalPerm_injective h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnotmem => ?_
  have hnot : ¬ ∀ a : Fin 6, ∀ p : Fin 2, (blockIdx.symm (σ (blockIdx (a, p)))).1 = a := by
    intro hall
    obtain ⟨τ, rfl⟩ := (mem_range_blockLocalPerm_iff σ).mpr hall
    exact hnotmem (Finset.mem_image_of_mem blockLocalPerm (Finset.mem_univ τ))
  obtain ⟨a, ha⟩ := Classical.not_forall.mp hnot
  obtain ⟨p, hne⟩ := Classical.not_forall.mp ha
  refine Finset.prod_eq_zero (Finset.mem_univ (blockIdx (a, p))) ?_
  set b := (blockIdx.symm (σ (blockIdx (a, p)))).1
  set q := (blockIdx.symm (σ (blockIdx (a, p)))).2
  have hσ_eq : σ (blockIdx (a, p)) = blockIdx (b, q) := (blockIdx.apply_symm_apply _).symm
  rw [hσ_eq]
  have hblk : block2 A b a = 0 := hdiag b a hne
  exact congr_fun (congr_fun hblk q) p

end Marcus62

end

end Papers.marcus_m6k2_all_rank
