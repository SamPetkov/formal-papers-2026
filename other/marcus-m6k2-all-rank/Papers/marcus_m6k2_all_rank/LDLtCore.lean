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

public import Papers.marcus_m6k2_all_rank.Definitions


/-!
# LDLtCore
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
# Algebraic Soundness of Pivoted Scaled-Integer `Pᵀ L D Lᵀ P = M` Certificates (Marcus m = 6, k = 2)

This module proves unconditionally (zero `sorry`, zero `native_decide`, standard axioms only):
1. `isScaledPivotedLDLT_posDef`: any `m × m` integer matrix `M` admitting an exact pivoted
   scaled-integer factorization `S * M (p i) (p j) = ∑ k, w k * L i k * L j k` (equivalently
   `S * (P * M * Pᵀ) = L * diag(w) * Lᵀ`, or `M = (1/S) * Pᵀ * L * diag(w) * Lᵀ * P`) with
   `S > 0`, `w k > 0`, permutation `p : Perm (Fin m)`, and lower-triangular `L` with positive
   diagonal `L k k > 0` is strictly `Matrix.PosDef` (and hence `Matrix.PosSemidef`) over `ℂ`.
2. Unified `BlockSpec` representation covering all three channels:
   - `(5+1*)`: `U(2) × U(5)` (`dimS = 2, dimW = 5, expNeg = -2`, `192` blocks, Weyl dim `604,128`)
   - `(4+2*)`: `U(4) × U(4)` (`dimS = 4, dimW = 4, expNeg = -4`, `382` blocks, Weyl dim `4,523,805`)
   - `(3+3*)`: `U(6) × U(3)` (`dimS = 6, dimW = 3, expNeg = -6`, `284` blocks, Weyl dim
   `28,716,765`)
3. Sound pure-kernel verifier `checkBlock` with theorems `checkBlock_sound_zero` and
   `checkBlock_sound_active`.
-/


open scoped BigOperators Matrix ComplexOrder
open Equiv Finset Matrix

namespace Marcus62

/-! ## Section 1: Exact Algebraic Soundness of Pivoted Scaled-Integer `L D Lᵀ` Certificates -/

/-- Exact integer matrix extracted from nested lists (defaulting out-of-range entries to `0`). -/
def matOfList (m : ℕ) (rows : List (List ℤ)) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

/-- Exact natural-number vector extracted from a list. -/
def vecNatOfList (m : ℕ) (xs : List ℕ) : Fin m → ℕ :=
  fun k => xs.getD k.val 0

/-- Complex cast of an integer matrix. -/
def intToComplexMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℂ :=
  M.map Int.cast

/-- Unpivoted scaled-integer `L D Lᵀ` certificate predicate for an `m × m` integer matrix `M`. -/
structure IsScaledLDLT {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (S : ℕ) (w : Fin m → ℕ) (L : Matrix (Fin m) (Fin m) ℤ) : Prop where
  /-- Field `S_pos`. -/
  S_pos : 0 < S
  /-- Field `w_pos`. -/
  w_pos : ∀ k : Fin m, 0 < w k
  /-- Field `L_lower`. -/
  L_lower : ∀ i k : Fin m, i.val < k.val → L i k = 0
  /-- Field `L_diag_pos`. -/
  L_diag_pos : ∀ k : Fin m, 0 < L k k
  /-- Field `factor_eq`. -/
  factor_eq : ∀ i j : Fin m, (S : ℤ) * M i j = ∑ k : Fin m, (w k : ℤ) * L i k * L j k

/-- Pivoted scaled-integer `Pᵀ L D Lᵀ P = M` certificate predicate:
    `S * M (p i) (p j) = ∑ k, w k * L i k * L j k` with `p : Perm (Fin m)`. -/
structure IsScaledPivotedLDLT {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (p : Perm (Fin m)) (S : ℕ) (w : Fin m → ℕ) (L : Matrix (Fin m) (Fin m) ℤ) : Prop where
  /-- Field `S_pos`. -/
  S_pos : 0 < S
  /-- Field `w_pos`. -/
  w_pos : ∀ k : Fin m, 0 < w k
  /-- Field `L_lower`. -/
  L_lower : ∀ i k : Fin m, i.val < k.val → L i k = 0
  /-- Field `L_diag_pos`. -/
  L_diag_pos : ∀ k : Fin m, 0 < L k k
  /-- Field `factor_eq`. -/
  factor_eq : ∀ i j : Fin m, (S : ℤ) * M (p i) (p j) = ∑ k : Fin m, (w k : ℤ) * L i k * L j k

lemma isScaledLDLT_hermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    {S : ℕ} {w : Fin m → ℕ} {L : Matrix (Fin m) (Fin m) ℤ}
    (h : IsScaledLDLT M S w L) : (intToComplexMat M).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, intToComplexMat, Matrix.map_apply]
  have hS : (S : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt h.S_pos)
  have hsym : M j i = M i j := by
    have hEq : (S : ℤ) * M j i = (S : ℤ) * M i j := by
      rw [h.factor_eq j i, h.factor_eq i j]
      refine Finset.sum_congr rfl fun k _ => by ring
    exact mul_left_cancel₀ hS hEq
  rw [hsym]
  simp

lemma isScaledLDLT_quad_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    {S : ℕ} {w : Fin m → ℕ} {L : Matrix (Fin m) (Fin m) ℤ}
    (h : IsScaledLDLT M S w L) (x : Fin m → ℂ) :
    (S : ℂ) * (star x ⬝ᵥ (intToComplexMat M *ᵥ x)) =
      ∑ k : Fin m, (w k : ℂ) *
        ((Complex.normSq (∑ i : Fin m, (L i k : ℂ) * x i) : ℝ) : ℂ) := by
  have hterm : ∀ k : Fin m,
      (w k : ℂ) * ((Complex.normSq (∑ i : Fin m, (L i k : ℂ) * x i) : ℝ) : ℂ) =
      ∑ i : Fin m, ∑ j : Fin m,
        star (x i) * ((w k : ℂ) * (L i k : ℂ) * (L j k : ℂ)) * x j := by
    intro k
    rw [← complex_star_mul_self_eq_normSq]
    rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [StarMul.star_mul]
    have hLstar : star (L i k : ℂ) = (L i k : ℂ) := by simp
    rw [hLstar]
    ring
  simp_rw [hterm]
  have hswap :
      (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
        star (x i) * ((w k : ℂ) * (L i k : ℂ) * (L j k : ℂ)) * x j) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        star (x i) * ((w k : ℂ) * (L i k : ℂ) * (L j k : ℂ)) * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  simp only [dotProduct, mulVec, Pi.star_apply, intToComplexMat, Matrix.map_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfac : ((S : ℂ) * (M i j : ℂ)) = ∑ k : Fin m, (w k : ℂ) * (L i k : ℂ) * (L j k : ℂ) := by
    have hz := congr_arg (Int.cast (R := ℂ)) (h.factor_eq i j)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hz
  calc
    (S : ℂ) * (star (x i) * ((M i j : ℂ) * x j))
      = star (x i) * ((S : ℂ) * (M i j : ℂ)) * x j := by ring
    _ = star (x i) * (∑ k : Fin m, (w k : ℂ) * (L i k : ℂ) * (L j k : ℂ)) * x j := by rw [hfac]
    _ = ∑ k : Fin m, star (x i) * ((w k : ℂ) * (L i k : ℂ) * (L j k : ℂ)) * x j := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Downward back-substitution: if `L` is lower-triangular with strictly positive diagonal and
    `Lᵀ * x = 0`, then `x = 0`. -/
lemma lowerTriangular_transpose_kernel_trivial {m : ℕ} {L : Matrix (Fin m) (Fin m) ℤ}
    (hLower : ∀ i k : Fin m, i.val < k.val → L i k = 0)
    (hDiag : ∀ k : Fin m, 0 < L k k)
    (x : Fin m → ℂ)
    (hker : ∀ k : Fin m, ∑ i : Fin m, (L i k : ℂ) * x i = 0) : x = 0 := by
  have hback : ∀ t : ℕ, ∀ i : Fin m, m - 1 - i.val < t → x i = 0 := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi
      by_cases hlt : m - 1 - i.val < t
      · exact ih i hlt
      · have hsum := hker i
        have hsingle : (∑ j : Fin m, (L j i : ℂ) * x j) = (L i i : ℂ) * x i := by
          refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt' | hgt'
          · rw [hLower j i hlt']; simp
          · have hxj : x j = 0 := ih j (by omega)
            rw [hxj, mul_zero]
        rw [hsingle] at hsum
        have hdiag_ne : (L i i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (hDiag i))
        exact (mul_eq_zero.mp hsum).resolve_left hdiag_ne
  funext i
  exact hback m i (by omega)

/-- Unpivoted scaled-integer `L D Lᵀ` implies strict `Matrix.PosDef` over `ℂ`. -/
theorem isScaledLDLT_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    {S : ℕ} {w : Fin m → ℕ} {L : Matrix (Fin m) (Fin m) ℤ}
    (h : IsScaledLDLT M S w L) : (intToComplexMat M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isScaledLDLT_hermitian h, fun x hx => ?_⟩
  rw [complex_pos_iff_re_im]
  have hq := isScaledLDLT_quad_eq h x
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr h.S_pos
  have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos
  have hre_eq : (S : ℝ) * (star x ⬝ᵥ (intToComplexMat M *ᵥ x)).re =
      ∑ k : Fin m, (w k : ℝ) * Complex.normSq (∑ i : Fin m, (L i k : ℂ) * x i) := by
    have := congr_arg Complex.re hq
    simpa [Complex.mul_re, Complex.re_sum] using this
  have him_eq : (S : ℝ) * (star x ⬝ᵥ (intToComplexMat M *ᵥ x)).im = 0 := by
    have := congr_arg Complex.im hq
    simpa [Complex.mul_im, Complex.im_sum] using this
  have him : (star x ⬝ᵥ (intToComplexMat M *ᵥ x)).im = 0 :=
    (mul_eq_zero.mp him_eq).resolve_left hS_ne
  have hsum_nn : 0 ≤ ∑ k : Fin m, (w k : ℝ) * Complex.normSq (∑ i : Fin m, (L i k : ℂ) * x i) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  have hsum_pos : 0 < ∑ k : Fin m, (w k : ℝ) * Complex.normSq (∑ i : Fin m, (L i k : ℂ) * x i) := by
    rcases eq_or_lt_of_le hsum_nn with hzero | hpos
    · exfalso
      have hterm0 : ∀ k : Fin m, (w k : ℝ) * Complex.normSq (∑ i : Fin m,
        (L i k : ℂ) * x i) = 0 := by
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))).mp hzero.symm k
          (Finset.mem_univ k)
      have hker : ∀ k : Fin m, ∑ i : Fin m, (L i k : ℂ) * x i = 0 := by
        intro k
        have hw_ne : (w k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (h.w_pos k))
        have hnsq0 : Complex.normSq (∑ i : Fin m, (L i k : ℂ) * x i) = 0 :=
          (mul_eq_zero.mp (hterm0 k)).resolve_left hw_ne
        exact Complex.normSq_eq_zero.mp hnsq0
      exact hx (lowerTriangular_transpose_kernel_trivial h.L_lower h.L_diag_pos x hker)
    · exact hpos
  exact ⟨by nlinarith, him⟩

/-- **Master Pivoted Algebraic Soundness Theorem (`Matrix.PosDef`):**
    Any integer matrix admitting an exact pivoted scaled-integer `Pᵀ L D Lᵀ P = M`
    certificate is strictly positive definite over `ℂ`. -/
theorem isScaledPivotedLDLT_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    {p : Perm (Fin m)} {S : ℕ} {w : Fin m → ℕ} {L : Matrix (Fin m) (Fin m) ℤ}
    (h : IsScaledPivotedLDLT M p S w L) : (intToComplexMat M).PosDef := by
  have hsub : IsScaledLDLT (M.submatrix p p) S w L :=
    { S_pos := h.S_pos
      w_pos := h.w_pos
      L_lower := h.L_lower
      L_diag_pos := h.L_diag_pos
      factor_eq := h.factor_eq }
  have hpd_sub : (intToComplexMat (M.submatrix p p)).PosDef := isScaledLDLT_posDef hsub
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hpd_sub ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    have hh := congr_fun (congr_fun hpd_sub.1.eq (p.symm i)) (p.symm j)
    simpa [conjTranspose_apply, intToComplexMat, Matrix.map_apply, submatrix_apply] using hh
  · let y : Fin m → ℂ := fun i => x (p i)
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      funext r
      have hr := congr_fun hy0 (p.symm r)
      simpa [y] using hr
    have hquad_eq : star x ⬝ᵥ (intToComplexMat M *ᵥ x) =
        star y ⬝ᵥ (intToComplexMat (M.submatrix p p) *ᵥ y) := by
      simp only [dotProduct, mulVec, Pi.star_apply, intToComplexMat, Matrix.map_apply,
        submatrix_apply, y]
      rw [← Equiv.sum_comp p (fun i => star (x i) * ∑ j : Fin m, (M i j : ℂ) * x j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (Equiv.sum_comp p (fun j => (M (p i) j : ℂ) * x j)).symm
    rw [hquad_eq]
    exact hpd_sub.2 hy

/-- Any integer matrix admitting an exact pivoted scaled-integer `L D Lᵀ` certificate is
    `PosSemidef`. -/
theorem isScaledPivotedLDLT_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    {p : Perm (Fin m)} {S : ℕ} {w : Fin m → ℕ} {L : Matrix (Fin m) (Fin m) ℤ}
    (h : IsScaledPivotedLDLT M p S w L) : (intToComplexMat M).PosSemidef :=
  (isScaledPivotedLDLT_posDef h).posSemidef

/-! ## Section 2: Unified Computable Block Specification & Sound Kernel Verifier -/

/-- Exact specification of one `U(2B) × U(A)` highest-weight block and its pivoted `L D Lᵀ` witness.
-/
structure BlockSpec where
  /-- Field `bid`. -/
  bid : ℕ
  /-- Field `mu`. -/
  mu : List ℤ
  /-- Field `lam`. -/
  lam : List ℕ
  /-- Field `mult`. -/
  mult : ℕ
  /-- Field `mat`. -/
  mat : List (List ℤ)
  /-- Field `scale`. -/
  scale : ℕ
  /-- Field `perm`. -/
  perm : List ℕ
  /-- Field `invPerm`. -/
  invPerm : List ℕ
  /-- Field `weights`. -/
  weights : List ℕ
  /-- Field `lowerL`. -/
  lowerL : List (List ℤ)

/-- Complex matrix represented by a `BlockSpec`. -/
def BlockSpec.complexMat (b : BlockSpec) : Matrix (Fin b.mult) (Fin b.mult) ℂ :=
  intToComplexMat (matOfList b.mult b.mat)

/-- Sum of negative `U(2B)` weight components `∑ (μ_S)_i⁻`. -/
def BlockSpec.negWeightSum (b : BlockSpec) : ℤ :=
  (b.mu.map fun x => if x < 0 then x else 0).sum

/-- Weakly decreasing check on integer lists. -/
def isWeaklyDecInt : List ℤ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≥ b) && isWeaklyDecInt (b :: rest)

/-- Weakly decreasing check on natural-number lists. -/
def isWeaklyDecNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≥ b) && isWeaklyDecNat (b :: rest)

/-- Exact Weyl dimension of a `U(n)` irrep with dominant integer weight `μ` (for `n ∈ {2, 3, 4, 5,
    6}`). -/
def weylDimInt (mu : List ℤ) : ℕ :=
  match mu with
  | [a, b] => (a - b + 1).toNat
  | [a, b, c] => (((a - b + 1) * (a - c + 2) * (b - c + 1)) / 2).toNat
  | [a, b, c, d] =>
      (((a - b + 1) * (a - c + 2) * (a - d + 3) * (b - c + 1) * (b - d + 2) * (c - d + 1)) /
      12).toNat
  | [a, b, c, d, e] =>
      (((a - b + 1) * (a - c + 2) * (a - d + 3) * (a - e + 4) *
        (b - c + 1) * (b - d + 2) * (b - e + 3) *
        (c - d + 1) * (c - e + 2) * (d - e + 1)) / 288).toNat
  | [a, b, c, d, e, f] =>
      (((a - b + 1) * (a - c + 2) * (a - d + 3) * (a - e + 4) * (a - f + 5) *
        (b - c + 1) * (b - d + 2) * (b - e + 3) * (b - f + 4) *
        (c - d + 1) * (c - e + 2) * (c - f + 3) *
        (d - e + 1) * (d - f + 2) * (e - f + 1)) / 34560).toNat
  | _ => 0

/-- Exact Weyl dimension of a `U(n)` irrep with dominant partition `λ` (for `n ∈ {3, 4, 5}`). -/
def weylDimNat (lam : List ℕ) : ℕ :=
  weylDimInt (lam.map Int.ofNat)

/-- Weyl dimension contribution `mult * dim_{U(2B)}(μ) * dim_{U(A)}(λ)` of a block. -/
def BlockSpec.weylDim (b : BlockSpec) : ℕ :=
  b.mult * weylDimInt b.mu * weylDimNat b.lam

/-- Sum of Weyl dimensions across a list of blocks. -/
def totalWeylDim (bs : List BlockSpec) : ℕ :=
  (bs.map BlockSpec.weylDim).sum

/-- Computable helper: `List.all` over `0 .. m - 1`. -/
def allFin (m : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range m).all p

lemma allFin_iff (m : ℕ) (p : ℕ → Bool) :
    allFin m p = true ↔ ∀ i : Fin m, p i.val = true := by
  unfold allFin
  rw [List.all_eq_true]
  constructor
  · intro h i; exact h i.val (List.mem_range.mpr i.isLt)
  · intro h x hx; exact h ⟨x, List.mem_range.mp hx⟩

/-- Computable sum of `f k` over `k ∈ [0, m)`. -/
def sumRange (m : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range m).map f).sum

lemma sumRange_eq_finset_sum (m : ℕ) (f : ℕ → ℤ) :
    sumRange m f = ∑ k : Fin m, f k.val := by
  unfold sumRange
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc, ih]
    rfl

lemma getD_eq_zero_of_length_le {xs : List ℤ} {k : ℕ} (h : xs.length ≤ k) :
    xs.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- Pure-kernel Boolean verifier for a single `BlockSpec` in channel `(dimS, dimW, expNeg)`:
    checks dominance, exact `∑ (μ_S)_i⁻` dichotomy, and either identically-zero matrix (`scale = 0`)
    or exact pivoted scaled-integer `Pᵀ L D Lᵀ P = M` certificate (`scale > 0`) with ragged lower
    `L`. -/
def checkBlock (dimS dimW : ℕ) (expNeg : ℤ) (b : BlockSpec) : Bool :=
  let m := b.mult
  let dom :=
    (b.mu.length == dimS) && (b.lam.length == dimW) &&
    isWeaklyDecInt b.mu && isWeaklyDecNat b.lam && decide (0 < m)
  if !dom then false
  else if b.scale == 0 then
    decide (b.negWeightSum = expNeg) &&
    allFin m (fun i => allFin m (fun j => decide ((b.mat.getD i []).getD j 0 = 0)))
  else
    decide (expNeg < b.negWeightSum) &&
    allFin m (fun i =>
      let pi := b.perm.getD i m
      let qi := b.invPerm.getD i m
      decide (pi < m ∧ qi < m ∧ b.invPerm.getD pi m = i ∧ b.perm.getD qi m = i)) &&
    allFin m (fun k => decide (0 < b.weights.getD k 0)) &&
    allFin m (fun i =>
      decide ((b.lowerL.getD i []).length ≤ i + 1 ∧ 0 < (b.lowerL.getD i []).getD i 0)) &&
    allFin m (fun i => allFin i (fun j =>
      decide ((b.mat.getD i []).getD j 0 = (b.mat.getD j []).getD i 0))) &&
    allFin m (fun i => allFin (m - i) (fun dj =>
      let j := i + dj
      let pi := b.perm.getD i m
      let pj := b.perm.getD j m
      decide ((b.scale : ℤ) * (b.mat.getD pi []).getD pj 0 =
        sumRange (i + 1) (fun k =>
          (b.weights.getD k 0 : ℤ) *
            (b.lowerL.getD i []).getD k 0 * (b.lowerL.getD j []).getD k 0))))

/-- Soundness of `checkBlock` for zero blocks (`scale = 0`). -/
theorem checkBlock_sound_zero {dimS dimW : ℕ} {expNeg : ℤ} {b : BlockSpec}
    (hchk : checkBlock dimS dimW expNeg b = true) (h0 : b.scale = 0) :
    b.complexMat = 0 ∧ b.complexMat.PosSemidef ∧ b.negWeightSum = expNeg := by
  dsimp only [checkBlock] at hchk
  set dom := (b.mu.length == dimS) && (b.lam.length == dimW) &&
    isWeaklyDecInt b.mu && isWeaklyDecNat b.lam && decide (0 < b.mult)
  cases hdom : dom
  · rw [hdom] at hchk; simp at hchk
  · rw [hdom] at hchk
    have hsc : (b.scale == 0) = true := by simp [h0]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsc] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hneg, hall⟩
    have hmat0 : b.complexMat = 0 := by
      ext i j
      have hij : (b.mat.getD i.val []).getD j.val 0 = 0 := by
        have hi := (allFin_iff b.mult _).mp hall i
        exact of_decide_eq_true ((allFin_iff b.mult _).mp hi j)
      change ((matOfList b.mult b.mat i j : ℤ) : ℂ) = 0
      unfold matOfList
      rw [hij]
      simp
    exact ⟨hmat0, hmat0 ▸ PosSemidef.zero, hneg⟩

/-- Soundness of `checkBlock` for active blocks (`scale ≠ 0`). -/
theorem checkBlock_sound_active {dimS dimW : ℕ} {expNeg : ℤ} {b : BlockSpec}
    (hchk : checkBlock dimS dimW expNeg b = true) (hne : b.scale ≠ 0) :
    b.complexMat.PosDef ∧ b.complexMat.PosSemidef ∧ expNeg < b.negWeightSum := by
  dsimp only [checkBlock] at hchk
  set dom := (b.mu.length == dimS) && (b.lam.length == dimW) &&
    isWeaklyDecInt b.mu && isWeaklyDecNat b.lam && decide (0 < b.mult)
  cases hdom : dom
  · rw [hdom] at hchk; simp at hchk
  · rw [hdom] at hchk
    have hsc : (b.scale == 0) = false := beq_false_of_ne hne
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsc] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hneg, hperm⟩, hw⟩, hlow⟩, hsym⟩, hfac⟩
    have hperm_spec : ∀ i : Fin b.mult,
        b.perm.getD i.val b.mult < b.mult ∧
        b.invPerm.getD i.val b.mult < b.mult ∧
        b.invPerm.getD (b.perm.getD i.val b.mult) b.mult = i.val ∧
        b.perm.getD (b.invPerm.getD i.val b.mult) b.mult = i.val := fun i =>
      of_decide_eq_true ((allFin_iff b.mult _).mp hperm i)
    let p : Perm (Fin b.mult) :=
      { toFun := fun i => ⟨b.perm.getD i.val b.mult, (hperm_spec i).1⟩
        invFun := fun i => ⟨b.invPerm.getD i.val b.mult, (hperm_spec i).2.1⟩
        left_inv := fun i => Fin.ext (hperm_spec i).2.2.1
        right_inv := fun i => Fin.ext (hperm_spec i).2.2.2 }
    have hL_lower : ∀ i k : Fin b.mult, i.val < k.val → matOfList b.mult b.lowerL i k = 0 := by
      intro i k hik
      have hlen := (of_decide_eq_true ((allFin_iff b.mult _).mp hlow i)).1
      exact getD_eq_zero_of_length_le (by omega)
    have hL_diag : ∀ k : Fin b.mult, 0 < matOfList b.mult b.lowerL k k := fun k =>
      (of_decide_eq_true ((allFin_iff b.mult _).mp hlow k)).2
    have hM_sym : ∀ i j : Fin b.mult, matOfList b.mult b.mat i j = matOfList b.mult b.mat j i := by
      intro i j
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · have hi := (allFin_iff b.mult _).mp hsym i
        exact of_decide_eq_true ((allFin_iff i.val _).mp hi ⟨j.val, hlt⟩)
      · have : i = j := Fin.ext heq.symm
        subst this; rfl
      · have hj := (allFin_iff b.mult _).mp hsym j
        exact (of_decide_eq_true ((allFin_iff j.val _).mp hj ⟨i.val, hgt⟩)).symm
    have hfac_le : ∀ i j : Fin b.mult, i.val ≤ j.val →
        (b.scale : ℤ) * matOfList b.mult b.mat (p i) (p j) =
          ∑ k : Fin b.mult, (vecNatOfList b.mult b.weights k : ℤ) *
            matOfList b.mult b.lowerL i k * matOfList b.mult b.lowerL j k := by
      intro i j hij
      have hi := (allFin_iff b.mult _).mp hfac i
      have hdj : j.val - i.val < b.mult - i.val := by omega
      have hji := of_decide_eq_true ((allFin_iff (b.mult - i.val) _).mp hi ⟨j.val - i.val, hdj⟩)
      have hadd : i.val + (j.val - i.val) = j.val := by omega
      simp only [hadd] at hji
      rw [sumRange_eq_finset_sum] at hji
      change (b.scale : ℤ) * matOfList b.mult b.mat (p i) (p j) = _
      have hlhs : (b.scale : ℤ) * matOfList b.mult b.mat (p i) (p j) =
          ∑ k : Fin (i.val + 1), (b.weights.getD k.val 0 : ℤ) *
            (b.lowerL.getD i.val []).getD k.val 0 * (b.lowerL.getD j.val []).getD k.val 0 := hji
      rw [hlhs]
      -- Embed `Fin (i.val + 1)` into `Fin b.mult`; all terms with `k.val ≥ i.val + 1` vanish by
      -- `hL_lower`
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin b.mult => k.val < i.val + 1)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun k hk => (⟨k.val,
        (Finset.mem_filter.mp hk).2⟩ : Fin (i.val + 1))) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ hEq; exact Fin.ext (by simpa using congr_arg Fin.val hEq)
        · intro k _
          exact ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
        · intro k _; rfl
      · intro k _ hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        have hzero : matOfList b.mult b.lowerL i k = 0 := hL_lower i k (by omega)
        simp [hzero]
    have hcert : IsScaledPivotedLDLT (matOfList b.mult b.mat) p b.scale
        (vecNatOfList b.mult b.weights) (matOfList b.mult b.lowerL) :=
      { S_pos := Nat.pos_of_ne_zero hne
        w_pos := fun k => of_decide_eq_true ((allFin_iff b.mult _).mp hw k)
        L_lower := hL_lower
        L_diag_pos := hL_diag
        factor_eq := fun i j => by
          by_cases hij : i.val ≤ j.val
          · exact hfac_le i j hij
          · rw [hM_sym (p i) (p j), hfac_le j i (by omega)]
            refine Finset.sum_congr rfl fun k _ => by ring }
    exact ⟨isScaledPivotedLDLT_posDef hcert, isScaledPivotedLDLT_posSemidef hcert, hneg⟩

end Marcus62

end

end Papers.marcus_m6k2_all_rank
