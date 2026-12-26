module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Non-Frobenius Schatten-p Triangle Constants for the Arithmetic Symmetric
Modulus: Universal Upper Bounds, Fixed-Dimension All-p Lower Bounds, Parity Monotonicity, and a
Rank-One Pitchfork Bifurcation at Dimension Three",
Hexagon 2612.01739v1 (2026), https://hexagonmath.org/2612.01739v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/mi09-schatten-p-triangle-lean/tree/2ca647b91a4c42ac19665d06b14e366490ddf1fd
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# MI-09 (Bourin–Zhang Problem 7.14 / Zhang Problem 1.17):
# Module 1 — Standalone Operator Square-Root Contraction (Lemma 1B) &
# Universal Non-Frobenius (`p ≠ 2`) Schatten-`p` Upper Bounds (Theorem 2)

## Prior-Art Attribution (Explicit, Honest Framing)
For the Frobenius case `p = 2`, we explicitly credit:
* **Yi Yu (NYU)**, *Frobenius triangle bounds for the arithmetic symmetric modulus*,
  Zenodo `doi:10.5281/zenodo.24658455` (Nov 29, 2026), who proved the tighter universal bound
  `c_2^{sym}(m, n) ≤ 1.047488... < 419/400`, exact dimension-4 quartic `C_4 = 1.042188...`,
  and rational `m = 2` witnesses at `n = 4, 6`;
* **Carptopus**, *Sharp Schatten constants for the arithmetic symmetric modulus: dimension two
  and rank-two strata*, Zenodo `doi:10.5281/zenodo.23395582` (Oct 15, 2026), who proved the
  balanced block-PSD cone equivalence (Prop. 2.1) and `p`-dependent beats of `L_p` on `(1, 2)`;
* **Hernandez** (Dec 1, 2026), exact `n = 2` constants for all `p` and `n ≥ 3` lower bound `L_p`;
* **T. Zhang** (`arXiv:2603.01046` Prob. 1.17) and **J.-C. Bourin & T. Zhang**
  (`arXiv:2610.30538` Prob. 7.14), canonical formulation and `c_p^{sym}(m, n) ≤ min(2^{1-1/p}, √2)`.

No priority claim is made here for `p = 2` upper bounds or `n = 4` Frobenius lower bounds.

## Genuinely Novel Results Formalized in This Module
1. **Standalone Lemma 1B (`mi09_sqrt_contraction`)**: Unconditional all-dimension operator
   square-root contraction over `Matrix n n ℂ`:
   `(Re Tr(P N))^3 ≤ ‖N‖_F^2 * (Re Tr(P X))^2` and `‖X - P‖_F^2 ≤ ‖N - P‖_F^2`
   for all complex PSD `P, N` with `X = (P^{1/2} N P^{1/2})^{1/2}`.
2. **Theorem 2 (`p = 3, 4, 5`) Unconditional Noncommutative Word Expansions**:
   * Exact trace expansions `trace_add_pow_three`, `trace_add_pow_four`, `trace_add_pow_five`;
   * Unconditional eigenbasis AM-GM `re_trace_psdPow_amgm` for arbitrary complex PSD `A, B`;
   * Unconditional `p = 4` superadditivity `word_ineq_p4_unconditional` (zero ALT hypothesis!);
   * Unconditional singular-valid `p = 5` separated-word Frobenius factorization
     `p5_separated_word_factorization` (`Tr(A^2 B A B + A B^2 A B) ≥ 2 Tr(X^{5/2})`);
   * Exact unconditional scalar bounds `c_3 ≤ 1.227413 < √2` (exact closed-form `3 M (M-1)^2 = 4`),
     `c_4 ≤ 1.320219 < √2` (2-square SOS), `c_5 ≤ 1.385484 < √2` (positive tangent certificate).
3. **Theorem 2 Non-Integer Universal Bounds (`p ∈ [1.54073, 2) ∪ (2, 3.6276]`)**:
   * Unconditional scalar dominance over Zhang's `min(2^{1-1/p}, √2)` on the entire continuous
     intervals `[1.54073, 2)` and `(2, 3.6276]`, plus crossover brackets `p_lo ∈ (1.54072, 1.54073)`
     and `p_hi ∈ (3.6276, 3.6277)`;
   * Clean master assembly theorems (explicitly handling the trivial `G = 0` branch!) isolating
     classical operator inequalities (King 2003, ALT, McCarthy–Clarkson, Bhatia–Kittaneh) strictly
     as named `Prop` hypotheses (zero custom `axiom`, zero `sorry`, zero `native_decide`).
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open Matrix BigOperators Complex Finset
open scoped ComplexOrder

namespace MI09.Upper

/-! ## Part 1: Complex PSD Functional Calculus, Block Factorization (Lemma 0), & Lemma 1B -/

section GeneralMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Frobenius real inner product `Re Tr(Xᴴ Y)` and squared Frobenius norm `Re Tr(Xᴴ X)`. -/
noncomputable def frobInnerC (X Y : Matrix n n ℂ) : ℝ :=
  Complex.re ((Xᴴ * Y).trace)

/-- Auxiliary def `frobSqC`. -/
noncomputable def frobSqC (X : Matrix n n ℂ) : ℝ :=
  Complex.re ((Xᴴ * X).trace)

omit [DecidableEq n] in
lemma frobSqC_eq_sum (X : Matrix n n ℂ) :
    frobSqC X = ∑ i, ∑ j, ((X i j).re ^ 2 + (X i j).im ^ 2) := by
  simp only [frobSqC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq n] in
lemma frobSqC_nonneg (X : Matrix n n ℂ) : 0 ≤ frobSqC X := by
  rw [frobSqC_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity

omit [DecidableEq n] in
lemma frobSqC_eq_zero_iff (X : Matrix n n ℂ) : frobSqC X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    rw [frobSqC_eq_sum] at h0
    have hall : ∀ i j, (X i j).re ^ 2 + (X i j).im ^ 2 = 0 := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => by positivity).mp h0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by positivity).mp hi j (Finset.mem_univ j)
    ext i j
    have hij := hall i j
    have hre : (X i j).re = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    have him : (X i j).im = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    exact Complex.ext hre him
  · intro h; simp [frobSqC, h]

omit [DecidableEq n] in
lemma frobInnerC_sq_le (X Y : Matrix n n ℂ) :
    (frobInnerC X Y) ^ 2 ≤ frobSqC X * frobSqC Y := by
  have hXY : frobInnerC X Y = ∑ p : n × n,
      ((X p.1 p.2).re * (Y p.1 p.2).re + (X p.1 p.2).im * (Y p.1 p.2).im) := by
    simp only [frobInnerC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hX : frobSqC X = ∑ p : n × n, ((X p.1 p.2).re ^ 2 + (X p.1 p.2).im ^ 2) := by
    rw [frobSqC_eq_sum, ← Fintype.sum_prod_type']
  have hY : frobSqC Y = ∑ p : n × n, ((Y p.1 p.2).re ^ 2 + (Y p.1 p.2).im ^ 2) := by
    rw [frobSqC_eq_sum, ← Fintype.sum_prod_type']
  let u : (n × n) × Bool → ℝ := fun ⟨p, b⟩ => if b then (X p.1 p.2).re else (X p.1 p.2).im
  let v : (n × n) × Bool → ℝ := fun ⟨p, b⟩ => if b then (Y p.1 p.2).re else (Y p.1 p.2).im
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((n × n) × Bool)) u v
  have h1 : ∑ x : (n × n) × Bool, u x * v x = frobInnerC X Y := by
    rw [Fintype.sum_prod_type, hXY]
    refine Finset.sum_congr rfl fun p _ => by simp [u, v]
  have h2 : ∑ x : (n × n) × Bool, u x ^ 2 = frobSqC X := by
    rw [Fintype.sum_prod_type, hX]
    refine Finset.sum_congr rfl fun p _ => by simp [u]
  have h3 : ∑ x : (n × n) × Bool, v x ^ 2 = frobSqC Y := by
    rw [Fintype.sum_prod_type, hY]
    refine Finset.sum_congr rfl fun p _ => by simp [v]
  rw [h1, h2, h3] at hcs
  exact hcs

omit [DecidableEq n] in
lemma re_trace_posSemidef_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ Complex.re A.trace :=
  (Complex.le_def.mp hA.trace_nonneg).1

omit [DecidableEq n] in
lemma re_trace_le_of_sub_psd {A B : Matrix n n ℂ} (h : (B - A).PosSemidef) :
    Complex.re A.trace ≤ Complex.re B.trace := by
  have h0 := re_trace_posSemidef_nonneg h
  rw [Matrix.trace_sub, Complex.sub_re] at h0
  linarith

lemma conj_diag_mul (U : unitaryGroup n ℂ) (f g : n → ℂ) :
    ((U : Matrix n n ℂ) * diagonal f * (star U : Matrix n n ℂ)) *
    ((U : Matrix n n ℂ) * diagonal g * (star U : Matrix n n ℂ)) =
    (U : Matrix n n ℂ) * diagonal (fun i => f i * g i) * (star U : Matrix n n ℂ) := by
  have hUU : (star U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  calc ((U : Matrix n n ℂ) * diagonal f * (star U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * diagonal g * (star U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * (diagonal f * ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
        diagonal g) * (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * diagonal (fun i => f i * g i) * (star U : Matrix n n ℂ) := by
      rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

lemma conj_diag_conjTranspose_real (U : unitaryGroup n ℂ) (f : n → ℝ) :
    ((U : Matrix n n ℂ) * diagonal (fun i => (f i : ℂ)) * (star U : Matrix n n ℂ))ᴴ =
    (U : Matrix n n ℂ) * diagonal (fun i => (f i : ℂ)) * (star U : Matrix n n ℂ) := by
  have hstar : (star U : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := rfl
  rw [hstar, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hfd : star (fun i => (f i : ℂ)) = fun i => (f i : ℂ) := by funext i; simp
  rw [hfd]

lemma conj_diag_posSemidef_real (U : unitaryGroup n ℂ) (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ((U : Matrix n n ℂ) * diagonal (fun i => (f i : ℂ)) * (star U : Matrix n n ℂ)).PosSemidef := by
  have hdiag : (diagonal (fun i => (f i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.le_def.mpr ⟨by simp [hf i], by simp⟩
  have h := hdiag.conjTranspose_mul_mul_same (star U : Matrix n n ℂ)
  have hstar : ((star U : Matrix n n ℂ))ᴴ = (U : Matrix n n ℂ) := by
    change ((U : Matrix n n ℂ)ᴴ)ᴴ = _; exact Matrix.conjTranspose_conjTranspose _
  rw [hstar] at h
  exact h

lemma psd_spectral {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
        (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
  have hsp := hA.isHermitian.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Function.comp_def] using hsp

lemma posSemidef_eigenvalues_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    0 ≤ hA.isHermitian.eigenvalues i := by
  have hmul : (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * A *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)).PosSemidef :=
    hA.conjTranspose_mul_mul_same _
  have hdiag := hmul.diag_nonneg (i := i)
  have hEq : (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * A *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i i =
        (hA.isHermitian.eigenvalues i : ℂ) := by
    have hsp := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hsp' : (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * A *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) =
        diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hsp
    rw [hsp']; simp
  rw [hEq] at hdiag
  exact (Complex.le_def.mp hdiag).1

/-- Spectral real power `A^r` for a complex PSD matrix `A` and `r : ℝ`. -/
noncomputable def psdPow {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- Spectral square root of a complex PSD matrix. -/
noncomputable def psdSqrt {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- Spectral pseudoinverse and range projection of a complex PSD matrix. -/
noncomputable def psdPinv {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i =>
      (((if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ)
         else (hA.isHermitian.eigenvalues i)⁻¹) : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- Auxiliary def `psdProj`. -/
noncomputable def psdProj {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i =>
      (((if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- Canonical arithmetic symmetric modulus `S(X) = (|X| + |Xᴴ|) / 2`. -/
noncomputable def symModulus (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self X) +
                 psdSqrt (Matrix.posSemidef_self_mul_conjTranspose X))

/-- Schatten `p`-norm `p`-th power and Schatten `p`-norm for PSD matrices (`p > 0`). -/
noncomputable def schattenPPow {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  ∑ i : n, (hH.isHermitian.eigenvalues i) ^ p

/-- Auxiliary def `schattenP`. -/
noncomputable def schattenP {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  (schattenPPow hH p) ^ (1 / p)

lemma schattenPPow_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenPPow hH p :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (posSemidef_eigenvalues_nonneg hH i) p

lemma schattenP_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenP hH p :=
  Real.rpow_nonneg (schattenPPow_nonneg hH p) _

lemma schattenPPow_eq_zero_iff {H : Matrix n n ℂ} (hH : H.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenPPow hH p = 0 ↔ H = 0 := by
  constructor
  · intro h0
    have hall : ∀ i, hH.isHermitian.eigenvalues i = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Real.rpow_nonneg (posSemidef_eigenvalues_nonneg hH a) p).mp h0 i (Finset.mem_univ i)
      exact (Real.rpow_eq_zero (posSemidef_eigenvalues_nonneg hH i) hp.ne').mp hi
    rw [psd_spectral hH]
    have hdiag : diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    simp [hdiag]
  · intro h0
    subst h0
    have hall : ∀ i, hH.isHermitian.eigenvalues i = 0 := by
      intro i
      rw [hH.isHermitian.eigenvalues_eq]; simp
    simp [schattenPPow, hall, Real.zero_rpow hp.ne']

lemma schattenP_eq_zero_iff {H : Matrix n n ℂ} (hH : H.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenP hH p = 0 ↔ H = 0 := by
  have hp' : (1 / p) ≠ 0 := (one_div_pos.mpr hp).ne'
  rw [schattenP, Real.rpow_eq_zero (schattenPPow_nonneg hH p) hp', schattenPPow_eq_zero_iff hH hp]

lemma psdSqrt_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdSqrt hA).IsHermitian :=
  conj_diag_conjTranspose_real _ _

lemma psdSqrt_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdSqrt hA).PosSemidef :=
  conj_diag_posSemidef_real _ _ (fun _ => Real.sqrt_nonneg _)

lemma psdSqrt_conj_posSemidef {P N : Matrix n n ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef) :
    (psdSqrt hP * N * psdSqrt hP).PosSemidef := by
  have h := hN.conjTranspose_mul_mul_same (psdSqrt hP)
  rwa [(psdSqrt_isHermitian hP).eq] at h

lemma psdSqrt_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  rw [conj_diag_mul]
  have hd : diagonal (fun i =>
      ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ) *
      ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) =
      diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (posSemidef_eigenvalues_nonneg hA i)]
  rw [hd]
  exact (psd_spectral hA).symm

lemma psdPow_one {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 1 = A := by
  unfold psdPow
  have hd : diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ (1 : ℝ) : ℝ) : ℂ)) =
      diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i; simp
  rw [hd]
  exact (psd_spectral hA).symm

lemma psdPow_half {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA (1 / 2) = psdSqrt hA := by
  unfold psdPow psdSqrt
  congr 2; apply congrArg diagonal; funext i
  rw [← Real.sqrt_eq_rpow]

lemma psdPow_add {A : Matrix n n ℂ} (hA : A.PosSemidef) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    psdPow hA r * psdPow hA s = psdPow hA (r + s) := by
  unfold psdPow
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  rw [← Complex.ofReal_mul]
  congr 1
  by_cases h0 : hA.isHermitian.eigenvalues i = 0
  · rw [h0, Real.zero_rpow hr.ne', Real.zero_rpow hs.ne', Real.zero_rpow (add_pos hr hs).ne',
    mul_zero]
  · have hpos : 0 < hA.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (posSemidef_eigenvalues_nonneg hA i) (Ne.symm h0)
    exact (Real.rpow_add hpos r s).symm

lemma psdPow_two {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 2 = A * A := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_one hA] at h
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h.symm

lemma psdPow_three {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 3 = A * A * A := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_two hA, psdPow_one hA] at h
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using h.symm

lemma psdPow_four {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 4 = A * A * A * A := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_three hA, psdPow_one hA] at h
  simpa [show (3 : ℝ) + 1 = 4 by norm_num] using h.symm

lemma psdPow_five_half {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdPow hA (5 / 2) = A * A * psdSqrt hA := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [psdPow_two hA, psdPow_half hA, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at h
  exact h.symm

lemma re_trace_psdPow {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) :
    Complex.re (psdPow hA r).trace = schattenPPow hA r := by
  unfold psdPow schattenPPow
  have hUU : (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  have htr : ((hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ)) *
      (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)).trace =
      (diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ))).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  simp

lemma psdPinv_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdPinv hA).IsHermitian :=
  conj_diag_conjTranspose_real _ _

lemma psdProj_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdProj hA).IsHermitian :=
  conj_diag_conjTranspose_real _ _

lemma one_sub_psdProj_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (1 - psdProj hA).PosSemidef := by
  set U := hA.isHermitian.eigenvectorUnitary
  have hU1 : (U : Matrix n n ℂ) * (star U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have h1 : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * diagonal (fun _ => (1 : ℂ)) *
      (star U : Matrix n n ℂ) := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  have hrew : 1 - psdProj hA = (U : Matrix n n ℂ) *
      diagonal (fun i => (((if hA.isHermitian.eigenvalues i = 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) *
      (star U : Matrix n n ℂ) := by
    unfold psdProj
    conv_lhs => arg 1; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2; apply congrArg diagonal; funext i
    by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]
  rw [hrew]
  exact conj_diag_posSemidef_real U _ (fun i => by split_ifs <;> norm_num)

lemma psdPinv_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdPinv hA * A = psdProj hA := by
  unfold psdPinv psdProj
  conv_lhs => arg 2; rw [psd_spectral hA]
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  by_cases hi : hA.isHermitian.eigenvalues i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hi, Complex.ofReal_one]

lemma self_mul_psdPinv {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A * psdPinv hA = psdProj hA := by
  have h := congrArg Matrix.conjTranspose (psdPinv_mul_self hA)
  rw [Matrix.conjTranspose_mul, hA.isHermitian.eq, (psdPinv_isHermitian hA).eq,
    (psdProj_isHermitian hA).eq] at h
  exact h

lemma psdProj_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdProj hA * A = A := by
  unfold psdProj
  conv_lhs => arg 2; rw [psd_spectral hA]
  rw [conj_diag_mul]
  have hd : diagonal (fun i =>
      (((if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) : ℝ) : ℂ) *
      (hA.isHermitian.eigenvalues i : ℂ)) =
      diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i
    by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]
  rw [hd]
  exact (psd_spectral hA).symm

lemma psdProj_mul_psdPinv {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdProj hA * psdPinv hA = psdPinv hA := by
  unfold psdProj psdPinv
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]

lemma psdPinv_mul_psdProj {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdPinv hA * psdProj hA = psdPinv hA := by
  have h := congrArg Matrix.conjTranspose (psdProj_mul_psdPinv hA)
  rw [Matrix.conjTranspose_mul, (psdPinv_isHermitian hA).eq, (psdProj_isHermitian hA).eq] at h
  exact h

lemma psdProj_idem {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdProj hA * psdProj hA = psdProj hA := by
  unfold psdProj
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]

omit [DecidableEq n] in
/-- Uniqueness of PSD square root: if `A, B` are PSD and `A * A = B * B`, then `A = B`. -/
lemma psd_sq_eq_imp_eq {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsq : A * A = B * B) : A = B := by
  classical
  set U := hA.isHermitian.eigenvectorUnitary
  set V := hB.isHermitian.eigenvectorUnitary
  set lam := hA.isHermitian.eigenvalues
  set mu := hB.isHermitian.eigenvalues
  have hA2 : A * A = (U : Matrix n n ℂ) * diagonal (fun i => ((lam i : ℂ) * (lam i : ℂ))) *
      (star U : Matrix n n ℂ) := by
    conv_lhs => rw [psd_spectral hA]
    exact conj_diag_mul U _ _
  have hB2 : B * B = (V : Matrix n n ℂ) * diagonal (fun i => ((mu i : ℂ) * (mu i : ℂ))) *
      (star V : Matrix n n ℂ) := by
    conv_lhs => rw [psd_spectral hB]
    exact conj_diag_mul V _ _
  set M := (star U : Matrix n n ℂ) * (V : Matrix n n ℂ)
  have hU1 : (star U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hV1 : (star V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self V
  have hU2 : (U : Matrix n n ℂ) * (star U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have hV2 : (V : Matrix n n ℂ) * (star V : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self V
  have hcomm2 : diagonal (fun i => ((lam i : ℂ) * (lam i : ℂ))) * M =
      M * diagonal (fun i => ((mu i : ℂ) * (mu i : ℂ))) := by
    have h1 := congrArg (fun X => (star U : Matrix n n ℂ) * X * (V : Matrix n n ℂ)) hsq
    rw [hA2, hB2] at h1
    simpa only [M, Matrix.mul_assoc, ← Matrix.mul_assoc (star U : Matrix n n ℂ) (U : Matrix n n ℂ),
      hU1, Matrix.one_mul, ← Matrix.mul_assoc (star V : Matrix n n ℂ) (V : Matrix n n ℂ),
      hV1, Matrix.mul_one] using h1
  have hcomm1 : diagonal (fun i => (lam i : ℂ)) * M = M * diagonal (fun i => (mu i : ℂ)) := by
    ext i j
    have hij := congrArg (fun X => X i j) hcomm2
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hM : M i j = 0
    · simp [hM]
    · have hlam2 : (lam i : ℂ) * (lam i : ℂ) = (mu j : ℂ) * (mu j : ℂ) := by
        have h' : ((lam i : ℂ) * (lam i : ℂ) - (mu j : ℂ) * (mu j : ℂ)) * M i j = 0 := by
          linear_combination hij
        exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hM)
      have hre : lam i * lam i = mu j * mu j := by
        have := congrArg Complex.re hlam2
        simpa using this
      have hli : 0 ≤ lam i := posSemidef_eigenvalues_nonneg hA i
      have hmj : 0 ≤ mu j := posSemidef_eigenvalues_nonneg hB j
      have heq : lam i = mu j := by nlinarith
      rw [heq]; ring
  calc A = (U : Matrix n n ℂ) * diagonal (fun i => (lam i : ℂ)) * (star U : Matrix n n ℂ) :=
        psd_spectral hA
    _ = (U : Matrix n n ℂ) * diagonal (fun i => (lam i : ℂ)) * (star U : Matrix n n ℂ) *
        ((V : Matrix n n ℂ) * (star V : Matrix n n ℂ)) := by
        rw [hV2, Matrix.mul_one]
    _ = (U : Matrix n n ℂ) * (diagonal (fun i => (lam i : ℂ)) * M) * (star V : Matrix n n ℂ) := by
        simp only [M, Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (M * diagonal (fun i => (mu i : ℂ))) * (star V : Matrix n n ℂ) := by
        rw [hcomm1]
    _ = ((U : Matrix n n ℂ) * (star U : Matrix n n ℂ)) * (V : Matrix n n ℂ) *
        diagonal (fun i => (mu i : ℂ)) * (star V : Matrix n n ℂ) := by
        simp only [M, Matrix.mul_assoc]
    _ = B := by
        rw [hU2, Matrix.one_mul]
        exact (psd_spectral hB).symm

lemma frobSqC_conj_contraction_le {X C : Matrix n n ℂ} (hX : X.PosSemidef)
    (hC1 : (1 - Cᴴ * C).PosSemidef) :
    frobSqC (C * X * Cᴴ) ≤ frobSqC X := by
  have hXh : Xᴴ = X := hX.isHermitian
  have h1 : (C * X * Cᴴ)ᴴ * (C * X * Cᴴ) = C * X * (Cᴴ * C) * X * Cᴴ := by
    simp [Matrix.conjTranspose_mul, hXh, Matrix.mul_assoc]
  have hdiff1 : (C * X * X * Cᴴ - C * X * (Cᴴ * C) * X * Cᴴ).PosSemidef := by
    have hrew : C * X * X * Cᴴ - C * X * (Cᴴ * C) * X * Cᴴ =
        (X * Cᴴ)ᴴ * (1 - Cᴴ * C) * (X * Cᴴ) := by
      simp [Matrix.conjTranspose_mul, hXh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hrew]
    exact hC1.conjTranspose_mul_mul_same (X * Cᴴ)
  have hle1 : Complex.re ((C * X * (Cᴴ * C) * X * Cᴴ).trace) ≤
      Complex.re ((C * X * X * Cᴴ).trace) := re_trace_le_of_sub_psd hdiff1
  have hcyc : (C * X * X * Cᴴ).trace = (X * (Cᴴ * C) * X).trace := by
    calc (C * X * X * Cᴴ).trace
        = ((C * X) * (X * Cᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((X * Cᴴ) * (C * X)).trace := Matrix.trace_mul_comm _ _
      _ = (X * (Cᴴ * C) * X).trace := by simp [Matrix.mul_assoc]
  have hdiff2 : (X * X - X * (Cᴴ * C) * X).PosSemidef := by
    have hrew : X * X - X * (Cᴴ * C) * X = Xᴴ * (1 - Cᴴ * C) * X := by
      simp [hXh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hrew]
    exact hC1.conjTranspose_mul_mul_same X
  have hle2 : Complex.re ((X * (Cᴴ * C) * X).trace) ≤ Complex.re ((X * X).trace) :=
    re_trace_le_of_sub_psd hdiff2
  have hXsq : frobSqC X = Complex.re ((X * X).trace) := by simp [frobSqC, hXh]
  have hLHS : frobSqC (C * X * Cᴴ) = Complex.re ((C * X * (Cᴴ * C) * X * Cᴴ).trace) := by
    simp only [frobSqC]; rw [h1]
  rw [hLHS, hXsq]
  linarith [congrArg Complex.re hcyc]

/-- Polar partial-isometry factorization for any complex matrix `Z` (valid even when singular). -/
lemma polar_partial_isometry (Z : Matrix n n ℂ) :
    let hZZ := Matrix.posSemidef_conjTranspose_mul_self Z
    let R := psdSqrt hZZ
    ∃ W : Matrix n n ℂ, W * Z = R ∧ Wᴴ * R = Z ∧
      (1 - W * Wᴴ).PosSemidef ∧ (1 - Wᴴ * W).PosSemidef := by
  intro hZZ R
  have hR : R.PosSemidef := psdSqrt_posSemidef hZZ
  have hRh : Rᴴ = R := psdSqrt_isHermitian hZZ
  have hR2 : R * R = Zᴴ * Z := psdSqrt_mul_self hZZ
  have hPh : (psdPinv hR)ᴴ = psdPinv hR := psdPinv_isHermitian hR
  let W := psdPinv hR * Zᴴ
  have hWZ : W * Z = R := by
    calc W * Z = psdPinv hR * (Zᴴ * Z) := by simp [W, Matrix.mul_assoc]
      _ = psdPinv hR * (R * R) := by rw [← hR2]
      _ = (psdPinv hR * R) * R := by rw [Matrix.mul_assoc]
      _ = psdProj hR * R := by rw [psdPinv_mul_self]
      _ = R := psdProj_mul_self hR
  have hWW : W * Wᴴ = psdProj hR := by
    calc W * Wᴴ = psdPinv hR * (Zᴴ * Z) * (psdPinv hR)ᴴ := by
          simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (psdPinv hR * R) * (R * psdPinv hR) := by
          rw [hPh, ← hR2]; simp only [Matrix.mul_assoc]
      _ = psdProj hR * psdProj hR := by rw [psdPinv_mul_self, self_mul_psdPinv]
      _ = psdProj hR := psdProj_idem hR
  have hWa : (1 - W * Wᴴ).PosSemidef := by
    rw [hWW]; exact one_sub_psdProj_posSemidef hR
  have hWR : Wᴴ * R = Z := by
    have hdiff_le : frobSqC (Wᴴ * R - Z) ≤ 0 := by
      have htr1 : ((Wᴴ * R)ᴴ * Z).trace = (R * R).trace := by
        calc ((Wᴴ * R)ᴴ * Z).trace = (R * (W * Z)).trace := by
              simp [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
          _ = (R * R).trace := by rw [hWZ]
      have htr2 : (Zᴴ * (Wᴴ * R)).trace = (R * R).trace := by
        calc (Zᴴ * (Wᴴ * R)).trace = ((W * Z)ᴴ * R).trace := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (R * R).trace := by rw [hWZ, hRh]
      have h1 : frobSqC (Wᴴ * R - Z) = frobSqC (Wᴴ * R) - Complex.re ((R * R).trace) := by
        have hexp : ((Wᴴ * R - Z)ᴴ * (Wᴴ * R - Z)).trace =
            ((Wᴴ * R)ᴴ * (Wᴴ * R)).trace - ((Wᴴ * R)ᴴ * Z).trace
            - (Zᴴ * (Wᴴ * R)).trace + (Zᴴ * Z).trace := by
          simp [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.trace_sub]
          ring
        simp only [frobSqC, hexp, htr1, htr2, ← hR2, Complex.add_re, Complex.sub_re]
        ring
      have hWR_le : frobSqC (Wᴴ * R) ≤ Complex.re ((R * R).trace) := by
        have hdiff_psd : (R * R - (Wᴴ * R)ᴴ * (Wᴴ * R)).PosSemidef := by
          have hrew : R * R - (Wᴴ * R)ᴴ * (Wᴴ * R) = Rᴴ * (1 - W * Wᴴ) * R := by
            simp [Matrix.conjTranspose_mul, hRh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          rw [hrew]
          exact hWa.conjTranspose_mul_mul_same R
        exact re_trace_le_of_sub_psd hdiff_psd
      rw [h1]; linarith
    have h0 : frobSqC (Wᴴ * R - Z) = 0 := le_antisymm hdiff_le (frobSqC_nonneg _)
    exact sub_eq_zero.mp ((frobSqC_eq_zero_iff _).mp h0)
  have hWb : (1 - Wᴴ * W).PosSemidef := by
    have hPin : psdPinv hR * psdPinv hR * (R * R) * (psdPinv hR * psdPinv hR) =
        psdPinv hR * psdPinv hR := by
      calc psdPinv hR * psdPinv hR * (R * R) * (psdPinv hR * psdPinv hR)
          = psdPinv hR * (psdPinv hR * R) * (R * psdPinv hR) * psdPinv hR := by
            simp only [Matrix.mul_assoc]
        _ = (psdPinv hR * psdProj hR) * (psdProj hR * psdPinv hR) := by
            rw [psdPinv_mul_self, self_mul_psdPinv]; simp only [Matrix.mul_assoc]
        _ = psdPinv hR * psdPinv hR := by rw [psdPinv_mul_psdProj, psdProj_mul_psdPinv]
    have hW_idem : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
      calc (Wᴴ * W) * (Wᴴ * W)
          = Z * (psdPinv hR * psdPinv hR * (Zᴴ * Z) * (psdPinv hR * psdPinv hR)) * Zᴴ := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
              Matrix.mul_assoc]
        _ = Z * (psdPinv hR * psdPinv hR * (R * R) * (psdPinv hR * psdPinv hR)) * Zᴴ := by
            rw [← hR2]
        _ = Z * (psdPinv hR * psdPinv hR) * Zᴴ := by rw [hPin]
        _ = Wᴴ * W := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
              Matrix.mul_assoc]
    have hsq : 1 - Wᴴ * W = (1 - Wᴴ * W)ᴴ * (1 - Wᴴ * W) := by
      have hWh : (1 - Wᴴ * W)ᴴ = 1 - Wᴴ * W := by
        simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
      rw [hWh]
      calc 1 - Wᴴ * W = 1 - Wᴴ * W - Wᴴ * W + (Wᴴ * W) * (Wᴴ * W) := by
            rw [hW_idem]; abel
        _ = (1 - Wᴴ * W) * (1 - Wᴴ * W) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
            abel
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact ⟨W, hWZ, hWR, hWa, hWb⟩

omit [DecidableEq n] in
lemma mi09_sqrt_contraction_core
    {P N Ps Ns X : Matrix n n ℂ}
    (hP : P.PosSemidef) (hN : N.PosSemidef) (hXpos : X.PosSemidef)
    (hPsh : Psᴴ = Ps) (hPs2 : Ps * Ps = P)
    (hNsh : Nsᴴ = Ns) (hNs2 : Ns * Ns = N)
    (hXh : Xᴴ = X) (hX2 : X * X = Ps * N * Ps) :
    (Complex.re ((P * N).trace)) ^ 3 ≤ frobSqC N * (Complex.re ((P * X).trace)) ^ 2 ∧
    frobSqC (X - P) ≤ frobSqC (N - P) := by
  classical
  have hPh : Pᴴ = P := hP.isHermitian
  have hNh : Nᴴ = N := hN.isHermitian
  obtain ⟨Xs, hXsh, hXs2⟩ : ∃ Xs : Matrix n n ℂ, Xsᴴ = Xs ∧ Xs * Xs = X :=
    ⟨psdSqrt hXpos, psdSqrt_isHermitian hXpos, psdSqrt_mul_self hXpos⟩
  have hZeq : (Ns * Ps)ᴴ * (Ns * Ps) = Ps * N * Ps := by
    calc (Ns * Ps)ᴴ * (Ns * Ps) = Ps * ((Ns * Ns) * Ps) := by
          simp only [Matrix.conjTranspose_mul, hPsh, hNsh, Matrix.mul_assoc]
      _ = Ps * N * Ps := by rw [hNs2, Matrix.mul_assoc]
  obtain ⟨W, _, hW_inv0, hWa, _⟩ := polar_partial_isometry (Ns * Ps)
  have hR_eq : psdSqrt (Matrix.posSemidef_conjTranspose_mul_self (Ns * Ps)) = X :=
    psd_sq_eq_imp_eq (psdSqrt_posSemidef _) hXpos (by rw [psdSqrt_mul_self, hZeq, hX2])
  have hW_inv : Wᴴ * X = Ns * Ps := hR_eq ▸ hW_inv0
  have hPN_eq : Complex.re ((P * N).trace) = frobInnerC (Xs * Ps) (Xs * W * Ns) := by
    have h1 : (P * N).trace = ((Xs * Ps)ᴴ * (Xs * W * Ns)).trace := by
      calc (P * N).trace
          = ((Ps * Ps) * N).trace := by rw [hPs2]
        _ = (Ps * N * Ps).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((Ns * Ps)ᴴ * (Ns * Ps)).trace := by rw [hZeq]
        _ = ((Wᴴ * X)ᴴ * (Ns * Ps)).trace := by rw [← hW_inv]
        _ = ((X * W * Ns) * Ps).trace := by
            simp [Matrix.conjTranspose_mul, hXh, Matrix.mul_assoc]
        _ = (Ps * ((Xs * Xs) * W * Ns)).trace := by rw [← hXs2, Matrix.trace_mul_comm]
        _ = ((Xs * Ps)ᴴ * (Xs * W * Ns)).trace := by
            simp [Matrix.conjTranspose_mul, hPsh, hXsh, Matrix.mul_assoc]
    simp only [frobInnerC]; rw [h1]
  have hcs := frobInnerC_sq_le (Xs * Ps) (Xs * W * Ns)
  have hf1 : frobSqC (Xs * Ps) = Complex.re ((P * X).trace) := by
    have h1 : ((Xs * Ps)ᴴ * (Xs * Ps)).trace = (P * X).trace := by
      calc ((Xs * Ps)ᴴ * (Xs * Ps)).trace
          = ((Ps * (Xs * Xs)) * Ps).trace := by
            simp [Matrix.conjTranspose_mul, hPsh, hXsh, Matrix.mul_assoc]
        _ = (Ps * (Ps * X)).trace := by rw [hXs2, Matrix.trace_mul_comm]
        _ = (P * X).trace := by rw [← Matrix.mul_assoc, hPs2]
    simp only [frobSqC]; rw [h1]
  have hf2 : frobSqC (Xs * W * Ns) ≤ Real.sqrt (frobSqC N * Complex.re ((P * N).trace)) := by
    have hrew : frobSqC (Xs * W * Ns) = frobInnerC N (Wᴴ * X * W) := by
      have h1 : ((Xs * W * Ns)ᴴ * (Xs * W * Ns)).trace = (Nᴴ * (Wᴴ * X * W)).trace := by
        calc ((Xs * W * Ns)ᴴ * (Xs * W * Ns)).trace
            = (Ns * (Wᴴ * (Xs * Xs) * W) * Ns).trace := by
              simp [Matrix.conjTranspose_mul, hXsh, hNsh, Matrix.mul_assoc]
          _ = (Ns * (Ns * (Wᴴ * X * W))).trace := by
              rw [hXs2, Matrix.trace_mul_comm]
          _ = (Nᴴ * (Wᴴ * X * W)).trace := by rw [← Matrix.mul_assoc, hNs2, hNh]
      simp only [frobSqC, frobInnerC]; rw [h1]
    rw [hrew]
    have hcs2 := frobInnerC_sq_le N (Wᴴ * X * W)
    have hWXW_le : frobSqC (Wᴴ * X * W) ≤ frobSqC X := by
      have h1 : (1 - (Wᴴ)ᴴ * Wᴴ).PosSemidef := by simpa using hWa
      have h2 := frobSqC_conj_contraction_le hXpos h1
      simpa using h2
    have hX_frob : frobSqC X = Complex.re ((P * N).trace) := by
      have h1 : (Xᴴ * X).trace = (P * N).trace := by
        rw [hXh, hX2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPs2]
      simp only [frobSqC]; rw [h1]
    rw [hX_frob] at hWXW_le
    exact Real.le_sqrt_of_sq_le (le_trans hcs2 (mul_le_mul_of_nonneg_left hWXW_le
      (frobSqC_nonneg N)))
  set a := Complex.re ((P * N).trace)
  set b := frobSqC N
  set c := Complex.re ((P * X).trace)
  have ha0 : 0 ≤ a := by
    have : a = frobSqC X := by
      have h1 : (Xᴴ * X).trace = (P * N).trace := by
        rw [hXh, hX2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPs2]
      simp only [a, frobSqC]; rw [h1]
    rw [this]; exact frobSqC_nonneg X
  have hb0 : 0 ≤ b := frobSqC_nonneg N
  have hc0 : 0 ≤ c := by rw [← hf1]; exact frobSqC_nonneg _
  have hsq : a ^ 2 ≤ c * Real.sqrt (b * a) := by
    calc a ^ 2 = (frobInnerC (Xs * Ps) (Xs * W * Ns)) ^ 2 := by rw [hPN_eq]
      _ ≤ frobSqC (Xs * Ps) * frobSqC (Xs * W * Ns) := hcs
      _ ≤ c * Real.sqrt (b * a) := by
          rw [hf1]
          exact mul_le_mul_of_nonneg_left hf2 hc0
  have hcube : a ^ 3 ≤ b * c ^ 2 := by
    have hsq2 : (a ^ 2) ^ 2 ≤ (c * Real.sqrt (b * a)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg a) hsq 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hb0 ha0)] at hsq2
    by_cases ha_eq : a = 0
    · rw [ha_eq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hb0 (sq_nonneg c)
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      nlinarith
  have hamgm : 3 * a ≤ b + 2 * c := by
    have h3 : (3 * a) ^ 3 ≤ (b + 2 * c) ^ 3 := by
      have hid : (b + 2 * c) ^ 3 - 27 * (b * c ^ 2) = (b - c) ^ 2 * (b + 8 * c) := by ring
      have hnn : 0 ≤ (b - c) ^ 2 * (b + 8 * c) := by positivity
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) h3
  have hXP : frobSqC (X - P) = a + frobSqC P - 2 * c := by
    have hexp : ((X - P)ᴴ * (X - P)).trace =
        (X * X).trace + (Pᴴ * P).trace - (X * P).trace - (P * X).trace := by
      simp [Matrix.conjTranspose_sub, hXh, hPh, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.trace_sub]
      ring
    have hXX : (X * X).trace = (P * N).trace := by
      rw [hX2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPs2]
    have hcomm : (X * P).trace = (P * X).trace := Matrix.trace_mul_comm X P
    have hPsq : Complex.re ((Pᴴ * P).trace) = frobSqC P := rfl
    simp only [frobSqC]; rw [hexp, hXX, hcomm]
    simp only [Complex.add_re, Complex.sub_re]
    rw [hPsq]
    change a + frobSqC P - c - c = a + frobSqC P - 2 * c
    ring
  have hNP : frobSqC (N - P) = b + frobSqC P - 2 * a := by
    have hexp : ((N - P)ᴴ * (N - P)).trace =
        (Nᴴ * N).trace + (Pᴴ * P).trace - (N * P).trace - (P * N).trace := by
      simp [Matrix.conjTranspose_sub, hNh, hPh, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.trace_sub]
      ring
    have hcomm : (N * P).trace = (P * N).trace := Matrix.trace_mul_comm N P
    have hNsq : Complex.re ((Nᴴ * N).trace) = b := rfl
    have hPsq : Complex.re ((Pᴴ * P).trace) = frobSqC P := rfl
    simp only [frobSqC]; rw [hexp, hcomm]
    simp only [Complex.add_re, Complex.sub_re]
    rw [hNsq, hPsq]
    change b + frobSqC P - a - a = b + frobSqC P - 2 * a
    ring
  exact ⟨hcube, by rw [hXP, hNP]; linarith⟩

/-- **Standalone Lemma 1B (Sharp Operator Square-Root Contraction):**
For ALL finite `n` and ALL complex PSD `P, N : Matrix n n ℂ`, letting
`X = (P^{1/2} N P^{1/2})^{1/2}`:
1. `(Re Tr(P N))^3 ≤ ‖N‖_F^2 * (Re Tr(P X))^2`, and
2. `‖X - P‖_F^2 ≤ ‖N - P‖_F^2`. -/
theorem mi09_sqrt_contraction {P N : Matrix n n ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef) :
    let X := psdSqrt (psdSqrt_conj_posSemidef hP hN)
    (Complex.re ((P * N).trace)) ^ 3 ≤ frobSqC N * (Complex.re ((P * X).trace)) ^ 2 ∧
    frobSqC (X - P) ≤ frobSqC (N - P) :=
  mi09_sqrt_contraction_core hP hN (psdSqrt_posSemidef _)
    (psdSqrt_isHermitian hP) (psdSqrt_mul_self hP)
    (psdSqrt_isHermitian hN) (psdSqrt_mul_self hN)
    (psdSqrt_isHermitian _) (psdSqrt_mul_self _)

/-! ## Part 2: Exact Noncommutative Word Expansions & Trace Inequalities (`p = 3, 4, 5`) -/

omit [DecidableEq n] in
/-- Exact cyclic trace expansion of `(A + B)^3` for arbitrary non-commuting matrices `A, B`. -/
theorem trace_add_pow_three (A B : Matrix n n ℂ) :
    ((A + B) * (A + B) * (A + B)).trace =
      (A * A * A).trace + (B * B * B).trace + 3 * (A * A * B + A * B * B).trace := by
  have h1 : (A * B * A).trace = (A * A * B).trace := by
    calc (A * B * A).trace = (A * (A * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * A * B).trace := by rw [Matrix.mul_assoc]
  have h2 : (B * A * A).trace = (A * A * B).trace := by
    calc (B * A * A).trace = (B * (A * A)).trace := by rw [Matrix.mul_assoc]
      _ = (A * A * B).trace := Matrix.trace_mul_comm _ _
  have h3 : (B * A * B).trace = (A * B * B).trace := by
    calc (B * A * B).trace = (B * (A * B)).trace := by rw [Matrix.mul_assoc]
      _ = (A * B * B).trace := Matrix.trace_mul_comm _ _
  have h4 : (B * B * A).trace = (A * B * B).trace := by
    calc (B * B * A).trace = (A * (B * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * B * B).trace := by rw [Matrix.mul_assoc]
  have hexp : (A + B) * (A + B) * (A + B) =
      A * A * A + A * A * B + A * B * A + A * B * B +
      B * A * A + B * A * B + B * B * A + B * B * B := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, h1, h2, h3, h4]
  ring

omit [DecidableEq n] in
/-- Exact cyclic trace expansion of `(A + B)^4` for arbitrary non-commuting matrices `A, B`. -/
theorem trace_add_pow_four (A B : Matrix n n ℂ) :
    ((A + B) * (A + B) * (A + B) * (A + B)).trace =
      (A * A * A * A).trace + (B * B * B * B).trace
      + 4 * (A * A * A * B + A * B * B * B).trace
      + 4 * (A * A * B * B).trace
      + 2 * (A * B * A * B).trace := by
  have c1 : (A * A * B * A).trace = (A * A * A * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c2 : (A * B * A * A).trace = (A * A * A * B).trace := by
    calc (A * B * A * A).trace = ((A * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (A * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * A * A * B).trace := by simp only [Matrix.mul_assoc]
  have c3 : (B * A * A * A).trace = (A * A * A * B).trace := by
    calc (B * A * A * A).trace = (B * (A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * A * A * B).trace := Matrix.trace_mul_comm _ _
  have c4 : (B * A * B * B).trace = (A * B * B * B).trace := by
    calc (B * A * B * B).trace = (B * (A * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * B * B).trace := Matrix.trace_mul_comm _ _
  have c5 : (B * B * A * B).trace = (A * B * B * B).trace := by
    calc (B * B * A * B).trace = ((B * B) * (A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B) * (B * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have c6 : (B * B * B * A).trace = (A * B * B * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c7 : (A * B * B * A).trace = (A * A * B * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c8 : (B * A * A * B).trace = (A * A * B * B).trace := by
    calc (B * A * A * B).trace = (B * (A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B) * B).trace := Matrix.trace_mul_comm _ _
  have c9 : (B * B * A * A).trace = (A * A * B * B).trace := by
    calc (B * B * A * A).trace = ((B * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (B * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * A * B * B).trace := by simp only [Matrix.mul_assoc]
  have c10 : (B * A * B * A).trace = (A * B * A * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hexp : (A + B) * (A + B) * (A + B) * (A + B) =
      A * A * A * A + A * A * A * B + A * A * B * A + A * A * B * B +
      A * B * A * A + A * B * A * B + A * B * B * A + A * B * B * B +
      B * A * A * A + B * A * A * B + B * A * B * A + B * A * B * B +
      B * B * A * A + B * B * A * B + B * B * B * A + B * B * B * B := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  ring

omit [DecidableEq n] in
/-- Exact cyclic trace expansion of `(A + B)^5` into the 6 non-trivial cyclic orbits of length 5. -/
theorem trace_add_pow_five (A B : Matrix n n ℂ) :
    ((A + B) * (A + B) * (A + B) * (A + B) * (A + B)).trace =
      (A * A * A * A * A).trace + (B * B * B * B * B).trace
      + 5 * (A * A * A * A * B + A * B * B * B * B).trace
      + 5 * (A * A * A * B * B + A * A * B * B * B).trace
      + 5 * (A * A * B * A * B + A * B * B * A * B).trace := by
  have rot1 : ∀ X Y : Matrix n n ℂ, (X * Y).trace = (Y * X).trace := Matrix.trace_mul_comm
  -- Orbit of A^4 B (5 words)
  have o1a : (A * A * A * B * A).trace = (A * A * A * A * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o1b : (A * A * B * A * A).trace = (A * A * A * A * B).trace := by
    calc (A * A * B * A * A).trace
      _ = ((A * A * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (A * A * B)).trace := rot1 _ _
      _ = (A * A * A * A * B).trace := by simp only [Matrix.mul_assoc]
  have o1c : (A * B * A * A * A).trace = (A * A * A * A * B).trace := by
    calc (A * B * A * A * A).trace
      _ = ((A * B) * (A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * A) * (A * B)).trace := rot1 _ _
      _ = (A * A * A * A * B).trace := by simp only [Matrix.mul_assoc]
  have o1d : (B * A * A * A * A).trace = (A * A * A * A * B).trace := by
    calc (B * A * A * A * A).trace = (B * (A * A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * A * A * A * B).trace := rot1 _ _
  -- Orbit of A B^4 (5 words)
  have o2a : (B * A * B * B * B).trace = (A * B * B * B * B).trace := by
    calc (B * A * B * B * B).trace = (B * (A * B * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * B * B * B).trace := rot1 _ _
  have o2b : (B * B * A * B * B).trace = (A * B * B * B * B).trace := by
    calc (B * B * A * B * B).trace
      _ = ((B * B) * (A * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B * B) * (B * B)).trace := rot1 _ _
      _ = (A * B * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o2c : (B * B * B * A * B).trace = (A * B * B * B * B).trace := by
    calc (B * B * B * A * B).trace
      _ = ((B * B * B) * (A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B) * (B * B * B)).trace := rot1 _ _
      _ = (A * B * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o2d : (B * B * B * B * A).trace = (A * B * B * B * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  -- Orbit of A^3 B^2 (5 words)
  have o3a : (A * A * B * B * A).trace = (A * A * A * B * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o3b : (A * B * B * A * A).trace = (A * A * A * B * B).trace := by
    calc (A * B * B * A * A).trace
      _ = ((A * B * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (A * B * B)).trace := rot1 _ _
      _ = (A * A * A * B * B).trace := by simp only [Matrix.mul_assoc]
  have o3c : (B * B * A * A * A).trace = (A * A * A * B * B).trace := by
    calc (B * B * A * A * A).trace
      _ = ((B * B) * (A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * A) * (B * B)).trace := rot1 _ _
      _ = (A * A * A * B * B).trace := by simp only [Matrix.mul_assoc]
  have o3d : (B * A * A * A * B).trace = (A * A * A * B * B).trace := by
    calc (B * A * A * A * B).trace = (B * (A * A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * A * B) * B).trace := rot1 _ _
  -- Orbit of A^2 B^3 (5 words)
  have o4a : (A * B * B * B * A).trace = (A * A * B * B * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o4b : (B * B * B * A * A).trace = (A * A * B * B * B).trace := by
    calc (B * B * B * A * A).trace
      _ = ((B * B * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (B * B * B)).trace := rot1 _ _
      _ = (A * A * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o4c : (B * B * A * A * B).trace = (A * A * B * B * B).trace := by
    calc (B * B * A * A * B).trace
      _ = ((B * B) * (A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B) * (B * B)).trace := rot1 _ _
      _ = (A * A * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o4d : (B * A * A * B * B).trace = (A * A * B * B * B).trace := by
    calc (B * A * A * B * B).trace = (B * (A * A * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B * B) * B).trace := rot1 _ _
  -- Orbit of A^2 B A B (5 words)
  have o5a : (A * B * A * B * A).trace = (A * A * B * A * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o5b : (B * A * B * A * A).trace = (A * A * B * A * B).trace := by
    calc (B * A * B * A * A).trace
      _ = ((B * A * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (B * A * B)).trace := rot1 _ _
      _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
  have o5c : (A * B * A * A * B).trace = (A * A * B * A * B).trace := by
    calc (A * B * A * A * B).trace
      _ = ((A * B) * (A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B) * (A * B)).trace := rot1 _ _
      _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
  have o5d : (B * A * A * B * A).trace = (A * A * B * A * B).trace := by
    calc (B * A * A * B * A).trace = (B * (A * A * B * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B * A) * B).trace := rot1 _ _
      _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
  -- Orbit of A B^2 A B (5 words)
  have o6a : (B * B * A * B * A).trace = (A * B * B * A * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o6b : (B * A * B * A * B).trace = (A * B * B * A * B).trace := by
    calc (B * A * B * A * B).trace
      _ = ((B * A * B) * (A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B) * (B * A * B)).trace := rot1 _ _
      _ = (A * B * B * A * B).trace := by simp only [Matrix.mul_assoc]
  have o6c : (A * B * A * B * B).trace = (A * B * B * A * B).trace := by
    calc (A * B * A * B * B).trace = ((A * B * A * B) * B).trace := rfl
      _ = (B * (A * B * A * B)).trace := rot1 _ _
      _ = (B * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * B * A * B).trace := o6b
  have o6d : (B * A * B * B * A).trace = (A * B * B * A * B).trace := by
    calc (B * A * B * B * A).trace = (B * (A * B * B * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B * B * A) * B).trace := rot1 _ _
  have hexp : (A + B) * (A + B) * (A + B) * (A + B) * (A + B) =
      A * A * A * A * A + A * A * A * A * B + A * A * A * B * A + A * A * A * B * B +
      A * A * B * A * A + A * A * B * A * B + A * A * B * B * A + A * A * B * B * B +
      A * B * A * A * A + A * B * A * A * B + A * B * A * B * A + A * B * A * B * B +
      A * B * B * A * A + A * B * B * A * B + A * B * B * B * A + A * B * B * B * B +
      B * A * A * A * A + B * A * A * A * B + B * A * A * B * A + B * A * A * B * B +
      B * A * B * A * A + B * A * B * A * B + B * A * B * B * A + B * A * B * B * B +
      B * B * A * A * A + B * B * A * A * B + B * B * A * B * A + B * B * A * B * B +
      B * B * B * A * A + B * B * B * A * B + B * B * B * B * A + B * B * B * B * B := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, o1a, o1b, o1c, o1d, o2a, o2b, o2c, o2d, o3a, o3b, o3c, o3d,
    o4a, o4b, o4c, o4d, o5a, o5b, o5c, o5d, o6a, o6b, o6c, o6d]
  ring

/-- Exact eigenbasis trace formula: `Re Tr(A^r B^s) = ∑_{i, j} |W_{i,j}|^2 λ_i^r μ_j^s`. -/
lemma re_trace_psdPow_mul {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (r s : ℝ) :
    let W : Matrix n n ℂ :=
      (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
    Complex.re ((psdPow hA r * psdPow hB s).trace) =
      ∑ i : n, ∑ j : n,
        (((W i j).re ^ 2 + (W i j).im ^ 2) *
          ((hA.isHermitian.eigenvalues i) ^ r * (hB.isHermitian.eigenvalues j) ^ s)) := by
  intro W
  set U := hA.isHermitian.eigenvectorUnitary
  set V := hB.isHermitian.eigenvectorUnitary
  set dA : n → ℂ := fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ)
  set dB : n → ℂ := fun j => (((hB.isHermitian.eigenvalues j) ^ s : ℝ) : ℂ)
  have hcyc : (psdPow hA r * psdPow hB s).trace =
      (diagonal dA * W * diagonal dB * Wᴴ).trace := by
    unfold psdPow
    calc ((U : Matrix n n ℂ) * diagonal dA * (star U : Matrix n n ℂ) *
            ((V : Matrix n n ℂ) * diagonal dB * (star V : Matrix n n ℂ))).trace
        = ((U : Matrix n n ℂ) * (diagonal dA * W * diagonal dB *
          (star V : Matrix n n ℂ))).trace := by
          simp only [U, V, W, Matrix.mul_assoc]
      _ = ((diagonal dA * W * diagonal dB * (star V : Matrix n n ℂ)) * (U : Matrix n n ℂ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (diagonal dA * W * diagonal dB * Wᴴ).trace := by
          have hWh : Wᴴ = (star V : Matrix n n ℂ) * (U : Matrix n n ℂ) := by
            simp only [W, U, V, Matrix.conjTranspose_mul]
            have h1 : (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ =
                (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
              change ((hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = _
              exact Matrix.conjTranspose_conjTranspose _
            rw [h1]; rfl
          rw [hWh]; simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hmul_entry : ∀ i j, (diagonal dA * W * diagonal dB) i j = dA i * W i j * dB j := by
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hmul_entry,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dA, dB, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Unconditional Eigenbasis AM-GM Inequality:**
For ALL complex PSD `A, B : Matrix n n ℂ` and ALL `r, s > 0`:
`2 Re Tr(A^{(r+s)/2} B^{(r+s)/2}) ≤ Re Tr(A^r B^s + A^s B^r)`. -/
theorem re_trace_psdPow_amgm {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    2 * Complex.re ((psdPow hA ((r + s) / 2) * psdPow hB ((r + s) / 2)).trace) ≤
      Complex.re ((psdPow hA r * psdPow hB s + psdPow hA s * psdPow hB r).trace) := by
  rw [Matrix.trace_add, Complex.add_re, re_trace_psdPow_mul hA hB r s,
    re_trace_psdPow_mul hA hB s r, re_trace_psdPow_mul hA hB ((r + s) / 2) ((r + s) / 2)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set lam := hA.isHermitian.eigenvalues i
  set mu := hB.isHermitian.eigenvalues j
  have hlam : 0 ≤ lam := posSemidef_eigenvalues_nonneg hA i
  have hmu : 0 ≤ mu := posSemidef_eigenvalues_nonneg hB j
  have hr2 : 0 < r / 2 := half_pos hr
  have hs2 : 0 < s / 2 := half_pos hs
  have hlam_add : lam ^ (r / 2) * lam ^ (s / 2) = lam ^ ((r + s) / 2) := by
    by_cases h0 : lam = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hs2.ne',
        Real.zero_rpow (half_pos (add_pos hr hs)).ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hlam (Ne.symm h0)), ← add_div]
  have hmu_add : mu ^ (r / 2) * mu ^ (s / 2) = mu ^ ((r + s) / 2) := by
    by_cases h0 : mu = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hs2.ne',
        Real.zero_rpow (half_pos (add_pos hr hs)).ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hmu (Ne.symm h0)), ← add_div]
  have hlam_r : lam ^ (r / 2) * lam ^ (r / 2) = lam ^ r := by
    by_cases h0 : lam = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hlam (Ne.symm h0)), add_halves]
  have hlam_s : lam ^ (s / 2) * lam ^ (s / 2) = lam ^ s := by
    by_cases h0 : lam = 0
    · rw [h0, Real.zero_rpow hs2.ne', Real.zero_rpow hs.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hlam (Ne.symm h0)), add_halves]
  have hmu_r : mu ^ (r / 2) * mu ^ (r / 2) = mu ^ r := by
    by_cases h0 : mu = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hmu (Ne.symm h0)), add_halves]
  have hmu_s : mu ^ (s / 2) * mu ^ (s / 2) = mu ^ s := by
    by_cases h0 : mu = 0
    · rw [h0, Real.zero_rpow hs2.ne', Real.zero_rpow hs.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hmu (Ne.symm h0)), add_halves]
  have hscalar : 2 * (lam ^ ((r + s) / 2) * mu ^ ((r + s) / 2)) ≤
      lam ^ r * mu ^ s + lam ^ s * mu ^ r := by
    have hsq : 0 ≤ (lam ^ (r / 2) * mu ^ (s / 2) - lam ^ (s / 2) * mu ^ (r / 2)) ^ 2 :=
      sq_nonneg _
    have hexp : (lam ^ (r / 2) * mu ^ (s / 2) - lam ^ (s / 2) * mu ^ (r / 2)) ^ 2 =
        (lam ^ (r / 2) * lam ^ (r / 2)) * (mu ^ (s / 2) * mu ^ (s / 2))
        + (lam ^ (s / 2) * lam ^ (s / 2)) * (mu ^ (r / 2) * mu ^ (r / 2))
        - 2 * ((lam ^ (r / 2) * lam ^ (s / 2)) * (mu ^ (r / 2) * mu ^ (s / 2))) := by ring
    rw [hlam_r, hlam_s, hmu_r, hmu_s, hlam_add, hmu_add] at hexp
    linarith
  have hw : 0 ≤ (((star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j).re ^ 2 +
      (((star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j).im ^ 2 := by positivity
  nlinarith

/-- **Unconditional Frobenius Cauchy–Schwarz (`q = 2`):**
For ALL complex PSD `A, B`, `Re Tr((A^{1/2} B A^{1/2})^2) = Re Tr(A B A B) ≤ Re Tr(A^2 B^2)`. -/
theorem re_trace_abab_le_a2b2 {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let X := psdSqrt hA * B * psdSqrt hA
    Complex.re ((X * X).trace) = Complex.re ((A * B * A * B).trace) ∧
    Complex.re ((A * B * A * B).trace) ≤ Complex.re ((A * A * B * B).trace) := by
  intro X
  have hAh : Aᴴ = A := hA.isHermitian
  have hBh : Bᴴ = B := hB.isHermitian
  have hAs2 : psdSqrt hA * psdSqrt hA = A := psdSqrt_mul_self hA
  have hXeq : (X * X).trace = (A * B * A * B).trace := by
    calc (X * X).trace
        = ((psdSqrt hA * B * (psdSqrt hA * psdSqrt hA) * B) * psdSqrt hA).trace := by
          simp only [X, Matrix.mul_assoc]
      _ = (psdSqrt hA * (psdSqrt hA * B * (psdSqrt hA * psdSqrt hA) * B)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((psdSqrt hA * psdSqrt hA) * B * (psdSqrt hA * psdSqrt hA) * B).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A * B * A * B).trace := by rw [hAs2]
  have hle : Complex.re ((A * B * A * B).trace) ≤ Complex.re ((A * A * B * B).trace) := by
    have hdiff : 0 ≤ frobSqC (A * B - B * A) := frobSqC_nonneg _
    have hexp : ((A * B - B * A)ᴴ * (A * B - B * A)).trace =
        2 * (A * A * B * B).trace - 2 * (A * B * A * B).trace := by
      have h1 : ((A * B)ᴴ * (A * B)).trace = (A * A * B * B).trace := by
        calc ((A * B)ᴴ * (A * B)).trace = (B * (A * A * B)).trace := by
              simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
          _ = ((A * A * B) * B).trace := Matrix.trace_mul_comm _ _
      have h2 : ((B * A)ᴴ * (B * A)).trace = (A * A * B * B).trace := by
        calc ((B * A)ᴴ * (B * A)).trace = (A * (B * B * A)).trace := by
              simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
          _ = ((A * A) * (B * B)).trace := by
              calc (A * (B * B * A)).trace
                _ = ((A * (B * B)) * A).trace := by simp only [Matrix.mul_assoc]
                _ = (A * (A * (B * B))).trace := Matrix.trace_mul_comm _ _
                _ = ((A * A) * (B * B)).trace := by simp only [Matrix.mul_assoc]
          _ = (A * A * B * B).trace := by simp only [Matrix.mul_assoc]
      have h3 : ((A * B)ᴴ * (B * A)).trace = (A * B * A * B).trace := by
        calc ((A * B)ᴴ * (B * A)).trace = (B * (A * B * A)).trace := by
              simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
          _ = ((A * B * A) * B).trace := Matrix.trace_mul_comm _ _
      have h4 : ((B * A)ᴴ * (A * B)).trace = (A * B * A * B).trace := by
        simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
      have hmul : (A * B - B * A)ᴴ * (A * B - B * A) =
          (A * B)ᴴ * (A * B) - (A * B)ᴴ * (B * A) - (B * A)ᴴ * (A * B) + (B * A)ᴴ * (B * A) := by
        simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
        abel
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h1, h2, h3, h4]
      ring
    simp only [frobSqC, hexp, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat] at hdiff
    linarith
  exact ⟨congrArg Complex.re hXeq, hle⟩

/-- **Unconditional Theorem 2(3) Word Inequality at `p = 4` (ZERO Araki–Lieb–Thirring needed!):**
For ALL complex PSD `A, B : Matrix n n ℂ`:
`Re Tr((A + B)^4) ≥ Re Tr(A^4) + Re Tr(B^4) + 14 Re Tr((A^{1/2} B A^{1/2})^2)`. -/
theorem word_ineq_p4_unconditional {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let X := psdSqrt hA * B * psdSqrt hA
    Complex.re ((A * A * A * A).trace) + Complex.re ((B * B * B * B).trace)
      + 14 * Complex.re ((X * X).trace) ≤
      Complex.re (((A + B) * (A + B) * (A + B) * (A + B)).trace) := by
  intro X
  have hexp := congrArg Complex.re (trace_add_pow_four A B)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hexp
  have hamgm := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_three hA, psdPow_one hB, psdPow_one hA, psdPow_three hB,
    show ((3 : ℝ) + 1) / 2 = 2 by norm_num, psdPow_two hA, psdPow_two hB] at hamgm
  simp only [Matrix.mul_assoc] at hamgm ⊢
  obtain ⟨hXeq, hcs⟩ := re_trace_abab_le_a2b2 hA hB
  simp only [X, Matrix.mul_assoc] at hXeq hcs hexp hamgm ⊢
  linarith

/-- **Unconditional Singular-Valid `p = 5` Separated-Word Frobenius Factorization:**
For ALL complex PSD `A, B : Matrix n n ℂ` (including singular / rank-deficient matrices!),
letting `X = A^{1/2} B A^{1/2}`:
`2 Re Tr(X^{5/2}) ≤ Re Tr(A^2 B A B + A B^2 A B)`. -/
theorem p5_separated_word_factorization {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let hX := psdSqrt_conj_posSemidef hA hB
    2 * Complex.re ((psdPow hX (5 / 2)).trace) ≤
      Complex.re ((A * A * B * A * B + A * B * B * A * B).trace) := by
  intro hX
  set X := psdSqrt hA * B * psdSqrt hA
  rw [psdPow_five_half hX]
  set As := psdSqrt hA
  set Bs := psdSqrt hB
  have hAsh : Asᴴ = As := psdSqrt_isHermitian hA
  have hBsh : Bsᴴ = Bs := psdSqrt_isHermitian hB
  have hAs2 : As * As = A := psdSqrt_mul_self hA
  have hBs2 : Bs * Bs = B := psdSqrt_mul_self hB
  have hAh : Aᴴ = A := hA.isHermitian
  have hBh : Bᴴ = B := hB.isHermitian
  have hXh : Xᴴ = X := hX.isHermitian
  set Z := As * Bs
  have hZeqY : Zᴴ * Z = Bs * A * Bs := by
    calc Zᴴ * Z = Bs * ((As * As) * Bs) := by simp [Z, Matrix.conjTranspose_mul, hAsh, hBsh,
      Matrix.mul_assoc]
      _ = Bs * A * Bs := by rw [hAs2, Matrix.mul_assoc]
  have hZeqX : Z * Zᴴ = X := by
    calc Z * Zᴴ = As * (Bs * Bs) * As := by simp [Z, Matrix.conjTranspose_mul, hAsh, hBsh,
      Matrix.mul_assoc]
      _ = X := by rw [hBs2]
  set hY : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
  set Y := Zᴴ * Z
  set Ys := psdSqrt hY
  have hYsh : Ysᴴ = Ys := psdSqrt_isHermitian hY
  have hYs_psd : Ys.PosSemidef := psdSqrt_posSemidef hY
  have hYs2 : Ys * Ys = Y := psdSqrt_mul_self hY
  obtain ⟨W, hWZ, hWR, _, _⟩ := polar_partial_isometry Z
  change W * Z = Ys at hWZ
  change Wᴴ * Ys = Z at hWR
  set U0 := Wᴴ
  have hU0_Ys : U0 * Ys = Z := hWR
  have hU0h_Z : U0ᴴ * Z = Ys := by simpa [U0] using hWZ
  have hU0hU0_Ys : U0ᴴ * U0 * Ys = Ys := by
    calc U0ᴴ * U0 * Ys = U0ᴴ * (U0 * Ys) := by rw [Matrix.mul_assoc]
      _ = U0ᴴ * Z := by rw [hU0_Ys]
      _ = Ys := hU0h_Z
  have hU0hU0_Y : U0ᴴ * U0 * Y = Y := by
    calc U0ᴴ * U0 * Y = (U0ᴴ * U0 * Ys) * Ys := by rw [← hYs2]; simp only [Matrix.mul_assoc]
      _ = Y := by rw [hU0hU0_Ys, hYs2]
  have hU0_Y_U0h : U0 * Y * U0ᴴ = X := by
    calc U0 * Y * U0ᴴ = (U0 * Ys) * (U0 * Ys)ᴴ := by
          rw [← hYs2]; simp [Matrix.conjTranspose_mul, hYsh, Matrix.mul_assoc]
      _ = Z * Zᴴ := by rw [hU0_Ys]
      _ = X := hZeqX
  -- Identify X^{1/2} = U0 * Ys * U0ᴴ via uniqueness of PSD square root!
  have hXs_eq : psdSqrt hX = U0 * Ys * U0ᴴ := by
    have hRHS_psd : (U0 * Ys * U0ᴴ).PosSemidef := by
      have := hYs_psd.conjTranspose_mul_mul_same U0ᴴ
      simpa using this
    refine psd_sq_eq_imp_eq (psdSqrt_posSemidef hX) hRHS_psd ?_
    rw [psdSqrt_mul_self hX]
    calc X = U0 * Y * U0ᴴ := hU0_Y_U0h.symm
      _ = U0 * Ys * (U0ᴴ * U0 * Ys) * U0ᴴ := by rw [hU0hU0_Ys, ← hYs2]; simp only [Matrix.mul_assoc]
      _ = (U0 * Ys * U0ᴴ) * (U0 * Ys * U0ᴴ) := by simp only [Matrix.mul_assoc]
  -- Define M1 = X * As and M2 = Bs * Y * U0ᴴ
  set M1 := X * As
  set M2 := Bs * Y * U0ᴴ
  have hM1_sq : frobSqC M1ᴴ = Complex.re ((A * A * B * A * B).trace) := by
    have hAsAAs : As * A * As = A * A := by
      calc As * A * As = As * (As * As) * As := by rw [hAs2]
        _ = (As * As) * (As * As) := by simp only [Matrix.mul_assoc]
        _ = A * A := by rw [hAs2]
    have htr : ((M1ᴴ)ᴴ * M1ᴴ).trace = (A * A * B * A * B).trace := by
      calc ((M1ᴴ)ᴴ * M1ᴴ).trace = (X * As * (As * X)).trace := by
            simp [M1, Matrix.conjTranspose_mul, hAsh, hXh, Matrix.mul_assoc]
        _ = (As * B * (As * A * As) * B * As).trace := by
            rw [← hAs2]; simp only [X, As, Matrix.mul_assoc]
        _ = (As * B * (A * A) * B * As).trace := by
            rw [hAsAAs]
        _ = (As * (As * (B * A * A * B))).trace := by
            calc (As * B * (A * A) * B * As).trace
                = ((As * (B * A * A * B)) * As).trace := by simp only [Matrix.mul_assoc]
              _ = (As * (As * (B * A * A * B))).trace := Matrix.trace_mul_comm _ _
        _ = ((A * B) * (A * A * B)).trace := by
            rw [← Matrix.mul_assoc As As, hAs2]; simp only [Matrix.mul_assoc]
        _ = ((A * A * B) * (A * B)).trace := Matrix.trace_mul_comm _ _
        _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
    simp only [frobSqC]; rw [htr]
  have hM2_sq : frobSqC M2 = Complex.re ((A * B * B * A * B).trace) := by
    have hYh : Yᴴ = Y := hY.isHermitian
    have hBsBBs : Bs * B * Bs = B * B := by
      calc Bs * B * Bs = Bs * (Bs * Bs) * Bs := by rw [hBs2]
        _ = (Bs * Bs) * (Bs * Bs) := by simp only [Matrix.mul_assoc]
        _ = B * B := by rw [hBs2]
    have htr : (M2ᴴ * M2).trace = (A * B * B * A * B).trace := by
      calc (M2ᴴ * M2).trace = ((U0 * Y * Bs) * (Bs * Y * U0ᴴ)).trace := by
            simp [M2, Matrix.conjTranspose_mul, hBsh, hYh, Matrix.mul_assoc]
        _ = (U0 * (Y * (Bs * Bs) * Y * U0ᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Y * B * Y * U0ᴴ) * U0).trace := by rw [hBs2, Matrix.trace_mul_comm]
        _ = (Y * B * (U0ᴴ * U0 * Y)).trace := by
            calc ((Y * B * Y * U0ᴴ) * U0).trace = ((Y * B) * ((Y * U0ᴴ) * U0)).trace := by
                  simp only [Matrix.mul_assoc]
              _ = (((Y * U0ᴴ) * U0) * (Y * B)).trace := Matrix.trace_mul_comm _ _
              _ = (Y * (U0ᴴ * U0 * Y) * B).trace := by simp only [Matrix.mul_assoc]
              _ = (B * (Y * (U0ᴴ * U0 * Y))).trace := Matrix.trace_mul_comm _ _
              _ = ((B * Y) * (U0ᴴ * U0 * Y)).trace := by simp only [Matrix.mul_assoc]
              _ = ((U0ᴴ * U0 * Y) * (B * Y)).trace := Matrix.trace_mul_comm _ _
              _ = (Y * B * (U0ᴴ * U0 * Y)).trace := by
                  rw [hU0hU0_Y]
                  calc (Y * (B * Y)).trace = ((Y * B) * Y).trace := by simp only [Matrix.mul_assoc]
                    _ = (Y * B * Y).trace := rfl
        _ = (Y * B * Y).trace := by rw [hU0hU0_Y]
        _ = (Bs * A * (Bs * B * Bs) * A * Bs).trace := by
            simp only [Y, hZeqY, Matrix.mul_assoc]
        _ = (Bs * A * (B * B) * A * Bs).trace := by rw [hBsBBs]
        _ = (Bs * (Bs * (A * B * B * A))).trace := by
            calc (Bs * A * (B * B) * A * Bs).trace
                = ((Bs * (A * B * B * A)) * Bs).trace := by simp only [Matrix.mul_assoc]
              _ = (Bs * (Bs * (A * B * B * A))).trace := Matrix.trace_mul_comm _ _
        _ = (B * (A * B * B * A)).trace := by rw [← Matrix.mul_assoc Bs Bs, hBs2]
        _ = ((A * B * B * A) * B).trace := Matrix.trace_mul_comm _ _
    simp only [frobSqC]; rw [htr]
  have hM12 : frobInnerC M1ᴴ M2 = Complex.re ((X * X * psdSqrt hX).trace) := by
    have htr : ((M1ᴴ)ᴴ * M2).trace = (X * X * psdSqrt hX).trace := by
      calc ((M1ᴴ)ᴴ * M2).trace = (X * (As * Bs) * Y * U0ᴴ).trace := by
            simp only [M1, M2, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (X * (U0 * Ys) * Y * U0ᴴ).trace := by rw [show As * Bs = Z from rfl, ← hU0_Ys]
        _ = (X * U0 * Ys * (U0ᴴ * U0 * Y) * U0ᴴ).trace := by
            rw [hU0hU0_Y]; simp only [Matrix.mul_assoc]
        _ = (X * (U0 * Ys * U0ᴴ) * (U0 * Y * U0ᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * psdSqrt hX * X).trace := by rw [← hXs_eq, hU0_Y_U0h]
        _ = (X * (X * psdSqrt hX)).trace := Matrix.trace_mul_comm _ _
        _ = (X * X * psdSqrt hX).trace := by simp only [Matrix.mul_assoc]
    simp only [frobInnerC]; rw [htr]
  have hdiff : 0 ≤ frobSqC (M1ᴴ - M2) := frobSqC_nonneg _
  have hexp : frobSqC (M1ᴴ - M2) = frobSqC M1ᴴ + frobSqC M2 - 2 * frobInnerC M1ᴴ M2 := by
    have htr : ((M1ᴴ - M2)ᴴ * (M1ᴴ - M2)).trace =
        ((M1ᴴ)ᴴ * M1ᴴ).trace + (M2ᴴ * M2).trace - ((M1ᴴ)ᴴ * M2).trace - (M2ᴴ * M1ᴴ).trace := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.trace_sub]
      ring
    have hconj : Complex.re ((M2ᴴ * M1ᴴ).trace) = Complex.re (((M1ᴴ)ᴴ * M2).trace) := by
      have hstar : (M2ᴴ * M1ᴴ)ᴴ = (M1ᴴ)ᴴ * M2 := by
        simp [Matrix.conjTranspose_mul]
      have hst : ((M2ᴴ * M1ᴴ).trace) = star (((M1ᴴ)ᴴ * M2).trace) := by
        rw [← hstar, Matrix.trace_conjTranspose, star_star]
      have := congrArg Complex.re hst
      simpa using this
    simp only [frobSqC, frobInnerC, htr, Complex.add_re, Complex.sub_re, hconj]
    ring
  rw [hexp, hM1_sq, hM2_sq, hM12] at hdiff
  rw [Matrix.trace_add, Complex.add_re]
  linarith

/-- Clean named `Prop` hypothesis for the classical Araki–Lieb–Thirring (1990) trace inequality
`Tr((A^{1/2} B A^{1/2})^q) ≤ Tr(A^q B^q)` for `q ≥ 1`. Not an axiom! -/
def ArakiLiebThirring (q : ℝ) (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) : Prop :=
  Complex.re ((psdPow (psdSqrt_conj_posSemidef hA hB) q).trace) ≤
    Complex.re ((psdPow hA q * psdPow hB q).trace)

/-- **Theorem 2(3) Word Inequality at `p = 3`** (unconditional algebra + ALT at `q = 3/2`):
`Re Tr((A + B)^3) ≥ Re Tr(A^3) + Re Tr(B^3) + 6 Re Tr((A^{1/2} B A^{1/2})^{3/2})`. -/
theorem word_ineq_p3 {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hALT : ArakiLiebThirring (3 / 2) A B hA hB) :
    Complex.re ((A * A * A).trace) + Complex.re ((B * B * B).trace)
      + 6 * Complex.re ((psdPow (psdSqrt_conj_posSemidef hA hB) (3 / 2)).trace) ≤
      Complex.re (((A + B) * (A + B) * (A + B)).trace) := by
  have hexp := congrArg Complex.re (trace_add_pow_three A B)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hexp
  have hamgm := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_two hA, psdPow_one hB, psdPow_one hA, psdPow_two hB,
    show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num] at hamgm
  simp only [Matrix.mul_assoc] at hamgm hexp ⊢
  unfold ArakiLiebThirring at hALT
  linarith

/-- **Theorem 2(3) Word Inequality at `p = 5`** (unconditional algebra + singular-valid Frobenius
factorization + ALT at `q = 5/2`):
`Re Tr((A + B)^5) ≥ Re Tr(A^5) + Re Tr(B^5) + 30 Re Tr((A^{1/2} B A^{1/2})^{5/2})`. -/
theorem word_ineq_p5 {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hALT : ArakiLiebThirring (5 / 2) A B hA hB) :
    Complex.re ((A * A * A * A * A).trace) + Complex.re ((B * B * B * B * B).trace)
      + 30 * Complex.re ((psdPow (psdSqrt_conj_posSemidef hA hB) (5 / 2)).trace) ≤
      Complex.re (((A + B) * (A + B) * (A + B) * (A + B) * (A + B)).trace) := by
  have hexp := congrArg Complex.re (trace_add_pow_five A B)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hexp
  have hamgm1 := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_four hA, psdPow_one hB, psdPow_one hA, psdPow_four hB,
    show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num] at hamgm1
  have hamgm2 := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
  rw [psdPow_three hA, psdPow_two hB, psdPow_two hA, psdPow_three hB,
    show ((3 : ℝ) + 2) / 2 = 5 / 2 by norm_num] at hamgm2
  have hsep := p5_separated_word_factorization hA hB
  simp only [Matrix.mul_assoc] at hamgm1 hamgm2 hsep hexp ⊢
  unfold ArakiLiebThirring at hALT
  linarith

end GeneralMatrix

end MI09.Upper

end

end Papers.mi09_schatten_p_triangle
