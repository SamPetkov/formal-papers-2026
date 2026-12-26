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
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# MI-09 (Bourin–Zhang Problem 7.14 / Zhang Problem 1.17):
# Module 2 — Fixed-Dimension All-`p` Lower Bounds, Strict Parity Monotonicity (Theorem 3C),
# and Analytic Dimension-3 Pitchfork Bifurcation (Theorem 3E)

## Prior-Art Attribution (Explicit, Honest Framing)
* **Yi Yu (NYU)** (`doi:10.5281/zenodo.24658455`, Nov 29, 2026) proved the tighter universal
  Frobenius bound `c_2^{sym} ≤ 1.047488... < 419/400`, exact `n = 4` quartic `C_4`, and
  rational `n = 4, 6` `m = 2` Frobenius witnesses.
* **Carptopus** (`doi:10.5281/zenodo.23395582`, Oct 15, 2026) established the balanced
  block-PSD cone equivalence (Prop. 2.1) and `p`-dependent beats of `L_p` on `(1, 2)`
  using growing dimensions `n(p)` and `m(p)`.
* **Hernandez** (Dec 1, 2026) established the exact `n = 2` constants for all `p` and the
  `n ≥ 3` lower bound `L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p}`.
* **T. Zhang** (`arXiv:2603.01046` Prob. 1.17) and **J.-C. Bourin & T. Zhang**
  (`arXiv:2610.30538` Prob. 7.14) formulated the canonical arithmetic symmetric modulus problem.

## Genuinely Novel Results Formalized Unconditionally in This Module (ZERO External Hypotheses!)
1. **Theorem 3C Part 1 (`mi09_thm3C_dim5_beats_hernandez`):** At FIXED dimension `n = 5` and
   FIXED `m = 2` real matrices, an explicit pair `(A₁, A₂) : Matrix (Fin 5) (Fin 5) ℂ` strictly
   beats Hernandez's `L_p` for EVERY finite `p ∈ (1, ∞)`.
2. **Theorem 3C Part 2 (`mi09_thm3C_parity_strict_mono`):** Complete strict parity
   monotonicity `K_p^{(n+2)} > K_p^{(n)}` for EVERY `n ≥ 3` and EVERY `p ∈ (1, ∞)`
   (compactness on `stdSimplex`, base cases `K_p^{(3)} > 1` and
   `K_p^{(4)} > 1`, unified elimination of `v*_0 = 0 ∨ v*_{n-2} = 0`, and closed-form
   tail-padding perturbation).
3. **Theorem 3E (`mi09_thm3E_pitchfork_unique_threshold`,
`mi09_thm3E_dim3_beats_hernandez_all_lt_pstar`,
   `mi09_thm3E_dim3_witness_p_five_fourths`):** Full analytic proof
   that the `n = 3, m = 2` rank-1 pitchfork bifurcation function `g(p)` has a UNIQUE root
   `p_* ∈ (1.4154, 1.4155)` on `(1, ∞)`, is strictly positive on `(1, p_*)` and strictly negative
   on `(p_*, ∞)`, yielding strict beats of `L_p` in `n = 3, m = 2` for ALL `p ∈ (1, p_*)`, plus
   an explicit concrete `3 × 3` rank-1 witness at `p = 5/4`.
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix Real

namespace MI09.Lower

/-! ## Part 1: Canonical PSD Square Root, Symmetric Modulus, Schatten-`p`, & Diagonal Spectrum -/

section CanonicalMatrixTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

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

/-- Canonical PSD square root via spectral decomposition. -/
noncomputable def psdSqrt {H : Matrix n n ℂ} (hH : H.PosSemidef) : Matrix n n ℂ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (star hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

lemma psdSqrt_posSemidef {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    (psdSqrt hH).PosSemidef :=
  conj_diag_posSemidef_real _ _ fun _ => Real.sqrt_nonneg _

lemma psdSqrt_mul_self {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    psdSqrt hH * psdSqrt hH = H := by
  unfold psdSqrt
  rw [conj_diag_mul]
  have hd : diagonal (fun i =>
      ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : ℂ) *
      ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : ℂ)) =
      diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (posSemidef_eigenvalues_nonneg hH i)]
  rw [hd]
  exact (psd_spectral hH).symm

omit [DecidableEq n] in
/-- Uniqueness of PSD square roots: `A ≥ 0, B ≥ 0, A^2 = B^2 ⇒ A = B`. -/
theorem psd_sq_eq_imp_eq {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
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

lemma psdSqrt_eq_of_sq {H S : Matrix n n ℂ} (hH : H.PosSemidef) (hS : S.PosSemidef)
    (hsq : S * S = H) : psdSqrt hH = S :=
  psd_sq_eq_imp_eq (psdSqrt_posSemidef hH) hS (by rw [psdSqrt_mul_self hH, hsq])

/-- Canonical arithmetic symmetric modulus `S(A) = (1/2) (|A| + |A^*|)`. -/
noncomputable def symModulus (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self A) +
    psdSqrt (Matrix.posSemidef_self_mul_conjTranspose A))

lemma symModulus_posSemidef (A : Matrix n n ℂ) : (symModulus A).PosSemidef := by
  unfold symModulus
  have hsum := (psdSqrt_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)).add
    (psdSqrt_posSemidef (Matrix.posSemidef_self_mul_conjTranspose A))
  have hsmul := hsum.smul (a := (1 / 2 : ℝ)) (by norm_num)
  have hEq : (1 / 2 : ℂ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self A) +
      psdSqrt (Matrix.posSemidef_self_mul_conjTranspose A)) =
      (1 / 2 : ℝ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self A) +
      psdSqrt (Matrix.posSemidef_self_mul_conjTranspose A)) := by
    ext i j; simp [Complex.real_smul]; ring
  rw [hEq]
  exact hsmul

lemma symModulus_add_posSemidef (A₁ A₂ : Matrix n n ℂ) :
    (symModulus A₁ + symModulus A₂).PosSemidef :=
  (symModulus_posSemidef A₁).add (symModulus_posSemidef A₂)

/-- Schatten-`p` norm `p`-th power `‖H‖_p^p = ∑ i, (λ_i(H))^p` for complex PSD `H`. -/
noncomputable def schattenPPow {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  ∑ i : n, (hH.isHermitian.eigenvalues i) ^ p

/-- Schatten-`p` norm `‖H‖_p = (∑ i, (λ_i(H))^p)^{1/p}` for complex PSD `H`. -/
noncomputable def schattenP {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  (schattenPPow hH p) ^ (1 / p)

lemma schattenPPow_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenPPow hH p :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (posSemidef_eigenvalues_nonneg hH i) p

lemma schattenP_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenP hH p :=
  Real.rpow_nonneg (schattenPPow_nonneg hH p) _

omit [Fintype n] in
/-- Real-diagonal complex matrix with nonnegative entries is PSD. -/
lemma diagonal_ofReal_posSemidef {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.le_def.mpr ⟨by simp [hd i], by simp⟩

/-- **Canonical Diagonal Schatten-`p` Formula:** For any real-diagonal complex PSD matrix
`H = diagonal (ofReal ∘ d)` with `d i ≥ 0`, `‖H‖_p^p = ∑ i, (d i)^p` for EVERY real `p`! -/
theorem schattenPPow_diagonal {H : Matrix n n ℂ} (hH : H.PosSemidef) {d : n → ℝ}
    (hHeq : H = Matrix.diagonal (fun i => (d i : ℂ))) (p : ℝ) :
    schattenPPow hH p = ∑ i : n, (d i) ^ p := by
  set U := hH.isHermitian.eigenvectorUnitary
  set eig := hH.isHermitian.eigenvalues
  set Λ : Matrix n n ℂ := Matrix.diagonal (fun i => (eig i : ℂ))
  have hUhU : (star U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hspec : H = (U : Matrix n n ℂ) * Λ * (star U : Matrix n n ℂ) := psd_spectral hH
  have hchar : (Matrix.diagonal (fun i => (d i : ℂ))).charpoly = Λ.charpoly := by
    calc (Matrix.diagonal (fun i => (d i : ℂ))).charpoly
        = H.charpoly := by rw [← hHeq]
      _ = (((U : Matrix n n ℂ) * Λ) * (star U : Matrix n n ℂ)).charpoly := by rw [hspec]
      _ = ((star U : Matrix n n ℂ) * ((U : Matrix n n ℂ) *
        Λ)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * Λ).charpoly := by rw [Matrix.mul_assoc]
      _ = Λ.charpoly := by rw [hUhU, Matrix.one_mul]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hchar
  have hne_d : (∏ i : n, (Polynomial.X - Polynomial.C (d i : ℂ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)).ne_zero
  have hne_e : (∏ i : n, (Polynomial.X - Polynomial.C (eig i : ℂ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)).ne_zero
  have hroots := congrArg Polynomial.roots hchar
  rw [Polynomial.roots_prod _ _ hne_d, Polynomial.roots_prod _ _ hne_e] at hroots
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  have hpow := congrArg (fun m : Multiset ℝ => (m.map (fun x => x ^ p)).sum) hre
  simp only [Multiset.map_map, Function.comp_def] at hpow
  unfold schattenPPow
  exact hpow.symm

/-- Real rank-1 outer product `u v^T` embedded in `Matrix n n ℂ`. -/
def realRank1 (u v : n → ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ((u i * v j : ℝ) : ℂ)

omit [Fintype n] [DecidableEq n] in
lemma realRank1_conjTranspose (u v : n → ℝ) :
    (realRank1 u v)ᴴ = realRank1 v u := by
  ext i j
  simp [realRank1, Matrix.conjTranspose_apply, mul_comm]

omit [DecidableEq n] in
lemma realRank1_mul (u₁ v₁ u₂ v₂ : n → ℝ) :
    realRank1 u₁ v₁ * realRank1 u₂ v₂ =
      ((∑ k : n, v₁ k * u₂ k : ℝ) : ℂ) • realRank1 u₁ v₂ := by
  ext i j
  simp only [realRank1, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [Fintype n] [DecidableEq n] in
lemma realRank1_self_posSemidef (u : n → ℝ) : (realRank1 u u).PosSemidef := by
  refine ⟨realRank1_conjTranspose u u, fun x => ?_⟩
  have hval : (x.sum fun i xi => x.sum fun j xj => star xi * realRank1 u u i j * xj) =
      star (x.sum fun i xi => (u i : ℂ) * xi) * (x.sum fun j xj => (u j : ℂ) * xj) := by
    simp only [Finsupp.sum, realRank1, Matrix.of_apply, star_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; simp [star_mul']; ring
  rw [hval]
  exact star_mul_self_nonneg _

/-- Exact symmetric modulus of a sum of two orthogonal balanced real rank-1 components:
if `u₁ ⊥ u₂`, `v₁ ⊥ v₂`, `‖u₁‖² = ‖v₁‖²`, and `‖u₂‖² = ‖v₂‖²`, then for
`A = realRank1 u₁ v₁ + realRank1 u₂ v₂`,
`symModulus A = (1/2) • (realRank1 v₁ v₁ + realRank1 v₂ v₂ + realRank1 u₁ u₁ + realRank1 u₂ u₂)`! -/
lemma symModulus_orth_pair {u₁ v₁ u₂ v₂ : n → ℝ}
    (hu_orth : ∑ k : n, u₁ k * u₂ k = 0)
    (hv_orth : ∑ k : n, v₁ k * v₂ k = 0)
    (h1 : ∑ k : n, u₁ k * u₁ k = ∑ k : n, v₁ k * v₁ k)
    (h2 : ∑ k : n, u₂ k * u₂ k = ∑ k : n, v₂ k * v₂ k) :
    symModulus (realRank1 u₁ v₁ + realRank1 u₂ v₂) =
      (1 / 2 : ℂ) • (realRank1 v₁ v₁ + realRank1 v₂ v₂ +
        realRank1 u₁ u₁ + realRank1 u₂ u₂) := by
  set A := realRank1 u₁ v₁ + realRank1 u₂ v₂
  have hu_orth' : ∑ k : n, u₂ k * u₁ k = 0 := by
    rw [← hu_orth]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hv_orth' : ∑ k : n, v₂ k * v₁ k = 0 := by
    rw [← hv_orth]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hR_psd : (realRank1 v₁ v₁ + realRank1 v₂ v₂).PosSemidef :=
    (realRank1_self_posSemidef v₁).add (realRank1_self_posSemidef v₂)
  have hL_psd : (realRank1 u₁ u₁ + realRank1 u₂ u₂).PosSemidef :=
    (realRank1_self_posSemidef u₁).add (realRank1_self_posSemidef u₂)
  have hR_sq : (realRank1 v₁ v₁ + realRank1 v₂ v₂) * (realRank1 v₁ v₁ + realRank1 v₂ v₂) =
      Aᴴ * A := by
    have hAh : Aᴴ = realRank1 v₁ u₁ + realRank1 v₂ u₂ := by
      simp [A, Matrix.conjTranspose_add, realRank1_conjTranspose]
    rw [hAh, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [realRank1_mul, hu_orth, hu_orth', hv_orth, hv_orth', h1, h2,
      Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  have hL_sq : (realRank1 u₁ u₁ + realRank1 u₂ u₂) * (realRank1 u₁ u₁ + realRank1 u₂ u₂) =
      A * Aᴴ := by
    have hAh : Aᴴ = realRank1 v₁ u₁ + realRank1 v₂ u₂ := by
      simp [A, Matrix.conjTranspose_add, realRank1_conjTranspose]
    rw [hAh, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [realRank1_mul, hu_orth, hu_orth', hv_orth, hv_orth', h1, h2,
      Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  unfold symModulus
  rw [psdSqrt_eq_of_sq (Matrix.posSemidef_conjTranspose_mul_self A) hR_psd hR_sq,
      psdSqrt_eq_of_sq (Matrix.posSemidef_self_mul_conjTranspose A) hL_psd hL_sq,
      ← add_assoc]

end CanonicalMatrixTheory

/-! ## Part 2: Elementary `rpow` Perturbation Lemma & Theorem 3C Part 1 (Fixed `n = 5, m = 2`) -/

section TailPaddingAndDim5

/-- Tangent lower bound for convex `t ↦ t^p` (`p ≥ 1`, `c > 0`, `h ≥ 0`):
`c^p + p * c^{p-1} * h ≤ (c + h)^p`. -/
lemma rpow_add_ge_linear {p c h : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hh : 0 ≤ h) :
    c ^ p + p * c ^ (p - 1) * h ≤ (c + h) ^ p := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  · have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc c (c + h)) :=
      fun x hx => (Real.continuousAt_rpow_const x p (Or.inl
        (lt_of_lt_of_le hc hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo c (c + h), HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hc hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ p)
      (fun x => p * x ^ (p - 1)) (by linarith : c < c + h) hcont hderiv
    have hξ_ge : c ^ (p - 1) ≤ ξ ^ (p - 1) :=
      Real.rpow_le_rpow hc.le hξ.1.le (by linarith)
    have heq : (c + h) ^ p - c ^ p = p * ξ ^ (p - 1) * h := by
      have hne : (c + h) - c ≠ 0 := by linarith
      rw [eq_div_iff hne] at hslope; linarith
    have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_ge (by linarith : 0 ≤
      p)) hhpos.le
    linarith

/-- MVT upper bound for convex `t ↦ t^p` (`p ≥ 1`, `v > 0`, `h ≥ 0`):
`(v + h)^p - v^p ≤ p * (v + h)^{p-1} * h`. -/
lemma rpow_add_sub_le_linear {p v h : ℝ} (hp : 1 ≤ p) (hv : 0 < v) (hh : 0 ≤ h) :
    (v + h) ^ p - v ^ p ≤ p * (v + h) ^ (p - 1) * h := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  · have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc v (v + h)) :=
      fun x hx => (Real.continuousAt_rpow_const x p (Or.inl
        (lt_of_lt_of_le hv hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo v (v + h), HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hv hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ p)
      (fun x => p * x ^ (p - 1)) (by linarith : v < v + h) hcont hderiv
    have hξ_le : ξ ^ (p - 1) ≤ (v + h) ^ (p - 1) :=
      Real.rpow_le_rpow (lt_trans hv hξ.1).le hξ.2.le (by linarith)
    have heq : (v + h) ^ p - v ^ p = p * ξ ^ (p - 1) * h := by
      have hne : (v + h) - v ≠ 0 := by linarith
      rw [eq_div_iff hne] at hslope; linarith
    have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le (by linarith : 0 ≤
      p)) hhpos.le
    linarith

/-- **Universal Explicit-`δ` Tail-Padding Increment Lemma** (ZERO `Filter.Tendsto`!):
For ANY `p > 1`, `M > 0`, `v0 > 0`, `c0 > 0`, there exist explicit `t > 0` and `δ > 0` such that
`M * (2 * (t^2 * δ)^p + 2 * ((v0 + δ)^p - v0^p)) < 2 * (t * δ)^p + 2 * ((c0 + t * δ)^p - c0^p)`. -/
lemma tail_pad_strict_gt {p M v0 c0 : ℝ} (hp : 1 < p) (hM : 0 < M) (hv0 : 0 < v0) (hc0 : 0 < c0) :
    ∃ t δ : ℝ, 0 < t ∧ 0 < δ ∧
      M * (2 * (t ^ 2 * δ) ^ p + 2 * ((v0 + δ) ^ p - v0 ^ p)) <
        2 * (t * δ) ^ p + 2 * ((c0 + t * δ) ^ p - c0 ^ p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  set t : ℝ := 2 * M * (v0 / c0) ^ (p - 1)
  have ht : 0 < t := mul_pos (mul_pos (by norm_num) hM) (Real.rpow_pos_of_pos (div_pos hv0 hc0) _)
  set r32 : ℝ := (3 / 2 : ℝ) ^ (1 / (p - 1))
  have hr32_gt : 1 < r32 := by
    have : (1 : ℝ) ^ (1 / (p - 1)) < (3 / 2 : ℝ) ^ (1 / (p - 1)) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (one_div_pos.mpr hp1)
    simpa [r32] using this
  set δ1 : ℝ := v0 * (r32 - 1)
  have hδ1 : 0 < δ1 := mul_pos hv0 (by linarith)
  set δ2 : ℝ := (p * v0 ^ (p - 1) / (4 * t ^ (2 * p))) ^ (1 / (p - 1))
  have ht2p : 0 < t ^ (2 * p) := Real.rpow_pos_of_pos ht _
  have hv0p1 : 0 < v0 ^ (p - 1) := Real.rpow_pos_of_pos hv0 _
  have hδ2 : 0 < δ2 := Real.rpow_pos_of_pos (div_pos (mul_pos hp0 hv0p1)
    (mul_pos (by norm_num) ht2p)) _
  set δ : ℝ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  refine ⟨t, δ, ht, hδ, ?_⟩
  -- 1. Lower bound on numerator increment: ≥ 2 * (2 * M * p * v0^{p-1} * δ)
  have hnum_ge : 2 * (2 * M * p * v0 ^ (p - 1) * δ) ≤
      2 * (t * δ) ^ p + 2 * ((c0 + t * δ) ^ p - c0 ^ p) := by
    have htan := rpow_add_ge_linear hp.le hc0 (mul_pos ht hδ).le
    have hct : c0 ^ (p - 1) * t = 2 * M * v0 ^ (p - 1) := by
      simp only [t]
      rw [Real.div_rpow hv0.le hc0.le]
      have hcp : c0 ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
      field_simp [hcp]
    have hlin : 2 * M * p * v0 ^ (p - 1) * δ ≤ (c0 + t * δ) ^ p - c0 ^ p := by
      have : p * c0 ^ (p - 1) * (t * δ) = 2 * M * p * v0 ^ (p - 1) * δ := by
        calc p * c0 ^ (p - 1) * (t * δ) = p * (c0 ^ (p - 1) * t) * δ := by ring
          _ = p * (2 * M * v0 ^ (p - 1)) * δ := by rw [hct]
          _ = 2 * M * p * v0 ^ (p - 1) * δ := by ring
      linarith
    have htd : 0 ≤ (t * δ) ^ p := Real.rpow_nonneg (mul_pos ht hδ).le p
    linarith
  -- 2. Upper bound on (v0 + δ)^p - v0^p ≤ (3/2) * p * v0^{p-1} * δ
  have hden1 : (v0 + δ) ^ p - v0 ^ p ≤ (3 / 2 : ℝ) * p * v0 ^ (p - 1) * δ := by
    have hmvt := rpow_add_sub_le_linear hp.le hv0 hδ.le
    have hle1 : v0 + δ ≤ v0 * r32 := by
      have : δ ≤ δ1 := min_le_left _ _
      simp only [δ1] at this; linarith
    have hpow : (v0 + δ) ^ (p - 1) ≤ (3 / 2 : ℝ) * v0 ^ (p - 1) := by
      calc (v0 + δ) ^ (p - 1)
          ≤ (v0 * r32) ^ (p - 1) := Real.rpow_le_rpow (by linarith) hle1 hp1.le
        _ = v0 ^ (p - 1) * r32 ^ (p - 1) := Real.mul_rpow hv0.le (by linarith)
        _ = v0 ^ (p - 1) * (3 / 2 : ℝ) := by
            rw [show r32 ^ (p - 1) = 3 / 2 by
              simp only [r32]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp1.ne',
                Real.rpow_one]]
        _ = (3 / 2 : ℝ) * v0 ^ (p - 1) := by ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hp0.le) hδ.le
    linarith
  -- 3. Upper bound on (t^2 * δ)^p ≤ (1/4) * p * v0^{p-1} * δ
  have hden2 : (t ^ 2 * δ) ^ p ≤ (1 / 4 : ℝ) * p * v0 ^ (p - 1) * δ := by
    have hle2 : δ ^ (p - 1) ≤ p * v0 ^ (p - 1) / (4 * t ^ (2 * p)) := by
      calc δ ^ (p - 1) ≤ δ2 ^ (p - 1) := Real.rpow_le_rpow hδ.le (min_le_right _ _) hp1.le
        _ = p * v0 ^ (p - 1) / (4 * t ^ (2 * p)) := by
            simp only [δ2]
            rw [← Real.rpow_mul (div_nonneg (mul_nonneg hp0.le hv0p1.le)
              (mul_nonneg (by norm_num) ht2p.le)),
                one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hrew : (t ^ 2 * δ) ^ p = t ^ (2 * p) * δ ^ (p - 1) * δ := by
      rw [Real.mul_rpow (sq_nonneg t) hδ.le,
          show (t ^ 2) ^ p = t ^ (2 * p) by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num,
          show δ ^ p = δ ^ (p - 1) * δ by
            rw [← Real.rpow_add_one hδ.ne', sub_add_cancel]]
      ring
    rw [hrew]
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 ht2p.le) hδ.le
    have hsimp : t ^ (2 * p) * (p * v0 ^ (p - 1) / (4 * t ^ (2 * p))) * δ =
        (1 / 4 : ℝ) * p * v0 ^ (p - 1) * δ := by
      field_simp [ht2p.ne']
    linarith
  -- 4. Combine: M * (2*(1/4 + 3/2)*...) = (7/2)*M*p*v0^{p-1}*δ < 4*M*p*v0^{p-1}*δ
  have hpos : 0 < M * p * v0 ^ (p - 1) * δ := mul_pos (mul_pos (mul_pos hM hp0) hv0p1) hδ
  have hden_tot : M * (2 * (t ^ 2 * δ) ^ p + 2 * ((v0 + δ) ^ p - v0 ^ p)) ≤
      (7 / 2 : ℝ) * (M * p * v0 ^ (p - 1) * δ) := by
    have hsum : 2 * (t ^ 2 * δ) ^ p + 2 * ((v0 + δ) ^ p - v0 ^ p) ≤
        (7 / 2 : ℝ) * (p * v0 ^ (p - 1) * δ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hM.le
    linarith
  linarith

/-- Hernandez's `n ≥ 3` symmetric lower bound `p`-th power: `L_p^p = 2^{(p-3)/2} + 2^{-(p+1)/2}`. -/
noncomputable def hernandezLPPow (p : ℝ) : ℝ :=
  (2 : ℝ) ^ ((p - 3) / 2) + (2 : ℝ) ^ (-(p + 1) / 2)

/-- Hernandez's `n ≥ 3` symmetric lower bound `L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p}`. -/
noncomputable def hernandezLP (p : ℝ) : ℝ :=
  (hernandezLPPow p) ^ (1 / p)

lemma hernandezLP_pow_pos (p : ℝ) : 0 < hernandezLPPow p :=
  add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Hernandez's `L_p^p > 1` for every `p > 1` (by AM-GM on `x = 2^{(p-1)/2} > 1`). -/
lemma hernandezLP_pow_gt_one {p : ℝ} (hp : 1 < p) : 1 < hernandezLPPow p := by
  set x : ℝ := (2 : ℝ) ^ ((p - 1) / 2)
  have hx1 : 1 < x := by
    have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((p - 1) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [x] using this
  have hrew : hernandezLPPow p = (x + x⁻¹) / 2 := by
    unfold hernandezLPPow
    have h1 : (2 : ℝ) ^ ((p - 3) / 2) = x / 2 := by
      simp only [x]
      rw [show (p - 3) / 2 = (p - 1) / 2 - 1 by ring, Real.rpow_sub (by norm_num), Real.rpow_one]
    have h2 : (2 : ℝ) ^ (-(p + 1) / 2) = x⁻¹ / 2 := by
      simp only [x]
      rw [show -(p + 1) / 2 = -((p - 1) / 2) - 1 by ring, Real.rpow_sub (by norm_num),
          Real.rpow_one, Real.rpow_neg (by norm_num)]
    rw [h1, h2]; ring
  rw [hrew]
  have hxpos : 0 < x := by linarith
  have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul : 2 * x < x ^ 2 + 1 := by linarith
  have hdiv : 2 < x + x⁻¹ := by
    have h1 : 2 < (x ^ 2 + 1) / x := (lt_div_iff₀ hxpos).mpr hmul
    have h2 : (x ^ 2 + 1) / x = x + x⁻¹ := by field_simp [hxpos.ne']
    linarith
  linarith

/-- Exact `n = 3` balance identity at `a = 2^{(1 - 1/p)/2}`:
`2 a^p + (2 a)^p = L_p^p * (2 (a^2)^p + 2^p)`. -/
lemma hernandez_balance_eq {p : ℝ} (hp : 0 < p) :
    let a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
    2 * a ^ p + (2 * a) ^ p = hernandezLPPow p * (2 * (a ^ 2) ^ p + (2 : ℝ) ^ p) := by
  intro a
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hap : a ^ p = (2 : ℝ) ^ ((p - 1) / 2) := by
    simp only [a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; field_simp [hp.ne']
  have ha2p : (a ^ 2) ^ p = (2 : ℝ) ^ (p - 1) := by
    rw [show (a ^ 2) ^ p = (a ^ p) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha0, ← Real.rpow_natCast (a ^ p) 2,
          ← Real.rpow_mul ha0, mul_comm]]
    rw [hap, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hden : 2 * (a ^ 2) ^ p + (2 : ℝ) ^ p = (2 : ℝ) ^ (p + 1) := by
    rw [ha2p, show (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p by
      rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 1 + (p - 1) ≠ 0)]
      · congr 1; ring]
    rw [show (2 : ℝ) ^ p + (2 : ℝ) ^ p = (2 : ℝ) ^ p * 2 by ring,
        ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hden, Real.mul_rpow (by norm_num) ha0, hap]
  unfold hernandezLPPow
  rw [add_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have he1 : (p - 3) / 2 + (p + 1) = p + (p - 1) / 2 := by ring
  have he2 : -(p + 1) / 2 + (p + 1) = 1 + (p - 1) / 2 := by ring
  rw [he1, he2, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring

/-- Explicit `5 × 5` two-matrix witness `(wit5A1, wit5A2)` for Theorem 3C (`m = 2`, ALL `p > 1`). -/
noncomputable def wit5U1p (t δ : ℝ) : Fin 5 → ℝ := ![t * Real.sqrt δ, 0, 0, Real.sqrt δ, 0]
/-- Auxiliary def `wit5U1m`. -/
noncomputable def wit5U1m (t δ : ℝ) : Fin 5 → ℝ := ![t * Real.sqrt δ, 0, 0, -Real.sqrt δ, 0]
/-- Auxiliary def `wit5V1p`. -/
noncomputable def wit5V1p (t δ : ℝ) : Fin 5 → ℝ := ![0, Real.sqrt δ, 0, 0, t * Real.sqrt δ]
/-- Auxiliary def `wit5V1m`. -/
noncomputable def wit5V1m (t δ : ℝ) : Fin 5 → ℝ := ![0, Real.sqrt δ, 0, 0, -t * Real.sqrt δ]
/-- Auxiliary def `wit5U2p`. -/
def wit5U2p (a : ℝ) : Fin 5 → ℝ := ![0, a, 1, 0, 0]
/-- Auxiliary def `wit5U2m`. -/
def wit5U2m (a : ℝ) : Fin 5 → ℝ := ![0, a, -1, 0, 0]
/-- Auxiliary def `wit5V2p`. -/
def wit5V2p (a : ℝ) : Fin 5 → ℝ := ![0, 0, 1, a, 0]
/-- Auxiliary def `wit5V2m`. -/
def wit5V2m (a : ℝ) : Fin 5 → ℝ := ![0, 0, 1, -a, 0]

/-- Auxiliary def `wit5A1`. -/
noncomputable def wit5A1 (a t δ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  realRank1 (wit5U1p t δ) (wit5V1p t δ) + realRank1 (wit5U2p a) (wit5V2p a)

/-- Auxiliary def `wit5A2`. -/
noncomputable def wit5A2 (a t δ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  realRank1 (wit5U1m t δ) (wit5V1m t δ) + realRank1 (wit5U2m a) (wit5V2m a)

lemma wit5_sum_symModulus {a t δ : ℝ} (hδ : 0 ≤ δ) :
    symModulus (wit5A1 a t δ) + symModulus (wit5A2 a t δ) =
      Matrix.diagonal (fun i : Fin 5 => ((![t ^ 2 * δ, a ^ 2 + δ, 2, a ^ 2 + δ,
        t ^ 2 * δ] i : ℝ) : ℂ)) := by
  have hS1 : symModulus (wit5A1 a t δ) =
      (1 / 2 : ℂ) • (realRank1 (wit5V1p t δ) (wit5V1p t δ) + realRank1 (wit5V2p a) (wit5V2p a) +
        realRank1 (wit5U1p t δ) (wit5U1p t δ) + realRank1 (wit5U2p a) (wit5U2p a)) := by
    apply symModulus_orth_pair
    · simp [Fin.sum_univ_five, wit5U1p, wit5U2p]
    · simp [Fin.sum_univ_five, wit5V1p, wit5V2p]
    · simp [Fin.sum_univ_five, wit5U1p, wit5V1p]; ring
    · simp [Fin.sum_univ_five, wit5U2p, wit5V2p]; ring
  have hS2 : symModulus (wit5A2 a t δ) =
      (1 / 2 : ℂ) • (realRank1 (wit5V1m t δ) (wit5V1m t δ) + realRank1 (wit5V2m a) (wit5V2m a) +
        realRank1 (wit5U1m t δ) (wit5U1m t δ) + realRank1 (wit5U2m a) (wit5U2m a)) := by
    apply symModulus_orth_pair
    · simp [Fin.sum_univ_five, wit5U1m, wit5U2m]
    · simp [Fin.sum_univ_five, wit5V1m, wit5V2m]
    · simp [Fin.sum_univ_five, wit5U1m, wit5V1m]; ring
    · simp [Fin.sum_univ_five, wit5U2m, wit5V2m]; ring
  rw [hS1, hS2]
  have hsqC : ((Real.sqrt δ : ℝ) : ℂ) ^ 2 = (δ : ℂ) := by exact_mod_cast Real.sq_sqrt hδ
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realRank1, wit5U1p, wit5U1m, wit5V1p, wit5V1m, wit5U2p, wit5U2m, wit5V2p,
      wit5V2m] <;>
    ring_nf <;> rw [hsqC]
  ring

lemma wit5_sum_eq {a t δ : ℝ} (hδ : 0 ≤ δ) :
    wit5A1 a t δ + wit5A2 a t δ = Matrix.of ![
      ![0, ((2 * (t * δ) : ℝ) : ℂ), 0, 0, 0],
      ![0, 0, ((2 * a : ℝ) : ℂ), 0, 0],
      ![0, 0, 0, ((2 * a : ℝ) : ℂ), 0],
      ![0, 0, 0, 0, ((2 * (t * δ) : ℝ) : ℂ)],
      ![0, 0, 0, 0, 0]] := by
  have hsqC : ((Real.sqrt δ : ℝ) : ℂ) ^ 2 = (δ : ℂ) := by exact_mod_cast Real.sq_sqrt hδ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wit5A1, wit5A2, realRank1, wit5U1p, wit5U1m, wit5V1p, wit5V1m,
      wit5U2p, wit5U2m, wit5V2p, wit5V2m] <;>
    ring_nf <;> rw [hsqC]
  ring

lemma wit5_symModulus_sum {a t δ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    symModulus (wit5A1 a t δ + wit5A2 a t δ) =
      Matrix.diagonal (fun i : Fin 5 => ((![t * δ, a + t * δ, 2 * a, a + t * δ,
        t * δ] i : ℝ) : ℂ)) := by
  set S := wit5A1 a t δ + wit5A2 a t δ
  have hS_eq := wit5_sum_eq (a := a) (t := t) hδ
  set dR : Fin 5 → ℝ := ![0, 2 * (t * δ), 2 * a, 2 * a, 2 * (t * δ)]
  set dL : Fin 5 → ℝ := ![2 * (t * δ), 2 * a, 2 * a, 2 * (t * δ), 0]
  have hdR_nn : ∀ i, 0 ≤ dR i := by
    intro i; fin_cases i <;> simp only [dR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity
  have hdL_nn : ∀ i, 0 ≤ dL i := by
    intro i; fin_cases i <;> simp only [dL, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity
  have hR_sq : Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      Sᴴ * S := by
    change Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      (wit5A1 a t δ + wit5A2 a t δ)ᴴ * (wit5A1 a t δ + wit5A2 a t δ)
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_five, Matrix.mul_apply, dR, map_ofNat]
  have hL_sq : Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      S * Sᴴ := by
    change Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      (wit5A1 a t δ + wit5A2 a t δ) * (wit5A1 a t δ + wit5A2 a t δ)ᴴ
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_five, Matrix.mul_apply, dL, map_ofNat]
  unfold symModulus
  rw [psdSqrt_eq_of_sq (Matrix.posSemidef_conjTranspose_mul_self S)
        (diagonal_ofReal_posSemidef hdR_nn) hR_sq,
      psdSqrt_eq_of_sq (Matrix.posSemidef_self_mul_conjTranspose S)
        (diagonal_ofReal_posSemidef hdL_nn) hL_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dR, dL] <;> ring

/-- **Theorem 3C Part 1 (Unconditional Fixed `n = 5, m = 2` All-`p` Improvement Over Hernandez):**
For EVERY finite real `p ∈ (1, ∞)`, there exist TWO explicit real-valued `5 × 5` matrices
`A₁, A₂ : Matrix (Fin 5) (Fin 5) ℂ` whose canonical arithmetic symmetric modulus strictly beats
Hernandez's lower bound `L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p}`! -/
theorem mi09_thm3C_dim5_beats_hernandez {p : ℝ} (hp : 1 < p) :
    ∃ A1 A2 : Matrix (Fin 5) (Fin 5) ℂ,
      hernandezLP p * schattenP (symModulus_add_posSemidef A1 A2) p <
        schattenP (symModulus_posSemidef (A1 + A2)) p := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set M : ℝ := hernandezLPPow p
  have hM : 0 < M := hernandezLP_pow_pos p
  obtain ⟨t, δ, ht, hδ, hinc⟩ := tail_pad_strict_gt hp hM (sq_pos_of_pos ha) ha
  refine ⟨wit5A1 a t δ, wit5A2 a t δ, ?_⟩
  set hN := symModulus_posSemidef (wit5A1 a t δ + wit5A2 a t δ)
  set hD := symModulus_add_posSemidef (wit5A1 a t δ) (wit5A2 a t δ)
  have hN_val : schattenPPow hN p =
      2 * (t * δ) ^ p + 2 * (a + t * δ) ^ p + (2 * a) ^ p := by
    rw [schattenPPow_diagonal hN (wit5_symModulus_sum ha.le ht.le hδ.le) p]
    simp [Fin.sum_univ_five]; ring
  have hD_val : schattenPPow hD p =
      2 * (t ^ 2 * δ) ^ p + 2 * (a ^ 2 + δ) ^ p + (2 : ℝ) ^ p := by
    rw [schattenPPow_diagonal hD (wit5_sum_symModulus hδ.le) p]
    simp [Fin.sum_univ_five]; ring
  have hbal : 2 * a ^ p + (2 * a) ^ p = M * (2 * (a ^ 2) ^ p + (2 : ℝ) ^ p) :=
    hernandez_balance_eq hp0
  have hpow_lt : M * schattenPPow hD p < schattenPPow hN p := by
    rw [hN_val, hD_val]; linarith
  have hrpow := Real.rpow_lt_rpow (mul_nonneg hM.le (schattenPPow_nonneg hD p)) hpow_lt
    (one_div_pos.mpr hp0)
  rw [Real.mul_rpow hM.le (schattenPPow_nonneg hD p)] at hrpow
  exact hrpow

end TailPaddingAndDim5

/-! ## Part 3: Strict Parity Monotonicity `K_p^{(n+2)} > K_p^{(n)}` -/

section ParityMonotonicity

/-- Palindromic edge weight `c_j = √(v_j * v_{k+1-j})` for dimension `n = k + 3` (`v : Fin (k + 2) →
    ℝ`). -/
noncomputable def palinEdge (k : ℕ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) : ℝ :=
  Real.sqrt (v j * v j.rev)

/-- Palindromic numerator `N_{k+3}(p, v) = c_0^p + ∑_{j=0}^{k} (c_j + c_{j+1})^p + c_{k+1}^p`. -/
noncomputable def palinNum (k : ℕ) (p : ℝ) (v : Fin (k + 2) → ℝ) : ℝ :=
  (palinEdge k v 0) ^ p +
    (∑ j : Fin (k + 1), (palinEdge k v j.castSucc + palinEdge k v j.succ) ^ p) +
    (palinEdge k v (Fin.last (k + 1))) ^ p

/-- Palindromic denominator `D_{k+3}(p, v) = v_0^p + ∑_{j=0}^{k} (v_{j+1} + v_{k+1-j})^p + v_0^p`.
-/
noncomputable def palinDen (k : ℕ) (p : ℝ) (v : Fin (k + 2) → ℝ) : ℝ :=
  (v 0) ^ p +
    (∑ j : Fin (k + 1), (v j.succ + v j.castSucc.rev) ^ p) +
    (v 0) ^ p

/-- Supremum `p`-th power ratio `K_p^{(k+3)} ^ p` over the standard unit simplex. -/
noncomputable def Kpow (k : ℕ) (p : ℝ) : ℝ :=
  sSup ((fun v : Fin (k + 2) → ℝ => palinNum k p v / palinDen k p v) ''
    { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 })

/-- Palindromic weighted-shift supremum `K_p^{(k+3)} = (Kpow k p)^{1/p}` for dimension `n = k + 3`.
-/
noncomputable def Kval (k : ℕ) (p : ℝ) : ℝ :=
  (Kpow k p) ^ (1 / p)

lemma palinEdge_rev (k : ℕ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) :
    palinEdge k v j.rev = palinEdge k v j := by
  simp only [palinEdge, Fin.rev_rev, mul_comm]

lemma palinEdge_nonneg (k : ℕ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) :
    0 ≤ palinEdge k v j := Real.sqrt_nonneg _

lemma palinNum_nonneg (k : ℕ) (p : ℝ) (v : Fin (k + 2) → ℝ) :
    0 ≤ palinNum k p v := by
  unfold palinNum
  have h1 : 0 ≤ (palinEdge k v 0) ^ p := Real.rpow_nonneg (palinEdge_nonneg k v 0) p
  have h2 : 0 ≤ ∑ j : Fin (k + 1), (palinEdge k v j.castSucc + palinEdge k v j.succ) ^ p :=
    Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (add_nonneg (palinEdge_nonneg k v _) (palinEdge_nonneg k v _)) p
  have h3 : 0 ≤ (palinEdge k v (Fin.last (k + 1))) ^ p :=
    Real.rpow_nonneg (palinEdge_nonneg k v _) p
  linarith

lemma palinDen_pos {k : ℕ} {p : ℝ} {v : Fin (k + 2) → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : 0 < ∑ i, v i) : 0 < palinDen k p v := by
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin (k + 2))), 0 < v i := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin (k + 2), v i ≤ 0 := Finset.sum_nonpos fun i _ => hall i (Finset.mem_univ i)
    linarith
  unfold palinDen
  have h0_nn : 0 ≤ (v 0) ^ p := Real.rpow_nonneg (hv_nn 0) p
  have hs_nn : 0 ≤ ∑ j : Fin (k + 1), (v j.succ + v j.castSucc.rev) ^ p :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (add_nonneg (hv_nn _) (hv_nn _)) p
  cases i using Fin.cases with
  | zero =>
    have hpos : 0 < (v 0) ^ p := Real.rpow_pos_of_pos hi p
    linarith
  | succ j =>
    have hj_pos : 0 < (v j.succ + v j.castSucc.rev) ^ p :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hi (hv_nn _)) p
    have hle : (v j.succ + v j.castSucc.rev) ^ p ≤
        ∑ m : Fin (k + 1), (v m.succ + v m.castSucc.rev) ^ p :=
      Finset.single_le_sum
        (f := fun m : Fin (k + 1) => (v m.succ + v m.castSucc.rev) ^ p)
        (fun m _ => Real.rpow_nonneg (add_nonneg (hv_nn _) (hv_nn _)) p)
        (Finset.mem_univ j)
    linarith

lemma palinNum_scale {k : ℕ} {p c : ℝ} (hc : 0 < c) (v : Fin (k + 2) → ℝ) :
    palinNum k p (c • v) = c ^ p * palinNum k p v := by
  have hedge : ∀ j : Fin (k + 2), palinEdge k (c • v) j = c * palinEdge k v j := by
    intro j
    simp only [palinEdge, Pi.smul_apply, smul_eq_mul]
    rw [show c * v j * (c * v j.rev) = (c * c) * (v j * v j.rev) by ring,
        Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]
  unfold palinNum
  simp only [hedge, ← mul_add, Real.mul_rpow hc.le (palinEdge_nonneg k v _),
    Real.mul_rpow hc.le (add_nonneg (palinEdge_nonneg k v _) (palinEdge_nonneg k v _)),
    ← Finset.mul_sum]

lemma palinDen_scale {k : ℕ} {p c : ℝ} (hc : 0 < c) {v : Fin (k + 2) → ℝ} (hv_nn : ∀ i, 0 ≤ v i) :
    palinDen k p (c • v) = c ^ p * palinDen k p v := by
  unfold palinDen
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add,
    Real.mul_rpow hc.le (hv_nn 0),
    Real.mul_rpow hc.le (add_nonneg (hv_nn _) (hv_nn _)), ← Finset.mul_sum]

lemma ratio_scale_invariant {k : ℕ} {p c : ℝ} (hc : 0 < c) {v : Fin (k + 2) → ℝ} (hv_nn : ∀ i,
  0 ≤ v i) :
    palinNum k p (c • v) / palinDen k p (c • v) = palinNum k p v / palinDen k p v := by
  rw [palinNum_scale hc v, palinDen_scale hc hv_nn,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc p).ne']

lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hcont : Continuous (fun x => f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hcont

lemma palinNum_continuous {k : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (fun v : Fin (k + 2) → ℝ => palinNum k p v) := by
  have he : ∀ j : Fin (k + 2), Continuous (fun v : Fin (k + 2) → ℝ => palinEdge k v j) := fun j =>
    Real.continuous_sqrt.comp ((continuous_apply j).mul (continuous_apply j.rev))
  unfold palinNum
  refine ((Continuous.rpow_const (he 0) (fun _ => Or.inr hp.le)).add ?_).add
    (Continuous.rpow_const (he (Fin.last (k + 1))) (fun _ => Or.inr hp.le))
  exact continuous_finset_sum_real _ fun j _ =>
    Continuous.rpow_const ((he j.castSucc).add (he j.succ)) (fun _ => Or.inr hp.le)

lemma palinDen_continuous {k : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (fun v : Fin (k + 2) → ℝ => palinDen k p v) := by
  unfold palinDen
  refine ((Continuous.rpow_const (continuous_apply 0) (fun _ => Or.inr hp.le)).add ?_).add
    (Continuous.rpow_const (continuous_apply 0) (fun _ => Or.inr hp.le))
  exact continuous_finset_sum_real _ fun j _ =>
    Continuous.rpow_const ((continuous_apply j.succ).add (continuous_apply j.castSucc.rev))
      (fun _ => Or.inr hp.le)

/-- **Compactness / Existence of Maximizer on the Standard Simplex**:
For every `k ≥ 0` (`n = k + 3`) and `p > 0`, `Kpow k p` is attained on the unit simplex. -/
lemma exists_simplex_maximizer {k : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ vstar ∈ { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 },
      palinNum k p vstar / palinDen k p vstar = Kpow k p ∧
      ∀ v ∈ { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 },
        palinNum k p v / palinDen k p v ≤ Kpow k p := by
  set S : Set (Fin (k + 2) → ℝ) := { v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 }
  have hcomp : IsCompact S := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin (k + 2) => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed (⋂ i : Fin (k + 2), { v : Fin (k + 2) → ℝ | 0 ≤ v i }) :=
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { v : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), v i = 1 } :=
        isClosed_eq (continuous_finset_sum_real Finset.univ fun i _ => continuous_apply i)
          continuous_const
      convert h1.inter h2 using 1
      ext v; simp [S, Set.mem_iInter]
    · intro v hv i _
      exact ⟨hv.1 i, hv.2 ▸ Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)⟩
  have hne : S.Nonempty := by
    refine ⟨Pi.single 0 1, ?_, ?_⟩
    · intro i; by_cases hi : i = 0 <;> simp [hi]
    · simp
  have hcont : ContinuousOn (fun v : Fin (k + 2) → ℝ => palinNum k p v / palinDen k p v) S := by
    refine ContinuousOn.div (palinNum_continuous hp).continuousOn
      (palinDen_continuous hp).continuousOn ?_
    intro v hv
    exact (palinDen_pos hv.1 (by rw [hv.2]; norm_num)).ne'
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := hcomp.exists_isMaxOn hne hcont
  have hsup : Kpow k p = palinNum k p vstar / palinDen k p vstar := by
    unfold Kpow
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hvstar_max hv
    · refine le_csSup ?_ ⟨vstar, hvstar_mem, rfl⟩
      refine ⟨palinNum k p vstar / palinDen k p vstar, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hvstar_max hv
  exact ⟨vstar, hvstar_mem, hsup.symm, fun v hv => hsup ▸ hvstar_max hv⟩

/-- Any nonzero nonnegative vector `w` gives a lower bound `N(w)/D(w) ≤ Kpow k p` via normalization.
-/
lemma ratio_le_Kpow {k : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin (k + 2) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) :
    palinNum k p w / palinDen k p w ≤ Kpow k p := by
  obtain ⟨_, _, _, hmax⟩ := exists_simplex_maximizer (k := k) hp
  set S := ∑ i, w i
  set w' : Fin (k + 2) → ℝ := S⁻¹ • w
  have hw'_mem : w' ∈ { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 } := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hw_sum.le) (hw_nn i), ?_⟩
    simp only [w', S, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hw_sum.ne']
  have hinv := ratio_scale_invariant (inv_pos.mpr hw_sum) hw_nn (k := k) (p := p)
  rw [← hinv]
  exact hmax w' hw'_mem

/-- Base case `k = 0` (`n = 3`): `Kpow 0 p > 1` for every `p > 1` (since `Kpow 0 p ≥ L_p^p > 1`). -/
lemma Kpow_zero_gt_one {p : ℝ} (hp : 1 < p) : 1 < Kpow 0 p := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set w : Fin 2 → ℝ := ![a ^ 2, 1]
  have hw_nn : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i
    · simp only [w, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
    · simp [w]
  have hw_sum : 0 < ∑ i, w i := by
    simp only [w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity
  have hle := ratio_le_Kpow hp0 hw_nn hw_sum
  have hN : palinNum 0 p w = 2 * a ^ p + (2 * a) ^ p := by
    unfold palinNum palinEdge
    simp [w, Real.sqrt_sq ha.le]
    ring_nf
  have hD : palinDen 0 p w = 2 * (a ^ 2) ^ p + (2 : ℝ) ^ p := by
    unfold palinDen
    simp [w]
    norm_num; ring
  have hDpos : 0 < palinDen 0 p w := palinDen_pos hw_nn hw_sum
  have hbal : palinNum 0 p w / palinDen 0 p w = hernandezLPPow p := by
    rw [div_eq_iff hDpos.ne', hN, hD]
    exact hernandez_balance_eq hp0
  rw [hbal] at hle
  exact lt_of_lt_of_le (hernandezLP_pow_gt_one hp) hle

/-- Base case `k = 1` (`n = 4`): `Kpow 1 p > 1` for every `p > 1`.
Constructive explicit witness `w = (4δ, 1, δ)` with `δ = min (1/4) ((p / (2 * 4^p))^{1/(p-1)})`! -/
lemma Kpow_one_gt_one {p : ℝ} (hp : 1 < p) : 1 < Kpow 1 p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set δ : ℝ := min (1 / 4) ((p / (2 * (4 : ℝ) ^ p)) ^ (1 / (p - 1)))
  have h4p : 0 < (4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hδ : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hp0 (mul_pos
    (by norm_num) h4p)) _)
  set w : Fin 3 → ℝ := ![4 * δ, 1, δ]
  have hw_nn : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i <;> simp only [w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity
  have hw_sum : 0 < ∑ i, w i := by simp [w, Fin.sum_univ_three]; linarith
  have hle := ratio_le_Kpow hp0 hw_nn hw_sum
  have hN : palinNum 1 p w = 2 * (2 * δ) ^ p + 2 * (1 + 2 * δ) ^ p := by
    unfold palinNum palinEdge
    have hrt : Real.sqrt (4 * δ * δ) = 2 * δ := by
      rw [show 4 * δ * δ = (2 * δ) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
    have hrt' : Real.sqrt (δ * (4 * δ)) = 2 * δ := by
      rw [show δ * (4 * δ) = (2 * δ) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
    simp [Fin.sum_univ_succ, w, hrt, hrt']
    ring_nf
  have hD : palinDen 1 p w = 2 * (4 * δ) ^ p + 2 * (1 + δ) ^ p := by
    unfold palinDen
    simp [Fin.sum_univ_succ, w]
    ring_nf
  have hDpos : 0 < palinDen 1 p w := palinDen_pos hw_nn hw_sum
  -- Prove N > D: (1 + 2δ)^p - (1 + δ)^p ≥ p * (1 + δ)^{p-1} * δ ≥ p * δ > (p/2) * δ ≥ (4δ)^p!
  have hdiff_ge : p * δ ≤ (1 + 2 * δ) ^ p - (1 + δ) ^ p := by
    have htan := rpow_add_ge_linear hp.le (by linarith : 0 < 1 + δ) hδ.le
    have h1ge : (1 : ℝ) ≤ (1 + δ) ^ (p - 1) := Real.one_le_rpow (by linarith) hp1.le
    have hmul : p * 1 * δ ≤ p * (1 + δ) ^ (p - 1) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ge hp0.le) hδ.le
    rw [show (1 + δ) + δ = 1 + 2 * δ by ring] at htan
    linarith
  have h4δ_le : (4 * δ) ^ p ≤ (p / 2) * δ := by
    have hδ_le : δ ^ (p - 1) ≤ p / (2 * (4 : ℝ) ^ p) := by
      calc δ ^ (p - 1)
          ≤ ((p / (2 * (4 : ℝ) ^ p)) ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow hδ.le (min_le_right _ _) hp1.le
        _ = p / (2 * (4 : ℝ) ^ p) := by
            rw [← Real.rpow_mul (div_nonneg hp0.le (mul_nonneg (by norm_num) h4p.le)),
                one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hrew : (4 * δ) ^ p = (4 : ℝ) ^ p * δ ^ (p - 1) * δ := by
      rw [Real.mul_rpow (by norm_num) hδ.le,
          show δ ^ p = δ ^ (p - 1) * δ by rw [← Real.rpow_add_one hδ.ne', sub_add_cancel]]
      ring
    rw [hrew]
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le h4p.le) hδ.le
    have hsimp : (4 : ℝ) ^ p * (p / (2 * (4 : ℝ) ^ p)) * δ = (p / 2) * δ := by
      field_simp [h4p.ne']
    linarith
  have hNgtD : palinDen 1 p w < palinNum 1 p w := by
    rw [hN, hD]
    have h2δ : 0 ≤ (2 * δ) ^ p := Real.rpow_nonneg (by linarith) p
    have hpδ : 0 < p * δ := mul_pos hp0 hδ
    linarith
  have hgt1 : 1 < palinNum 1 p w / palinDen 1 p w := (one_lt_div hDpos).mpr hNgtD
  exact lt_of_lt_of_le hgt1 hle

/-- Tail-padding vector `padVec t δ v : Fin (k + 4) → ℝ` given by `(t^2 δ, v_0, ..., v_{k+1}, δ)`.
-/
def padVec {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) : Fin (k + 4) → ℝ :=
  Fin.cons (t ^ 2 * δ) (Fin.snoc v δ)

lemma padVec_zero {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) :
    padVec t δ v 0 = t ^ 2 * δ := by simp [padVec]

lemma padVec_last {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) :
    padVec t δ v (Fin.last (k + 3)) = δ := by
  have hlast : (Fin.last (k + 3) : Fin (k + 4)) = (Fin.last (k + 2)).succ := rfl
  rw [hlast, padVec, Fin.cons_succ, Fin.snoc_last]

lemma padVec_mid {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) :
    padVec t δ v j.castSucc.succ = v j := by
  simp [padVec, Fin.cons_succ, Fin.snoc_castSucc]

lemma padVec_nonneg {k : ℕ} {t δ : ℝ} (hδ : 0 ≤ δ) {v : Fin (k + 2) → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ padVec t δ v i := by
  intro i
  cases i using Fin.cases with
  | zero => rw [padVec_zero]; positivity
  | succ i' =>
    cases i' using Fin.lastCases with
    | last => rw [show (Fin.last (k + 2)).succ = Fin.last (k + 3) from rfl, padVec_last]; exact hδ
    | cast j => rw [padVec_mid]; exact hv j

/-- Exact `palinNum` identity under tail-padding `padVec t δ v`! -/
lemma palinNum_padVec {k : ℕ} {p t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (v : Fin (k + 2) → ℝ) :
    palinNum (k + 2) p (padVec t δ v) =
      palinNum k p v + 2 * (t * δ) ^ p + 2 * ((palinEdge k v 0 + t * δ) ^ p -
        (palinEdge k v 0) ^ p) := by
  have he0 : palinEdge (k + 2) (padVec t δ v) 0 = t * δ := by
    simp only [palinEdge, Fin.rev_zero, padVec_zero, padVec_last]
    rw [show t ^ 2 * δ * δ = (t * δ) ^ 2 by ring]; exact Real.sqrt_sq (mul_nonneg ht hδ)
  have heL : palinEdge (k + 2) (padVec t δ v) (Fin.last (k + 3)) = t * δ := by
    rw [show Fin.last (k + 3) = (0 : Fin (k + 4)).rev from rfl, palinEdge_rev]; exact he0
  have heMid : ∀ j : Fin (k + 2), palinEdge (k + 2) (padVec t δ v) j.castSucc.succ =
    palinEdge k v j := by
    intro j
    simp only [palinEdge]
    have hrev : j.castSucc.succ.rev = j.rev.castSucc.succ := by
      ext; simp [Fin.rev]; omega
    rw [hrev, padVec_mid, padVec_mid]
  unfold palinNum
  rw [he0, heL]
  -- Peel first term (j = 0) and last term (j = k + 2) from ∑ j : Fin (k + 3)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, he0]
  have hfirst : (1 : Fin (k + 4)) = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
  rw [hfirst, heMid 0]
  have hlast1 : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc =
    (Fin.last (k + 1)).castSucc.succ := by
    ext; simp
  have hlast2 : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by
    ext; simp
  rw [hlast1, hlast2, heMid (Fin.last (k + 1)), heL]
  have hmid_sum : ∑ x : Fin (k + 1),
      (palinEdge (k + 2) (padVec t δ v) x.castSucc.succ.castSucc +
        palinEdge (k + 2) (padVec t δ v) x.castSucc.succ.succ) ^ p =
      ∑ j : Fin (k + 1), (palinEdge k v j.castSucc + palinEdge k v j.succ) ^ p := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : j.castSucc.succ.castSucc = j.castSucc.castSucc.succ := by ext; simp
    have h2 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
    rw [h1, h2, heMid j.castSucc, heMid j.succ]
  rw [hmid_sum]
  have he_sym : palinEdge k v (Fin.last (k + 1)) = palinEdge k v 0 := by
    rw [show Fin.last (k + 1) = (0 : Fin (k + 2)).rev from rfl, palinEdge_rev]
  rw [he_sym]
  have hcomm : t * δ + palinEdge k v 0 = palinEdge k v 0 + t * δ := add_comm _ _
  rw [hcomm]; ring

/-- Exact `palinDen` identity under tail-padding `padVec t δ v`! -/
lemma palinDen_padVec {k : ℕ} {p t δ : ℝ} (v : Fin (k + 2) → ℝ) :
    palinDen (k + 2) p (padVec t δ v) =
      palinDen k p v + 2 * (t ^ 2 * δ) ^ p + 2 * ((v 0 + δ) ^ p - (v 0) ^ p) := by
  unfold palinDen
  rw [padVec_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0_s : (0 : Fin (k + 3)).succ = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
  have h0_r : (0 : Fin (k + 3)).castSucc.rev = Fin.last (k + 3) := by ext; simp [Fin.rev]
  rw [h0_s, h0_r, padVec_mid t δ v 0, padVec_last]
  have hL_s : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by ext; simp
  have hL_r : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc.rev =
    (0 : Fin (k + 2)).castSucc.succ := by
    ext; simp [Fin.rev]
  rw [hL_s, hL_r, padVec_last, padVec_mid t δ v 0]
  have hmid_sum : ∑ x : Fin (k + 1),
      (padVec t δ v x.castSucc.succ.succ + padVec t δ v x.castSucc.succ.castSucc.rev) ^ p =
      ∑ j : Fin (k + 1), (v j.succ + v j.castSucc.rev) ^ p := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
    have h2 : j.castSucc.succ.castSucc.rev = j.castSucc.rev.castSucc.succ := by
      ext; simp [Fin.rev]; omega
    rw [h1, h2, padVec_mid, padVec_mid]
  rw [hmid_sum, add_comm δ (v 0)]; ring

/-- Trimming operator `trimVec v : Fin (k + 2) → ℝ` taking the middle `k + 2` entries of `v : Fin (k
    + 4) → ℝ`. -/
def trimVec {k : ℕ} (v : Fin (k + 4) → ℝ) : Fin (k + 2) → ℝ :=
  fun j => v j.castSucc.succ

/-- Unified boundary reduction: whenever `v 0 = 0 ∨ v (Fin.last (k + 3)) = 0` (`n = k + 5`),
the trimmed vector `u = trimVec v` satisfies `palinNum (k + 2) p v = palinNum k p u`
and `palinDen k p u ≤ palinDen (k + 2) p v`! -/
lemma boundary_trim_reduction {k : ℕ} {p : ℝ} (hp : 0 < p) {v : Fin (k + 4) → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hbd : v 0 = 0 ∨ v (Fin.last (k + 3)) = 0) :
    palinNum (k + 2) p v = palinNum k p (trimVec v) ∧
    palinDen k p (trimVec v) ≤ palinDen (k + 2) p v := by
  have he0 : palinEdge (k + 2) v 0 = 0 := by
    simp only [palinEdge, Fin.rev_zero]
    rcases hbd with h0 | hL
    · rw [h0, zero_mul, Real.sqrt_zero]
    · rw [hL, mul_zero, Real.sqrt_zero]
  have heL : palinEdge (k + 2) v (Fin.last (k + 3)) = 0 := by
    rw [show Fin.last (k + 3) = (0 : Fin (k + 4)).rev from rfl, palinEdge_rev]; exact he0
  have heMid : ∀ j : Fin (k + 2), palinEdge (k + 2) v j.castSucc.succ =
    palinEdge k (trimVec v) j := by
    intro j
    simp only [palinEdge, trimVec]
    have hrev : j.castSucc.succ.rev = j.rev.castSucc.succ := by ext; simp [Fin.rev]; omega
    rw [hrev]
  constructor
  · unfold palinNum
    rw [he0, heL, Real.zero_rpow hp.ne', zero_add, add_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, he0, zero_add]
    have hfirst : (1 : Fin (k + 4)) = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
    have hlast1 : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc =
      (Fin.last (k + 1)).castSucc.succ := by
      ext; simp
    have hlast2 : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by ext; simp
    rw [hfirst, heMid 0, hlast1, hlast2, heMid (Fin.last (k + 1)), heL, add_zero]
    have hmid : ∑ x : Fin (k + 1),
        (palinEdge (k + 2) v x.castSucc.succ.castSucc +
          palinEdge (k + 2) v x.castSucc.succ.succ) ^ p =
        ∑ j : Fin (k + 1), (palinEdge k (trimVec v) j.castSucc +
          palinEdge k (trimVec v) j.succ) ^ p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : j.castSucc.succ.castSucc = j.castSucc.castSucc.succ := by ext; simp
      have h2 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
      rw [h1, h2, heMid j.castSucc, heMid j.succ]
    rw [hmid]; ring
  · unfold palinDen
    conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0_s : (0 : Fin (k + 3)).succ = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
    have h0_r : (0 : Fin (k + 3)).castSucc.rev = Fin.last (k + 3) := by ext; simp [Fin.rev]
    have hL_s : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by ext; simp
    have hL_r : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc.rev =
      (0 : Fin (k + 2)).castSucc.succ := by
      ext; simp [Fin.rev]
    rw [h0_s, h0_r, hL_s, hL_r]
    have hmid : ∑ x : Fin (k + 1),
        (v x.castSucc.succ.succ + v x.castSucc.succ.castSucc.rev) ^ p =
        ∑ j : Fin (k + 1), (trimVec v j.succ + trimVec v j.castSucc.rev) ^ p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
      have h2 : j.castSucc.succ.castSucc.rev = j.castSucc.rev.castSucc.succ := by
        ext; simp [Fin.rev]; omega
      rw [h1, h2]; rfl
    rw [hmid]
    have h1 : (trimVec v 0) ^ p ≤ (v (0 : Fin (k + 2)).castSucc.succ + v (Fin.last (k + 3))) ^ p :=
      Real.rpow_le_rpow (hv_nn _) (le_add_of_nonneg_right (hv_nn _)) hp.le
    have h2 : (trimVec v 0) ^ p ≤ (v (Fin.last (k + 3)) + v (0 : Fin (k + 2)).castSucc.succ) ^ p :=
      Real.rpow_le_rpow (hv_nn _) (le_add_of_nonneg_left (hv_nn _)) hp.le
    have h0_nn : 0 ≤ (v 0) ^ p := Real.rpow_nonneg (hv_nn 0) p
    linarith

/-- **Strong-Induction Theorem for Palindromic Constants:**
For EVERY `k : ℕ` (dimension `n = k + 3 ≥ 3`) and EVERY `p > 1`, we have simultaneously
`1 < Kpow k p` AND `Kpow k p < Kpow (k + 2) p`! -/
theorem Kpow_gt_one_and_strict_mono {p : ℝ} (hp : 1 < p) :
    ∀ k : ℕ, 1 < Kpow k p ∧ Kpow k p < Kpow (k + 2) p := by
  have hp0 : 0 < p := by linarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    -- Step 1: 1 < Kpow k p (base cases k = 0, 1; inductive step k ≥ 2 via ih (k - 2))
    have hgt1 : 1 < Kpow k p := by
      match k with
      | 0 => exact Kpow_zero_gt_one hp
      | 1 => exact Kpow_one_gt_one hp
      | k' + 2 =>
        have hprev := ih k' (by omega)
        exact lt_trans hprev.1 hprev.2
    refine ⟨hgt1, ?_⟩
    -- Step 2: Obtain simplex maximizer v* attaining Kpow k p
    obtain ⟨v, hv_mem, hv_att, _⟩ := exists_simplex_maximizer (k := k) hp0
    have hDpos : 0 < palinDen k p v := palinDen_pos hv_mem.1 (by rw [hv_mem.2]; norm_num)
    -- Step 3: Prove BOTH v 0 > 0 AND v (Fin.last (k + 1)) > 0!
    have h_end_pos : 0 < v 0 ∧ 0 < v (Fin.last (k + 1)) := by
      by_contra hnot
      have hbd : v 0 = 0 ∨ v (Fin.last (k + 1)) = 0 := by
        rcases eq_or_lt_of_le (hv_mem.1 0) with h0 | h0
        · exact Or.inl h0.symm
        · rcases eq_or_lt_of_le (hv_mem.1 (Fin.last (k + 1))) with hL | hL
          · exact Or.inr hL.symm
          · exact absurd ⟨h0, hL⟩ hnot
      match k with
      | 0 =>
        -- k = 0 (n = 3): edge c_0 = √(v_0 v_1) = 0 ⇒ palinNum = 0, contradicting Kpow 0 p > 1
        have he0 : palinEdge 0 v 0 = 0 := by
          simp only [palinEdge, Fin.rev_zero]
          rcases hbd with h0 | hL
          · rw [h0, zero_mul, Real.sqrt_zero]
          · rw [hL, mul_zero, Real.sqrt_zero]
        have he1 : palinEdge 0 v 1 = 0 := by
          rw [show (1 : Fin 2) = (0 : Fin 2).rev from rfl, palinEdge_rev]; exact he0
        have hN0 : palinNum 0 p v = 0 := by
          unfold palinNum
          simp [he0, he1, Real.zero_rpow hp0.ne']
        rw [hN0, zero_div] at hv_att
        linarith
      | 1 =>
        -- k = 1 (n = 4): c_0 = c_2 = 0, c_1 = v_1 ⇒ N = 2 v_1^p ≤ 2 (v_1 + v_2)^p ≤ D ⇒ ratio ≤ 1
        have he0 : palinEdge 1 v 0 = 0 := by
          simp only [palinEdge, Fin.rev_zero]
          rcases hbd with h0 | hL
          · rw [h0, zero_mul, Real.sqrt_zero]
          · rw [hL, mul_zero, Real.sqrt_zero]
        have he2 : palinEdge 1 v (Fin.last 2) = 0 := by
          rw [show Fin.last 2 = (0 : Fin 3).rev from rfl, palinEdge_rev]; exact he0
        have he1 : palinEdge 1 v 1 = v 1 := by
          simp only [palinEdge]
          have hrev1 : (1 : Fin 3).rev = 1 := rfl
          rw [hrev1, Real.sqrt_mul_self (hv_mem.1 1)]
        have hN_le_D : palinNum 1 p v ≤ palinDen 1 p v := by
          unfold palinNum palinDen
          have he2' : palinEdge 1 v 2 = 0 := he2
          simp [Fin.sum_univ_succ, he0, he1, he2', Real.zero_rpow hp0.ne']
          have h1 : (v 1) ^ p ≤ (v 1 + v 2) ^ p :=
            Real.rpow_le_rpow (hv_mem.1 1) (le_add_of_nonneg_right (hv_mem.1 2)) hp0.le
          have h2 : (v 1) ^ p ≤ (v 2 + v 1) ^ p :=
            Real.rpow_le_rpow (hv_mem.1 1) (le_add_of_nonneg_left (hv_mem.1 2)) hp0.le
          have h0_nn : 0 ≤ (v 0) ^ p := Real.rpow_nonneg (hv_mem.1 0) p
          linarith
        have hle1 : palinNum 1 p v / palinDen 1 p v ≤ 1 := (div_le_one hDpos).mpr hN_le_D
        linarith
      | k' + 2 =>
        -- k = k' + 2 (n ≥ 5): trim to u = trimVec v, contradicting ih k' (Kpow k' p < Kpow (k'+2)
        -- p)!
        have hred := boundary_trim_reduction (k := k') hp0 hv_mem.1 hbd
        set u := trimVec v
        have hu_nn : ∀ i, 0 ≤ u i := fun i => hv_mem.1 i.castSucc.succ
        by_cases hu_sum : ∑ i, u i = 0
        · have hu0 : ∀ i, u i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu_nn j)).mp hu_sum i (Finset.mem_univ i)
          have hNu0 : palinNum k' p u = 0 := by
            unfold palinNum palinEdge
            simp only [hu0, mul_zero, Real.sqrt_zero, add_zero, Real.zero_rpow hp0.ne',
              Finset.sum_const_zero]
          rw [hred.1, hNu0, zero_div] at hv_att
          linarith
        · have hu_pos : 0 < ∑ i, u i :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hu_nn i) (Ne.symm hu_sum)
          have hDu_pos : 0 < palinDen k' p u := palinDen_pos hu_nn hu_pos
          have hle_prev : palinNum (k' + 2) p v / palinDen (k' + 2) p v ≤ Kpow k' p := by
            calc palinNum (k' + 2) p v / palinDen (k' + 2) p v
                = palinNum k' p u / palinDen (k' + 2) p v := by rw [hred.1]
              _ ≤ palinNum k' p u / palinDen k' p u :=
                  div_le_div_of_nonneg_left (palinNum_nonneg k' p u) hDu_pos hred.2
              _ ≤ Kpow k' p := ratio_le_Kpow hp0 hu_nn hu_pos
          have hprev := (ih k' (by omega)).2
          linarith
    -- Step 4: Both endpoints > 0 ⇒ c_0 = √(v_0 * v_{last}) > 0 ⇒ explicit tail-padding beats Kpow k
    -- p!
    have hc0_pos : 0 < palinEdge k v 0 := by
      simp only [palinEdge, Fin.rev_zero]
      exact Real.sqrt_pos.mpr (mul_pos h_end_pos.1 h_end_pos.2)
    have hKpos : 0 < Kpow k p := by linarith
    obtain ⟨t, δ, ht, hδ, hinc⟩ := tail_pad_strict_gt hp hKpos h_end_pos.1 hc0_pos
    set w := padVec t δ v
    have hw_nn : ∀ i, 0 ≤ w i := padVec_nonneg hδ.le hv_mem.1
    have hw_sum : 0 < ∑ i, w i := by
      have h0 : w 0 ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw_nn i) (Finset.mem_univ 0)
      simp only [w, padVec_zero] at h0
      linarith [mul_pos (sq_pos_of_pos ht) hδ]
    have hDw_pos : 0 < palinDen (k + 2) p w := palinDen_pos hw_nn hw_sum
    have hN_eq : palinNum k p v = Kpow k p * palinDen k p v := by
      rw [← hv_att, div_mul_cancel₀ _ hDpos.ne']
    have hstrict : Kpow k p * palinDen (k + 2) p w < palinNum (k + 2) p w := by
      rw [palinNum_padVec ht.le hδ.le v, palinDen_padVec v]
      linarith
    have hgt : Kpow k p < palinNum (k + 2) p w / palinDen (k + 2) p w :=
      (lt_div_iff₀ hDw_pos).mpr hstrict
    exact lt_of_lt_of_le hgt (ratio_le_Kpow hp0 hw_nn hw_sum)

/-- **Theorem 3C Part 2 (Strict Parity Monotonicity of Palindromic Constants):**
For EVERY dimension `n = k + 3 ≥ 3` and EVERY finite real `p ∈ (1, ∞)`,
`K_p^{(n)} < K_p^{(n + 2)}` strictly! -/
theorem mi09_thm3C_parity_strict_mono (k : ℕ) {p : ℝ} (hp : 1 < p) :
    Kval k p < Kval (k + 2) p := by
  have hp0 : 0 < p := by linarith
  have h := Kpow_gt_one_and_strict_mono hp k
  unfold Kval
  exact Real.rpow_lt_rpow (by linarith) h.2 (one_div_pos.mpr hp0)

end ParityMonotonicity


end MI09.Lower

end

end Papers.mi09_schatten_p_triangle
