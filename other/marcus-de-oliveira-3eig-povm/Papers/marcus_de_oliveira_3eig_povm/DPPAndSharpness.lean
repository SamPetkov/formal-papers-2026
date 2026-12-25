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

public import Papers.marcus_de_oliveira_3eig_povm.ProjectionDPP
public import Papers.marcus_de_oliveira_3eig_povm.SharpnessFourEig

/-!
# Theorem 3: Schur-complement PSD minor dominance and the 6D `F01` facet

Proves `schur_gram_identity`, `schur_complement_psd_minor_dominance`, and the explicit
six-dimensional `(2, 2, 2)` facet inequality `facet_F01_n6_222` (including the singular case).
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace DPPAndSharpness

/-! ### Section 4: Theorem 3 — Schur-Complement PSD Minor Dominance & Explicit `F01` Facet -/

section Theorem3

/-- Every Hermitian `k × k` complex matrix is unitarily diagonalizable with real eigenvalues. -/
private lemma exists_unitary_diagonal_of_hermitian {k : ℕ} {X : Matrix (Fin k) (Fin k) ℂ}
    (hX : X.IsHermitian) :
    ∃ (U : Matrix (Fin k) (Fin k) ℂ) (α : Fin k → ℂ),
      U * Uᴴ = 1 ∧ X = U * Matrix.diagonal α * Uᴴ ∧
      (∀ i : Fin k, ((α i).re : ℂ) = α i ∧
        star (fun r => U r i) ⬝ᵥ X.mulVec (fun r => U r i) = α i) := by
  have hmonic : X.charpoly.Monic := Matrix.charpoly_monic X
  have hnatdeg : X.charpoly.natDegree = k := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hsplits : X.charpoly.Splits := IsAlgClosed.splits X.charpoly
  have hcard : X.charpoly.roots.card = k := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hnatdeg]
  let eRoots : Fin k ≃ Fin X.charpoly.roots.toList.length :=
    finCongr (by rw [Multiset.length_toList, hcard])
  let α : Fin k → ℂ := fun i => X.charpoly.roots.toList.get (eRoots i)
  have hchar : X.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i)) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hcard, hnatdeg])
    rw [← hprod, ← Multiset.coe_toList X.charpoly.roots, Multiset.map_coe, Multiset.prod_coe]
    symm
    calc ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i))
        = ∏ j : Fin X.charpoly.roots.toList.length,
            (Polynomial.X - Polynomial.C (X.charpoly.roots.toList.get j)) :=
          Fintype.prod_equiv eRoots _ _ (fun _ => rfl)
      _ = (List.ofFn fun j : Fin X.charpoly.roots.toList.length =>
            Polynomial.X - Polynomial.C (X.charpoly.roots.toList.get j)).prod :=
          List.prod_ofFn.symm
      _ = (X.charpoly.roots.toList.map fun a => Polynomial.X - Polynomial.C a).prod := by
          congr 1; exact List.ext_getElem (by simp) (fun i hi _ => by simp)
  have hXnorm : X * Xᴴ = Xᴴ * X := by rw [hX.eq]
  obtain ⟨U, hU, hX_eq⟩ :=
    MarcusDeOliveira3Eig.exists_unitary_diagonal_of_normal_charpoly X α hXnorm hchar
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  refine ⟨U, α, hU, hX_eq, fun i => ?_⟩
  let v : Fin k → ℂ := fun r => U r i
  have hq : star v ⬝ᵥ X.mulVec v = α i := by
    have h1 : (Uᴴ * X * U) i i = α i := by
      rw [hX_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    rw [← h1, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, v]
  exact ⟨hq ▸ POVM3.herm_quad_ofReal hX v, hq⟩

/-- General `k × k` Loewner determinant monotonicity for complex PSD matrices:
if `X ≽ 0` and `Y ≽ 0`, then `0 ≤ X.det.re ≤ (X + Y).det.re` (with zero imaginary parts). -/
lemma det_posSemidef_re_nonneg {k : ℕ} {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.PosSemidef) :
    0 ≤ X.det.re ∧ (X.det.re : ℂ) = X.det := by
  obtain ⟨U, α, hU, hX_eq, hα_info⟩ := exists_unitary_diagonal_of_hermitian hX.isHermitian
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hα : ∀ i : Fin k, 0 ≤ (α i).re ∧ ((α i).re : ℂ) = α i := fun i =>
    ⟨(hα_info i).2 ▸ POVM3.posSemidef_quad_re_nonneg hX _, (hα_info i).1⟩
  have hdet : X.det = ((∏ i : Fin k, (α i).re : ℝ) : ℂ) := by
    rw [hX_eq, Matrix.det_mul, Matrix.det_mul, mul_comm _ Uᴴ.det, ← mul_assoc,
        ← Matrix.det_mul, hU', Matrix.det_one, one_mul, Matrix.det_diagonal, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => (hα i).2.symm
  rw [hdet, Complex.ofReal_re]
  exact ⟨Finset.prod_nonneg fun i _ => (hα i).1, rfl⟩

lemma det_add_ge_of_posSemidef {k : ℕ} {X Y : Matrix (Fin k) (Fin k) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    X.det.re ≤ (X + Y).det.re := by
  -- First prove for `X + t • 1` (`t > 0`), then take `t → 0⁺` by continuity!
  have hstrict : ∀ t : ℝ, 0 < t → (X + (t : ℂ) • 1).det.re ≤ (X + (t : ℂ) • 1 + Y).det.re := by
    intro t ht
    let Xt : Matrix (Fin k) (Fin k) ℂ := X + (t : ℂ) • 1
    have hXt_psd : Xt.PosSemidef := by
      rw [POVM3.posSemidef_iff_herm_quad_re]
      refine ⟨hX.isHermitian.add (by
        ext i j; by_cases hij : i = j <;>
          simp [hij, Matrix.conjTranspose_apply, eq_comm]), fun v => ?_⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hvv : 0 ≤ (star v ⬝ᵥ v).re := by
        rw [dotProduct, POVM3.re_sum]
        refine Finset.sum_nonneg fun i _ => by
          simp [mul_comm, Complex.mul_conj, Complex.normSq_nonneg]
      nlinarith [POVM3.posSemidef_quad_re_nonneg hX v]
    obtain ⟨U, α, hU, hXt_eq, hα_info⟩ := exists_unitary_diagonal_of_hermitian hXt_psd.isHermitian
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have hα_pos : ∀ i : Fin k, 0 < (α i).re ∧ ((α i).re : ℂ) = α i := by
      intro i
      let v : Fin k → ℂ := fun r => U r i
      have hvv1 : (star v ⬝ᵥ v).re = 1 := by
        have h1 := congrFun (congrFun hU' i) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have h2 : star v ⬝ᵥ v = 1 := h1
        rw [h2]; simp
      have hpos : 0 < (star v ⬝ᵥ Xt.mulVec v).re := by
        dsimp only [Xt]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hvv1, mul_one]
        linarith [POVM3.posSemidef_quad_re_nonneg hX v]
      exact ⟨(hα_info i).2 ▸ hpos, (hα_info i).1⟩
    -- Factor `Xt + Y = S * (1 + Z) * Sᴴ` where `S = U * diag(√α_i)` and `Z = S⁻¹ Y (S⁻¹)ᴴ ≽ 0`!
    let S : Matrix (Fin k) (Fin k) ℂ := U * Matrix.diagonal (fun i => (Real.sqrt (α i).re : ℂ))
    let Sinv : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.diagonal (fun i => ((Real.sqrt (α i).re)⁻¹ : ℂ)) * Uᴴ
    have hSSinv : S * Sinv = 1 := by
      dsimp only [S, Sinv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin k => (Real.sqrt (α i).re : ℂ) * ((Real.sqrt (α i).re)⁻¹ : ℂ)) =
          fun _ => 1 := by
        funext i
        have hne : (Real.sqrt (α i).re : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hα_pos i).1))
        exact mul_inv_cancel₀ hne
      rw [h1, Matrix.diagonal_one, Matrix.one_mul, hU]
    have hSSh : S * Sᴴ = Xt := by
      dsimp only [S]
      rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      simp only [Pi.star_apply]
      have h1 : (fun i : Fin k => (Real.sqrt (α i).re : ℂ) * star (Real.sqrt (α i).re : ℂ)) =
          α := by
        funext i
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (le_of_lt (hα_pos i).1), (hα_pos i).2]
      rw [h1, ← Matrix.mul_assoc, ← hXt_eq]
    let Z : Matrix (Fin k) (Fin k) ℂ := Sinv * Y * Sinvᴴ
    have hconj_psd : ∀ T : Matrix (Fin k) (Fin k) ℂ, (T * Y * Tᴴ).PosSemidef := fun T => by
      rw [POVM3.posSemidef_iff_herm_quad_re]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hY.isHermitian.eq, Matrix.mul_assoc], fun v => ?_⟩
      have hq : star v ⬝ᵥ (T * Y * Tᴴ).mulVec v = star (Tᴴ.mulVec v) ⬝ᵥ Y.mulVec (Tᴴ.mulVec v) := by
        have h1 : star v ⬝ᵥ (T * Y * Tᴴ).mulVec v = (star v ᵥ* T) ⬝ᵥ Y.mulVec (Tᴴ.mulVec v) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec]
        have h2 : star v ᵥ* T = star (Tᴴ.mulVec v) := by
          ext j
          simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
            Matrix.conjTranspose_apply, star_star]
          refine Finset.sum_congr rfl fun l _ => mul_comm _ _
        rw [h1, h2]
      rw [hq]; exact POVM3.posSemidef_quad_re_nonneg hY _
    have hZ_psd : Z.PosSemidef := hconj_psd Sinv
    have hfact : Xt + Y = S * (1 + Z) * Sᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSSh]
      congr 1
      symm
      dsimp only [Z]
      have hSinvS : Sinvᴴ * Sᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hSSinv, Matrix.conjTranspose_one]
      calc S * (Sinv * Y * Sinvᴴ) * Sᴴ
          = (S * Sinv) * Y * (Sinvᴴ * Sᴴ) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
    have h1Z_ge : 1 ≤ (1 + Z).det.re ∧ (((1 + Z).det.re : ℝ) : ℂ) = (1 + Z).det := by
      obtain ⟨W, μ, hW, hZ_eq, hμ_info⟩ := exists_unitary_diagonal_of_hermitian hZ_psd.isHermitian
      have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
      have hμ_nn : ∀ i : Fin k, 0 ≤ (μ i).re ∧ ((μ i).re : ℂ) = μ i := fun i =>
        ⟨(hμ_info i).2 ▸ POVM3.posSemidef_quad_re_nonneg hZ_psd _, (hμ_info i).1⟩
      have h1Z_eq : 1 + Z = W * Matrix.diagonal (fun i => 1 + μ i) * Wᴴ := by
        have h1 : (1 : Matrix (Fin k) (Fin k) ℂ) = W * 1 * Wᴴ := by rw [Matrix.mul_one, hW]
        conv_lhs => rw [h1, hZ_eq]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      have hdet1Z : (1 + Z).det = ((∏ i : Fin k, (1 + (μ i).re) : ℝ) : ℂ) := by
        rw [h1Z_eq, Matrix.det_mul, Matrix.det_mul, mul_comm _ Wᴴ.det, ← mul_assoc,
          ← Matrix.det_mul, hW', Matrix.det_one, one_mul, Matrix.det_diagonal, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => by
          rw [Complex.ofReal_add, Complex.ofReal_one, (hμ_nn i).2]
      rw [hdet1Z, Complex.ofReal_re]
      refine ⟨?_, rfl⟩
      have hprod1 : ∀ s : Finset (Fin k), 1 ≤ ∏ i ∈ s, (1 + (μ i).re) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          nlinarith [(hμ_nn a).1]
      exact hprod1 Finset.univ
    have hdet_eq : (Xt + Y).det = Xt.det * (1 + Z).det := by
      rw [hfact, Matrix.det_mul, Matrix.det_mul, mul_comm (S.det * (1 + Z).det) Sᴴ.det,
          ← mul_assoc, mul_comm Sᴴ.det S.det, ← Matrix.det_mul, hSSh]
    have hXt_det := det_posSemidef_re_nonneg hXt_psd
    have hmul_re : (Xt + Y).det = ((Xt.det.re * (1 + Z).det.re : ℝ) : ℂ) := by
      rw [hdet_eq, Complex.ofReal_mul, hXt_det.2, h1Z_ge.2]
    have hre : (Xt + Y).det.re = Xt.det.re * (1 + Z).det.re := by
      rw [hmul_re, Complex.ofReal_re]
    nlinarith [hXt_det.1, h1Z_ge.1]
  -- Pass `t → 0⁺` via continuity of `t ↦ ((X + t•1 + Y).det - (X + t•1).det).re`!
  let F : ℝ → ℝ := fun t => ((X + (t : ℂ) • 1 + Y).det - (X + (t : ℂ) • 1).det).re
  have hcont : Continuous F := by
    have hdet_cont : ∀ M : Matrix (Fin k) (Fin k) ℂ,
        Continuous (fun t : ℝ => (M + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det) := by
      intro M
      rw [show (fun t : ℝ => (M + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det) =
          (fun t : ℝ => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
            ∏ i : Fin k, (M + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) (σ i) i) by
        funext t; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
      refine continuous_finsetSum _ fun σ _ => Continuous.mul continuous_const ?_
      refine continuous_finsetProd _ fun i _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : ∀ t : ℝ, (X + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + Y).det =
        ((X + Y) + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det := fun t => by congr 1; abel
    dsimp only [F]; simp_rw [h1]
    exact Complex.continuous_re.comp ((hdet_cont (X + Y)).sub (hdet_cont X))
  have hF0 : 0 ≤ F 0 := POVM3.nonneg_of_strict_tendsto hcont (fun t ht _ => by
    dsimp only [F]; rw [Complex.sub_re]; linarith [hstrict t ht])
  simpa [F] using hF0

/-- **Theorem 3, Part 1 (5-Line Schur-Complement Gram Identity):**
For unitary `U` partitioned into row blocks `(A1, R1)` and `(A3, R3)` (`A3` invertible),
the Schur complement `S1' = R1 - A1 * A3⁻¹ * R3` satisfies
`S1' * S1'ᴴ = 1 + A1 * (A3ᴴ * A3)⁻¹ * A1ᴴ ≽ 1`. -/
theorem schur_gram_identity {r1 r3 m : ℕ}
    (A1 : Matrix (Fin r1) (Fin r3) ℂ) (R1 : Matrix (Fin r1) (Fin m) ℂ)
    (A3 : Matrix (Fin r3) (Fin r3) ℂ) (R3 : Matrix (Fin r3) (Fin m) ℂ)
    (h11 : A1 * A1ᴴ + R1 * R1ᴴ = 1)
    (h33 : A3 * A3ᴴ + R3 * R3ᴴ = 1)
    (h13 : A1 * A3ᴴ + R1 * R3ᴴ = 0)
    (hA3 : IsUnit A3.det) :
    let S1p := R1 - A1 * A3⁻¹ * R3
    S1p * S1pᴴ = 1 + (A1 * A3⁻¹) * (A1 * A3⁻¹)ᴴ ∧
    (S1p * S1pᴴ - 1).PosSemidef := by
  intro S1p
  have hR1R3 : R1 * R3ᴴ = -(A1 * A3ᴴ) := eq_neg_of_add_eq_zero_right h13
  have hR3R1 : R3 * R1ᴴ = -(A3 * A1ᴴ) := by
    have h := congrArg Matrix.conjTranspose hR1R3
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg] using h
  have hR1R1 : R1 * R1ᴴ = 1 - A1 * A1ᴴ := eq_sub_of_add_eq' h11
  have hR3R3 : R3 * R3ᴴ = 1 - A3 * A3ᴴ := eq_sub_of_add_eq' h33
  have hA3_inv : A3 * A3⁻¹ = 1 := Matrix.mul_nonsing_inv A3 hA3
  have hA3_inv' : A3⁻¹ * A3 = 1 := Matrix.nonsing_inv_mul A3 hA3
  have hA3h_inv : A3ᴴ * (A3⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hA3_inv', Matrix.conjTranspose_one]
  have hA3h_inv' : (A3⁻¹)ᴴ * A3ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hA3_inv, Matrix.conjTranspose_one]
  have hid : S1p * S1pᴴ = 1 + (A1 * A3⁻¹) * (A1 * A3⁻¹)ᴴ := by
    dsimp only [S1p]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have t1 : R1 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ)) = -(A1 * A1ᴴ) := by
      calc R1 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ))
          = (R1 * R3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by simp only [Matrix.mul_assoc]
        _ = -(A1 * A3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by rw [hR1R3]
        _ = -(A1 * (A3ᴴ * (A3⁻¹)ᴴ) * A1ᴴ) := by simp [Matrix.mul_assoc]
        _ = -(A1 * A1ᴴ) := by rw [hA3h_inv, Matrix.mul_one]
    have t2 : A1 * A3⁻¹ * R3 * R1ᴴ = -(A1 * A1ᴴ) := by
      calc A1 * A3⁻¹ * R3 * R1ᴴ
          = A1 * A3⁻¹ * (R3 * R1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = A1 * A3⁻¹ * (-(A3 * A1ᴴ)) := by rw [hR3R1]
        _ = -(A1 * (A3⁻¹ * A3) * A1ᴴ) := by simp [Matrix.mul_assoc]
        _ = -(A1 * A1ᴴ) := by rw [hA3_inv', Matrix.mul_one]
    have t3 : A1 * A3⁻¹ * R3 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ)) =
        A1 * A3⁻¹ * ((A3⁻¹)ᴴ * A1ᴴ) - A1 * A1ᴴ := by
      calc A1 * A3⁻¹ * R3 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ))
          = A1 * A3⁻¹ * (R3 * R3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by simp only [Matrix.mul_assoc]
        _ = A1 * A3⁻¹ * (1 - A3 * A3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by rw [hR3R3]
        _ = A1 * A3⁻¹ * (A3⁻¹)ᴴ * A1ᴴ - A1 * (A3⁻¹ * A3) * (A3ᴴ * (A3⁻¹)ᴴ) * A1ᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = A1 * A3⁻¹ * ((A3⁻¹)ᴴ * A1ᴴ) - A1 * A1ᴴ := by
            rw [hA3_inv', hA3h_inv, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hR1R1, t1, t2, t3]
    abel
  refine ⟨hid, ?_⟩
  rw [hid, add_sub_cancel_left]
  have hmul : (A1 * A3⁻¹) * (A1 * A3⁻¹)ᴴ = ((A1 * A3⁻¹)ᴴ)ᴴ * (A1 * A3⁻¹)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Theorem 3, Part 2 (Schur-Complement PSD Minor Dominance):**
Given `S1' : r1 × m` with `G = S1' * S1'ᴴ ≽ 1`, there exists an orthonormal row frame
`Q : r1 × m` (`Q * Qᴴ = 1`) such that for EVERY `k`-subset `K ⊆ Fin m`:
`det((Qᴴ * Q)_{K, K}).re ≤ ∑_{|I|=k} |det((S1')_{I, K})|² = det((S1')_{:, K}ᴴ * (S1')_{:, K}).re`.
-/
theorem schur_complement_psd_minor_dominance {r1 m : ℕ}
    (S1p : Matrix (Fin r1) (Fin m) ℂ) (hG : (S1p * S1pᴴ - 1).PosSemidef) :
    ∃ Q : Matrix (Fin r1) (Fin m) ℂ, Q * Qᴴ = 1 ∧
      ∀ {k : ℕ} (K : Finset (Fin m)) (hK : K.card = k),
        (submat (Qᴴ * Q) K K hK hK).det.re ≤
        ∑ I : {I : Finset (Fin r1) // I.card = k},
          Complex.normSq (Matrix.det fun i j : Fin k =>
            S1p (I.val.orderIsoOfFin I.property i).val (K.orderIsoOfFin hK j).val) := by
  let G : Matrix (Fin r1) (Fin r1) ℂ := S1p * S1pᴴ
  have hG_herm : G.IsHermitian := by
    dsimp only [G]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨U, α, hU, hG_eq, hα_info⟩ := exists_unitary_diagonal_of_hermitian hG_herm
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hα_ge1 : ∀ i : Fin r1, 1 ≤ (α i).re ∧ ((α i).re : ℂ) = α i := by
    intro i
    let v : Fin r1 → ℂ := fun r => U r i
    have hvv1 : star v ⬝ᵥ v = 1 := by
      have h1 := congrFun (congrFun hU' i) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, v] using h1
    have hq : star v ⬝ᵥ (G - 1).mulVec v = α i - 1 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, (hα_info i).2, hvv1]
    have hnn : 0 ≤ ((α i) - 1).re := hq ▸ POVM3.posSemidef_quad_re_nonneg hG v
    rw [Complex.sub_re, Complex.one_re] at hnn
    exact ⟨by linarith, (hα_info i).1⟩
  let Dinv : Matrix (Fin r1) (Fin r1) ℂ := Matrix.diagonal (fun i => ((Real.sqrt (α i).re)⁻¹ : ℂ))
  let Dsqrt : Matrix (Fin r1) (Fin r1) ℂ := Matrix.diagonal (fun i => (Real.sqrt (α i).re : ℂ))
  let Q : Matrix (Fin r1) (Fin m) ℂ := Dinv * Uᴴ * S1p
  have hDinv_mul : Dinv * Matrix.diagonal α * Dinvᴴ = 1 := by
    dsimp only [Dinv]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply]
    convert Matrix.diagonal_one
    rename_i i
    have hpos : 0 < (α i).re := by linarith [(hα_ge1 i).1]
    have hne : Real.sqrt (α i).re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hαeq : ((α i).re : ℂ) = α i := (hα_ge1 i).2
    have h1 : ((Real.sqrt (α i).re : ℂ)⁻¹) * α i * star ((Real.sqrt (α i).re : ℂ)⁻¹) =
        (((Real.sqrt (α i).re)⁻¹ * (α i).re * (Real.sqrt (α i).re)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← hαeq, Complex.ofReal_re]
      push_cast; ring
    rw [h1, ← Complex.ofReal_one]
    congr 1
    have hsq : Real.sqrt (α i).re * Real.sqrt (α i).re = (α i).re :=
      Real.mul_self_sqrt (le_of_lt hpos)
    field_simp [hne]; nlinarith [hsq]
  have hQ_unit : Q * Qᴴ = 1 := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hassoc : Dinv * Uᴴ * S1p * (S1pᴴ * (U * Dinvᴴ)) =
        Dinv * (Uᴴ * G * U) * Dinvᴴ := by
      dsimp only [G]; simp only [Matrix.mul_assoc]
    have hUdiag : Uᴴ * G * U = Matrix.diagonal α := by
      rw [hG_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, Matrix.mul_one]
    rw [hassoc, hUdiag, hDinv_mul]
  have hS1p_fac : S1p = U * Dsqrt * Q := by
    dsimp only [Q, Dsqrt, Dinv]
    have hDD : Dsqrt * Dinv = 1 := by
      dsimp only [Dsqrt, Dinv]
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      rename_i i
      have hne : (Real.sqrt (α i).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by linarith [(hα_ge1 i).1])))
      exact mul_inv_cancel₀ hne
    symm
    calc U * Dsqrt * (Dinv * Uᴴ * S1p)
        = U * (Dsqrt * Dinv) * Uᴴ * S1p := by simp only [Matrix.mul_assoc]
      _ = (U * Uᴴ) * S1p := by rw [hDD, Matrix.mul_one]
      _ = S1p := by rw [hU, Matrix.one_mul]
  refine ⟨Q, hQ_unit, fun {k} K hK => ?_⟩
  let S_K : Matrix (Fin r1) (Fin k) ℂ := fun i j => S1p i (K.orderIsoOfFin hK j).val
  let Q_K : Matrix (Fin r1) (Fin k) ℂ := fun i j => Q i (K.orderIsoOfFin hK j).val
  have hS_K_eq : S_K = U * Dsqrt * Q_K := by
    ext i j
    have h := congrFun (congrFun hS1p_fac i) (K.orderIsoOfFin hK j).val
    simp only [Matrix.mul_apply] at h ⊢
    exact h
  let DΔ : Matrix (Fin r1) (Fin r1) ℂ := Matrix.diagonal (fun i => (Real.sqrt ((α i).re - 1) : ℂ))
  have hDsq_split : (U * Dsqrt)ᴴ * (U * Dsqrt) = 1 + DΔᴴ * DΔ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul]
    dsimp only [Dsqrt, DΔ]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [Real.mul_self_sqrt (by linarith [(hα_ge1 i).1]),
          Real.mul_self_sqrt (by linarith [(hα_ge1 i).1])]
      push_cast; ring
    · simp [hij]
  have hgram_split : S_Kᴴ * S_K = Q_Kᴴ * Q_K + (DΔ * Q_K)ᴴ * (DΔ * Q_K) := by
    rw [hS_K_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U * Dsqrt)ᴴ,
        hDsq_split, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsubQ : submat (Qᴴ * Q) K K hK hK = Q_Kᴴ * Q_K := by
    ext a b; simp only [submat, Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
  have hle := det_add_ge_of_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self Q_K)
    (Matrix.posSemidef_conjTranspose_mul_self (DΔ * Q_K))
  rw [← hgram_split, ← hsubQ] at hle
  have hcb := congrArg Complex.re (cauchy_binet_gram_det S_K)
  rw [POVM3.re_sum] at hcb
  simp only [Complex.ofReal_re] at hcb
  simpa only [S_K, hcb] using hle

/-- **Theorem 3, Block-Schur Minor Factorization:**
For disjoint `S1, S3 ⊆ Fin n`, `T3 ⊆ Fin n` (`|T3| = |S3|`), `K ⊆ T3ᶜ`, and `I1 ⊆ S1`
(`|I1| = |K|`), if `A3 = U_{S3, T3}` is invertible, then
`|det(U_{I1 ∪ S3, K ∪ T3})|² = |det(A3)|² * |det((S1')_{I1, K})|²`. -/
lemma schur_block_minor_normSq {n r1 r3 k : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (S1 S3 T3 K I1 : Finset (Fin n))
    (hS1 : S1.card = r1) (hS3 : S3.card = r3) (hT3 : T3.card = r3)
    (hK : K.card = k) (hI1 : I1.card = k)
    (hI1S1 : I1 ⊆ S1) (hS13 : Disjoint S1 S3) (hKT3 : Disjoint K T3)
    (hA3 : IsUnit (submat U S3 T3 hS3 hT3).det) :
    let eT3c := T3ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hT3])
    let A1 : Matrix (Fin r1) (Fin r3) ℂ :=
      fun i j => U (S1.orderIsoOfFin hS1 i).val (T3.orderIsoOfFin hT3 j).val
    let R1 : Matrix (Fin r1) (Fin (n - r3)) ℂ :=
      fun i j => U (S1.orderIsoOfFin hS1 i).val (eT3c j).val
    let A3 : Matrix (Fin r3) (Fin r3) ℂ := submat U S3 T3 hS3 hT3
    let R3 : Matrix (Fin r3) (Fin (n - r3)) ℂ :=
      fun i j => U (S3.orderIsoOfFin hS3 i).val (eT3c j).val
    let S1p := R1 - A1 * A3⁻¹ * R3
    let hI1S3 : (I1 ∪ S3).card = k + r3 := by
      rw [Finset.card_union_of_disjoint (hS13.mono_left hI1S1), hI1, hS3]
    let hKT3c : (K ∪ T3).card = k + r3 := by
      rw [Finset.card_union_of_disjoint hKT3, hK, hT3]
    Complex.normSq (submat U (I1 ∪ S3) (K ∪ T3) hI1S3 hKT3c).det =
      Complex.normSq A3.det *
      Complex.normSq (Matrix.det fun i j : Fin k =>
        S1p ((S1.orderIsoOfFin hS1).symm
              ⟨(I1.orderIsoOfFin hI1 i).val, hI1S1 (I1.orderIsoOfFin hI1 i).property⟩)
            (eT3c.symm ⟨(K.orderIsoOfFin hK j).val,
              Finset.mem_compl.mpr
                (Finset.disjoint_left.mp hKT3 (K.orderIsoOfFin hK j).property)⟩)) := by
  intro eT3c A1 R1 A3 R3 S1p hI1S3 hKT3c
  have hdisjI : Disjoint I1 S3 := hS13.mono_left hI1S1
  let eRow : Fin k ⊕ Fin r3 ≃ Fin (k + r3) :=
    { toFun := Sum.elim
        (fun i => ((I1 ∪ S3).orderIsoOfFin hI1S3).symm
          ⟨(I1.orderIsoOfFin hI1 i).val,
            Finset.mem_union_left S3 (I1.orderIsoOfFin hI1 i).property⟩)
        (fun j => ((I1 ∪ S3).orderIsoOfFin hI1S3).symm
          ⟨(S3.orderIsoOfFin hS3 j).val,
            Finset.mem_union_right I1 (S3.orderIsoOfFin hS3 j).property⟩)
      invFun := fun idx =>
        let x := ((I1 ∪ S3).orderIsoOfFin hI1S3 idx)
        if hx : x.val ∈ I1 then Sum.inl ((I1.orderIsoOfFin hI1).symm ⟨x.val, hx⟩)
        else Sum.inr ((S3.orderIsoOfFin hS3).symm
          ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩)
      left_inv := fun z => by cases z with
        | inl i =>
          dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply, dite_eq_left (I1.orderIsoOfFin hI1 i).property]
          congr 1; exact (I1.orderIsoOfFin hI1).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (S3.orderIsoOfFin hS3 j).val ∉ I1 :=
            Finset.disjoint_right.mp hdisjI (S3.orderIsoOfFin hS3 j).property
          rw [OrderIso.apply_symm_apply, dite_eq_right hnot]
          congr 1; exact (S3.orderIsoOfFin hS3).symm_apply_apply j
      right_inv := fun idx => by
        dsimp only
        by_cases hx : ((I1 ∪ S3).orderIsoOfFin hI1S3 idx).val ∈ I1
        · rw [dite_eq_left hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]
          exact ((I1 ∪ S3).orderIsoOfFin hI1S3).symm_apply_apply idx
        · rw [dite_eq_right hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]
          exact ((I1 ∪ S3).orderIsoOfFin hI1S3).symm_apply_apply idx }
  let eCol : Fin k ⊕ Fin r3 ≃ Fin (k + r3) :=
    { toFun := Sum.elim
        (fun i => ((K ∪ T3).orderIsoOfFin hKT3c).symm
          ⟨(K.orderIsoOfFin hK i).val, Finset.mem_union_left T3 (K.orderIsoOfFin hK i).property⟩)
        (fun j => ((K ∪ T3).orderIsoOfFin hKT3c).symm
          ⟨(T3.orderIsoOfFin hT3 j).val,
            Finset.mem_union_right K (T3.orderIsoOfFin hT3 j).property⟩)
      invFun := fun idx =>
        let x := ((K ∪ T3).orderIsoOfFin hKT3c idx)
        if hx : x.val ∈ K then Sum.inl ((K.orderIsoOfFin hK).symm ⟨x.val, hx⟩)
        else Sum.inr ((T3.orderIsoOfFin hT3).symm
          ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩)
      left_inv := fun z => by cases z with
        | inl i =>
          dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply, dite_eq_left (K.orderIsoOfFin hK i).property]
          congr 1; exact (K.orderIsoOfFin hK).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (T3.orderIsoOfFin hT3 j).val ∉ K :=
            Finset.disjoint_right.mp hKT3 (T3.orderIsoOfFin hT3 j).property
          rw [OrderIso.apply_symm_apply, dite_eq_right hnot]
          congr 1; exact (T3.orderIsoOfFin hT3).symm_apply_apply j
      right_inv := fun idx => by
        dsimp only
        by_cases hx : ((K ∪ T3).orderIsoOfFin hKT3c idx).val ∈ K
        · rw [dite_eq_left hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]
          exact ((K ∪ T3).orderIsoOfFin hKT3c).symm_apply_apply idx
        · rw [dite_eq_right hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]
          exact ((K ∪ T3).orderIsoOfFin hKT3c).symm_apply_apply idx }
  let M : Matrix (Fin (k + r3)) (Fin (k + r3)) ℂ := submat U (I1 ∪ S3) (K ∪ T3) hI1S3 hKT3c
  let Mblk : Matrix (Fin k ⊕ Fin r3) (Fin k ⊕ Fin r3) ℂ := M.submatrix eRow eCol
  have hnorm_blk : Complex.normSq M.det = Complex.normSq Mblk.det := by
    have hre :
        Mblk = (Matrix.reindex eRow.symm eRow.symm M).submatrix id (eCol.trans eRow.symm) := by
      ext p q; simp [Mblk, Matrix.reindex_apply]
    rw [hre, Matrix.det_permute', Matrix.det_reindex_self, map_mul]
    have hsign : Complex.normSq (Equiv.Perm.sign (eCol.trans eRow.symm) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (eCol.trans eRow.symm)) with h | h <;> simp [h]
    rw [hsign, one_mul]
  let B11 : Matrix (Fin k) (Fin k) ℂ :=
    fun i j => U (I1.orderIsoOfFin hI1 i).val (K.orderIsoOfFin hK j).val
  let B12 : Matrix (Fin k) (Fin r3) ℂ :=
    fun i j => U (I1.orderIsoOfFin hI1 i).val (T3.orderIsoOfFin hT3 j).val
  let B21 : Matrix (Fin r3) (Fin k) ℂ :=
    fun i j => U (S3.orderIsoOfFin hS3 i).val (K.orderIsoOfFin hK j).val
  have hMblk_eq : Mblk = Matrix.fromBlocks B11 B12 B21 A3 := by
    ext p q
    cases p <;> cases q
    · simp only [Matrix.fromBlocks_apply₁₁]; simp [Mblk, M, submat, eRow, eCol, B11]
    · simp only [Matrix.fromBlocks_apply₁₂]; simp [Mblk, M, submat, eRow, eCol, B12]
    · simp only [Matrix.fromBlocks_apply₂₁]; simp [Mblk, M, submat, eRow, eCol, B21]
    · simp only [Matrix.fromBlocks_apply₂₂]; simp [Mblk, M, submat, eRow, eCol, A3]
  have hmul : Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℂ) (-(B12 * A3⁻¹)) 0
        (1 : Matrix (Fin r3) (Fin r3) ℂ) * Matrix.fromBlocks B11 B12 B21 A3 =
      Matrix.fromBlocks (B11 - B12 * A3⁻¹ * B21) 0 B21 A3 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul A3 hA3, sub_eq_add_neg]
  have hdet_blk : Mblk.det = A3.det * (B11 - B12 * A3⁻¹ * B21).det := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, Matrix.det_one, one_mul, one_mul, ← hMblk_eq] at h
    rw [h, mul_comm]
  have hschur_eq : B11 - B12 * A3⁻¹ * B21 =
      fun i j : Fin k =>
        S1p ((S1.orderIsoOfFin hS1).symm
              ⟨(I1.orderIsoOfFin hI1 i).val, hI1S1 (I1.orderIsoOfFin hI1 i).property⟩)
            (eT3c.symm ⟨(K.orderIsoOfFin hK j).val,
              Finset.mem_compl.mpr
                (Finset.disjoint_left.mp hKT3 (K.orderIsoOfFin hK j).property)⟩) := by
    ext i j
    simp only [S1p, Matrix.sub_apply, Matrix.mul_apply]
    simp only [B11, B12, B21, R1, A1, R3, OrderIso.apply_symm_apply]
  rw [hnorm_blk, hdet_blk, hschur_eq, map_mul]

/-- `2 × 4` orthonormal row-frame identity:
`det((Qᴴ * Q)_{KZ, KZ}).re + (Qᴴ * Q)_{j1, j1}.re + (Qᴴ * Q)_{j2, j2}.re ≥ 1`. -/
private lemma frame2x4_minor_sum_ge_one (Q : Matrix (Fin 2) (Fin 4) ℂ) (hQ : Q * Qᴴ = 1)
    (KZ : Finset (Fin 4)) (j1 j2 : Fin 4) (hKZ_card : KZ.card = 2)
    (hj1_notZ : j1 ∉ KZ) (hj2_notZ : j2 ∉ KZ) (hj12 : j1 ≠ j2) :
    1 ≤ (submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card).det.re +
      (submat (Qᴴ * Q) {j1} {j1} (Finset.card_singleton j1) (Finset.card_singleton j1)).det.re +
      (submat (Qᴴ * Q) {j2} {j2} (Finset.card_singleton j2) (Finset.card_singleton j2)).det.re := by
  let d2 (a b : Fin 4) : ℂ := Q 0 a * Q 1 b - Q 1 a * Q 0 b
  have hd2_symm : ∀ a b : Fin 4, Complex.normSq (d2 a b) = Complex.normSq (d2 b a) := fun a b => by
    have h : d2 b a = - d2 a b := by dsimp only [d2]; ring
    rw [h, Complex.normSq_neg]
  have hd2_diag : ∀ a : Fin 4, Complex.normSq (d2 a a) = 0 := fun a => by
    have h : d2 a a = 0 := by dsimp only [d2]; ring
    rw [h, map_zero]
  have hQ00 : ∑ b : Fin 4, Q 0 b * star (Q 0 b) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 0) 0
  have hQ11 : ∑ b : Fin 4, Q 1 b * star (Q 1 b) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 1) 1
  have hQ01 : ∑ b : Fin 4, Q 0 b * star (Q 1 b) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 0) 1
  have hQ10 : ∑ b : Fin 4, Q 1 b * star (Q 0 b) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 1) 0
  have hdiag_sum : ∀ a : Fin 4,
      ((Qᴴ * Q) a a).re = ∑ b : Fin 4, Complex.normSq (d2 a b) := by
    intro a
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    have hC : (∑ b : Fin 4, (Complex.normSq (d2 a b) : ℂ)) = (Qᴴ * Q) a a := by
      have hexp : ∀ b : Fin 4, (Complex.normSq (d2 a b) : ℂ) =
          (Q 0 a * star (Q 0 a)) * (Q 1 b * star (Q 1 b)) +
          (Q 1 a * star (Q 1 a)) * (Q 0 b * star (Q 0 b)) -
          (Q 0 a * star (Q 1 a)) * (Q 1 b * star (Q 0 b)) -
          (Q 1 a * star (Q 0 a)) * (Q 0 b * star (Q 1 b)) := fun b => by
        rw [← Complex.mul_conj, ← Complex.star_def]
        dsimp only [d2]; simp only [star_sub, star_mul']; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hQ00, hQ11, hQ01, hQ10]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring
    rw [hC]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    have h0 : star (Q 0 a) * Q 0 a = (Complex.normSq (Q 0 a) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have h1 : star (Q 1 a) * Q 1 a = (Complex.normSq (Q 1 a) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h0, h1, ← Complex.ofReal_add, Complex.ofReal_re]
  have htot_sum : ∑ a : Fin 4, ((Qᴴ * Q) a a).re = 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    have htr : ∑ a : Fin 4, (((Qᴴ * Q) a a).re : ℂ) = ∑ a : Fin 4, (Qᴴ * Q) a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      have h0 : star (Q 0 a) * Q 0 a = (Complex.normSq (Q 0 a) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have h1 : star (Q 1 a) * Q 1 a = (Complex.normSq (Q 1 a) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [h0, h1, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [htr]
    have h2 : ∑ a : Fin 4, (Qᴴ * Q) a a =
        (∑ b : Fin 4, Q 0 b * star (Q 0 b)) + (∑ b : Fin 4, Q 1 b * star (Q 1 b)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Finset.sum_add_distrib]
      congr 1 <;> (refine Finset.sum_congr rfl fun b _ => mul_comm _ _)
    rw [h2, hQ00, hQ11]; norm_num
  set z0 : Fin 4 := (KZ.orderIsoOfFin hKZ_card 0).val
  set z1 : Fin 4 := (KZ.orderIsoOfFin hKZ_card 1).val
  have hz01 : z0 ≠ z1 := fun h => by
    have := (KZ.orderIsoOfFin hKZ_card).injective (Subtype.ext h); exact absurd this (by decide)
  have hz0j1 : z0 ≠ j1 := fun h => hj1_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 0).property)
  have hz1j1 : z1 ≠ j1 := fun h => hj1_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 1).property)
  have hz0j2 : z0 ≠ j2 := fun h => hj2_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 0).property)
  have hz1j2 : z1 ≠ j2 := fun h => hj2_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 1).property)
  have hU4 : ({z0, z1, j1, j2} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hz01, hz0j1, hz0j2]),
        Finset.card_insert_of_notMem (by simp [hz1j1, hz1j2]),
        Finset.card_insert_of_notMem (by simp [hj12]),
        Finset.card_singleton]
    rfl
  have hsum4 : ∀ f : Fin 4 → ℝ, ∑ a : Fin 4, f a = f z0 + f z1 + f j1 + f j2 := fun f => by
    rw [← hU4,
        Finset.sum_insert (by simp [hz01, hz0j1, hz0j2]),
        Finset.sum_insert (by simp [hz1j1, hz1j2]),
        Finset.sum_insert (by simp [hj12]),
        Finset.sum_singleton]
    ring
  have hdetKZ : (submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card).det.re = Complex.normSq (d2 z0 z1) := by
    let QKZ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Q i (KZ.orderIsoOfFin hKZ_card j).val
    have hM : submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card = QKZᴴ * QKZ := by
      ext i j; simp only [submat, Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
    rw [hM, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re]
    congr 1
    rw [Matrix.det_fin_two]
    dsimp only [QKZ, d2, z0, z1]; ring
  have hdetj1 :
      (submat (Qᴴ * Q) {j1} {j1} (Finset.card_singleton j1) (Finset.card_singleton j1)).det.re =
      ((Qᴴ * Q) j1 j1).re := by
    rw [Matrix.det_fin_one]
    have h0 : (({j1} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j1) 0).val = j1 :=
      Finset.mem_singleton.mp
        (({j1} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j1) 0).property
    simp [submat, h0]
  have hdetj2 :
      (submat (Qᴴ * Q) {j2} {j2} (Finset.card_singleton j2) (Finset.card_singleton j2)).det.re =
      ((Qᴴ * Q) j2 j2).re := by
    rw [Matrix.det_fin_one]
    have h0 : (({j2} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j2) 0).val = j2 :=
      Finset.mem_singleton.mp
        (({j2} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j2) 0).property
    simp [submat, h0]
  rw [hdetKZ, hdetj1, hdetj2, hdiag_sum j1, hdiag_sum j2]
  rw [hsum4] at htot_sum
  rw [hdiag_sum z0, hdiag_sum z1, hdiag_sum j1, hdiag_sum j2] at htot_sum
  simp_rw [hsum4] at htot_sum ⊢
  simp only [hd2_diag, hd2_symm z1 z0, hd2_symm j1 z0, hd2_symm j1 z1,
      hd2_symm j2 z0, hd2_symm j2 z1, hd2_symm j2 j1] at htot_sum ⊢
  linarith [Complex.normSq_nonneg (d2 j1 j2)]

/-- `Z`-block bound for `facet_F01_n6_222` combining Schur dominance with block-Schur minor
factorization. -/
private lemma facet_F01_Z_bound (U : Matrix (Fin 6) (Fin 6) ℂ)
    (S1 S3 Y Z : Finset (Fin 6))
    (hS1 : S1.card = 2) (hS3 : S3.card = 2) (hY : Y.card = 2) (hZ : Z.card = 2)
    (hS13 : Disjoint S1 S3) (hYZ : Disjoint Y Z)
    (hA3 : IsUnit (submat U S3 Y hS3 hY).det)
    (Q : Matrix (Fin 2) (Fin 4) ℂ) :
    let hYc_card : Yᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hY]
    let eYc := Yᶜ.orderIsoOfFin hYc_card
    let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => U (S1.orderIsoOfFin hS1 i).val (Y.orderIsoOfFin hY j).val
    let R1 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S1.orderIsoOfFin hS1 i).val (eYc j).val
    let R3 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S3.orderIsoOfFin hS3 i).val (eYc j).val
    let S1p : Matrix (Fin 2) (Fin 4) ℂ := R1 - A1 * (submat U S3 Y hS3 hY)⁻¹ * R3
    let KZ : Finset (Fin 4) := Z.attach.image fun z =>
      eYc.symm ⟨z.val, Finset.mem_compl.mpr (Finset.disjoint_right.mp hYZ z.property)⟩
    ∀ (hKZ_card : KZ.card = 2),
      ((submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card).det.re ≤
        ∑ I : {I : Finset (Fin 2) // I.card = 2},
          Complex.normSq (Matrix.det fun i j : Fin 2 =>
            S1p (I.val.orderIsoOfFin I.property i).val (KZ.orderIsoOfFin hKZ_card j).val)) →
      Complex.normSq (submat U S3 Y hS3 hY).det *
          (submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card).det.re ≤
        Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z)
          (by rw [Finset.card_union_of_disjoint hS13, hS1, hS3])
          (by rw [Finset.card_union_of_disjoint hYZ, hY, hZ])).det := by
  intro hYc_card eYc A1 R1 R3 S1p KZ hKZ_card hdomKZ
  have hS1S3 : (S1 ∪ S3).card = 4 := by rw [Finset.card_union_of_disjoint hS13, hS1, hS3]
  have hYZ4 : (Y ∪ Z).card = 4 := by rw [Finset.card_union_of_disjoint hYZ, hY, hZ]
  have h1 := mul_le_mul_of_nonneg_left hdomKZ (Complex.normSq_nonneg (submat U S3 Y hS3 hY).det)
  have hsum_Z : ∑ I : {I : Finset (Fin 2) // I.card = 2},
        Complex.normSq (Matrix.det fun i j : Fin 2 =>
          S1p (I.val.orderIsoOfFin I.property i).val (KZ.orderIsoOfFin hKZ_card j).val) =
      Complex.normSq (Matrix.det fun i j : Fin 2 =>
        S1p ((S1.orderIsoOfFin hS1).symm
              ⟨(S1.orderIsoOfFin hS1 i).val, (S1.orderIsoOfFin hS1 i).property⟩)
          (eYc.symm ⟨(Z.orderIsoOfFin hZ j).val,
            Finset.mem_compl.mpr
              (Finset.disjoint_right.mp hYZ (Z.orderIsoOfFin hZ j).property)⟩)) := by
    have huniq : (Finset.univ : Finset {I : Finset (Fin 2) // I.card = 2}) =
        {⟨Finset.univ, by decide⟩} := by
      ext ⟨I, hI⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.eq_univ_of_card I hI
    rw [huniq, Finset.sum_singleton]
    have hcol_eq : ∀ j : Fin 2, (KZ.orderIsoOfFin hKZ_card j).val =
        eYc.symm ⟨(Z.orderIsoOfFin hZ j).val,
          Finset.mem_compl.mpr
            (Finset.disjoint_right.mp hYZ (Z.orderIsoOfFin hZ j).property)⟩ := by
      let f : Fin 2 ↪o KZ :=
        OrderEmbedding.ofStrictMono
          (fun j => ⟨eYc.symm ⟨(Z.orderIsoOfFin hZ j).val,
            Finset.mem_compl.mpr (Finset.disjoint_right.mp hYZ (Z.orderIsoOfFin hZ j).property)⟩,
            Finset.mem_image.mpr ⟨⟨(Z.orderIsoOfFin hZ j).val, (Z.orderIsoOfFin hZ j).property⟩,
              Finset.mem_attach _ _, rfl⟩⟩)
          (fun a b hab => by
            change eYc.symm _ < eYc.symm _
            rw [eYc.symm.lt_iff_lt]
            exact (Z.orderIsoOfFin hZ).strictMono hab)
      have hsurj : Function.Surjective f := by
        rintro ⟨idx, hidx⟩
        obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hidx
        refine ⟨(Z.orderIsoOfFin hZ).symm ⟨z, hz⟩, Subtype.ext ?_⟩
        change eYc.symm ⟨(Z.orderIsoOfFin hZ ((Z.orderIsoOfFin hZ).symm ⟨z, hz⟩)).val, _⟩ =
          eYc.symm ⟨z, _⟩
        exact congrArg eYc.symm (Subtype.ext (congrArg (Subtype.val : ↥Z → Fin 6)
          ((Z.orderIsoOfFin hZ).apply_symm_apply ⟨z, hz⟩)))
      let g : Fin 2 ≃o KZ := RelIso.ofSurjective f hsurj
      intro j
      have hEq := congrArg (fun φ : Fin 2 ≃o Fin 2 => (g (φ j)).val)
        (orderIso_fin_eq_refl ((KZ.orderIsoOfFin hKZ_card).trans g.symm))
      simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply, OrderIso.refl_apply] at hEq
      exact hEq
    have hrow_eq :
        ∀ i : Fin 2, ((Finset.univ : Finset (Fin 2)).orderIsoOfFin (by decide) i).val = i := by
      intro i
      have hEq := congrArg (fun φ : Fin 2 ≃o Fin 2 => φ i)
        (orderIso_fin_eq_refl ((Finset.univ : Finset (Fin 2)).orderIsoOfFin (by decide) |>.trans
          { toFun := Subtype.val, invFun := fun x => ⟨x, Finset.mem_univ x⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            map_rel_iff' := Iff.rfl }))
      simpa using hEq
    congr 1; congr 1; ext i j
    rw [hcol_eq j, hrow_eq i, OrderIso.symm_apply_apply]
  rw [hsum_Z] at h1
  have hfac := schur_block_minor_normSq U S1 S3 Y Z S1 hS1 hS3 hY hZ hS1
    (Finset.Subset.refl S1) hS13 hYZ.symm hA3
  dsimp only at hfac
  have hZY4 : (Z ∪ Y).card = 4 := by rw [Finset.card_union_of_disjoint hYZ.symm, hZ, hY]
  have hU_eq : Complex.normSq (submat U (S1 ∪ S3) (Z ∪ Y) hS1S3 hZY4).det =
      Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z) hS1S3 hYZ4).det := by
    have hZY : Z ∪ Y = Y ∪ Z := Finset.union_comm Z Y
    congr 1; congr 1; ext i j
    simp only [submat]; congr 1
    exact orderIsoOfFin_val_congr (Z ∪ Y) (Y ∪ Z) hZY hZY4 hYZ4 rfl j j rfl
  rw [hU_eq] at hfac
  linarith

/-- Singleton `x`-bound for `facet_F01_n6_222` combining Schur dominance with block-Schur minor
factorization. -/
private lemma facet_F01_x_bound (U : Matrix (Fin 6) (Fin 6) ℂ)
    (S1 S3 Y : Finset (Fin 6)) (x : Fin 6)
    (hS1 : S1.card = 2) (hS3 : S3.card = 2) (hY : Y.card = 2)
    (hS13 : Disjoint S1 S3) (hxY : x ∉ Y) (hYx : (insert x Y).card = 3)
    (hA3 : IsUnit (submat U S3 Y hS3 hY).det)
    (Q : Matrix (Fin 2) (Fin 4) ℂ) :
    let hYc_card : Yᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hY]
    let eYc := Yᶜ.orderIsoOfFin hYc_card
    let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => U (S1.orderIsoOfFin hS1 i).val (Y.orderIsoOfFin hY j).val
    let R1 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S1.orderIsoOfFin hS1 i).val (eYc j).val
    let R3 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S3.orderIsoOfFin hS3 i).val (eYc j).val
    let S1p : Matrix (Fin 2) (Fin 4) ℂ := R1 - A1 * (submat U S3 Y hS3 hY)⁻¹ * R3
    let jx : Fin 4 := eYc.symm ⟨x, Finset.mem_compl.mpr hxY⟩
    ((submat (Qᴴ * Q) {jx} {jx} (Finset.card_singleton jx) (Finset.card_singleton jx)).det.re ≤
      ∑ I : {I : Finset (Fin 2) // I.card = 1},
        Complex.normSq (Matrix.det fun i j : Fin 1 =>
          S1p (I.val.orderIsoOfFin I.property i).val
            (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) j).val)) →
    Complex.normSq (submat U S3 Y hS3 hY).det *
        (submat (Qᴴ * Q) {jx} {jx} (Finset.card_singleton jx) (Finset.card_singleton jx)).det.re ≤
      ∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.val S3) (insert x Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.property), hS3])
          hYx).det := by
  intro hYc_card eYc A1 R1 R3 S1p jx hdomx
  have h1 := mul_le_mul_of_nonneg_left hdomx (Complex.normSq_nonneg (submat U S3 Y hS3 hY).det)
  rw [Finset.mul_sum] at h1
  have hsum_x :
      ∑ I : {I : Finset (Fin 2) // I.card = 1},
        Complex.normSq (submat U S3 Y hS3 hY).det *
          Complex.normSq (Matrix.det fun i j : Fin 1 =>
            S1p (I.val.orderIsoOfFin I.property i).val
              (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) j).val) =
      ∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.val S3) (insert x Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.property), hS3])
          hYx).det := by
    let e1 : {I : Finset (Fin 2) // I.card = 1} ≃ {a : Fin 6 // a ∈ S1} :=
      { toFun := fun I => S1.orderIsoOfFin hS1 (I.val.orderIsoOfFin I.property 0).val
        invFun := fun a => ⟨{(S1.orderIsoOfFin hS1).symm a}, Finset.card_singleton _⟩
        left_inv := fun ⟨I, hI⟩ => Subtype.ext (by
          obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hI
          have h0 : (({t} : Finset (Fin 2)).orderIsoOfFin (Finset.card_singleton t) 0).val = t :=
            Finset.mem_singleton.mp
              (({t} : Finset (Fin 2)).orderIsoOfFin (Finset.card_singleton t) 0).property
          simp [h0])
        right_inv := fun a => by
          have h0 : (({(S1.orderIsoOfFin hS1).symm a} : Finset (Fin 2)).orderIsoOfFin
              (Finset.card_singleton _) 0).val = (S1.orderIsoOfFin hS1).symm a :=
            Finset.mem_singleton.mp
              (({(S1.orderIsoOfFin hS1).symm a} : Finset (Fin 2)).orderIsoOfFin
                (Finset.card_singleton _) 0).property
          simp [h0] }
    rw [← Finset.sum_coe_sort S1.attach]
    let eAtt : {a : Fin 6 // a ∈ S1} ≃ S1.attach :=
      { toFun := fun a => ⟨a, Finset.mem_attach S1 a⟩
        invFun := fun a => a.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv (e1.trans eAtt) _ _ fun I => ?_
    set idx : Fin 2 := (I.val.orderIsoOfFin I.property 0).val
    set a := (S1.orderIsoOfFin hS1 idx)
    have hfac := schur_block_minor_normSq U S1 S3 Y {x} {a.val} hS1 hS3 hY
      (Finset.card_singleton x) (Finset.card_singleton a.val)
      (Finset.singleton_subset_iff.mpr a.property) hS13
      (Finset.disjoint_singleton_left.mpr hxY) hA3
    dsimp only at hfac
    have haS3 : ({a.val} ∪ S3).card = 1 + 2 := by
      rw [Finset.card_union_of_disjoint
            (hS13.mono_left (Finset.singleton_subset_iff.mpr a.property)),
          Finset.card_singleton, hS3]
    have hxY3 : ({x} ∪ Y).card = 1 + 2 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hxY),
          Finset.card_singleton, hY]
    have hInsA : (insert a.val S3).card = 3 := by
      rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 a.property), hS3]
    have hLHS_eq : Complex.normSq (submat U ({a.val} ∪ S3) ({x} ∪ Y) haS3 hxY3).det =
        Complex.normSq (submat U (insert a.val S3) (insert x Y) hInsA hYx).det := by
      have hs1 : {a.val} ∪ S3 = insert a.val S3 := Finset.singleton_union a.val S3
      have hs2 : {x} ∪ Y = insert x Y := Finset.singleton_union x Y
      refine congrArg Complex.normSq (congrArg Matrix.det (Matrix.ext fun p q => ?_))
      simp only [submat]
      exact congrArg₂ U
        (orderIsoOfFin_val_congr ({a.val} ∪ S3) (insert a.val S3) hs1 haS3 hInsA rfl p p rfl)
        (orderIsoOfFin_val_congr ({x} ∪ Y) (insert x Y) hs2 hxY3 hYx rfl q q rfl)
    rw [hLHS_eq] at hfac
    have hRHS_eq :
        (Matrix.det fun i j : Fin 1 =>
          S1p (I.val.orderIsoOfFin I.property i).val
            (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) j).val) =
        (Matrix.det fun i j : Fin 1 =>
          S1p ((S1.orderIsoOfFin hS1).symm
              ⟨(({a.val} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.val) i).val,
                Finset.singleton_subset_iff.mpr a.property
                  (({a.val} : Finset (Fin 6)).orderIsoOfFin
                    (Finset.card_singleton a.val) i).property⟩)
            (eYc.symm ⟨(({x} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton x) j).val,
                Finset.mem_compl.mpr
                  (Finset.disjoint_left.mp (Finset.disjoint_singleton_left.mpr hxY)
                    (({x} : Finset (Fin 6)).orderIsoOfFin
                      (Finset.card_singleton x) j).property)⟩)) := by
      congr 1; ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      have h0j : (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) 0).val = jx :=
        Finset.mem_singleton.mp
          (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) 0).property
      have h0a :
          (({a.val} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.val) 0).val = a.val :=
        Finset.mem_singleton.mp
          (({a.val} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.val) 0).property
      have h0x : (({x} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton x) 0).val = x :=
        Finset.mem_singleton.mp
          (({x} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton x) 0).property
      rw [h0j]
      congr 1
      · change idx = (S1.orderIsoOfFin hS1).symm ⟨_, _⟩
        have hsub :
            (⟨(({a.val} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.val) 0).val,
              Finset.singleton_subset_iff.mpr a.property
                (({a.val} : Finset (Fin 6)).orderIsoOfFin
                  (Finset.card_singleton a.val) 0).property⟩ : ↥S1) = a := Subtype.ext h0a
        rw [hsub]
        exact ((S1.orderIsoOfFin hS1).symm_apply_apply idx).symm
      · dsimp only [jx]
        exact congrArg eYc.symm (Subtype.ext h0x.symm)
    rw [hRHS_eq, ← hfac]; rfl
  linarith

/-- **Theorem 3, Part 3 (Explicit `n = 6 (2, 2, 2)` Facet `F01`, Including `det A3 = 0` Case):**
For ANY `U ∈ U(6)`, ANY disjoint 2-element row blocks `S1, S3 ⊆ Fin 6`, and ANY partition
`Fin 6 = Y ⊔ Z ⊔ {x1, x2}` (`|Y| = |Z| = 2`, `x1 ≠ x2`),
`q3(Y) ≤ C(2, 0, 2; Y ∪ Z) + C(1, 0, 2; Y ∪ {x1}) + C(1, 0, 2; Y ∪ {x2})`. -/
theorem facet_F01_n6_222 (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : U * Uᴴ = 1)
    (S1 S3 Y Z : Finset (Fin 6)) (x1 x2 : Fin 6)
    (hS1 : S1.card = 2) (hS3 : S3.card = 2) (hY : Y.card = 2) (hZ : Z.card = 2)
    (hS13 : Disjoint S1 S3) (hYZ : Disjoint Y Z)
    (hx1Y : x1 ∉ Y) (hx2Y : x2 ∉ Y) (hx1Z : x1 ∉ Z) (hx2Z : x2 ∉ Z) (hx12 : x1 ≠ x2) :
    let hS1S3 : (S1 ∪ S3).card = 4 := by rw [Finset.card_union_of_disjoint hS13, hS1, hS3]
    let hYZ4 : (Y ∪ Z).card = 4 := by rw [Finset.card_union_of_disjoint hYZ, hY, hZ]
    let hYx1 : (insert x1 Y).card = 3 := by rw [Finset.card_insert_of_notMem hx1Y, hY]
    let hYx2 : (insert x2 Y).card = 3 := by rw [Finset.card_insert_of_notMem hx2Y, hY]
    Complex.normSq (submat U S3 Y hS3 hY).det ≤
      Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z) hS1S3 hYZ4).det +
      (∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.val S3) (insert x1 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.property), hS3])
          hYx1).det) +
      (∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.val S3) (insert x2 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.property), hS3])
          hYx2).det) := by
  intro hS1S3 hYZ4 hYx1 hYx2
  set A3 : Matrix (Fin 2) (Fin 2) ℂ := submat U S3 Y hS3 hY
  by_cases hA3_0 : A3.det = 0
  · rw [hA3_0, map_zero]
    have h0 : 0 ≤ Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z) hS1S3 hYZ4).det :=
      Complex.normSq_nonneg _
    have h1 : 0 ≤ ∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.val S3) (insert x1 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.property), hS3])
          hYx1).det :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h2 : 0 ≤ ∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.val S3) (insert x2 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.property), hS3])
          hYx2).det :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  · have hA3 : IsUnit A3.det := isUnit_iff_ne_zero.mpr hA3_0
    have hYc_card : Yᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hY]
    set eYc := Yᶜ.orderIsoOfFin hYc_card
    let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => U (S1.orderIsoOfFin hS1 i).val (Y.orderIsoOfFin hY j).val
    let R1 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S1.orderIsoOfFin hS1 i).val (eYc j).val
    let R3 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S3.orderIsoOfFin hS3 i).val (eYc j).val
    have hrow_ip : ∀ r s : Fin 6,
        (∑ j : Fin 2, U r (Y.orderIsoOfFin hY j).val * star (U s (Y.orderIsoOfFin hY j).val)) +
        (∑ j : Fin 4, U r (eYc j).val * star (U s (eYc j).val)) = if r = s then 1 else 0 := by
      intro r s
      have h1 :
          ∑ j : Fin 2, U r (Y.orderIsoOfFin hY j).val * star (U s (Y.orderIsoOfFin hY j).val) =
          ∑ x ∈ Y, U r x * star (U s x) := by
        rw [← Finset.sum_coe_sort Y (fun x => U r x * star (U s x))]
        exact Fintype.sum_equiv (Y.orderIsoOfFin hY).toEquiv _ _ fun _ => rfl
      have h2 : ∑ j : Fin 4, U r (eYc j).val * star (U s (eYc j).val) =
          ∑ x ∈ Yᶜ, U r x * star (U s x) := by
        rw [← Finset.sum_coe_sort Yᶜ (fun x => U r x * star (U s x))]
        exact Fintype.sum_equiv eYc.toEquiv _ _ fun _ => rfl
      rw [h1, h2, Finset.sum_add_sum_compl]
      have hent := congrFun (congrFun hU r) s
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
    have h11 : A1 * A1ᴴ + R1 * R1ᴴ = 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      have h := hrow_ip (S1.orderIsoOfFin hS1 i).val (S1.orderIsoOfFin hS1 j).val
      simpa [A1, R1, Subtype.val_inj, OrderIso.apply_eq_iff_eq] using h
    have h33 : A3 * A3ᴴ + R3 * R3ᴴ = 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      have h := hrow_ip (S3.orderIsoOfFin hS3 i).val (S3.orderIsoOfFin hS3 j).val
      simpa [A3, submat, R3, Subtype.val_inj, OrderIso.apply_eq_iff_eq] using h
    have h13 : A1 * A3ᴴ + R1 * R3ᴴ = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
      have h := hrow_ip (S1.orderIsoOfFin hS1 i).val (S3.orderIsoOfFin hS3 j).val
      have hne : (S1.orderIsoOfFin hS1 i).val ≠ (S3.orderIsoOfFin hS3 j).val :=
        fun heq => Finset.disjoint_left.mp hS13 (S1.orderIsoOfFin hS1 i).property
          (heq ▸ (S3.orderIsoOfFin hS3 j).property)
      rw [ite_eq_right hne] at h
      simpa [A1, A3, submat, R1, R3] using h
    let S1p : Matrix (Fin 2) (Fin 4) ℂ := R1 - A1 * A3⁻¹ * R3
    have hG_psd : (S1p * S1pᴴ - 1).PosSemidef := (schur_gram_identity A1 R1 A3 R3 h11 h33 h13 hA3).2
    obtain ⟨Q, hQ, hdom⟩ := schur_complement_psd_minor_dominance S1p hG_psd
    let KZ : Finset (Fin 4) := Z.attach.image fun z =>
      eYc.symm ⟨z.val, Finset.mem_compl.mpr (Finset.disjoint_right.mp hYZ z.property)⟩
    let j1 : Fin 4 := eYc.symm ⟨x1, Finset.mem_compl.mpr hx1Y⟩
    let j2 : Fin 4 := eYc.symm ⟨x2, Finset.mem_compl.mpr hx2Y⟩
    have hKZ_card : KZ.card = 2 := by
      dsimp only [KZ]
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
        have := congrArg (fun idx => (eYc idx).val) h; simpa using this)),
        Finset.card_attach, hZ]
    have hj1_notZ : j1 ∉ KZ := by
      intro hmem
      obtain ⟨⟨z, hz⟩, _, heq⟩ := Finset.mem_image.mp hmem
      have hzx : z = x1 := by
        have := congrArg (fun idx => (eYc idx).val) heq; simpa [j1] using this
      exact hx1Z (hzx ▸ hz)
    have hj2_notZ : j2 ∉ KZ := by
      intro hmem
      obtain ⟨⟨z, hz⟩, _, heq⟩ := Finset.mem_image.mp hmem
      have hzx : z = x2 := by
        have := congrArg (fun idx => (eYc idx).val) heq; simpa [j2] using this
      exact hx2Z (hzx ▸ hz)
    have hj12 : j1 ≠ j2 := fun h => hx12 (by
      have := congrArg (fun idx => (eYc idx).val) h; simpa [j1, j2] using this)
    have hQ_ge1 := frame2x4_minor_sum_ge_one Q hQ KZ j1 j2 hKZ_card hj1_notZ hj2_notZ hj12
    have hq3_nn : 0 ≤ Complex.normSq A3.det := Complex.normSq_nonneg _
    have hZ_bound := facet_F01_Z_bound U S1 S3 Y Z hS1 hS3 hY hZ hS13 hYZ hA3 Q hKZ_card
      (hdom KZ hKZ_card)
    have hx1_b := facet_F01_x_bound U S1 S3 Y x1 hS1 hS3 hY hS13 hx1Y hYx1 hA3 Q
      (hdom {j1} (Finset.card_singleton j1))
    have hx2_b := facet_F01_x_bound U S1 S3 Y x2 hS1 hS3 hY hS13 hx2Y hYx2 hA3 Q
      (hdom {j2} (Finset.card_singleton j2))
    nlinarith [hQ_ge1, hZ_bound, hx1_b, hx2_b, hq3_nn]

end Theorem3


end DPPAndSharpness

end
end

end Papers.marcus_de_oliveira_3eig_povm
