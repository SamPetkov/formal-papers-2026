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

public import Papers.marcus_de_oliveira_3eig_povm.MarcusDeOliveiraCore

/-!
# Complex normal spectral theorem, normal-matrix Theorem 5B, and Theorem 4 equivalence

Self-contained complex normal spectral theorem via Householder induction, full normal-matrix
Theorem 5B (`marcus_de_oliveira_normal_three_eig_N_minus_3`), and Theorem 4 equivalence
(`povm_k_3_iff_eigenvalue_independent_moc`).
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace MarcusDeOliveira3Eig

/-! ### Section 5: Complex Normal Spectral Theorem, Normal-Matrix Form & Naimark Dilation -/

/-- Householder unitary matrix whose 0-th column is an arbitrary unit vector `v₀ ∈ ℂ^{n+1}`. -/
lemma exists_unitary_col_zero {n : ℕ} (v₀ : Fin (n + 1) → ℂ)
    (hv₀ : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i = 1) :
    ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      V * Vᴴ = 1 ∧ ∀ i : Fin (n + 1), V i 0 = v₀ i := by
  let r : ℝ := Real.sqrt (Complex.normSq (v₀ 0))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r * r = Complex.normSq (v₀ 0) := Real.mul_self_sqrt (Complex.normSq_nonneg _)
  let θ : ℂ := if v₀ 0 = 0 then 1 else - v₀ 0 / (r : ℂ)
  have hθ_unit : star θ * θ = 1 := by
    by_cases h0 : v₀ 0 = 0
    · simp [θ, h0]
    · have hns_pos : 0 < Complex.normSq (v₀ 0) := Complex.normSq_pos.mpr h0
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hmul : star (v₀ 0) * v₀ 0 = (r : ℂ) * (r : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.ofReal_mul, hr_sq]
      simp only [θ, ite_eq_right h0, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]
      field_simp [hr_ne]
      rw [← Complex.star_def]
      linear_combination hmul
  have hθ_v0 : star θ * v₀ 0 = -(r : ℂ) := by
    by_cases h0 : v₀ 0 = 0
    · simp [θ, r, h0]
    · have hns_pos : 0 < Complex.normSq (v₀ 0) := Complex.normSq_pos.mpr h0
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hmul : star (v₀ 0) * v₀ 0 = (r : ℂ) * (r : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.ofReal_mul, hr_sq]
      simp only [θ, ite_eq_right h0, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]
      field_simp [hr_ne]
      rw [← Complex.star_def]
      linear_combination -hmul
  have hv0_θ : θ * star (v₀ 0) = -(r : ℂ) := by
    have h := congrArg star hθ_v0
    rw [star_mul', star_star, star_neg, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def] at h
    exact mul_comm (star (v₀ 0)) θ ▸ h
  let u : Fin (n + 1) → ℂ := fun i => θ * (if i = 0 then 1 else 0) - v₀ i
  have hu_norm : ∑ k : Fin (n + 1), star (u k) * u k = 2 * (1 + (r : ℂ)) := by
    have hexp : ∀ k : Fin (n + 1), star (u k) * u k =
        (if k = 0 then star θ * θ - star θ * v₀ 0 - θ * star (v₀ 0) else 0) +
          star (v₀ k) * v₀ k := by
      intro k
      dsimp only [u]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, mul_one, star_sub]; ring
      · simp [hk]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      hv₀, hθ_unit, hθ_v0, hv0_θ]
    ring
  have h1r_ne : (1 + (r : ℂ)) ≠ 0 := by
    have h1r : (0 : ℝ) < 1 + r := by linarith
    exact_mod_cast ne_of_gt h1r
  let c : ℂ := (1 + (r : ℂ))⁻¹
  have hc_star : star c = c := by
    dsimp only [c]
    rw [star_inv₀, star_add, star_one, Complex.star_def, Complex.conj_ofReal]
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun i j => (if i = j then 1 else 0) - c * u i * star (u j)
  have hH_herm : Hᴴ = H := by
    ext i j
    simp only [Matrix.conjTranspose_apply]
    simp only [H, star_sub, star_mul, star_star, hc_star]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  have hH_sq : H * H = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [H]
    have hsplit : ∀ k : Fin (n + 1),
        ((if i = k then (1 : ℂ) else 0) - c * u i * star (u k)) *
        ((if k = j then (1 : ℂ) else 0) - c * u k * star (u j)) =
        (if i = k then (if k = j then 1 else 0) else 0) -
        (if i = k then c * u k * star (u j) else 0) -
        (if k = j then c * u i * star (u k) else 0) +
        (c * c * u i * star (u j)) * (star (u k) * u k) := by
      intro k
      by_cases hik : i = k
      · subst hik
        by_cases hkj : i = j <;> simp [hkj] <;> ring
      · by_cases hkj : k = j
        · subst hkj; simp [hik]; ring
        · simp [hik, hkj]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm]
    have hs1 : ∑ k : Fin (n + 1), (if i = k then (if k = j then (1 : ℂ) else 0) else 0) =
        if i = j then 1 else 0 := by simp [Finset.sum_ite_eq]
    have hs2 : ∑ k : Fin (n + 1), (if i = k then c * u k * star (u j) else 0) =
        c * u i * star (u j) := by simp [Finset.sum_ite_eq]
    have hs3 : ∑ k : Fin (n + 1), (if k = j then c * u i * star (u k) else 0) =
        c * u i * star (u j) := by simp [Finset.sum_ite_eq']
    rw [hs1, hs2, hs3]
    have hc_cancel : c * (1 + (r : ℂ)) = 1 := inv_mul_cancel₀ h1r_ne
    calc (if i = j then (1 : ℂ) else 0) - c * u i * star (u j) - c * u i * star (u j) +
          c * c * u i * star (u j) * (2 * (1 + (r : ℂ)))
        = (if i = j then (1 : ℂ) else 0) +
          2 * c * u i * star (u j) * (c * (1 + (r : ℂ)) - 1) := by ring
      _ = if i = j then 1 else 0 := by rw [hc_cancel, sub_self, mul_zero, add_zero]
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := θ • H
  refine ⟨V, ?_, ?_⟩
  · dsimp only [V]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hH_herm, hH_sq, smul_smul,
      mul_comm, hθ_unit, one_smul]
  · intro i
    dsimp only [V, H, Matrix.smul_apply, smul_eq_mul]
    have hu0 : star (u 0) * θ = 1 + (r : ℂ) := by
      dsimp only [u]
      simp only [↓reduceIte, mul_one, star_sub]
      rw [sub_mul, hθ_unit]
      have h' : star (v₀ 0) * θ = -(r : ℂ) := by rw [mul_comm, hv0_θ]
      rw [h']; ring
    have hc_cancel : c * (1 + (r : ℂ)) = 1 := inv_mul_cancel₀ h1r_ne
    calc θ * ((if i = 0 then (1 : ℂ) else 0) - c * u i * star (u 0))
        = θ * (if i = 0 then (1 : ℂ) else 0) - (c * (star (u 0) * θ)) * u i := by ring
      _ = θ * (if i = 0 then (1 : ℂ) else 0) - 1 * u i := by rw [hu0, hc_cancel]
      _ = v₀ i := by dsimp only [u]; ring

/-- Helper: any normal `(n + 1) × (n + 1)` matrix with split charpoly has a unit eigenvector
for both `A` (with eigenvalue `α 0`) and `Aᴴ` (with eigenvalue `star (α 0)`). -/
private lemma exists_unit_eigenvector_normal {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (α : Fin (n + 1) → ℂ)
    (hA_norm : A * Aᴴ = Aᴴ * A)
    (hα : A.charpoly = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (α i))) :
    ∃ v₀ : Fin (n + 1) → ℂ,
      (∑ i : Fin (n + 1), star (v₀ i) * v₀ i = 1) ∧
      A *ᵥ v₀ = α 0 • v₀ ∧
      Aᴴ *ᵥ v₀ = star (α 0) • v₀ := by
  let μ : ℂ := α 0
  have hdet0 : (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - A).det = 0 := by
    have heval_zero : A.charpoly.eval μ = 0 := by
      rw [hα, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp [μ])
    have hmap := RingHom.map_det (Polynomial.evalRingHom μ) (Matrix.charmatrix A)
    have hchar_eval : A.charpoly.eval μ =
        (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - A).det := by
      change Polynomial.evalRingHom μ (Matrix.charmatrix A).det = _
      rw [hmap]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Polynomial.coe_evalRingHom]
      by_cases hij : i = j <;> simp [hij]
    rw [← hchar_eval, heval_zero]
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hw_eig : A *ᵥ w = μ • w := by
    have h1 : (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *ᵥ w - A *ᵥ w = 0 := by
      simpa [Matrix.sub_mulVec] using hw_ker
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact (sub_eq_zero.mp h1).symm
  have hw_norm_pos : 0 < ∑ i : Fin (n + 1), Complex.normSq (w i) := by
    have ⟨i₀, hi₀⟩ : ∃ i₀, w i₀ ≠ 0 := by
      by_contra h
      apply hw_ne
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
  let s : ℝ := Real.sqrt (∑ i : Fin (n + 1), Complex.normSq (w i))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_norm_pos
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  let v₀ : Fin (n + 1) → ℂ := ((s : ℂ)⁻¹) • w
  have hv₀_unit : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i = 1 := by
    have hs_sq : (s : ℂ) * (s : ℂ) = ∑ i : Fin (n + 1), star (w i) * w i := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hw_norm_pos), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hpull : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i =
        ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * ∑ i : Fin (n + 1), star (w i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v₀, Pi.smul_apply, smul_eq_mul, star_mul, star_inv₀, Complex.star_def,
        Complex.conj_ofReal]
      ring
    rw [hpull, ← hs_sq]
    field_simp [hs_ne]
  have hv₀_eig : A *ᵥ v₀ = μ • v₀ := by
    dsimp only [v₀]
    rw [Matrix.mulVec_smul, hw_eig, smul_comm]
  have hv₀_eig_star : Aᴴ *ᵥ v₀ = star μ • v₀ := by
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A - μ • 1
    have hBstar : Bᴴ = Aᴴ - star μ • 1 := by
      ext i j
      simp only [B, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, star_sub]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hB_norm : B * Bᴴ = Bᴴ * B := by
      rw [hBstar]
      calc (A - μ • 1) * (Aᴴ - star μ • 1)
          = A * Aᴴ - star μ • A - μ • Aᴴ + (μ * star μ) • 1 := by
            simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.one_mul, smul_smul, mul_comm (star μ) μ]
            abel
        _ = Aᴴ * A - star μ • A - μ • Aᴴ + (star μ * μ) • 1 := by
            rw [hA_norm, mul_comm μ (star μ)]
        _ = (Aᴴ - star μ • 1) * (A - μ • 1) := by
            simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.one_mul, smul_smul, mul_comm μ (star μ)]
            abel
    have hBv0 : B *ᵥ v₀ = 0 := by
      dsimp only [B]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv₀_eig, sub_self]
    have hnorm0 : ∑ i : Fin (n + 1), Complex.normSq ((Bᴴ *ᵥ v₀) i) = 0 := by
      have hC : ((∑ i : Fin (n + 1), Complex.normSq ((Bᴴ *ᵥ v₀) i) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum]
        have h1 : ∑ i : Fin (n + 1), (Complex.normSq ((Bᴴ *ᵥ v₀) i) : ℂ) =
            star v₀ ⬝ᵥ ((B * Bᴴ) *ᵥ v₀) := by
          calc ∑ i : Fin (n + 1), (Complex.normSq ((Bᴴ *ᵥ v₀) i) : ℂ)
              = ∑ i : Fin (n + 1), star ((Bᴴ *ᵥ v₀) i) * (Bᴴ *ᵥ v₀) i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Complex.star_def, mul_comm, Complex.mul_conj]
            _ = star (Bᴴ *ᵥ v₀) ⬝ᵥ (Bᴴ *ᵥ v₀) := rfl
            _ = (star v₀ ᵥ* B) ⬝ᵥ (Bᴴ *ᵥ v₀) := by
                congr 1
                ext j
                simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
                  Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
                refine Finset.sum_congr rfl fun k _ => mul_comm _ _
            _ = star v₀ ⬝ᵥ (B *ᵥ (Bᴴ *ᵥ v₀)) := (Matrix.dotProduct_mulVec _ _ _).symm
            _ = star v₀ ⬝ᵥ ((B * Bᴴ) *ᵥ v₀) := by rw [Matrix.mulVec_mulVec]
        rw [h1, hB_norm, ← Matrix.mulVec_mulVec, hBv0, Matrix.mulVec_zero, dotProduct_zero]
      exact Complex.ofReal_injective hC
    have hBstar_v0 : Bᴴ *ᵥ v₀ = 0 := by
      funext i
      have hi : Complex.normSq ((Bᴴ *ᵥ v₀) i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp
          hnorm0 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp hi
    rw [hBstar, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hBstar_v0
    exact sub_eq_zero.mp hBstar_v0
  exact ⟨v₀, hv₀_unit, hv₀_eig, hv₀_eig_star⟩

/-- Complex Normal Matrix Spectral Theorem (self-contained via Householder induction). -/
theorem exists_unitary_diagonal_of_normal_charpoly :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (α : Fin n → ℂ),
      A * Aᴴ = Aᴴ * A →
      A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) →
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        U * Uᴴ = 1 ∧ A = U * Matrix.diagonal α * Uᴴ
  | 0, A, α, _, _ => by
      refine ⟨1, by simp, ?_⟩
      ext i; exact Fin.elim0 i
  | n + 1, A, α, hA_norm, hα => by
      let μ : ℂ := α 0
      obtain ⟨v₀, hv₀_unit, hv₀_eig, hv₀_eig_star⟩ :=
        exists_unit_eigenvector_normal A α hA_norm hα
      obtain ⟨V, hV_unit, hV_col0⟩ := exists_unitary_col_zero v₀ hv₀_unit
      have hV_unit' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV_unit
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Vᴴ * A * V
      have hM_col0 : ∀ i : Fin (n + 1), M i 0 = if i = 0 then μ else 0 := by
        intro i
        have h1 : M i 0 = ∑ k : Fin (n + 1), Vᴴ i k * (A *ᵥ v₀) k := by
          dsimp only [M]
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => by rw [hV_col0 l]
        rw [h1, hv₀_eig]
        have h2 : ∑ k : Fin (n + 1), Vᴴ i k * (μ • v₀) k = μ * (Vᴴ * V) i 0 := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, hV_col0 k]
          ring
        rw [h2, hV_unit', Matrix.one_apply]
        by_cases hi : i = 0 <;> simp [hi]
      have hM_row0 : ∀ j : Fin (n + 1), M 0 j = if j = 0 then μ else 0 := by
        intro j
        have h1 : M 0 j = ∑ k : Fin (n + 1), star ((Aᴴ *ᵥ v₀) k) * V k j := by
          dsimp only [M]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Matrix.mul_apply]
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply,
            star_star, hV_col0]
          refine Finset.sum_congr rfl fun l _ => mul_comm _ _
        rw [h1, hv₀_eig_star]
        have h2 : ∑ k : Fin (n + 1), star ((star μ • v₀) k) * V k j = μ * (Vᴴ * V) 0 j := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_star, Matrix.conjTranspose_apply,
            hV_col0 k]
          ring
        rw [h2, hV_unit', Matrix.one_apply]
        by_cases hj : j = 0 <;> simp [hj, eq_comm]
      let A' : Matrix (Fin n) (Fin n) ℂ := fun i j => M i.succ j.succ
      have hM_norm : M * Mᴴ = Mᴴ * M := by
        have hMstar : Mᴴ = Vᴴ * Aᴴ * V := by
          dsimp only [M]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hMstar]
        calc (Vᴴ * A * V) * (Vᴴ * Aᴴ * V)
            = Vᴴ * A * (V * Vᴴ) * Aᴴ * V := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (A * Aᴴ) * V := by rw [hV_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Vᴴ * (Aᴴ * A) * V := by rw [hA_norm]
          _ = Vᴴ * Aᴴ * (V * Vᴴ) * A * V := by
                rw [hV_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Vᴴ * Aᴴ * V) * (Vᴴ * A * V) := by simp only [Matrix.mul_assoc]
      have hA'_norm : A' * A'ᴴ = A'ᴴ * A' := by
        ext i j
        have h := congrFun (congrFun hM_norm i.succ) j.succ
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
          hM_row0, hM_col0, Fin.succ_ne_zero, ↓reduceIte, star_zero, mul_zero, zero_add] at h
        exact h
      have hM_charpoly : M.charpoly = (Polynomial.X - Polynomial.C μ) * A'.charpoly := by
        dsimp only [Matrix.charpoly]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hrest : ∑ j : Fin n,
            (-1 : Polynomial ℂ) ^ (j.succ : ℕ) * Matrix.charmatrix M 0 j.succ *
              ((Matrix.charmatrix M).submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 : Matrix.charmatrix M 0 j.succ = 0 := by
            simp [hM_row0 j.succ, (Fin.succ_ne_zero j).symm]
          rw [h0, mul_zero, zero_mul]
        rw [hrest, add_zero]
        have h00 : Matrix.charmatrix M 0 0 = Polynomial.X - Polynomial.C μ := by
          simp [hM_row0 0]
        have hsub : (Matrix.charmatrix M).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
            Matrix.charmatrix A' := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.charmatrix_apply,
            Matrix.diagonal_apply, Fin.succ_inj]
          rfl
        rw [h00, hsub]; simp
      have hM_eq_A_char : M.charpoly = A.charpoly := by
        dsimp only [M]
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV_unit, Matrix.one_mul]
      have hA'_char : A'.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i.succ)) := by
        have hprod : (Polynomial.X - Polynomial.C μ) * A'.charpoly =
            (Polynomial.X - Polynomial.C μ) *
              ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i.succ)) := by
          rw [← hM_charpoly, hM_eq_A_char, hα, Fin.prod_univ_succ]
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero μ) hprod
      obtain ⟨U', hU'_unit, hA'_diag⟩ :=
        exists_unitary_diagonal_of_normal_charpoly A' (fun i => α i.succ) hA'_norm hA'_char
      let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (fun j => U' i j))
      have hW_unit : W * Wᴴ = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Fin.sum_univ_succ, W]
        · intro b; simp [Fin.sum_univ_succ, (Fin.succ_ne_zero b).symm, W]
        · intro a; simp [Fin.sum_univ_succ, W]
        · intro b a
          have hab := congrFun (congrFun hU'_unit a) b
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hab
          simpa [Fin.sum_univ_succ, W] using hab
      have hM_diag : M = W * Matrix.diagonal α * Wᴴ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Fin.sum_univ_succ, W, hM_row0, μ]
        · intro b; simp [Fin.sum_univ_succ, W, hM_row0]
        · intro a; simp [Fin.sum_univ_succ, W, hM_col0]
        · intro b a
          have hab := congrFun (congrFun hA'_diag a) b
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hab
          simpa [Fin.sum_univ_succ, W, A'] using hab
      refine ⟨V * W, ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW_unit,
          Matrix.one_mul, hV_unit]
      · have hA_eq : A = V * M * Vᴴ := by
          dsimp only [M]
          simp only [Matrix.mul_assoc, hV_unit, Matrix.mul_one]
          rw [← Matrix.mul_assoc V, hV_unit, Matrix.one_mul]
        rw [hA_eq, hM_diag, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-- **Theorem 5B (Full Normal-Matrix Form for Arbitrary `A * Aᴴ = Aᴴ * A`, `B * Bᴴ = Bᴴ * B`):**
For ALL `N : ℕ` and arbitrary complex normal `N × N` matrices `A, B` with eigenvalue tuples
`α, β : Fin N → ℂ`, whenever `α` takes at most 3 distinct values and `β` has an eigenvalue of
multiplicity at least `N - 3`, `det (A + B) ∈ convexHull ℝ {∏ i, (α i + β (σ i)) | σ ∈ S_N}`. -/
theorem marcus_de_oliveira_normal_three_eig_N_minus_3
    {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A * Aᴴ = Aᴴ * A) (hB : B * Bᴴ = Bᴴ * B)
    {α β : Fin N → ℂ}
    (hα : A.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (α i)))
    (hβ : B.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (β i)))
    (h3 : (Finset.univ.image α).card ≤ 3)
    (hBspec : ∃ μ₀ : ℂ, (Finset.univ.filter fun i : Fin N => β i ≠ μ₀).card ≤ 3) :
    (A + B).det ∈ convexHull ℝ { ∏ i : Fin N, (α i + β (σ i)) | σ : Equiv.Perm (Fin N) } := by
  obtain ⟨U₁, hU₁, hA_eq⟩ := exists_unitary_diagonal_of_normal_charpoly A α hA hα
  obtain ⟨U₂, hU₂, hB_eq⟩ := exists_unitary_diagonal_of_normal_charpoly B β hB hβ
  let U1u : unitary (Matrix (Fin N) (Fin N) ℂ) :=
    ⟨U₁, (Matrix.mem_unitaryGroup_iff).mpr (by simpa [Matrix.star_eq_conjTranspose] using hU₁)⟩
  let U2u : unitary (Matrix (Fin N) (Fin N) ℂ) :=
    ⟨U₂, (Matrix.mem_unitaryGroup_iff).mpr (by simpa [Matrix.star_eq_conjTranspose] using hU₂)⟩
  have hAB : A + B =
      (U1u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal α * (star U1u : Matrix (Fin N) (Fin N) ℂ) +
      (U2u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal β *
        (star U2u : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hA_eq, hB_eq]; rfl
  rw [hAB]
  exact marcus_de_oliveira_three_eig_N_minus_3 (Fin N) α β U1u U2u h3 hBspec

/-! ### Section 6: Theorem 4 — Exact Equivalence `POVM(k, 3) ↔ Eigenvalue-Independent MOC` -/

/-- Every complex PSD matrix `A : k × k` admits a square-root Gram factor `S : k × k`
(`Sᴴ * S = A`). -/
lemma exists_psd_gram_factor {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix (Fin k) (Fin k) ℂ, Sᴴ * S = A := by
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hnatdeg : A.charpoly.natDegree = k := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = k := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hnatdeg]
  let eRoots : Fin k ≃ Fin A.charpoly.roots.toList.length :=
    finCongr (by rw [Multiset.length_toList, hcard])
  let α : Fin k → ℂ := fun i => A.charpoly.roots.toList.get (eRoots i)
  have hchar : A.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i)) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hcard, hnatdeg])
    rw [← hprod, ← Multiset.coe_toList A.charpoly.roots, Multiset.map_coe, Multiset.prod_coe]
    symm
    calc ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i))
        = ∏ j : Fin A.charpoly.roots.toList.length,
            (Polynomial.X - Polynomial.C (A.charpoly.roots.toList.get j)) :=
          Fintype.prod_equiv eRoots _ _ (fun _ => rfl)
      _ = (List.ofFn fun j : Fin A.charpoly.roots.toList.length =>
            Polynomial.X - Polynomial.C (A.charpoly.roots.toList.get j)).prod :=
          List.prod_ofFn.symm
      _ = (A.charpoly.roots.toList.map fun a => Polynomial.X - Polynomial.C a).prod := by
          congr 1; exact List.ext_getElem (by simp) (fun i hi _ => by simp)
  have hAnorm : A * Aᴴ = Aᴴ * A := by rw [hA.isHermitian.eq]
  obtain ⟨U, hU, hA_eq⟩ := exists_unitary_diagonal_of_normal_charpoly A α hAnorm hchar
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hα_real : ∀ i : Fin k, 0 ≤ (α i).re ∧ ((α i).re : ℂ) = α i := by
    intro i
    let v : Fin k → ℂ := fun r => U r i
    have hquad : star v ⬝ᵥ A.mulVec v = α i := by
      have h1 : (Uᴴ * A * U) i i = α i := by
        rw [hA_eq]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, Matrix.mul_one,
            Matrix.diagonal_apply_eq]
      rw [← h1, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, v]
    have hre : 0 ≤ (α i).re := by rw [← hquad]; exact POVM3.posSemidef_quad_re_nonneg hA v
    have hcast : ((α i).re : ℂ) = α i := by
      rw [← hquad]; exact POVM3.herm_quad_ofReal hA.isHermitian v
    exact ⟨hre, hcast⟩
  let S : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (Real.sqrt (α i).re : ℂ)) * Uᴴ
  refine ⟨S, ?_⟩
  dsimp only [S]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _)ᴴ, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
  have hdiag :
      (fun i : Fin k => star ((Real.sqrt (α i).re : ℂ)) * (Real.sqrt (α i).re : ℂ)) = α := by
    funext i
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hα_real i).1, (hα_real i).2]
  simp only [Pi.star_apply]
  rw [hdiag, ← Matrix.mul_assoc, ← hA_eq]

/-- Complete any isometry `V : Matrix (Fin m) (Fin k) ℂ` (`k ≤ m`, `Vᴴ * V = 1`) to a unitary
`U : Matrix (Fin m) (Fin m) ℂ` (`U * Uᴴ = 1`) whose first `k` columns equal `V`! -/
lemma exists_unitary_complete_isometry :
    ∀ {k m : ℕ} (hkm : k ≤ m) (V : Matrix (Fin m) (Fin k) ℂ),
      Vᴴ * V = 1 →
      ∃ U : Matrix (Fin m) (Fin m) ℂ,
        U * Uᴴ = 1 ∧ ∀ (i : Fin m) (j : Fin k), U i ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ = V i j
  | 0, m, _, _, _ => ⟨1, by simp, fun _ j => Fin.elim0 j⟩
  | k + 1, 0, hkm, _, _ => absurd hkm (by omega)
  | k + 1, m + 1, hkm, V, hV => by
      let v₀ : Fin (m + 1) → ℂ := fun i => V i 0
      have hv₀ : ∑ i : Fin (m + 1), star (v₀ i) * v₀ i = 1 := by
        have h00 := congrFun (congrFun hV 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, v₀] using h00
      obtain ⟨H, hH, hH_col0⟩ := exists_unitary_col_zero v₀ hv₀
      have hH' : Hᴴ * H = 1 := mul_eq_one_comm.mp hH
      let HV : Matrix (Fin (m + 1)) (Fin (k + 1)) ℂ := Hᴴ * V
      have hHV_row0 : ∀ j : Fin k, HV 0 j.succ = 0 := by
        intro j
        have h0j := congrFun (congrFun hV 0) j.succ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          (Fin.succ_ne_zero j).symm, ↓reduceIte] at h0j
        simp only [HV, Matrix.mul_apply, Matrix.conjTranspose_apply, hH_col0]
        exact h0j
      let V' : Matrix (Fin m) (Fin k) ℂ := fun i j => HV i.succ j.succ
      have hV' : V'ᴴ * V' = 1 := by
        ext j₁ j₂
        have h12 : (HVᴴ * HV) j₁.succ j₂.succ = (1 : Matrix (Fin k) (Fin k) ℂ) j₁ j₂ := by
          have heq : HVᴴ * HV = 1 := by
            dsimp only [HV]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
                ← Matrix.mul_assoc H, hH, Matrix.one_mul, hV]
          simp only [heq, Matrix.one_apply, Fin.succ_inj]
        rw [← h12]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
        simp only [hHV_row0, star_zero, zero_mul, zero_add, V']
      obtain ⟨U', hU', hU'_cols⟩ :=
        exists_unitary_complete_isometry (Nat.le_of_succ_le_succ hkm) V' hV'
      let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (fun j => U' i j))
      have hW : W * Wᴴ = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Fin.sum_univ_succ, W]
        · intro b; simp [Fin.sum_univ_succ, (Fin.succ_ne_zero b).symm, W]
        · intro a; simp [Fin.sum_univ_succ, W]
        · intro b a
          have hab := congrFun (congrFun hU' a) b
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hab
          simpa [Fin.sum_univ_succ, W] using hab
      refine ⟨H * W, ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW,
            Matrix.one_mul, hH]
      · intro i j
        refine Fin.cases ?_ ?_ j
        · have h0 :
              (⟨(0 : Fin (k + 1)).val, lt_of_lt_of_le (0 : Fin (k + 1)).isLt hkm⟩ : Fin (m + 1)) =
              0 := Fin.ext rfl
          rw [h0]
          simp only [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [W, Fin.cons_zero, Fin.cons_succ, mul_one, mul_zero,
            Finset.sum_const_zero, add_zero]
          exact hH_col0 i
        · intro j'
          have hidx : (⟨j'.succ.val, lt_of_lt_of_le j'.succ.isLt hkm⟩ : Fin (m + 1)) =
              (⟨j'.val, lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le_succ hkm)⟩ : Fin m).succ :=
            Fin.ext rfl
          have hWcol : ∀ l : Fin (m + 1), W l ⟨j'.succ.val, lt_of_lt_of_le j'.succ.isLt hkm⟩ =
              HV l j'.succ := by
            intro l
            rw [hidx]
            refine Fin.cases ?_ ?_ l
            · simp only [W, Fin.cons_zero, Fin.cons_succ, hHV_row0 j']
            · intro l'
              simp only [W, Fin.cons_succ]
              exact hU'_cols l' j'
          calc (H * W) i ⟨j'.succ.val, lt_of_lt_of_le j'.succ.isLt hkm⟩
              = ∑ l : Fin (m + 1), H i l * HV l j'.succ := by
                rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by rw [hWcol l]
            _ = (H * HV) i j'.succ := rfl
            _ = V i j'.succ := by
                dsimp only [HV]; rw [← Matrix.mul_assoc, hH, Matrix.one_mul]

/-- The eigenvalue-independent `(r₁, r₂, r₃) × (N - k, 1^k)` MOC statement for a fixed `k`. -/
def EigIndepMOC3kHolds (k : ℕ) : Prop :=
  ∀ (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ), U * Uᴴ = 1 →
    ∀ (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N),
      ∃ W_perm : Equiv.Perm (Fin N) → ℝ,
        (∀ σ, 0 ≤ W_perm σ) ∧
        (∑ σ : Equiv.Perm (Fin N), W_perm σ = 1) ∧
        ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ),
          (Matrix.diagonal (fun i => lam (color i)) +
            U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
            ∑ σ : Equiv.Perm (Fin N),
              (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i))

/-- Continuity extension of the `POVM(k, 3)` polynomial identity from `x a ≠ 0, β j ≠ 0`. -/
private lemma povm_poly_of_open_locus {k : ℕ}
    (A : Fin 3 → Matrix (Fin k) (Fin k) ℂ) (W : (Fin k → Fin 3) → ℝ)
    (hopen : ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
      (∀ a : Fin 3, x a ≠ 0) → (∀ j : Fin k, β j ≠ 0) →
      (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j))
    (x : Fin 3 → ℂ) (β : Fin k → ℂ) :
    (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
      ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) := by
  let xT : ℝ → Fin 3 → ℂ := fun t a => x a + (t : ℂ)
  let βT : ℝ → Fin k → ℂ := fun t j => β j + (t : ℂ)
  let lhsF : ℝ → ℂ := fun t =>
    (xT t 0 • A 0 + xT t 1 • A 1 + xT t 2 • A 2 + Matrix.diagonal (βT t)).det
  let rhsF : ℝ → ℂ := fun t =>
    ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (xT t (c j) + βT t j)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      (∀ a : Fin 3, xT t a ≠ 0) ∧ (∀ j : Fin k, βT t j ≠ 0) := by
    let fA : Fin 3 → ℝ := fun a => if x a = 0 then 1 else ‖x a‖
    let fB : Fin k → ℝ := fun j => if β j = 0 then 1 else ‖β j‖
    let S : Finset ℝ := ({1} : Finset ℝ) ∪ (Finset.univ.image fA) ∪ (Finset.univ.image fB)
    have hSne : S.Nonempty := ⟨1, by simp [S]⟩
    refine ⟨S.min' hSne, ?_, fun t ht0 htδ => ⟨fun a => ?_, fun j => ?_⟩⟩
    · rw [Finset.lt_min'_iff]
      intro r hr
      simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and] at hr
      rcases hr with (rfl | ⟨a, rfl⟩) | ⟨j, rfl⟩
      · norm_num
      · dsimp only [fA]; split_ifs with h
        · norm_num
        · exact norm_pos_iff.mpr h
      · dsimp only [fB]; split_ifs with h
        · norm_num
        · exact norm_pos_iff.mpr h
    · have hle : S.min' hSne ≤ fA a := Finset.min'_le S (fA a) (by simp [S])
      intro h0
      have hteq : x a = -(t : ℂ) := by dsimp only [xT] at h0; linear_combination h0
      by_cases hz : x a = 0
      · rw [hz] at hteq
        exact ne_of_gt ht0 (Complex.ofReal_eq_zero.mp (by linear_combination hteq))
      · have hn : ‖x a‖ = t := by
          rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
        simp only [fA, hz, ↓reduceIte] at hle; linarith
    · have hle : S.min' hSne ≤ fB j := Finset.min'_le S (fB j) (by simp [S])
      intro h0
      have hteq : β j = -(t : ℂ) := by dsimp only [βT] at h0; linear_combination h0
      by_cases hz : β j = 0
      · rw [hz] at hteq
        exact ne_of_gt ht0 (Complex.ofReal_eq_zero.mp (by linear_combination hteq))
      · have hn : ‖β j‖ = t := by
          rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
        simp only [fB, hz, ↓reduceIte] at hle; linarith
  obtain ⟨δ, hδ_pos, hδ_ok⟩ := hδ
  have hcontL : Continuous lhsF := by
    dsimp only [lhsF]
    rw [show (fun t =>
          (xT t 0 • A 0 + xT t 1 • A 1 + xT t 2 • A 2 + Matrix.diagonal (βT t)).det) =
        (fun t => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin k,
            (xT t 0 • A 0 + xT t 1 • A 1 + xT t 2 • A 2 + Matrix.diagonal (βT t)) (σ i) i) by
      funext t; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
    refine continuous_finsetSum _ fun σ _ => Continuous.mul continuous_const ?_
    refine continuous_finsetProd _ fun i _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      xT, βT]
    have h0 : Continuous (fun t : ℝ => (x 0 + (t : ℂ)) * A 0 (σ i) i) :=
      (continuous_const.add Complex.continuous_ofReal).mul continuous_const
    have h1 : Continuous (fun t : ℝ => (x 1 + (t : ℂ)) * A 1 (σ i) i) :=
      (continuous_const.add Complex.continuous_ofReal).mul continuous_const
    have h2 : Continuous (fun t : ℝ => (x 2 + (t : ℂ)) * A 2 (σ i) i) :=
      (continuous_const.add Complex.continuous_ofReal).mul continuous_const
    have hd : Continuous (fun t : ℝ => if σ i = i then β (σ i) + (t : ℂ) else 0) := by
      by_cases hsi : σ i = i
      · simp only [hsi, ↓reduceIte]; exact continuous_const.add Complex.continuous_ofReal
      · simp only [hsi, ↓reduceIte]; exact continuous_const
    exact ((h0.add h1).add h2).add hd
  have hcontR : Continuous rhsF := by
    dsimp only [rhsF]
    refine continuous_finsetSum _ fun c _ => Continuous.mul continuous_const ?_
    refine continuous_finsetProd _ fun j _ => ?_
    exact (continuous_const.add Complex.continuous_ofReal).add
      (continuous_const.add Complex.continuous_ofReal)
  have hseq : ∀ n : ℕ, lhsF (δ / (n + 2 : ℝ)) = rhsF (δ / (n + 2 : ℝ)) := by
    intro n
    have hpos : 0 < δ / (n + 2 : ℝ) := div_pos hδ_pos (by positivity)
    have hlt : δ / (n + 2 : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]; nlinarith
    have ⟨hx', hβ'⟩ := hδ_ok _ hpos hlt
    exact hopen (xT _) (βT _) hx' hβ'
  have hlim0 : Filter.Tendsto (fun n : ℕ => δ / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hL := (hcontL.tendsto 0).comp hlim0
  have hR := (hcontR.tendsto 0).comp hlim0
  have hR' :
      Filter.Tendsto (lhsF ∘ fun n : ℕ => δ / (n + 2 : ℝ)) Filter.atTop (nhds (rhsF 0)) := by
    have heq :
        (lhsF ∘ fun n : ℕ => δ / (n + 2 : ℝ)) = (rhsF ∘ fun n : ℕ => δ / (n + 2 : ℝ)) :=
      funext fun n => hseq n
    rwa [heq]
  have hLR : lhsF 0 = rhsF 0 := tendsto_nhds_unique hL hR'
  simpa [lhsF, rhsF, xT, βT] using hLR

/-- Explicit `3k × 3k` Naimark dilation of a `k × k` 3-outcome POVM (`k > 0`). -/
private lemma naimark_dilation_3k {k : ℕ} (hk_pos : 0 < k)
    {A : Fin 3 → Matrix (Fin k) (Fin k) ℂ} (hA : IsPOVMk3 A) :
    ∃ (U : Matrix (Fin (3 * k)) (Fin (3 * k)) ℂ) (color : Fin (3 * k) → Fin 3)
      (B_idx : Fin k ↪ Fin (3 * k)),
      U * Uᴴ = 1 ∧
      compressedPOVM U color B_idx = A ∧
      ∀ a : Fin 3, (Finset.univ.filter fun i : Fin (3 * k) => color i = a).card = k := by
  obtain ⟨S0, hS0⟩ := exists_psd_gram_factor (hA.1 0)
  obtain ⟨S1, hS1⟩ := exists_psd_gram_factor (hA.1 1)
  obtain ⟨S2, hS2⟩ := exists_psd_gram_factor (hA.1 2)
  let N := 3 * k
  let S : Fin 3 → Matrix (Fin k) (Fin k) ℂ := ![S0, S1, S2]
  have hS_eq : ∀ a : Fin 3, (S a)ᴴ * S a = A a := by
    intro a; fin_cases a <;> assumption
  let color : Fin N → Fin 3 := fun i =>
    ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; dsimp only [N] at this; linarith)⟩
  let V : Matrix (Fin N) (Fin k) ℂ := fun i j =>
    S (color i) ⟨i.val % k, Nat.mod_lt _ hk_pos⟩ j
  have hV_iso : Vᴴ * V = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [V]
    have hsum_blk :
        ∑ i : Fin N, star (S (color i) ⟨i.val % k, Nat.mod_lt _ hk_pos⟩ j₁) *
          S (color i) ⟨i.val % k, Nat.mod_lt _ hk_pos⟩ j₂ =
        ∑ a : Fin 3, ∑ t : Fin k, star (S a t j₁) * S a t j₂ := by
      let eBlk : Fin 3 × Fin k ≃ Fin N :=
        { toFun := fun p => ⟨k * p.1.val + p.2.val, by
            have h1 := p.1.isLt; have h2 := p.2.isLt; dsimp only [N]; nlinarith⟩
          invFun := fun i => (color i, ⟨i.val % k, Nat.mod_lt _ hk_pos⟩)
          left_inv := fun ⟨a, t⟩ => by
            apply Prod.ext
            · apply Fin.ext; simp only [color]
              rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero]
            · apply Fin.ext; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          right_inv := fun i => by
            apply Fin.ext; simp only [color]
            exact Nat.div_add_mod i.val k }
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv eBlk _ _ fun ⟨a, t⟩ => ?_).symm
      have hc : color (eBlk (a, t)) = a := by
        apply Fin.ext; simp only [color, eBlk, Equiv.coe_fn_mk]
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero]
      have hm : (eBlk (a, t)).val % k = t.val := by
        simp only [eBlk, Equiv.coe_fn_mk, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      have hfin : (⟨(eBlk (a, t)).val % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = t := Fin.ext hm
      simp [hc, hfin]
    rw [hsum_blk, Fin.sum_univ_three]
    have h0 : ∑ t : Fin k, star (S 0 t j₁) * S 0 t j₂ = A 0 j₁ j₂ := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun (hS_eq 0) j₁) j₂
    have h1 : ∑ t : Fin k, star (S 1 t j₁) * S 1 t j₂ = A 1 j₁ j₂ := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun (hS_eq 1) j₁) j₂
    have h2 : ∑ t : Fin k, star (S 2 t j₁) * S 2 t j₂ = A 2 j₁ j₂ := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun (hS_eq 2) j₁) j₂
    rw [h0, h1, h2]
    simpa [Matrix.add_apply] using congrFun (congrFun hA.2 j₁) j₂
  obtain ⟨U, hU, hU_cols⟩ :=
    exists_unitary_complete_isometry (by dsimp only [N]; omega) V hV_iso
  let B_idx : Fin k ↪ Fin N := ⟨fun j => ⟨j.val, by dsimp only [N]; omega⟩,
    fun (j₁ j₂ : Fin k) h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
  have hcomp_rec : compressedPOVM U color B_idx = A := by
    funext a j₁ j₂
    simp only [compressedPOVM]
    have hsum_a : ∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = a),
          star (U i (B_idx j₁)) * U i (B_idx j₂) =
        ∑ t : Fin k, star (S a t j₁) * S a t j₂ := by
      refine Finset.sum_nbij' (fun i => ⟨i.val % k, Nat.mod_lt _ hk_pos⟩)
        (fun t => ⟨k * a.val + t.val, by
          have := a.isLt; have := t.isLt; dsimp only [N]; nlinarith⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
      · intro t _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        apply Fin.ext; simp only [color]
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero]
      · intro i hi
        have hc : i.val / k = a.val := congrArg Fin.val (Finset.mem_filter.mp hi).2
        apply Fin.ext; simp only [← hc]
        exact Nat.div_add_mod i.val k
      · intro t _
        apply Fin.ext; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      · intro i hi
        have hc : color i = a := (Finset.mem_filter.mp hi).2
        have h1 : U i (B_idx j₁) = V i j₁ := hU_cols i j₁
        have h2 : U i (B_idx j₂) = V i j₂ := hU_cols i j₂
        rw [h1, h2]
        simp [V, hc]
    rw [hsum_a]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun (hS_eq a) j₁) j₂
  have hcard_a : ∀ a : Fin 3, (Finset.univ.filter fun i : Fin N => color i = a).card = k := by
    intro a
    rw [← Fintype.card_fin k, ← Finset.card_univ]
    refine Finset.card_bij (fun (i : Fin N) _ => (⟨i.val % k, Nat.mod_lt _ hk_pos⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.val / k = a.val := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have h2 : i₂.val / k = a.val := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      have hm : i₁.val % k = i₂.val % k := congrArg Fin.val heq
      apply Fin.ext
      rw [← Nat.div_add_mod i₁.val k, ← Nat.div_add_mod i₂.val k, h1, h2, hm]
    · intro t _
      refine ⟨⟨k * a.val + t.val, by have := a.isLt; have := t.isLt; dsimp only [N]; nlinarith⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
          simp only [color]; rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero])⟩,
        Fin.ext (by simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt])⟩
  exact ⟨U, color, B_idx, hU, hcomp_rec, hcard_a⟩

/-- **Theorem 4 (Exact `POVM(k, 3) ↔` Eigenvalue-Independent `(r₁, r₂, r₃) × (N - k, 1^k)` MOC):**
For every `k : ℕ`, `POVM(k, 3)` holds for all `k × k` complex 3-outcome POVMs IF AND ONLY IF
eigenvalue-independent Marcus–de Oliveira holds for ALL `N ≥ k`, ALL `(r₁, r₂, r₃)` partitions,
ALL `(N - k, 1^k)` spectra, and ALL `U ∈ U(N)`. (Reverse direction via explicit `3k × 3k` Naimark
dilation `V = [S₀; S₁; S₂]`!) -/
theorem povm_k_3_iff_eigenvalue_independent_moc (k : ℕ) :
    POVMk3Holds k ↔ EigIndepMOC3kHolds k := by
  constructor
  · intro hPOVM N U hU color B_idx
    exact moc_weights_of_compressedPOVM hU color B_idx
      (hPOVM _ (compressedPOVM_isPOVM hU color B_idx))
  · intro hMOC A hA
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun _ => 1, fun _ => by norm_num, by simp, fun x β => ?_⟩
      simp
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      let N := 3 * k
      obtain ⟨U, color, B_idx, hU, hcomp_rec, hcard_a⟩ := naimark_dilation_3k hk_pos hA
      obtain ⟨W_perm, hW_nn, hW_sum, hW_eq⟩ := hMOC N U hU color B_idx
      let colOf : Equiv.Perm (Fin N) → (Fin k → Fin 3) := fun σ j => color (σ.symm (B_idx j))
      let W : (Fin k → Fin 3) → ℝ := fun c =>
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => colOf σ = c), W_perm σ
      have hopen : ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
          (∀ a : Fin 3, x a ≠ 0) → (∀ j : Fin k, β j ≠ 0) →
          (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
            ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) := by
        intro x β hx hβ
        let lam : Fin 3 → ℂ := fun a => (x a)⁻¹
        let μ : Fin k → ℂ := fun j => (β j)⁻¹
        have hlam : ∀ a : Fin 3, lam a + 0 ≠ 0 := fun a => by simp [lam, hx a]
        have hΔ : ∀ j : Fin k, μ j - 0 ≠ 0 := fun j => by simp [μ, hβ j]
        have hred := det_reduction_open hU color B_idx lam 0 μ hlam hΔ
        rw [hW_eq lam 0 μ, hcomp_rec] at hred
        simp only [add_zero, sub_zero, inv_inv, lam, μ] at hred
        have hpref_ne : (∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) ≠ 0 := by
          refine mul_ne_zero
            (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero k (inv_ne_zero (hx a)))
            (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hβ j))
        have hprod_σ : ∀ σ : Equiv.Perm (Fin N),
            ∏ i : Fin N, ((x (color i))⁻¹ + fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i)) =
            (∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) *
              ∏ j : Fin k, (x (colOf σ j) + β j) := by
          intro σ
          have h1 : ∏ a : Fin 3, (x a)⁻¹ ^ k = ∏ i : Fin N, (x (color i))⁻¹ := by
            have hsp : ∀ i : Fin N, (x (color i))⁻¹ =
                (if color i = 0 then (x 0)⁻¹ else 1) *
                (if color i = 1 then (x 1)⁻¹ else 1) *
                (if color i = 2 then (x 2)⁻¹ else 1) := fun i => by
              generalize color i = b; fin_cases b <;> simp
            have hrw : ∏ i : Fin N, (x (color i))⁻¹ =
                ∏ i : Fin N, ((if color i = 0 then (x 0)⁻¹ else 1) *
                  (if color i = 1 then (x 1)⁻¹ else 1) *
                  (if color i = 2 then (x 2)⁻¹ else 1)) :=
              Finset.prod_congr rfl fun i _ => hsp i
            rw [hrw]
            simp only [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.prod_const, Fin.prod_univ_three]
            rw [hcard_a 0, hcard_a 1, hcard_a 2]
          rw [h1, mul_assoc, ← Finset.prod_mul_distrib]
          have hfac : ∀ i : Fin N, (x (color i))⁻¹ + fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i) =
              (x (color i))⁻¹ * (1 + x (color i) * fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i)) :=
            fun i => by have := hx (color i); field_simp [this]
          simp_rw [hfac, Finset.prod_mul_distrib]
          congr 1
          let Bset : Finset (Fin N) := Finset.univ.image B_idx
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => σ i ∈ Bset)]
          have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin N => σ i ∉ Bset),
              (1 + x (color i) * fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i)) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            rw [fullBSpec_apply_notMem B_idx 0 _ (Finset.mem_filter.mp hi).2, mul_zero, add_zero]
          rw [hrest, mul_one, ← Finset.prod_mul_distrib]
          symm
          refine Finset.prod_bij (fun j _ => σ.symm (B_idx j)) ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Equiv.apply_symm_apply]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
          · intro j₁ _ j₂ _ h
            exact B_idx.injective (σ.symm.injective h)
          · intro i hi
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
            exact ⟨j, Finset.mem_univ j, by rw [hj, Equiv.symm_apply_apply]⟩
          · intro j _
            rw [Equiv.apply_symm_apply, fullBSpec_apply_mem]
            change (β j)⁻¹ * (x (colOf σ j) + β j) = 1 + x (color (σ.symm (B_idx j))) * (β j)⁻¹
            have hβj := hβ j
            dsimp only [colOf]
            field_simp [hβj]
            ring
        have hfib : ∑ σ : Equiv.Perm (Fin N), (W_perm σ : ℂ) * ∏ j : Fin k, (x (colOf σ j) + β j) =
            ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) := by
          symm
          have h1 : ∀ c : Fin k → Fin 3,
              (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) =
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => colOf σ = c),
                (W_perm σ : ℂ) * ∏ j : Fin k, (x (colOf σ j) + β j) := by
            intro c
            dsimp only [W]
            rw [Complex.ofReal_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
          simp_rw [h1]
          exact Finset.sum_fiberwise_of_maps_to (g := colOf) (fun _ _ => Finset.mem_univ _) _
        simp_rw [hprod_σ, hcard_a] at hred
        have hpull : ∑ σ : Equiv.Perm (Fin N),
            (W_perm σ : ℂ) * ((∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) *
              ∏ j : Fin k, (x (colOf σ j) + β j)) =
            (∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) *
              ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) := by
          rw [← hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hpull] at hred
        exact (mul_left_cancel₀ hpref_ne hred).symm
      refine ⟨W, fun c => Finset.sum_nonneg fun σ _ => hW_nn σ, ?_,
        povm_poly_of_open_locus A W hopen⟩
      dsimp only [W]
      rw [Finset.sum_fiberwise_of_maps_to (g := colOf) (fun _ _ => Finset.mem_univ _)]
      exact hW_sum


end MarcusDeOliveira3Eig

end
end

end Papers.marcus_de_oliveira_3eig_povm
