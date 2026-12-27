module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with
Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet's Conjecture",
Hexagon 2612.01991v1 (2026), https://hexagonmath.org/2612.01991v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-diagonal-kge3-lean/tree/b23dd4302dca7913a5a98f9a54d991d943fde064
-/

public import Papers.marcus_diagonal_kge3.Pillar1EntropyLogConvexity
public import Papers.marcus_diagonal_kge3.Pillar2ContractionPart2
public import Papers.marcus_diagonal_kge3.BernsteinCertsPart4
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Order

/-!
# Strong Modulus Marcus Block-Permanent Theorem (`k ≥ 3`) & All-Rank `k = 2` (`G_{ab} ≥ 0`)

Conditional results in this file
1. **Theorem B (`theoremB_strong_modulus_marcus` & `theoremB_equality_iff`):**
   Strong Modulus Marcus Block-Permanent Inequality for ALL `m ≥ 1`, ALL `k ≥ 3`,
   arbitrary rank, arbitrary complex Hermitian PSD `A ∈ ℙ_{mk}` with diagonal diagonal-blocks
   `A_{aa}`:
     `per(A) ≥ per([|per(A_{ab})|]) ≥ |per(G)| = per(G) ≥ 0`,
   and when all `A_{aa} ≻ 0`, equality `per(A) = per(G)` holds iff `A` is block-diagonal.
2. **Theorem C (`theoremC_k2_nonneg_blockperm` & `theoremC_equality_iff`):**
   All-rank generalization of Chollet's conjecture: for ALL `m ≥ 1`, `k = 2`, arbitrary rank,
   complex Hermitian PSD `A ∈ ℙ_{2m}` with diagonal `A_{aa}` and nonnegative block permanents
   `per(A_{ab}) ≥ 0`, we have `per(A) ≥ per(G)`, and when all `A_{aa} ≻ 0`, equality holds
   iff `A` is block-diagonal — proved via the verified non-strict `δ ≤ (1 + c_{ab})^{-2}`
   boundary adaptation of Zhang Lemmas 2.2 & 1.3.

The analytic inputs (`LiebPermanentInequality`,
`GaussianSubharmonicBound`, `AnariRezaeiEntropyBound`, and for Theorem C only,
`ZhangWickMarginalBound` and `ZhangLemma15EntropyStrict`) are stated as explicit `Prop` hypotheses.
The five
inputs are not proved here.
-/

namespace Papers.marcus_diagonal_kge3

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Real Set Filter Topology

namespace MarcusDiagonal

/-! ### Section 1: PSD Permanent Positivity, Gram Factorization, and Diagonal Normalization -/

lemma posSemidef_diag_im_zero {ι : Type*}
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : (A i i).im = 0 := by
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.2.symm

lemma posSemidef_diag_re_nonneg {ι : Type*}
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : 0 ≤ (A i i).re := by
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.1

lemma posSemidef_diag_eq_ofReal {ι : Type*}
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : A i i = ((A i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_diag_im_zero hA i]

lemma posSemidef_quad_re_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  have h := hA.dotProduct_mulVec_nonneg x
  rw [Complex.le_def] at h
  exact h.1

lemma posSemidef_entry_normSq_le {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hij : i = j
  · subst hij
    have him := posSemidef_diag_im_zero hA i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
    ring_nf; exact le_rfl
  · have hHerm : A j i = star (A i j) := by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hquad : ∀ t : ℝ,
        0 ≤ t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re + 2 * t * ‖A i j‖ ^ 2 + (A j j).re := by
      intro t
      let c : ℂ := (t : ℂ) * A i j
      let x : ι → ℂ := fun l => (if l = i then c else 0) + (if l = j then 1 else 0)
      have hnonneg := posSemidef_quad_re_nonneg hA x
      have hexp : star x ⬝ᵥ (A *ᵥ x) =
          star c * A i i * c + star c * A i j + A j i * c + A j j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x]
        have hrow : ∀ l : ι, ∑ r : ι, A l r * ((if r = i then c else 0) + (if r =
          j then 1 else 0)) =
            A l i * c + A l j := by
          intro l
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hrow, star_add, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ l : ι, star (if l = i then c else (0 : ℂ)) * (A l i * c + A l j) =
            star c * (A i i * c + A i j) := by
          have : ∀ l : ι, star (if l = i then c else (0 : ℂ)) * (A l i * c + A l j) =
              if l = i then star c * (A i i * c + A i j) else 0 := fun l => by
            by_cases h : l = i <;> simp [h]
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 : ∑ l : ι, star (if l = j then (1 : ℂ) else 0) * (A l i * c + A l j) =
            A j i * c + A j j := by
          have : ∀ l : ι, star (if l = j then (1 : ℂ) else 0) * (A l i * c + A l j) =
              if l = j then A j i * c + A j j else 0 := fun l => by
            by_cases h : l = j <;> simp [h]
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [h1, h2]; ring
      rw [hexp] at hnonneg
      have hns : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc1 : star c * A i i * c = ((t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re : ℝ) : ℂ) := by
        calc star c * A i i * c
            = (t : ℂ) * (t : ℂ) * (star (A i j) * A i j) * ((A i i).re : ℂ) := by
                dsimp only [c]
                rw [posSemidef_diag_eq_ofReal hA i, Complex.ofReal_re, star_mul, Complex.star_def,
                  Complex.conj_ofReal, ← Complex.star_def]
                ring
          _ = ((t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re : ℝ) : ℂ) := by rw [hns]; push_cast; ring
      have hc2 : star c * A i j = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        calc star c * A i j
            = (t : ℂ) * (star (A i j) * A i j) := by
                dsimp only [c]
                rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
                ring
          _ = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by rw [hns]; push_cast; ring
      have hc3 : A j i * c = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hHerm]; dsimp only [c]
        have : star (A i j) * ((t : ℂ) * A i j) = (t : ℂ) * (star (A i j) * A i j) := by ring
        rw [this, hns]; push_cast; ring
      rw [hc1, hc2, hc3] at hnonneg
      simp only [Complex.add_re, Complex.ofReal_re] at hnonneg
      linarith
    have hii_nn := posSemidef_diag_re_nonneg hA i
    rcases hii_nn.eq_or_lt with hii0 | hiipos
    · rw [← hii0, zero_mul]
      by_contra hgt; push Not at hgt
      have hq := hquad (-((A j j).re + 1) / (2 * ‖A i j‖ ^ 2))
      rw [← hii0, mul_zero, zero_add] at hq
      have hne : ‖A i j‖ ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt
      have hsimp : 2 * (-((A j j).re + 1) / (2 * ‖A i j‖ ^ 2)) * ‖A i j‖ ^ 2 = -((A j j).re + 1) :=
        by
        field_simp [hne]
      linarith
    · have hq := hquad (-(A i i).re⁻¹)
      have h1 : (-(A i i).re⁻¹) ^ 2 * ‖A i j‖ ^ 2 * (A i i).re +
          2 * (-(A i i).re⁻¹) * ‖A i j‖ ^ 2 = -(‖A i j‖ ^ 2 / (A i i).re) := by
        field_simp [hiipos.ne']; ring
      rw [h1] at hq
      have hle : ‖A i j‖ ^ 2 / (A i i).re ≤ (A j j).re := by linarith
      linarith [(div_le_iff₀ hiipos).mp hle]

/-- Every complex Hermitian PSD matrix admits an explicit Gram factorization `A_{ij} = ∑_p V_{pi}^*
V_{pj}`. -/
lemma exists_gram_factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ, ∀ i j : Fin n, A i j = ∑ p : Fin n, star (V p i) * V p j := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  let μ : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hμ_nn : ∀ p, 0 ≤ μ p := fun p => by
    dsimp only [μ]
    rw [hA.isHermitian.eigenvalues_eq p]
    simpa using posSemidef_quad_re_nonneg hA ⇑(hA.isHermitian.eigenvectorBasis p)
  refine ⟨fun p i => ((Real.sqrt (μ p) : ℝ) : ℂ) * star (U i p), fun i j => ?_⟩
  have hspec := congrFun (congrFun hA.isHermitian.spectral_theorem i) j
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, star_mul', Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  have hsq : ((Real.sqrt (μ p) : ℝ) : ℂ) * ((Real.sqrt (μ p) : ℝ) : ℂ) = (μ p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_nn p)]
  calc U i p * (μ p : ℂ) * (starRingEnd ℂ) (U j p)
      = U i p * (((Real.sqrt (μ p) : ℝ) : ℂ) * ((Real.sqrt (μ p) : ℝ) : ℂ)) *
        (starRingEnd ℂ) (U j p) := by rw [hsq]
    _ = ((Real.sqrt (μ p) : ℝ) : ℂ) * U i p * (((Real.sqrt (μ p) : ℝ) : ℂ) *
      (starRingEnd ℂ) (U j p)) := by ring

/-- Every complex Hermitian PSD matrix has real nonnegative permanent: `per(M).im = 0 ∧ 0 ≤
per(M).re`. -/
theorem posSemidef_perm_real_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    M.permanent.im = 0 ∧ 0 ≤ M.permanent.re := by
  obtain ⟨V, hV⟩ := exists_gram_factor hM
  let F : (Fin n → Fin n) → ℂ := fun p =>
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, V (p i) (σ i)
  have hsum : ∑ p : Fin n → Fin n, star (F p) * F p = (n.factorial : ℂ) * M.permanent := by
    have hterm : ∀ p : Fin n → Fin n, star (F p) * F p =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ∏ i : Fin n, star (V (p i) (σ i)) * V (p i) (τ i) := by
      intro p
      simp only [F, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap2 : ∀ σ : Equiv.Perm (Fin n),
        (∑ p : Fin n → Fin n, ∑ τ : Equiv.Perm (Fin n),
          ∏ i : Fin n, star (V (p i) (σ i)) * V (p i) (τ i)) =
        ∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) (τ i) := by
      intro σ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Fintype.prod_sum (fun (i : Fin n) (q : Fin n) => star (V q (σ i)) * V q (τ i))]
      refine Finset.prod_congr rfl fun i _ => (hV (σ i) (τ i)).symm
    simp_rw [hswap2]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) (τ i)) = M.permanent := by
      intro σ
      rw [permanent_eq_sum_row]
      rw [← Equiv.sum_comp (Equiv.mulRight σ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Equiv.prod_comp σ.symm]
      refine Finset.prod_congr rfl fun i _ => by simp [Equiv.Perm.mul_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hlhs : ∑ p : Fin n → Fin n, star (F p) * F p =
      ((∑ p : Fin n → Fin n, ‖F p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs] at hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
  have hnn : 0 ≤ ∑ p : Fin n → Fin n, ‖F p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact (mul_eq_zero.mp him.symm).resolve_left hfac_pos.ne'
  · nlinarith

/-- For any complex PSD block matrix `A ∈ ℙ_{mk}`, the block-permanent matrix `G = [per(A_{ab})]`
    is itself Hermitian positive semidefinite (`G ∈ ℙ_m`). -/
theorem blockPermanentMatrix_posSemidef {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) :
    (blockPermanentMatrix A).PosSemidef := by
  obtain ⟨V, hV⟩ := exists_gram_factor hA
  let W : Fin m → (Fin k → Fin (m * k)) → ℂ := fun a p =>
    ∑ σ : Equiv.Perm (Fin k), ∏ l : Fin k, V (p l) (finProdFinEquiv (a, σ l))
  have hgram : ∀ a b : Fin m,
      ∑ p : Fin k → Fin (m * k), star (W a p) * W b p =
        (k.factorial : ℂ) * blockPermanentMatrix A a b := by
    intro a b
    have hterm : ∀ p : Fin k → Fin (m * k), star (W a p) * W b p =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ∏ l : Fin k, star (V (p l) (finProdFinEquiv (a, σ l))) *
            V (p l) (finProdFinEquiv (b, τ l)) := by
      intro p
      simp only [W, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap2 : ∀ σ : Equiv.Perm (Fin k),
        (∑ p : Fin k → Fin (m * k), ∑ τ : Equiv.Perm (Fin k),
          ∏ l : Fin k, star (V (p l) (finProdFinEquiv (a, σ l))) *
            V (p l) (finProdFinEquiv (b, τ l))) =
        ∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, blockMatrix A a b (σ l) (τ l) := by
      intro σ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Fintype.prod_sum (fun (l : Fin k) (q : Fin (m * k)) =>
        star (V q (finProdFinEquiv (a, σ l))) * V q (finProdFinEquiv (b, τ l)))]
      refine Finset.prod_congr rfl fun l _ => (hV _ _).symm
    simp_rw [hswap2]
    have hinner : ∀ σ : Equiv.Perm (Fin k),
        (∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, blockMatrix A a b (σ l) (τ l)) =
          blockPermanentMatrix A a b := by
      intro σ
      unfold blockPermanentMatrix
      rw [permanent_eq_sum_row]
      rw [← Equiv.sum_comp (Equiv.mulRight σ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Equiv.prod_comp σ.symm]
      refine Finset.prod_congr rfl fun l _ => by simp [Equiv.Perm.mul_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply]
    apply mul_left_cancel₀ hfac_ne
    rw [← hgram a b]
    have hst : (k.factorial : ℂ) * star (blockPermanentMatrix A b a) =
        star ((k.factorial : ℂ) * blockPermanentMatrix A b a) := by
      simp [star_mul']
    rw [hst, ← hgram b a, star_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [star_mul', star_star, mul_comm]
  · intro x
    have hquad : (k.factorial : ℂ) * (star x ⬝ᵥ (blockPermanentMatrix A *ᵥ x)) =
        ((∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      have h1 : ∑ a : Fin m, ∑ b : Fin m,
          (k.factorial : ℂ) * (star (x a) * (blockPermanentMatrix A a b * x b)) =
          ∑ a : Fin m, ∑ b : Fin m,
            star (x a) * ((k.factorial : ℂ) * blockPermanentMatrix A a b) * x b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      simp_rw [← hgram, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h2 : ∀ a : Fin m,
          (∑ b : Fin m, ∑ p : Fin k → Fin (m * k), star (x a) * (star (W a p) * W b p) * x b) =
          ∑ p : Fin k → Fin (m * k), ∑ b : Fin m, star (x a) * (star (W a p) * W b p) * x b :=
        fun _ => Finset.sum_comm
      -- Swap `p` outermost
      calc ∑ b : Fin m, ∑ a : Fin m, ∑ p : Fin k → Fin (m * k),
              star (x a) * (star (W a p) * W b p) * x b
          = ∑ b : Fin m, ∑ p : Fin k → Fin (m * k), ∑ a : Fin m,
              star (x a) * (star (W a p) * W b p) * x b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p : Fin k → Fin (m * k), ∑ b : Fin m, ∑ a : Fin m,
              star (x a) * (star (W a p) * W b p) * x b := Finset.sum_comm
        _ = ∑ p : Fin k → Fin (m * k),
              star (∑ a : Fin m, W a p * x a) * (∑ b : Fin m, W b p * x b) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ((∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hquad
    have him := congrArg Complex.im hquad
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im]
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ ∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · exact ((mul_eq_zero.mp him).resolve_left hfac_pos.ne').symm

/-- Triangle inequality + PSD positivity: `0 ≤ per(G).re = ‖per(G)‖ ≤ per(|G|)`. -/
theorem modulus_perm_ge_abs_perm {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) :
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent := by
  have hG := posSemidef_perm_real_nonneg (blockPermanentMatrix_posSemidef hA)
  have habs : ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re := by
    have hEq : (blockPermanentMatrix A).permanent =
      (((blockPermanentMatrix A).permanent.re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hG.1])
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg hG.2, Complex.ofReal_re]
  have htri : ‖(blockPermanentMatrix A).permanent‖ ≤ (modulusBlockPermMatrix A).permanent := by
    unfold Matrix.permanent modulusBlockPermMatrix blockPermanentMatrix
    calc ‖∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, (blockMatrix A (σ a) a).permanent‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖∏ a : Fin m, (blockMatrix A (σ a) a).permanent‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, ‖(blockMatrix A (σ a) a).permanent‖ := by
          refine Finset.sum_congr rfl fun σ _ => norm_prod _ _
  exact ⟨hG.1, hG.2, habs, habs ▸ htri⟩

lemma permanent_eq_zero_of_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] {M : Matrix ι ι R} {i₀ : ι} (hrow : ∀ j, M i₀ j = 0) :
    M.permanent = 0 := by
  unfold Matrix.permanent
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) (by simp [hrow])

lemma rowNormSq_pos_of_perm_ne_zero {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hne : B.permanent ≠ 0) (l : Fin k) : 0 < rowNormSq B l := by
  have hnn := rowNormSq_nonneg B l
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    apply hne
    refine permanent_eq_zero_of_row_zero (i₀ := l) fun j => ?_
    have hle : ‖B l j‖ ^ 2 ≤ rowNormSq B l := by
      unfold rowNormSq
      exact Finset.single_le_sum (fun j' _ => sq_nonneg (‖B l j'‖)) (Finset.mem_univ j)
    have hsq0 : ‖B l j‖ ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · exact hpos

lemma zero_diag_reduction {m k : ℕ} {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) {i₀ : Fin (m * k)} (h0 : (A i₀ i₀).re = 0) :
    A.permanent = 0 ∧ (modulusBlockPermMatrix A).permanent = 0 ∧
      (blockPermanentMatrix A).permanent = 0 := by
  have hrow : ∀ j, A i₀ j = 0 := by
    intro j
    have hle := posSemidef_entry_normSq_le hA i₀ j
    rw [h0, zero_mul] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  let p := finProdFinEquiv.symm i₀
  have hp : finProdFinEquiv p = i₀ := finProdFinEquiv.apply_symm_apply i₀
  have hblock_zero : ∀ b : Fin m, (blockMatrix A p.1 b).permanent = 0 := fun b =>
    permanent_eq_zero_of_row_zero (i₀ := p.2) fun v => by
      unfold blockMatrix
      have hpair : (p.1, p.2) = p := Prod.mk.eta
      rw [hpair, hp]; exact hrow _
  refine ⟨permanent_eq_zero_of_row_zero hrow, ?_, ?_⟩
  · refine permanent_eq_zero_of_row_zero (i₀ := p.1) fun b => ?_
    simp [modulusBlockPermMatrix, hblock_zero b]
  · refine permanent_eq_zero_of_row_zero (i₀ := p.1) fun b => hblock_zero b

lemma permanent_diag_mul_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (M : Matrix ι ι R) (d : ι → R) :
    (Matrix.of fun i j => d i * M i j * d j).permanent =
      (∏ i : ι, d i * d i) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  have h1 : ∏ i : ι, d (σ i) * M (σ i) i * d i =
      (∏ i : ι, d (σ i)) * (∏ i : ι, d i) * (∏ i : ι, M (σ i) i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ i : ι, d (σ i) = ∏ i : ι, d i :=
    Fintype.prod_equiv σ (fun i => d (σ i)) d (fun _ => rfl)
  rw [h1, h2, ← Finset.prod_mul_distrib]

/-- Step 0b: Positive diagonal scaling of a diagonal-block PSD matrix `A` produces `A'` with
    `blockMatrix A' a a = 1`, multiplying `per(A)`, `per(|G|)`, and `per(G)` by the same
    strictly positive real factor `c = ∏_i (A_{ii}.re)⁻¹`. -/
lemma diag_normalize_block_diag {m k : ℕ} {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) (hpos : ∀ i, 0 < (A i i).re) :
    let d : Fin (m * k) → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    let A' : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
      Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
    let scale : ℝ := ∏ i : Fin (m * k), d i * d i
    A'.PosSemidef ∧
    (∀ a : Fin m, blockMatrix A' a a = 1) ∧
    0 < scale ∧
    A'.permanent.re = scale * A.permanent.re ∧
    (modulusBlockPermMatrix A').permanent = scale * (modulusBlockPermMatrix A).permanent ∧
    (blockPermanentMatrix A').permanent.re = scale * (blockPermanentMatrix A).permanent.re ∧
    (IsBlockDiagonal A' ↔ IsBlockDiagonal A) ∧
    ((∀ a b, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re) →
     (∀ a b, (blockPermanentMatrix A' a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A' a b).re)) := by
  intro d A' scale
  have hd_pos : ∀ i, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
  let D : Matrix (Fin (m * k)) (Fin (m * k)) ℂ := Matrix.diagonal fun i => (d i : ℂ)
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hA'_eq : A' = Dᴴ * A * D := by
    rw [hD_herm]; ext i j
    simp [A', D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hA'_psd : A'.PosSemidef := hA'_eq ▸ hA.conjTranspose_mul_mul_same D
  have hA'_blocks : ∀ a : Fin m, blockMatrix A' a a = 1 := by
    intro a; ext u v
    simp only [blockMatrix, A', Matrix.of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, posSemidef_diag_eq_ofReal hA _]
      set r := (A (finProdFinEquiv (a, u)) (finProdFinEquiv (a, u))).re
      have hr : 0 < r := hpos _
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
      have hreal : ((Real.sqrt r)⁻¹ * r * (Real.sqrt r)⁻¹ : ℝ) = 1 := by
        field_simp [(Real.sqrt_pos.mpr hr).ne']; rw [sq, hsq]
      exact_mod_cast hreal
    · rw [ite_eq_right huv, show A (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) =
      0 from hdiag a u v huv]
      simp
  have hscale_pos : 0 < scale := Finset.prod_pos fun i _ => mul_pos (hd_pos i) (hd_pos i)
  have hA'_perm : A'.permanent = (scale : ℂ) * A.permanent := by
    have h := permanent_diag_mul_diag A (fun i => (d i : ℂ))
    have hsc : (∏ i : Fin (m * k), (d i : ℂ) * (d i : ℂ)) = (scale : ℂ) := by
      simp [scale, Complex.ofReal_prod]
    rw [hsc] at h; exact h
  have hA'_re : A'.permanent.re = scale * A.permanent.re := by
    rw [hA'_perm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let P : Fin m → ℝ := fun a => ∏ u : Fin k, d (finProdFinEquiv (a, u))
  have hP_pos : ∀ a, 0 < P a := fun a => Finset.prod_pos fun u _ => hd_pos _
  have hG_entry : ∀ a b : Fin m,
      blockPermanentMatrix A' a b = (P a : ℂ) * blockPermanentMatrix A a b * (P b : ℂ) := by
    intro a b
    simp only [blockPermanentMatrix, Matrix.permanent]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [blockMatrix, A', Matrix.of_apply, P, Complex.ofReal_prod]
    have h1 : ∏ u : Fin k, (d (finProdFinEquiv (a, σ u)) : ℂ) *
          A (finProdFinEquiv (a, σ u)) (finProdFinEquiv (b, u)) *
          (d (finProdFinEquiv (b, u)) : ℂ) =
        (∏ u : Fin k, (d (finProdFinEquiv (a, σ u)) : ℂ)) *
        (∏ u : Fin k, A (finProdFinEquiv (a, σ u)) (finProdFinEquiv (b, u))) *
        (∏ u : Fin k, (d (finProdFinEquiv (b, u)) : ℂ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have h2 : ∏ u : Fin k, (d (finProdFinEquiv (a, σ u)) : ℂ) =
        ∏ u : Fin k, (d (finProdFinEquiv (a, u)) : ℂ) :=
      Fintype.prod_equiv σ _ _ (fun _ => rfl)
    rw [h1, h2]
  have hP_prod : ∏ a : Fin m, P a * P a = scale := by
    dsimp [scale, P]
    have h1 : ∏ i : Fin (m * k), d i * d i =
        ∏ p : Fin m × Fin k, d (finProdFinEquiv p) * d (finProdFinEquiv p) :=
      (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    rw [h1, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => (Finset.prod_mul_distrib).symm
  have hG_perm : (blockPermanentMatrix A').permanent = (scale : ℂ) *
    (blockPermanentMatrix A).permanent := by
    have hmat : blockPermanentMatrix A' =
        Matrix.of fun a b => (P a : ℂ) * blockPermanentMatrix A a b * (P b : ℂ) := by
      ext a b; exact hG_entry a b
    rw [hmat, permanent_diag_mul_diag]
    congr 1
    rw [← hP_prod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun a _ => by push_cast; rfl
  have hG_re : (blockPermanentMatrix A').permanent.re = scale *
    (blockPermanentMatrix A).permanent.re := by
    rw [hG_perm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hC_perm : (modulusBlockPermMatrix A').permanent = scale *
    (modulusBlockPermMatrix A).permanent := by
    have hmat : modulusBlockPermMatrix A' =
        Matrix.of fun a b => P a * modulusBlockPermMatrix A a b * P b := by
      ext a b
      simp only [modulusBlockPermMatrix, Matrix.of_apply]
      have hg := hG_entry a b
      unfold blockPermanentMatrix at hg
      rw [hg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (hP_pos a)), Real.norm_of_nonneg (le_of_lt (hP_pos b))]
    rw [hmat, permanent_diag_mul_diag, hP_prod]
  have hbd : IsBlockDiagonal A' ↔ IsBlockDiagonal A := by
    constructor <;> intro h a b hab <;> ext u v
    · have h0 := congr_fun (congr_fun (h a b hab) u) v
      simp only [blockMatrix, A', Matrix.of_apply, Matrix.zero_apply] at h0 ⊢
      have hd1 : (d (finProdFinEquiv (a, u)) : ℂ) ≠ 0 := by exact_mod_cast (hd_pos _).ne'
      have hd2 : (d (finProdFinEquiv (b, v)) : ℂ) ≠ 0 := by exact_mod_cast (hd_pos _).ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd2)).resolve_left hd1
    · have h0 := congr_fun (congr_fun (h a b hab) u) v
      simp only [blockMatrix, A', Matrix.of_apply, Matrix.zero_apply] at h0 ⊢
      rw [h0]; ring
  have hnonneg : (∀ a b, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤
    (blockPermanentMatrix A a b).re) →
      (∀ a b, (blockPermanentMatrix A' a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A' a b).re) := by
    intro h a b
    rw [hG_entry a b]
    have hab := h a b
    have hPa := le_of_lt (hP_pos a)
    have hPb := le_of_lt (hP_pos b)
    have hre := hab.2
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, hab.1]
    exact ⟨trivial, by positivity⟩
  exact ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, hC_perm, hG_re, hbd, hnonneg⟩

lemma posDef_diag_blocks_implies_diag_re_pos {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hpd : HasPosDefDiagBlocks A) (i : Fin (m * k)) : 0 < (A i i).re := by
  let p := finProdFinEquiv.symm i
  have hp : finProdFinEquiv p = i := finProdFinEquiv.apply_symm_apply i
  have h := (hpd p.1).diag_pos (i := p.2)
  rw [Complex.lt_def] at h
  have hentry : blockMatrix A p.1 p.1 p.2 p.2 = A i i := by
    unfold blockMatrix; rw [show (p.1, p.2) = p from Prod.mk.eta, hp]
  rw [← hentry]; exact h.1

/-! ### Section 2: Monotone Fixed-Point Iteration (Zhang Lemma 1.3 Step 1 — Unconditional!) -/

/-- `ru(r) = r * u(r)`, a continuous strictly increasing bijection `[0, ∞) → [0, ∞)`. -/
noncomputable def ruOfR (r : ℝ) : ℝ := r * uOfR r

lemma ruOfR_zero : ruOfR 0 = 0 := by simp [ruOfR]

lemma continuousOn_uOfR : ContinuousOn uOfR (Ici 0) := by
  unfold uOfR
  exact continuousOn_xOfR.div (continuousOn_const.add continuousOn_id) (fun r hr =>
    by linarith [mem_Ici.mp hr])

lemma continuousOn_ruOfR : ContinuousOn ruOfR (Ici 0) :=
  continuousOn_id.mul continuousOn_uOfR

lemma ruOfR_strictMonoOn : StrictMonoOn ruOfR (Ici 0) := by
  intro r hr s hs hrs
  unfold ruOfR
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have hs0 : 0 < s := by linarith
  have hur : 0 ≤ uOfR r := by
    rcases hr0.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (uOfR_pos hp)
  have hus : 0 < uOfR s := uOfR_pos hs0
  have hu_lt : uOfR r < uOfR s := uOfR_strictMonoOn hr hs hrs
  nlinarith

lemma ruOfR_surj_nonneg {y : ℝ} (hy : 0 ≤ y) : ∃ r : ℝ, 0 ≤ r ∧ ruOfR r = y := by
  -- At `r = 2 * y + 2`, `x(r) > 1` so `u(r) > 1/2` and `r * u(r) ≥ y + 1 > y`
  have h1 : (1 / 2 : ℝ) ≤ uOfR (2 * y + 2) := by
    have hge : (1 / 2 : ℝ) ≤ 2 * y + 2 := by linarith
    have hu_half : uOfR (1 / 2) = 2 / 3 := by
      have hx : xOfR (1 / 2) = 1 := by
        have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
        unfold rOfX at this; norm_num at this; exact this
      unfold uOfR; rw [hx]; norm_num
    have hmono := uOfR_strictMonoOn.monotoneOn (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mem_Ici.mpr (by linarith)) hge
    linarith
  have htop : y ≤ ruOfR (2 * y + 2) := by
    unfold ruOfR; nlinarith
  have hmem : y ∈ Icc (ruOfR 0) (ruOfR (2 * y + 2)) := by
    rw [ruOfR_zero]; exact ⟨hy, htop⟩
  have hivt := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * y + 2)
    (continuousOn_ruOfR.mono (fun r hr => hr.1)) hmem
  rcases hivt with ⟨r, hr, hEq⟩
  exact ⟨r, hr.1, hEq⟩

/-- Unique nonnegative inverse `invRU y` satisfying `ruOfR (invRU y) = y` for `y ≥ 0`. -/
noncomputable def invRU (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then Classical.choose (ruOfR_surj_nonneg hy) else 0

lemma invRU_nonneg (y : ℝ) : 0 ≤ invRU y := by
  unfold invRU
  split_ifs with hy
  · exact (Classical.choose_spec (ruOfR_surj_nonneg hy)).1
  · exact le_rfl

lemma ruOfR_invRU {y : ℝ} (hy : 0 ≤ y) : ruOfR (invRU y) = y := by
  unfold invRU
  rw [dite_eq_left hy]
  exact (Classical.choose_spec (ruOfR_surj_nonneg hy)).2

lemma invRU_ruOfR {r : ℝ} (hr : 0 ≤ r) : invRU (ruOfR r) = r := by
  have hy : 0 ≤ ruOfR r := by
    unfold ruOfR
    rcases hr.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (mul_pos hp (uOfR_pos hp))
  exact ruOfR_strictMonoOn.injOn (invRU_nonneg (ruOfR r)) hr (ruOfR_invRU hy)

lemma invRU_mono {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hle : y₁ ≤ y₂) : invRU y₁ ≤ invRU y₂ := by
  have hy₂ : 0 ≤ y₂ := le_trans hy₁ hle
  by_contra hlt; push Not at hlt
  have := ruOfR_strictMonoOn (invRU_nonneg y₂) (invRU_nonneg y₁) hlt
  rw [ruOfR_invRU hy₁, ruOfR_invRU hy₂] at this
  linarith

/-- **Zhang Lemma 1.3 Step 1 (Monotone Fixed-Point Iteration — Zero PSD Assumption on `C`!):**
    For any nonnegative matrix `C : Matrix (Fin m) (Fin m) ℝ` (`m ≥ 1`) whose every row has a
    positive off-diagonal sum, there exist `r_1, ..., r_m > 0` solving
    `r_a u(r_a) = ∑_{b ≠ a} C_{ab} u(r_b)`. -/
theorem exists_balance_params {m : ℕ} (hm : 1 ≤ m) {C : Matrix (Fin m) (Fin m) ℝ}
    (hC_nn : ∀ a b, 0 ≤ C a b)
    (hC_pos : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, C a b) :
    ∃ r : Fin m → ℝ, (∀ a, 0 < r a) ∧
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let deg : Fin m → ℝ := fun a => ∑ b ∈ Finset.univ.erase a, C a b
  have hdeg_pos : ∀ a, 0 < deg a := hC_pos
  obtain ⟨a_min, _, ha_min⟩ := Finset.exists_min_image Finset.univ deg Finset.univ_nonempty
  obtain ⟨a_max, _, ha_max⟩ := Finset.exists_max_image Finset.univ deg Finset.univ_nonempty
  set d_min : ℝ := deg a_min
  set d_max : ℝ := deg a_max
  have hdmin_pos : 0 < d_min := hdeg_pos a_min
  have hdeg_ge : ∀ a, d_min ≤ deg a := fun a => ha_min a (Finset.mem_univ a)
  have hdeg_le : ∀ a, deg a ≤ d_max := fun a => ha_max a (Finset.mem_univ a)
  -- Recursive monotone sequence `seq n a`
  let step : (Fin m → ℝ) → (Fin m → ℝ) := fun r a =>
    invRU (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
  let seq : ℕ → (Fin m → ℝ) := fun n => step^[n] (fun _ => d_min)
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n => Function.iterate_succ_apply' step n _
  have hstep_mono : ∀ {r₁ r₂ : Fin m → ℝ}, (∀ b, 0 ≤ r₁ b) → (∀ b, r₁ b ≤ r₂ b) →
      ∀ a, step r₁ a ≤ step r₂ a := by
    intro r₁ r₂ hr₁ hle a
    apply invRU_mono
    · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b) ?_
      rcases (hr₁ b).eq_or_lt with h0 | hp
      · rw [← h0, uOfR_zero]
      · exact le_of_lt (uOfR_pos hp)
    · refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hC_nn a b)
      exact uOfR_strictMonoOn.monotoneOn (hr₁ b) (le_trans (hr₁ b) (hle b)) (hle b)
  have hseq_ge : ∀ n a, d_min ≤ seq n a := by
    intro n
    induction n with
    | zero => intro a; exact le_rfl
    | succ n ih =>
      intro a
      rw [hseq_succ]
      have h1 : d_min ≤ step (fun _ => d_min) a := by
        conv_lhs => rw [← invRU_ruOfR (le_of_lt hdmin_pos)]
        apply invRU_mono (le_of_lt (mul_pos hdmin_pos (uOfR_pos hdmin_pos)))
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hdeg_ge a) (le_of_lt (uOfR_pos hdmin_pos))
      exact le_trans h1 (hstep_mono (fun _ => le_of_lt hdmin_pos) ih a)
  have hseq_mono : ∀ n a, seq n a ≤ seq (n + 1) a := by
    intro n
    induction n with
    | zero => intro a; exact hseq_ge 1 a
    | succ n ih =>
      intro a
      rw [hseq_succ, hseq_succ]
      exact hstep_mono (fun b => le_trans (le_of_lt hdmin_pos) (hseq_ge n b)) ih a
  have hseq_le : ∀ n a, seq n a ≤ d_max := by
    intro n
    induction n with
    | zero => intro a; exact le_trans (hdeg_ge a) (hdeg_le a)
    | succ n ih =>
      intro a
      rw [hseq_succ]
      have hdmax_nn : 0 ≤ d_max := le_trans (le_of_lt hdmin_pos) (le_trans (hdeg_ge a) (hdeg_le a))
      rw [← invRU_ruOfR hdmax_nn]
      apply invRU_mono
      · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
          (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b))))
      · calc ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)
            ≤ ∑ b ∈ Finset.univ.erase a, C a b * uOfR d_max :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                (uOfR_strictMonoOn.monotoneOn (le_trans (le_of_lt hdmin_pos) (hseq_ge n b))
                  hdmax_nn (ih b)) (hC_nn a b)
          _ = deg a * uOfR d_max := (Finset.sum_mul _ _ _).symm
          _ ≤ d_max * uOfR d_max := mul_le_mul_of_nonneg_right (hdeg_le a)
              (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (le_trans (hdeg_ge a) (hdeg_le a)))))
  -- Limit `r a := ⨆ n, seq n a`
  let r : Fin m → ℝ := fun a => ⨆ n : ℕ, seq n a
  have hbdd : ∀ a, BddAbove (Set.range (fun n => seq n a)) := fun a =>
    ⟨d_max, by rintro _ ⟨n, rfl⟩; exact hseq_le n a⟩
  have htend : ∀ a, Tendsto (fun n => seq n a) atTop (𝓝 (r a)) := fun a =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hseq_mono n a) (hbdd a)
  have hr_ge : ∀ a, d_min ≤ r a := fun a => le_ciSup_of_le (hbdd a) 0 (le_rfl)
  have hr_pos : ∀ a, 0 < r a := fun a => lt_of_lt_of_le hdmin_pos (hr_ge a)
  refine ⟨r, hr_pos, fun a => ?_⟩
  -- Pass to limit in `ruOfR (seq (n + 1) a) = ∑_{b ≠ a} C a b * uOfR (seq n b)`
  have hrec : ∀ n, ruOfR (seq (n + 1) a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b) := by
    intro n
    rw [hseq_succ]
    exact ruOfR_invRU (Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
      (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b)))))
  have hL : Tendsto (fun n => ruOfR (seq (n + 1) a)) atTop (𝓝 (ruOfR (r a))) := by
    have hcont : ContinuousAt ruOfR (r a) :=
      continuousOn_ruOfR.continuousAt (Ici_mem_nhds (hr_pos a))
    exact (hcont.tendsto.comp (htend a)).comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun n => ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)) atTop
      (𝓝 (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))) := by
    have hterm : ∀ b, Tendsto (fun n => C a b * uOfR (seq n b)) atTop (𝓝 (C a b * uOfR (r b))) := by
      intro b
      have hcont : ContinuousAt uOfR (r b) :=
        continuousOn_uOfR.continuousAt (Ici_mem_nhds (hr_pos b))
      exact (hcont.tendsto.comp (htend b)).const_mul (C a b)
    induction (Finset.univ.erase a) using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hterm b).add ih
  exact tendsto_nhds_unique hL (hR.congr fun n => (hrec n).symm)

/-! ### Section 3: Analytic hypotheses -/

/-- **Lieb's Permanental Inequality (Lieb 1966):**
    For every complex Hermitian PSD matrix `A` and any subset `S` of indices,
    `per(A[S, S]) * per(A[Sᶜ, Sᶜ]) ≤ per(A)`. -/
def LiebPermanentInequality : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef →
    ∀ (S : Finset (Fin n)),
      (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).permanent.re *
      (A.submatrix (fun i : (Sᶜ : Finset (Fin n)) => i.val)
        (fun j : (Sᶜ : Finset (Fin n)) => j.val)).permanent.re ≤
      A.permanent.re

/-- **Zhang's Complex-Gaussian Subharmonic Covariance-Change Bound (`arXiv:2612.07595v1`,
    Lemma 3.1 + Eqs. 3.6–3.9):**
    For every unit-diagonal complex Hermitian PSD matrix `A ∈ ℙ_N` (`A_{ii} = 1`, `per(A) > 0`)
    and any positive weights `w_i > 0`, letting `x_i = ∑_j |A_{ij}|^2 w_j`,
    `log per(A) ≥ ∑_i h(x_i; w_i)`. -/
def GaussianSubharmonicBound : Prop :=
  ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ), A.PosSemidef →
    (∀ i, A i i = 1) → 0 < A.permanent.re →
    ∀ (w : Fin N → ℝ), (∀ i, 0 < w i) →
      ∑ i : Fin N, hFn (∑ j : Fin N, ‖A i j‖ ^ 2 * w j) (w i) ≤ Real.log A.permanent.re

/-- **Anari–Rezaei Universal Entropy Upper Bound (Anari–Rezaei 2025 / Zhang Lemma 4.1 + Eqs. 4.7,
    B.8, B.18 — Zero PSD Assumption on `C`!):**
    For any symmetric nonnegative matrix `C` with `C_{aa} = 1`, positive off-diagonal row sums,
    and balance parameters `r_a > 0` solving `r_a u(r_a) = ∑_{b ≠ a} C_{ab} u(r_b)`,
    `log per(C) ≤ ∑_a (1/2) log(1 + r_a^2)`. -/
def AnariRezaeiEntropyBound : Prop :=
  ∀ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ),
    (∀ a b, C a b = C b a) → (∀ a b, 0 ≤ C a b) → (∀ a, C a a = 1) →
    (∀ a, 0 < ∑ b ∈ Finset.univ.erase a, C a b) →
    ∀ (r : Fin m → ℝ), (∀ a, 0 < r a) →
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) →
      Real.log C.permanent ≤ ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2)

/-! #### Elementary Permanent Consequences of `LiebPermanentInequality` -/

lemma perm_submatrix_equiv_real {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Type*} [CommSemiring R]
    (M : Matrix β β R) (e : α ≃ β) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  let ePerm : Equiv.Perm α ≃ Equiv.Perm β := Equiv.permCongr e
  rw [← Equiv.sum_comp ePerm.symm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl fun b _ => by
    simp [ePerm, Matrix.submatrix_apply]

lemma posSemidef_submatrix_fin {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (f : Fin m → Fin n) : (A.submatrix f f).PosSemidef :=
  hA.submatrix f

lemma lieb_unit_diag_ge_one (hLieb : LiebPermanentInequality) :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → (∀ i, A i i = 1) →
      1 ≤ A.permanent.re := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    simp [Matrix.permanent]
  | succ n ih =>
    intro A hA hdiag
    have hL := hLieb A hA {0}
    have h1 : (A.submatrix (fun i : ({0} : Finset (Fin (n + 1))) => i.val)
        (fun j : ({0} : Finset (Fin (n + 1))) => j.val)).permanent.re = 1 := by
      let e1 : Fin 1 ≃ ({0} : Finset (Fin (n + 1))) :=
        { toFun := fun _ => ⟨0, Finset.mem_singleton_self 0⟩
          invFun := fun _ => 0
          left_inv := fun i => Subsingleton.elim _ _
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm }
      have hpe := perm_submatrix_equiv_real
        (A.submatrix (fun i : ({0} : Finset (Fin (n + 1))) => i.val)
          (fun j : ({0} : Finset (Fin (n + 1))) => j.val)) e1
      rw [← hpe]
      simp [Matrix.permanent, e1, hdiag 0]
    let e2 : Fin n ≃ (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) :=
      { toFun := fun i => ⟨i.succ, by simp [Fin.succ_ne_zero]⟩
        invFun := fun ⟨x, hx⟩ => x.pred (by simpa using hx)
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.succ_pred x (by simpa using hx)) }
    have hpe2 := perm_submatrix_equiv_real
      (A.submatrix (fun i : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => i.val)
        (fun j : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => j.val)) e2
    have hA2_psd : (A.submatrix (fun i : Fin n => i.succ) (fun j : Fin n => j.succ)).PosSemidef :=
      hA.submatrix Fin.succ
    have h2 : 1 ≤
        (A.submatrix (fun i : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => i.val)
          (fun j : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => j.val)).permanent.re :=
      by
      rw [← hpe2]
      exact ih (A.submatrix Fin.succ Fin.succ) hA2_psd (fun i => hdiag i.succ)
    rw [h1, one_mul] at hL
    linarith

lemma lieb_2x2_strict_of_offdiag_ne_zero (hLieb : LiebPermanentInequality)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {i j : Fin n} (hij : i ≠ j) (hne : A i j ≠ 0) :
    1 < A.permanent.re := by
  let S : Finset (Fin n) := {i, j}
  have hL := hLieb A hA S
  let e2 : Fin 2 ≃ S :=
    { toFun := fun t => if t = 0 then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
      invFun := fun ⟨x, hx⟩ => if x = i then 0 else 1
      left_inv := fun t => by fin_cases t <;> simp [hij.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [hij.symm] }
  have hS_perm : (A.submatrix (fun x : S => x.val) (fun y : S => y.val)).permanent.re = 1 +
    ‖A i j‖ ^ 2 := by
    rw [← perm_submatrix_equiv_real _ e2]
    have h2 := perm_fin2_eq
      ((A.submatrix (fun x : S => x.val) (fun y : S => y.val)).submatrix e2 e2)
    rw [h2]
    have hHerm : A j i = star (A i j) := by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    simp only [Matrix.submatrix_apply, e2, Equiv.coe_fn_mk, ↓reduceIte, Fin.isValue,
      Fin.reduceEq, hdiag i, hdiag j, hHerm, mul_one]
    have hmul : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hSc_ge : 1 ≤ (A.submatrix (fun x : (Sᶜ : Finset (Fin n)) => x.val)
      (fun y : (Sᶜ : Finset (Fin n)) => y.val)).permanent.re := by
    let eC : Fin ((Sᶜ : Finset (Fin n)).card) ≃ (Sᶜ : Finset (Fin n)) :=
      ((Sᶜ : Finset (Fin n)).equivFinOfCardEq rfl).symm
    rw [← perm_submatrix_equiv_real _ eC]
    exact lieb_unit_diag_ge_one hLieb _ (hA.submatrix (fun t => (eC t).val))
      (fun t => hdiag (eC t).val)
  rw [hS_perm] at hL
  have hpos : 0 < ‖A i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  nlinarith

/-- Deleting block `a` from an `(m + 1) * k` block matrix using `Fin.succAbove a`. -/
def deleteBlock {m k : ℕ} (A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ)
    (a : Fin (m + 1)) : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
  A.submatrix
    (fun idx => finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1,
      (finProdFinEquiv.symm idx).2))
    (fun idx => finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1,
      (finProdFinEquiv.symm idx).2))

lemma deleteBlock_posSemidef {m k : ℕ} {A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ}
    (hA : A.PosSemidef) (a : Fin (m + 1)) : (deleteBlock A a).PosSemidef :=
  hA.submatrix _

lemma blockMatrix_deleteBlock {m k : ℕ} (A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ)
    (a : Fin (m + 1)) (x y : Fin m) :
    blockMatrix (deleteBlock A a) x y = blockMatrix A (a.succAbove x) (a.succAbove y) := by
  ext u v
  simp only [blockMatrix, deleteBlock, Matrix.submatrix_apply, Equiv.symm_apply_apply]

lemma lieb_deleteBlock_le (hLieb : LiebPermanentInequality) {m k : ℕ}
    {A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ b : Fin (m + 1), blockMatrix A b b = 1) (a : Fin (m + 1)) :
    (deleteBlock A a).permanent.re ≤ A.permanent.re := by
  let S : Finset (Fin ((m + 1) * k)) :=
    Finset.univ.image (fun u : Fin k => finProdFinEquiv (a, u))
  have hL := hLieb A hA S
  have hS_perm : (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).permanent.re = 1 := by
    let eS : Fin k ≃ S :=
      { toFun := fun u => ⟨finProdFinEquiv (a, u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        invFun := fun ⟨idx, _⟩ => (finProdFinEquiv.symm idx).2
        left_inv := fun u => by simp
        right_inv := fun ⟨idx, hidx⟩ => by
          rcases Finset.mem_image.mp hidx with ⟨u, -, rfl⟩
          simp }
    rw [← perm_submatrix_equiv_real _ eS]
    have hmat : (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).submatrix eS eS = 1 := by
      ext u v
      simpa [eS, blockMatrix] using congr_fun (congr_fun (hdiag a) u) v
    rw [hmat, Matrix.permanent_one, Complex.one_re]
  have hSc_perm : (A.submatrix (fun i : (Sᶜ : Finset (Fin ((m + 1) * k))) => i.val)
      (fun j : (Sᶜ : Finset (Fin ((m + 1) * k))) => j.val)).permanent =
      (deleteBlock A a).permanent := by
    let f : Fin (m * k) → (Sᶜ : Finset (Fin ((m + 1) * k))) := fun idx =>
      ⟨finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2), by
        simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro u hEq
        have hp := congrArg Prod.fst (finProdFinEquiv.injective hEq)
        exact Fin.succAbove_ne a _ hp.symm⟩
    have hfinj : Function.Injective f := by
      intro idx₁ idx₂ hEq
      have hval : finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx₁).1,
        (finProdFinEquiv.symm idx₁).2) =
          finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx₂).1,
            (finProdFinEquiv.symm idx₂).2) :=
        congrArg Subtype.val hEq
      have h1 := finProdFinEquiv.injective hval
      have hp1 : (finProdFinEquiv.symm idx₁).1 = (finProdFinEquiv.symm idx₂).1 :=
        a.succAbove_right_injective (congrArg Prod.fst h1)
      have hp2 : (finProdFinEquiv.symm idx₁).2 = (finProdFinEquiv.symm idx₂).2 := by
        have hs := congrArg Prod.snd h1; exact hs
      exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)
    have hcard_S : S.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro u₁ u₂ h; exact congrArg Prod.snd (finProdFinEquiv.injective h)
    have hcard_eq : Fintype.card (Fin (m * k)) = Fintype.card (Sᶜ : Finset (Fin ((m + 1) * k))) :=
      by
      simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, hcard_S]
      have : (m + 1) * k - k = m * k := by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
      exact this.symm
    let eC : Fin (m * k) ≃ (Sᶜ : Finset (Fin ((m + 1) * k))) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
    rw [← perm_submatrix_equiv_real _ eC]
    rfl
  rw [hS_perm, one_mul, hSc_perm] at hL
  exact hL

/-- Deleting two distinct blocks `a ≠ b` from an `(m + 2) * k` block matrix. -/
noncomputable def deleteTwoBlocks {m k : ℕ}
    (A : Matrix (Fin ((m + 2) * k)) (Fin ((m + 2) * k)) ℂ)
    {a b : Fin (m + 2)} (hab : a ≠ b) : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
  have hT : T.card = m := by
    have h := card_erase_erase_eq hab
    simpa [T] using h
  let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  A.submatrix
    (fun idx => finProdFinEquiv
      ((eT (finProdFinEquiv.symm idx).1).val, (finProdFinEquiv.symm idx).2))
    (fun idx => finProdFinEquiv
      ((eT (finProdFinEquiv.symm idx).1).val, (finProdFinEquiv.symm idx).2))

/-- Deleting two distinct indices `a ≠ b` from an `(m + 2) × (m + 2)` real matrix. -/
noncomputable def deletePairReal {m : ℕ} (C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    {a b : Fin (m + 2)} (hab : a ≠ b) : Matrix (Fin m) (Fin m) ℝ :=
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
  have hT : T.card = m := by
    have h := card_erase_erase_eq hab
    simpa [T] using h
  let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  C.submatrix (fun i => (eT i).val) (fun j => (eT j).val)

lemma deleteTwoBlocks_posSemidef {m k : ℕ}
    {A : Matrix (Fin ((m + 2) * k)) (Fin ((m + 2) * k)) ℂ} (hA : A.PosSemidef)
    {a b : Fin (m + 2)} (hab : a ≠ b) : (deleteTwoBlocks A hab).PosSemidef :=
  hA.submatrix _

lemma lieb_two_blocks_k2 (hLieb : LiebPermanentInequality) {m : ℕ}
    {A : Matrix (Fin ((m + 2) * 2)) (Fin ((m + 2) * 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ c : Fin (m + 2), blockMatrix A c c = 1)
    {a b : Fin (m + 2)} (hab : a ≠ b) :
    (1 + ‖(blockMatrix A a b).permanent‖) ^ 2 * (deleteTwoBlocks A hab).permanent.re ≤
      A.permanent.re := by
  let S : Finset (Fin ((m + 2) * 2)) :=
    Finset.univ.filter (fun idx => (finProdFinEquiv.symm idx).1 = a ∨ (finProdFinEquiv.symm idx).1 =
      b)
  have hL := hLieb A hA S
  -- First factor: `S` is the `4 × 4` block `twoBlockMatrix (blockMatrix A a b)`
  let gS : Fin 4 → S := fun t =>
    let p := (finProdFinEquiv (m := 2) (n := 2)).symm t
    ⟨finProdFinEquiv (if p.1 = 0 then a else b, p.2), by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      split_ifs <;> simp⟩
  have hgS_inj : Function.Injective gS := by
    intro t₁ t₂ hEq
    have h1 := finProdFinEquiv.injective (congrArg Subtype.val hEq)
    have hp1 : ((finProdFinEquiv (m := 2) (n := 2)).symm t₁).1 =
        ((finProdFinEquiv (m := 2) (n := 2)).symm t₂).1 := by
      have hf := congrArg Prod.fst h1
      dsimp only at hf
      generalize ((finProdFinEquiv (m := 2) (n := 2)).symm t₁).1 = a₁ at hf ⊢
      generalize ((finProdFinEquiv (m := 2) (n := 2)).symm t₂).1 = a₂ at hf ⊢
      fin_cases a₁ <;> fin_cases a₂ <;> simp_all [hab.symm]
    have hp2 : ((finProdFinEquiv (m := 2) (n := 2)).symm t₁).2 =
        ((finProdFinEquiv (m := 2) (n := 2)).symm t₂).2 := by
      have hs := congrArg Prod.snd h1
      exact hs
    exact (finProdFinEquiv (m := 2) (n := 2)).symm.injective (Prod.ext hp1 hp2)
  have hgS_surj : Function.Surjective gS := by
    intro ⟨idx, hidx⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    let p := finProdFinEquiv.symm idx
    rcases hidx with ha | hb
    · refine ⟨finProdFinEquiv ((0 : Fin 2), p.2), Subtype.ext ?_⟩
      simp only [gS, Equiv.symm_apply_apply, ↓reduceIte]
      rw [← ha, show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply]
    · refine ⟨finProdFinEquiv ((1 : Fin 2), p.2), Subtype.ext ?_⟩
      simp only [gS, Equiv.symm_apply_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [← hb, show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply]
  have hgS_bij : Function.Bijective gS := ⟨hgS_inj, hgS_surj⟩
  let eS : Fin 4 ≃ S := Equiv.ofBijective gS hgS_bij
  have hS_mat : (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).submatrix eS eS =
      twoBlockMatrix (blockMatrix A a b) := by
    ext i j
    simp only [Matrix.submatrix_apply, twoBlockMatrix]
    dsimp only [eS]
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]
    dsimp only [gS]
    have hba : blockMatrix A b a = (blockMatrix A a b)ᴴ := by
      ext u v
      simp only [blockMatrix, Matrix.conjTranspose_apply]
      simpa [Matrix.conjTranspose_apply] using
        (congrFun (congrFun hA.isHermitian.eq (finProdFinEquiv (b, u))) (finProdFinEquiv (a,
          v))).symm
    generalize (finProdFinEquiv (m := 2) (n := 2)).symm i = pi
    generalize (finProdFinEquiv (m := 2) (n := 2)).symm j = pj
    rcases pi with ⟨i₁, i₂⟩
    rcases pj with ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases j₁
    · simpa [blockMatrix] using congrFun (congrFun (hdiag a) i₂) j₂
    · simp [blockMatrix]
    · simpa [blockMatrix] using congrFun (congrFun hba i₂) j₂
    · simpa [blockMatrix] using congrFun (congrFun (hdiag b) i₂) j₂
  have hS_ge : (1 + ‖(blockMatrix A a b).permanent‖) ^ 2 ≤
      (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).permanent.re := by
    rw [← perm_submatrix_equiv_real _ eS, hS_mat]
    exact (pillar2_k2_two_block_perm (blockMatrix A a b)).2
  -- Second factor: `Sᶜ` is `deleteTwoBlocks A hab`
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
  have hT : T.card = m := by simpa [T] using card_erase_erase_eq hab
  let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  let gC : Fin (m * 2) → (Sᶜ : Finset (Fin ((m + 2) * 2))) := fun idx =>
    ⟨finProdFinEquiv ((eT (finProdFinEquiv.symm idx).1).val, (finProdFinEquiv.symm idx).2), by
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply, not_or]
      have hm := (eT (finProdFinEquiv.symm idx).1).property
      exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩⟩
  have hgC_inj : Function.Injective gC := by
    intro idx₁ idx₂ hEq
    have hval : finProdFinEquiv ((eT (finProdFinEquiv.symm idx₁).1).val,
      (finProdFinEquiv.symm idx₁).2) =
        finProdFinEquiv ((eT (finProdFinEquiv.symm idx₂).1).val, (finProdFinEquiv.symm idx₂).2) :=
      congrArg Subtype.val hEq
    have h1 := finProdFinEquiv.injective hval
    have hp1 := eT.injective (Subtype.ext (congrArg Prod.fst h1))
    have hp2 := congrArg Prod.snd h1
    exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)
  have hgC_surj : Function.Surjective gC := by
    intro ⟨idx, hidx⟩
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hidx
    let p := finProdFinEquiv.symm idx
    have hpT : p.1 ∈ T := Finset.mem_erase.mpr ⟨hidx.2, Finset.mem_erase.mpr ⟨hidx.1,
      Finset.mem_univ _⟩⟩
    refine ⟨finProdFinEquiv (eT.symm ⟨p.1, hpT⟩, p.2), Subtype.ext ?_⟩
    simp only [gC, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply]
  let eC : Fin (m * 2) ≃ (Sᶜ : Finset (Fin ((m + 2) * 2))) := Equiv.ofBijective gC ⟨hgC_inj,
    hgC_surj⟩
  have hSc_perm : (A.submatrix (fun i : (Sᶜ : Finset (Fin ((m + 2) * 2))) => i.val)
      (fun j : (Sᶜ : Finset (Fin ((m + 2) * 2))) => j.val)).permanent =
      (deleteTwoBlocks A hab).permanent := by
    rw [← perm_submatrix_equiv_real _ eC]
    rfl
  rw [hSc_perm] at hL
  have hnn : 0 ≤ (deleteTwoBlocks A hab).permanent.re :=
    (posSemidef_perm_real_nonneg (deleteTwoBlocks_posSemidef hA hab)).2
  exact le_trans (mul_le_mul_of_nonneg_right hS_ge hnn) hL


end MarcusDiagonal

end

end Papers.marcus_diagonal_kge3
