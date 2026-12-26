module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Inequality and Sub-Pate Permanental Domination for
Rank-One Diagonal Block Matrices Across All m >= 1, k >= 3",
Hexagon 2612.01706v1 (2026), https://hexagonmath.org/2612.01706v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-ext-d-rank1-lean/tree/f59da80a598ec68b4962a5c892969840927b6f9f
-/

public import Papers.marcus_ext_d_rank1.PadeAndTranscendentalBounds
public import Papers.marcus_ext_d_rank1.BernsteinRayBridges
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Deriv

/-!
# Extension D: Strong Modulus Marcus Block-Permanent Inequality & Sub-Pate Domination
# for Rank-One Diagonal Blocks (`A = D (H ⊗ J_k) D^*`, All `m ≥ 1`, All `k ≥ 3` & Unified `k ≥ 2`)

Production Lean 4.36 formalization of **Extension D** (`marcus-ext-d-rank1`), establishing
four core architectural guarantees:

1. **Prior-Art Attribution & Strict Novelty Framing (`k ≥ 3` vs `k = 2`):**
   - **At `k = 2`:** Thomas H. Pate (1984, *Linear Algebra Appl.* **57**, 147–155; Fuzhen Zhang,
     `arXiv:1608.02844`, Eq. (19)) proved `2^m (per H)^2 ≤ per(H ⊗ J_2)` for all `m ≥ 1, H ∈ ℙ_m`,
     and Teng Zhang (`arXiv:2612.07595v1`, Dec 4, 2026) proved Chollet's conjecture
     `per(H ∘ H̄) ≤ (per H)^2`; chaining these two results already yields
     `(1 / 2^m) per(H ⊗ J_2) ≥ (per H)^2 ≥ per(H ∘ H̄) = per(|H|^{∘ 2}) ≥ per(H^{∘ 2}) ≥ 0`
     at `k = 2`.
   - **At ALL `m ≥ 1, k ≥ 3` (Strict Priority Landmark):** Pate's conjecture Eq. (19)
     `(k!)^m (per H)^k ≤ per(H ⊗ J_k)` remains **open** for all `m ≥ 3, k ≥ 3`, and the companion
     diagonal-block theorem treats diagonal `A_{aa}` (rank `k` when `A_{aa} ≻ 0`), which is
     strictly disjoint from rank-1 `A_{aa} = w_a w_a^*` for every `k ≥ 2`.
   - **Unified Value Across ALL `k ≥ 2`:** This formalization establishes the **unified, zero-float,
     Pate-free, Lieb-free, and Zhang-Eq.-(2.9)-free proof** across ALL `m ≥ 1, k ≥ 2` together with
     the **complete equality characterization** (`per(A) = per(G) ↔ IsBlockDiagonal A` when no
     diagonal entry of `A` vanishes).
2. **Exact Isolated-Block Multiplicativity:**
   Stripping an isolated block `a` (`H a b = 0` for `b ≠ a`, `H a a = 1`) is proved as an **exact
   block-diagonal equality** `per(H ⊗ J_k) = k! * per(H[-a] ⊗ J_k)` (zero use of Lieb's
   inequality!).
3. **Explicit `m_i = 0` Boundary Handling in Eq. (4.7):**
   The exact binary-entropy bound `m log r + (1/2) h_bin(m) ≤ (1/2) log(1 + r^2)` is proved
   unconditionally for all `m ∈ [0, 1]`, including the boundary points `m = 0` (strictly
   `0 < (1/2) log(1 + r^2)`) and `m = 1` (`log r < (1/2) log(1 + r^2)`).
4. **Cleanly Isolated External Analytic Hypotheses:**
   ONLY the two published external analytic steps (`GaussianSubharmonicBoundRankOne` and
   `AnariRezaeiEntropyBound`) are stated as named `Prop` hypotheses — zero custom `axiom`s,
   zero `LiebPermanentInequality`, zero Zhang Eq. (2.9), zero `sorry`, zero `native_decide`,
   strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Papers.marcus_ext_d_rank1

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Real Set Filter Topology

namespace ExtensionD

/-! ### Section 1: Canonical Block, Kronecker, Hadamard, and Diagonal-Congruence Definitions -/

/-- The `(a, b)`-th `k × k` block of an `(m * k) × (m * k)` complex matrix via `finProdFinEquiv`. -/
def blockMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) (a b : Fin m) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun u v => A (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))

/-- The `m × m` block-permanent matrix `G_{ab} = per(A_{ab})`. -/
def blockPermanentMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun a b => (blockMatrix A a b).permanent

/-- The `m × m` entrywise modulus block-permanent matrix `C_{ab} = ‖per(A_{ab})‖`. -/
noncomputable def modulusBlockPermMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ‖(blockMatrix A a b).permanent‖

/-- Kronecker product `H ⊗ J_k` of an `m × m` complex matrix `H` with the `k × k` all-ones matrix
    `J_k`. -/
def kroneckerJ {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
  fun i j => H (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1

/-- Complex Hadamard product `H ∘ H̄` with entries `H_{ab} * conj(H_{ab})`. -/
def hadamardConj {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => H a b * star (H a b)

/-- Real nonnegative matrix `C_2 = [|H_{ab}|^2]`, the real realization of `H ∘ H̄`. -/
noncomputable def hadamardSqMod {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ‖H a b‖ ^ 2

/-- Entrywise `k`-th modulus power `|H|^{∘ k} = [‖H_{ab}‖^k]`. -/
noncomputable def hadamardModPow {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ‖H a b‖ ^ k

/-- Entrywise `k`-th complex Hadamard power `H^{∘ k} = [H_{ab}^k]`. -/
def hadamardPow {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => (H a b) ^ k

/-- Diagonal congruence `D M D^*` for `D = diag(d)`. -/
noncomputable def diagCongruence {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ

lemma conjTranspose_diagonal_eq {n : ℕ} (d : Fin n → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma diagCongruence_apply {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    diagCongruence d M i j = d i * M i j * star (d j) := by
  unfold diagCongruence
  rw [conjTranspose_diagonal_eq]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Every `k × k` diagonal block `A_{aa}` has rank `≤ 1` (Hermitian PSD outer product `w_a w_a^*`).
-/
def HasRankLeOneDiagBlocks {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Prop :=
  ∀ a : Fin m, ∃ w : Fin k → ℂ, ∀ u v : Fin k, blockMatrix A a a u v = w u * star (w v)

/-- `A` is block-diagonal (`A_{ab} = 0` for all `a ≠ b`). -/
def IsBlockDiagonal {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Prop :=
  ∀ a b : Fin m, a ≠ b → blockMatrix A a b = 0

/-- Named `Nat.AtLeastTwo` witnesses ensuring identical kernel terms across module boundaries. -/
theorem instAtLeastTwo2 : Nat.AtLeastTwo 2 := inferInstance
theorem instAtLeastTwo4 : Nat.AtLeastTwo 4 := inferInstance

section
attribute [local instance high] instAtLeastTwo2 instAtLeastTwo4

/-- Unique positive root `y(r) = (r + √(r^2 + 4 r)) / 2` of `r(y) = y^2 / (1 + y) = r`. -/
noncomputable def yOfR (r : ℝ) : ℝ := (r + Real.sqrt (r ^ 2 + 4 * r)) / 2

/-- Balance weight `u(r) = y(r) / (1 + r) ∈ [0, 1)`. -/
noncomputable def uOfR (r : ℝ) : ℝ := yOfR r / (1 + r)

end

/-- Spectral-Jensen concavity profile `ψ(λ) = D(λ) / λ = 1 - log(1 + λ) / λ` (with `ψ(0) = 0`). -/
noncomputable def psiSpectral (lam : ℝ) : ℝ :=
  if lam = 0 then 0 else DFn lam / lam

/-- Binary entropy `h_bin(m) = -m log m - (1 - m) log (1 - m)` (`0` at `m = 0, 1`). -/
noncomputable def binEnt (m : ℝ) : ℝ :=
  -m * Real.log m - (1 - m) * Real.log (1 - m)

/-! ### Section 2: PSD Permanent Basics, Gram Factorization, and Kronecker-`J_k` Identities -/

lemma permanent_eq_sum_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] (M : Matrix ι ι R) :
    M.permanent = ∑ σ : Equiv.Perm ι, ∏ i : ι, M i (σ i) := by
  unfold Matrix.permanent
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => by simp

lemma perm_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Type*} [CommSemiring R]
    (M : Matrix β β R) (e : α ≃ β) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  let ePerm : Equiv.Perm α ≃ Equiv.Perm β := Equiv.permCongr e
  rw [← Equiv.sum_comp ePerm.symm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl fun b _ => by simp [ePerm, Matrix.submatrix_apply]

lemma permanent_eq_zero_of_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] {M : Matrix ι ι R} {i₀ : ι} (hrow : ∀ j, M i₀ j = 0) :
    M.permanent = 0 := by
  unfold Matrix.permanent
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) (by simp [hrow])

lemma permanent_smul {n : ℕ} {R : Type*} [CommSemiring R] (c : R) (M : Matrix (Fin n) (Fin n) R) :
    (c • M).permanent = c ^ n * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma perm_const_matrix {k : ℕ} {R : Type*} [CommSemiring R] (c : R) :
    (Matrix.of fun _ _ : Fin k => c).permanent = (k.factorial : R) * c ^ k := by
  unfold Matrix.permanent
  simp only [Matrix.of_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]

lemma posSemidef_diag_im_zero {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : (A i i).im = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.2.symm

lemma posSemidef_diag_re_nonneg {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : 0 ≤ (A i i).re := by
  have : Fintype ι := Fintype.ofFinite ι
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.1

lemma posSemidef_diag_eq_ofReal {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : A i i = ((A i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_diag_im_zero hA i]

lemma posSemidef_diag_re_pos_iff_ne_zero {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) :
    0 < (A i i).re ↔ A i i ≠ 0 := by
  have hnn := posSemidef_diag_re_nonneg hA i
  have him := posSemidef_diag_im_zero hA i
  constructor
  · intro hpos h0; rw [h0] at hpos; norm_num at hpos
  · intro hne
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso; apply hne
      exact Complex.ext (by simp [← h0]) (by simp [him])
    · exact hpos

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
      have hsimp : 2 * (-((A j j).re + 1) / (2 * ‖A i j‖ ^ 2)) * ‖A i j‖ ^ 2 =
        -((A j j).re + 1) := by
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
  have hre := congr_arg Complex.re hsum
  have him := congr_arg Complex.im hsum
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
  have hnn : 0 ≤ ∑ p : Fin n → Fin n, ‖F p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact (mul_eq_zero.mp him.symm).resolve_left hfac_pos.ne'
  · nlinarith

/-- For any complex PSD block matrix `A ∈ ℙ_{mk}`, `G = [per(A_{ab})]` is Hermitian PSD. -/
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
        star ((k.factorial : ℂ) * blockPermanentMatrix A b a) := by simp [star_mul']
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
    have hre := congr_arg Complex.re hquad
    have him := congr_arg Complex.im hquad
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

lemma kroneckerJ_posSemidef {m k : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) :
    (kroneckerJ H k).PosSemidef := by
  change (H.submatrix (fun i : Fin (m * k) => (finProdFinEquiv.symm i).1)
      (fun j : Fin (m * k) => (finProdFinEquiv.symm j).1)).PosSemidef
  exact hH.submatrix _

lemma blockMatrix_kroneckerJ {m k : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) :
    blockMatrix (kroneckerJ H k) a b = Matrix.of fun _ _ : Fin k => H a b := by
  ext u v
  simp [blockMatrix, kroneckerJ]

lemma blockPermanentMatrix_kroneckerJ {m k : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    blockPermanentMatrix (kroneckerJ H k) = (k.factorial : ℂ) • hadamardPow H k := by
  ext a b
  simp only [blockPermanentMatrix, blockMatrix_kroneckerJ, perm_const_matrix, Matrix.smul_apply,
    smul_eq_mul, hadamardPow]

lemma modulusBlockPermMatrix_kroneckerJ {m k : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    modulusBlockPermMatrix (kroneckerJ H k) = (k.factorial : ℝ) • hadamardModPow H k := by
  ext a b
  simp only [modulusBlockPermMatrix, blockMatrix_kroneckerJ, perm_const_matrix, Matrix.smul_apply,
    smul_eq_mul, hadamardModPow, norm_mul, norm_pow, Complex.norm_natCast]

/-- Schur product power theorem: `H.PosSemidef → (H^{∘ k}).PosSemidef` for every `k : ℕ`. -/
theorem hadamardPow_posSemidef {m k : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) :
    (hadamardPow H k).PosSemidef := by
  have hG : (blockPermanentMatrix (kroneckerJ H k)).PosSemidef :=
    blockPermanentMatrix_posSemidef (kroneckerJ_posSemidef hH)
  rw [blockPermanentMatrix_kroneckerJ] at hG
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let c : ℝ := (Real.sqrt (k.factorial : ℝ))⁻¹
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun _ => (c : ℂ))
  have hEq : hadamardPow H k = Dᴴ * ((k.factorial : ℂ) • hadamardPow H k) * D := by
    ext a b
    dsimp only [D]
    rw [conjTranspose_diagonal_eq]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
    have hsq : (c : ℂ) * ((k.factorial : ℂ) * hadamardPow H k a b) * (c : ℂ) =
        (((c * c * (k.factorial : ℝ)) : ℝ) : ℂ) * hadamardPow H k a b := by
      push_cast; ring
    rw [hsq]
    have h1 : c * c * (k.factorial : ℝ) = 1 := by
      dsimp only [c]
      have hsr : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac_pos).ne'
      have hms : Real.sqrt (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ) = (k.factorial : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hfac_pos)
      field_simp [hsr]; rw [sq, hms]
    rw [h1]; simp
  rw [hEq]
  exact hG.conjTranspose_mul_mul_same D

lemma hadamardConj_permanent_eq {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    (hadamardConj H).permanent = ((hadamardSqMod H).permanent : ℂ) := by
  unfold Matrix.permanent hadamardConj hadamardSqMod
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Unconditional lower part of the Extension D chain for normalized correlation matrices `H ∈ ℙ_m`:
    `0 ≤ per(H^{∘ k}).re = ‖per(H^{∘ k})‖ ≤ per(|H|^{∘ k}) ≤ per(H ∘ H̄)` for all `k ≥ 2`. -/
theorem hadamardPow_le_hadamardModPow_le_C2 {m k : ℕ} (hk : 2 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1) :
    (hadamardPow H k).permanent.im = 0 ∧
    0 ≤ (hadamardPow H k).permanent.re ∧
    ‖(hadamardPow H k).permanent‖ = (hadamardPow H k).permanent.re ∧
    (hadamardPow H k).permanent.re ≤ (hadamardModPow H k).permanent ∧
    (hadamardModPow H k).permanent ≤ (hadamardSqMod H).permanent := by
  have hP := posSemidef_perm_real_nonneg (hadamardPow_posSemidef (k := k) hH)
  have habs : ‖(hadamardPow H k).permanent‖ = (hadamardPow H k).permanent.re := by
    have hEq : (hadamardPow H k).permanent = (((hadamardPow H k).permanent.re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hP.1])
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg hP.2, Complex.ofReal_re]
  have htri : (hadamardPow H k).permanent.re ≤ (hadamardModPow H k).permanent := by
    rw [← habs]
    unfold Matrix.permanent hadamardPow hadamardModPow
    calc ‖∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, (H (σ a) a) ^ k‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖∏ a : Fin m, (H (σ a) a) ^ k‖ := norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, ‖H (σ a) a‖ ^ k := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun a _ => norm_pow _ k
  have hnorm_le : ∀ a b : Fin m, ‖H a b‖ ≤ 1 := by
    intro a b
    have hle := posSemidef_entry_normSq_le hH a b
    rw [hdiag a, hdiag b, Complex.one_re, mul_one] at hle
    nlinarith [norm_nonneg (H a b)]
  have hmod_le : (hadamardModPow H k).permanent ≤ (hadamardSqMod H).permanent := by
    unfold Matrix.permanent hadamardModPow hadamardSqMod
    refine Finset.sum_le_sum fun σ _ => ?_
    refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) (hnorm_le (σ a) a) hk
  exact ⟨hP.1, hP.2, habs, htri, hmod_le⟩

/-! ### Section 3: Exact Block-Diagonal Multiplicativity (NO Lieb Needed!) -/

/-- Exact permanent factorization for any block-triangular matrix `M : Matrix (α ⊕ β) (α ⊕ β) R`
    whose upper-right block vanishes (`M (inl u) (inr j) = 0`). -/
theorem permanent_block_upper_zero {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Type*} [CommSemiring R]
    {M : Matrix (α ⊕ β) (α ⊕ β) R} (hzero : ∀ (u : α) (j : β), M (Sum.inl u) (Sum.inr j) = 0) :
    M.permanent =
      (M.submatrix Sum.inl Sum.inl).permanent * (M.submatrix Sum.inr Sum.inr).permanent := by
  -- Only permutations preserving the `α ⊕ β` split survive.
  let preserves : Equiv.Perm (α ⊕ β) → Prop := fun σ => ∀ j : β, (σ (Sum.inr j)).isRight
  have : DecidablePred preserves := fun σ => inferInstance
  have hkill : ∀ σ : Equiv.Perm (α ⊕ β), ¬ preserves σ →
      ∏ x : α ⊕ β, M (σ x) x = 0 := by
    intro σ hnot
    dsimp only [preserves] at hnot
    push Not at hnot
    rcases hnot with ⟨j, hj⟩
    cases hσj : σ (Sum.inr j) with
    | inl u =>
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) (by rw [hσj]; exact hzero u j)
    | inr j' =>
      simp [hσj] at hj
  have hfilt : M.permanent =
      ∑ σ ∈ Finset.univ.filter preserves, ∏ x : α ⊕ β, M (σ x) x := by
    unfold Matrix.permanent
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    exact hkill σ (by simpa using hnot)
  rw [hfilt]
  unfold Matrix.permanent
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun (p : Equiv.Perm α × Equiv.Perm β) _ => Equiv.sumCongr p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, preserves]
    intro j; simp
  · intro p₁ _ p₂ _ hEq
    ext a
    · have h := congr_arg (fun g : Equiv.Perm (α ⊕ β) => g (Sum.inl a)) hEq
      simpa using h
    · have h := congr_arg (fun g : Equiv.Perm (α ⊕ β) => g (Sum.inr a)) hEq
      simpa using h
  · intro σ hσ
    have hR : ∀ j : β, (σ (Sum.inr j)).isRight := (Finset.mem_filter.mp hσ).2
    -- Construct `τ₂ : Equiv.Perm β`
    let f₂ : β → β := fun j =>
      match h : σ (Sum.inr j) with
      | Sum.inr j' => j'
      | Sum.inl _ => (by have := hR j; simp [h] at this)
    have hf₂_eq : ∀ j : β, σ (Sum.inr j) = Sum.inr (f₂ j) := by
      intro j
      dsimp only [f₂]
      split
      · rename_i j' h; exact h
      · rename_i u h; exfalso; have := hR j; simp [h] at this
    have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h => by
      have h1 : σ (Sum.inr j₁) = σ (Sum.inr j₂) := by rw [hf₂_eq j₁, hf₂_eq j₂, h]
      exact Sum.inr.inj (σ.injective h1)
    let τ₂ : Equiv.Perm β := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
    have hL : ∀ u : α, (σ (Sum.inl u)).isLeft := by
      intro u
      cases h : σ (Sum.inl u) with
      | inl _ => simp
      | inr j' =>
        exfalso
        obtain ⟨j, hj⟩ := τ₂.surjective j'
        have h1 : σ (Sum.inr j) = Sum.inr j' := by
          rw [hf₂_eq j]; exact congr_arg Sum.inr hj
        have h2 := σ.injective (h.trans h1.symm)
        exact Sum.inl_ne_inr h2
    let f₁ : α → α := fun u =>
      match h : σ (Sum.inl u) with
      | Sum.inl u' => u'
      | Sum.inr _ => (by have := hL u; simp [h] at this)
    have hf₁_eq : ∀ u : α, σ (Sum.inl u) = Sum.inl (f₁ u) := by
      intro u
      dsimp only [f₁]
      split
      · rename_i u' h; exact h
      · rename_i j' h; exfalso; have := hL u; simp [h] at this
    have hf₁_inj : Function.Injective f₁ := fun u₁ u₂ h => by
      have h1 : σ (Sum.inl u₁) = σ (Sum.inl u₂) := by rw [hf₁_eq u₁, hf₁_eq u₂, h]
      exact Sum.inl.inj (σ.injective h1)
    let τ₁ : Equiv.Perm α := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
    refine ⟨(τ₁, τ₂), Finset.mem_univ _, ?_⟩
    ext x
    cases x with
    | inl u => simpa [τ₁] using (hf₁_eq u).symm
    | inr j => simpa [τ₂] using (hf₂_eq j).symm
  · intro p _
    rw [Fintype.prod_sum_type]
    rfl

/-- **Exact Block-Diagonal Equality for Isolated Blocks (NO Lieb Needed!):**
    If row `a` of `H` has `H a a = 1` and `H a b = 0` for all `b ≠ a`, then
    `per(H ⊗ J_k) = k! * per(H[-a] ⊗ J_k)` holds with **exact equality**. -/
theorem kroneckerJ_perm_isolated_eq {m k : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {a : Fin (m + 1)}
    (hdiag : H a a = 1) (hrow : ∀ b, b ≠ a → H a b = 0) :
    (kroneckerJ H k).permanent =
      (k.factorial : ℂ) * (kroneckerJ (H.submatrix a.succAbove a.succAbove) k).permanent := by
  let invSucc : ∀ (x : Fin (m + 1)), x ≠ a → Fin m := fun x h =>
    Classical.choose (Fin.exists_succAbove_eq h)
  have hinv : ∀ (x : Fin (m + 1)) (h : x ≠ a), a.succAbove (invSucc x h) = x := fun x h =>
    Classical.choose_spec (Fin.exists_succAbove_eq h)
  have hinv_succ : ∀ y : Fin m, invSucc (a.succAbove y) (Fin.succAbove_ne a y) = y := fun y =>
    a.succAbove_right_injective (hinv (a.succAbove y) (Fin.succAbove_ne a y))
  let e : Fin k ⊕ Fin (m * k) ≃ Fin ((m + 1) * k) :=
    { toFun := fun s => match s with
        | Sum.inl u => finProdFinEquiv (a, u)
        | Sum.inr idx =>
          finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)
      invFun := fun idx =>
        let p := finProdFinEquiv.symm idx
        if h : p.1 = a then Sum.inl p.2
        else Sum.inr (finProdFinEquiv (invSucc p.1 h, p.2))
      left_inv := fun s => by
        cases s with
        | inl u => simp
        | inr idx =>
          simp only [Equiv.symm_apply_apply, Fin.succAbove_ne a, ↓reduceDIte, hinv_succ,
            Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun idx => by
        dsimp only
        split_ifs with h
        · dsimp only
          have hp : (a, (finProdFinEquiv.symm idx).2) = finProdFinEquiv.symm idx :=
            Prod.ext h.symm rfl
          rw [hp, Equiv.apply_symm_apply]
        · simp only [Equiv.symm_apply_apply, hinv, Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [← perm_submatrix_equiv (kroneckerJ H k) e]
  have hzero : ∀ (u : Fin k) (j : Fin (m * k)),
      ((kroneckerJ H k).submatrix e e) (Sum.inl u) (Sum.inr j) = 0 := by
    intro u j
    simp only [Matrix.submatrix_apply, kroneckerJ, e, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    exact hrow _ (Fin.succAbove_ne a _)
  rw [permanent_block_upper_zero hzero]
  have hL : (((kroneckerJ H k).submatrix e e).submatrix Sum.inl Sum.inl).permanent =
      (k.factorial : ℂ) := by
    have hmat : (((kroneckerJ H k).submatrix e e).submatrix Sum.inl Sum.inl) =
        Matrix.of fun _ _ : Fin k => (1 : ℂ) := by
      ext u v
      simp [Matrix.submatrix_apply, kroneckerJ, e, hdiag]
    rw [hmat, perm_const_matrix, one_pow, mul_one]
  have hR : (((kroneckerJ H k).submatrix e e).submatrix Sum.inr Sum.inr) =
      kroneckerJ (H.submatrix a.succAbove a.succAbove) k := by
    ext i j
    simp [Matrix.submatrix_apply, kroneckerJ, e]
  rw [hL, hR]

/-- Exact isolated-row permanent invariance for real/complex matrices (via
    `permanent_block_upper_zero`). -/
lemma perm_eq_delete_isolated {m : ℕ} {R : Type*} [CommSemiring R]
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) R} {a : Fin (m + 1)}
    (hdiag : C a a = 1) (hrow : ∀ b, b ≠ a → C a b = 0) :
    C.permanent = (C.submatrix a.succAbove a.succAbove).permanent := by
  let invSucc : ∀ (x : Fin (m + 1)), x ≠ a → Fin m := fun x h =>
    Classical.choose (Fin.exists_succAbove_eq h)
  have hinv : ∀ (x : Fin (m + 1)) (h : x ≠ a), a.succAbove (invSucc x h) = x := fun x h =>
    Classical.choose_spec (Fin.exists_succAbove_eq h)
  have hinv_succ : ∀ y : Fin m, invSucc (a.succAbove y) (Fin.succAbove_ne a y) = y := fun y =>
    a.succAbove_right_injective (hinv (a.succAbove y) (Fin.succAbove_ne a y))
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := fun s => match s with
        | Sum.inl _ => a
        | Sum.inr y => a.succAbove y
      invFun := fun x => if h : x = a then Sum.inl 0 else Sum.inr (invSucc x h)
      left_inv := fun s => by
        cases s with
        | inl u => fin_cases u; simp
        | inr y => simp [Fin.succAbove_ne a, hinv_succ]
      right_inv := fun x => by
        dsimp only; split_ifs with h
        · exact h.symm
        · exact hinv x h }
  rw [← perm_submatrix_equiv C e]
  have hzero : ∀ (u : Fin 1) (j : Fin m), (C.submatrix e e) (Sum.inl u) (Sum.inr j) = 0 := by
    intro u j
    simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk]
    exact hrow _ (Fin.succAbove_ne a j)
  rw [permanent_block_upper_zero hzero]
  have hL : ((C.submatrix e e).submatrix Sum.inl Sum.inl).permanent = 1 := by
    have hmat : ((C.submatrix e e).submatrix Sum.inl Sum.inl) =
        Matrix.of fun _ _ : Fin 1 => (1 : R) := by
      ext u v; simp [Matrix.submatrix_apply, e, hdiag]
    rw [hmat, perm_const_matrix]; simp
  rw [hL, one_mul]
  rfl

/-- Exact permanent of the block-diagonal identity Kronecker matrix: `per(I_m ⊗ J_k) = (k!)^m`. -/
theorem kroneckerJ_one_perm {m k : ℕ} :
    (kroneckerJ (1 : Matrix (Fin m) (Fin m) ℂ) k).permanent = (k.factorial : ℂ) ^ m := by
  induction m with
  | zero =>
    have : IsEmpty (Fin (0 * k)) := ⟨fun i => Fin.elim0 (Fin.cast (zero_mul k) i)⟩
    unfold Matrix.permanent
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 * k)))]
    · simp
    · intro σ _ hne; exact (hne (Equiv.ext fun i => isEmptyElim i)).elim
    · intro h; exact (h (Finset.mem_univ 1)).elim
  | succ m ih =>
    have h := kroneckerJ_perm_isolated_eq (H := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))
      (k := k) (a := 0) (by simp) (fun b hb => by simp [hb.symm])
    have hsub : ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).submatrix
        (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove) = 1 := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    rw [hsub, ih] at h
    rw [h, pow_succ']

/-! ### Section 4: Zero-Diagonal Reduction & Rank-One Diagonal-Block Factorization `A = D (H ⊗ J_k)
D^*` -/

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

lemma permanent_diagCongruence {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (diagCongruence d M).permanent =
      ((∏ i : Fin n, ‖d i‖ ^ 2 : ℝ) : ℂ) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hent : ∀ i : Fin n,
      (diagCongruence d M) (σ i) i =
        d (σ i) * M (σ i) i * star (d i) := fun i => diagCongruence_apply d M (σ i) i
  simp_rw [hent]
  have h1 : ∏ i : Fin n, d (σ i) * M (σ i) i * star (d i) =
      (∏ i : Fin n, d (σ i)) * (∏ i : Fin n, star (d i)) * (∏ i : Fin n, M (σ i) i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ i : Fin n, d (σ i) = ∏ i : Fin n, d i :=
    Fintype.prod_equiv σ (fun i => d (σ i)) d (fun _ => rfl)
  rw [h1, h2, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma permanent_diag_mul_real {n : ℕ} (c : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j => c i * M i j * c j).permanent =
      (∏ i : Fin n, c i ^ 2) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  have h1 : ∏ i : Fin n, c (σ i) * M (σ i) i * c i =
      (∏ i : Fin n, c (σ i)) * (∏ i : Fin n, c i) * (∏ i : Fin n, M (σ i) i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ i : Fin n, c (σ i) = ∏ i : Fin n, c i :=
    Fintype.prod_equiv σ (fun i => c (σ i)) c (fun _ => rfl)
  rw [h1, h2, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => by ring

/-- Complex diagonal congruence scaling of `per(A)`, `per(|G|)`, and `per(G)` for `A = D (H ⊗ J_k)
    D^*`. -/
lemma diagCongruence_kroneckerJ_scaling {m k : ℕ} (d : Fin (m * k) → ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) :
    let A := diagCongruence d (kroneckerJ H k)
    let scale : ℝ := ∏ i : Fin (m * k), ‖d i‖ ^ 2
    A.permanent = (scale : ℂ) * (kroneckerJ H k).permanent ∧
    (blockPermanentMatrix A).permanent =
      (scale : ℂ) * ((k.factorial : ℂ) ^ m) * (hadamardPow H k).permanent ∧
    (modulusBlockPermMatrix A).permanent =
      scale * ((k.factorial : ℝ) ^ m) * (hadamardModPow H k).permanent := by
  intro A scale
  have hA_perm : A.permanent = (scale : ℂ) * (kroneckerJ H k).permanent :=
    permanent_diagCongruence d (kroneckerJ H k)
  let P : Fin m → ℂ := fun a => ∏ u : Fin k, d (finProdFinEquiv (a, u))
  have hG_entry : ∀ a b : Fin m,
      blockPermanentMatrix A a b = P a * ((k.factorial : ℂ) * (H a b) ^ k) * star (P b) := by
    intro a b
    unfold blockPermanentMatrix Matrix.permanent
    have hent : ∀ σ : Equiv.Perm (Fin k),
        ∏ u : Fin k, blockMatrix A a b (σ u) u =
          P a * (H a b) ^ k * star (P b) := by
      intro σ
      have hterm : ∀ u : Fin k,
          blockMatrix A a b (σ u) u =
            d (finProdFinEquiv (a, σ u)) * H a b * star (d (finProdFinEquiv (b, u))) := fun u => by
        unfold blockMatrix
        dsimp only [A]
        rw [diagCongruence_apply]
        simp [kroneckerJ]
      simp_rw [hterm]
      have h1 : ∏ u : Fin k, d (finProdFinEquiv (a, σ u)) * H a b * star (d (finProdFinEquiv (b,
        u))) =
          (∏ u : Fin k, d (finProdFinEquiv (a, σ u))) * (∏ _u : Fin k, H a b) *
            (∏ u : Fin k, star (d (finProdFinEquiv (b, u)))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have h2 : ∏ u : Fin k, d (finProdFinEquiv (a, σ u)) = P a :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      rw [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, star_prod]
    simp_rw [hent, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hP_scale : ∏ a : Fin m, ‖P a‖ ^ 2 = scale := by
    dsimp only [scale, P]
    have h1 : ∏ i : Fin (m * k), ‖d i‖ ^ 2 =
        ∏ p : Fin m × Fin k, ‖d (finProdFinEquiv p)‖ ^ 2 :=
      (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    rw [h1, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [norm_prod, Finset.prod_pow]
  have hG_eq : blockPermanentMatrix A =
      diagCongruence P ((k.factorial : ℂ) • hadamardPow H k) := by
    ext a b
    rw [hG_entry a b, diagCongruence_apply]
    simp [hadamardPow]
  have hG_perm : (blockPermanentMatrix A).permanent =
      (scale : ℂ) * ((k.factorial : ℂ) ^ m) * (hadamardPow H k).permanent := by
    rw [hG_eq, permanent_diagCongruence, hP_scale, permanent_smul, mul_assoc]
  have hC_eq : modulusBlockPermMatrix A =
      Matrix.of fun a b => ‖P a‖ * (((k.factorial : ℝ) • hadamardModPow H k) a b) * ‖P b‖ := by
    ext a b
    simp only [modulusBlockPermMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hadamardModPow]
    have hg := hG_entry a b
    unfold blockPermanentMatrix at hg
    rw [hg, norm_mul, norm_mul, norm_mul, norm_pow, norm_star, Complex.norm_natCast]
  have hC_perm : (modulusBlockPermMatrix A).permanent =
      scale * ((k.factorial : ℝ) ^ m) * (hadamardModPow H k).permanent := by
    rw [hC_eq, permanent_diag_mul_real, hP_scale, permanent_smul, mul_assoc]
  exact ⟨hA_perm, hG_perm, hC_perm⟩

/-- **Rank-1 Diagonal-Block Factorization Theorem:**
    Every complex Hermitian PSD matrix `A ∈ ℙ_{mk}` (`k ≥ 1`) with rank-`≤ 1` diagonal blocks and
    no zero diagonal entry factors as `A = D (H ⊗ J_k) D^*` with invertible diagonal `D = diag(d)`
    and unit-diagonal correlation matrix `H ∈ ℙ_m` (`H a a = 1`), preserving block-diagonality
    (`IsBlockDiagonal A ↔ H = 1`). -/
theorem rankOneDiagBlocks_factorization {m k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef)
    (hr1 : HasRankLeOneDiagBlocks A) (hpos : ∀ i, 0 < (A i i).re) :
    ∃ (d : Fin (m * k) → ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
      (∀ i, d i ≠ 0) ∧
      H.PosSemidef ∧
      (∀ a : Fin m, H a a = 1) ∧
      A = diagCongruence d (kroneckerJ H k) ∧
      (IsBlockDiagonal A ↔ H = 1) := by
  -- Extract rank-1 factors `w a : Fin k → ℂ` for each diagonal block `A_{aa} = w_a w_a^*`.
  let w : Fin m → Fin k → ℂ := fun a => Classical.choose (hr1 a)
  have hw : ∀ a u v, blockMatrix A a a u v = w a u * star (w a v) := fun a =>
    Classical.choose_spec (hr1 a)
  let d : Fin (m * k) → ℂ := fun i => w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hd_ne : ∀ i : Fin (m * k), d i ≠ 0 := by
    intro i h0
    let p := finProdFinEquiv.symm i
    have hdiag_eq : A i i = w p.1 p.2 * star (w p.1 p.2) := by
      have h := hw p.1 p.2 p.2
      unfold blockMatrix at h
      rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h
    have hi0 : A i i = 0 := by
      rw [hdiag_eq]
      change d i * star (d i) = 0
      rw [h0, zero_mul]
    have hlt := hpos i
    rw [hi0, Complex.zero_re] at hlt
    exact lt_irrefl 0 hlt
  -- Unscale `B = D⁻¹ A (D⁻¹)^*`
  let E : Matrix (Fin (m * k)) (Fin (m * k)) ℂ := Matrix.diagonal (fun i => (star (d i))⁻¹)
  let B : Matrix (Fin (m * k)) (Fin (m * k)) ℂ := Eᴴ * A * E
  have hB_psd : B.PosSemidef := hA.conjTranspose_mul_mul_same E
  have hB_entry : ∀ i j, B i j = (d i)⁻¹ * A i j * (star (d j))⁻¹ := by
    intro i j
    dsimp only [B, E]
    rw [conjTranspose_diagonal_eq]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hB_diag : ∀ a : Fin m, ∀ u v : Fin k, blockMatrix B a a u v = 1 := by
    intro a u v
    unfold blockMatrix
    rw [hB_entry]
    have h1 : A (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = w a u * star (w a v) := hw a u v
    have hd1 : d (finProdFinEquiv (a, u)) = w a u := by dsimp only [d]; rw [Equiv.symm_apply_apply]
    have hd2 : d (finProdFinEquiv (a, v)) = w a v := by dsimp only [d]; rw [Equiv.symm_apply_apply]
    have hwu : w a u ≠ 0 := hd1 ▸ hd_ne (finProdFinEquiv (a, u))
    have hwv : star (w a v) ≠ 0 := star_ne_zero.mpr (hd2 ▸ hd_ne (finProdFinEquiv (a, v)))
    rw [h1, hd1, hd2]
    field_simp [hwu, hwv]
  -- Using Gram factorization of PSD `B`, `B_{aa} = J_k` forces all `k` columns in block `a` to
  -- agree!
  obtain ⟨V, hV⟩ := exists_gram_factor hB_psd
  have hV_const : ∀ (a : Fin m) (u v : Fin k) (p : Fin (m * k)),
      V p (finProdFinEquiv (a, u)) = V p (finProdFinEquiv (a, v)) := by
    intro a u v
    let iu := finProdFinEquiv (a, u)
    let iv := finProdFinEquiv (a, v)
    have hsum0 : ∑ p : Fin (m * k), ‖V p iu - V p iv‖ ^ 2 = 0 := by
      have hcalc : ((∑ p : Fin (m * k), ‖V p iu - V p iv‖ ^ 2 : ℝ) : ℂ) =
          B iu iu - B iu iv - B iv iu + B iv iv := by
        rw [Complex.ofReal_sum]
        have h1 : ∑ p : Fin (m * k), ((‖V p iu - V p iv‖ ^ 2 : ℝ) : ℂ) =
            ∑ p : Fin (m * k),
              (star (V p iu) * V p iu - star (V p iu) * V p iv -
                star (V p iv) * V p iu + star (V p iv) * V p iv) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm,
            star_sub]
          ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← hV iu iu, ← hV iu iv, ← hV iv iu, ← hV iv iv]
      have hB1 : B iu iu = 1 := hB_diag a u u
      have hB2 : B iu iv = 1 := hB_diag a u v
      have hB3 : B iv iu = 1 := hB_diag a v u
      have hB4 : B iv iv = 1 := hB_diag a v v
      rw [hB1, hB2, hB3, hB4] at hcalc
      have hre := congr_arg Complex.re hcalc
      rw [Complex.ofReal_re] at hre
      simpa using hre
    intro p
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg (‖V q iu - V q iv‖)).mp
      hsum0 p (Finset.mem_univ p)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  -- Define correlation matrix `H a b = B (a, 0) (b, 0)`
  let z0 : Fin k := ⟨0, hk⟩
  let H : Matrix (Fin m) (Fin m) ℂ :=
    B.submatrix (fun a => finProdFinEquiv (a, z0)) (fun b => finProdFinEquiv (b, z0))
  have hH_psd : H.PosSemidef := hB_psd.submatrix _
  have hH_diag : ∀ a : Fin m, H a a = 1 := fun a => hB_diag a z0 z0
  have hB_eq : B = kroneckerJ H k := by
    ext i j
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    have hi : finProdFinEquiv (pi.1, pi.2) = i := by
      rw [show (pi.1, pi.2) = pi from Prod.mk.eta, Equiv.apply_symm_apply]
    have hj : finProdFinEquiv (pj.1, pj.2) = j := by
      rw [show (pj.1, pj.2) = pj from Prod.mk.eta, Equiv.apply_symm_apply]
    change B i j = B (finProdFinEquiv (pi.1, z0)) (finProdFinEquiv (pj.1, z0))
    rw [← hi, ← hj, hV, hV]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hV_const pi.1 pi.2 z0 p, hV_const pj.1 pj.2 z0 p]
  have hA_eq : A = diagCongruence d (kroneckerJ H k) := by
    rw [← hB_eq]
    ext i j
    rw [diagCongruence_apply, hB_entry]
    have hi : d i ≠ 0 := hd_ne i
    have hj : star (d j) ≠ 0 := star_ne_zero.mpr (hd_ne j)
    field_simp [hi, hj]
  have hbd : IsBlockDiagonal A ↔ H = 1 := by
    constructor
    · intro h
      ext a b
      by_cases hab : a = b
      · subst hab; simp [hH_diag a]
      · simp only [Matrix.one_apply, hab, ↓reduceIte]
        have h0 := congr_fun (congr_fun (h a b hab) z0) z0
        rw [hA_eq] at h0
        unfold blockMatrix at h0
        rw [diagCongruence_apply] at h0
        simp only [kroneckerJ, Equiv.symm_apply_apply, Matrix.zero_apply] at h0
        have hd1 : d (finProdFinEquiv (a, z0)) ≠ 0 := hd_ne _
        have hd2 : star (d (finProdFinEquiv (b, z0))) ≠ 0 := star_ne_zero.mpr (hd_ne _)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd2)).resolve_left hd1
    · intro hH1 a b hab
      ext u v
      rw [hA_eq]
      unfold blockMatrix
      rw [diagCongruence_apply]
      simp only [kroneckerJ, Equiv.symm_apply_apply, hH1, Matrix.one_apply, hab, ↓reduceIte,
        mul_zero, zero_mul, Matrix.zero_apply]
  exact ⟨d, H, hd_ne, hH_psd, hH_diag, hA_eq, hbd⟩

end ExtensionD

end

end Papers.marcus_ext_d_rank1
