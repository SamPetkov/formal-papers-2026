module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples to Uniform Frobenius Risk Dominance for Transformed Moore–Penrose
Precision Estimators",
Hexagon 2612.01043v1 (29 November 2026), https://hexagonmath.org/2612.01043v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/moore-penrose-risk-lean/tree/727f8fcbe16e44420c6b38fd366ce337e7b43aed
-/

public import Papers.moore_penrose_risk.Part01

/-!
# Counterexamples to Uniform Frobenius Risk Dominance for Transformed Moore–Penrose Precision
Estimators (Part 2)

Part 2 of 4 of the Lean 4 formalization of Hexagon `2612.01043v1`.
-/

namespace Papers.moore_penrose_risk

@[expose] public section

namespace SolveAll.MoorePenroseUniformRiskDominance
open scoped BigOperators Matrix ENNReal NNReal
open Matrix Filter Topology

/-- Exact Tikhonov regularization limit: `(Aᵀ A + (k + 1)⁻¹ I)⁻¹ Aᵀ → A†` as `k → ∞`. -/
theorem tendsto_tikhonov_moorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    Tendsto
      (fun k : ℕ => (Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Aᵀ)
      atTop (nhds (moorePenrose A)) := by
  set B := moorePenrose A
  rcases isMoorePenrose_moorePenrose A with ⟨h1, h2, h3, h4⟩
  have hM_psd : IsPosSemidef (Aᵀ * A) := isPosSemidef_transpose_mul_self A
  have hAtAB : Aᵀ * A * B = Aᵀ := by
    calc Aᵀ * A * B = Aᵀ * (A * B) := Matrix.mul_assoc _ _ _
      _ = Aᵀ * (A * B)ᵀ := by rw [h3]
      _ = (A * B * A)ᵀ := (Matrix.transpose_mul (A * B) A).symm
      _ = Aᵀ := by rw [h1]
  have hMB : (Aᵀ * A) * (B * Bᵀ * B) = B := by
    calc (Aᵀ * A) * (B * Bᵀ * B)
        = (Aᵀ * A * B) * Bᵀ * B := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * Bᵀ * B := by rw [hAtAB]
      _ = (B * A)ᵀ * B := by rw [Matrix.transpose_mul]
      _ = B * A * B := by rw [h4]
      _ = B := h2
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  set v : Fin p → ℝ := (B * Bᵀ * B) *ᵥ Pi.single j (1 : ℝ)
  have hbound : ∀ k : ℕ,
      |((Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Aᵀ - B) i j| ≤
        2 * ((k : ℝ) + 1)⁻¹ * vecNorm v := by
    intro k
    set eps : ℝ := ((k : ℝ) + 1)⁻¹
    have heps : 0 < eps := by positivity
    set Meps : Matrix (Fin p) (Fin p) ℝ := Aᵀ * A + eps • (1 : Matrix (Fin p) (Fin p) ℝ)
    have hMeps_pd : IsPosDef Meps := hM_psd.add_isPosDef (isPosDef_smul_one heps)
    have hMeps_unit : IsUnit Meps.det := hMeps_pd.isUnit_det
    have hMeps_mul_inv : Meps * Meps⁻¹ = 1 := Matrix.mul_nonsing_inv Meps hMeps_unit
    have hMeps_inv_mul : Meps⁻¹ * Meps = 1 := Matrix.nonsing_inv_mul Meps hMeps_unit
    have hdiff_eq : Meps⁻¹ * Aᵀ - B = -eps • ((1 - eps • Meps⁻¹) * (B * Bᵀ * B)) := by
      have hMeps_diff : Meps * (Meps⁻¹ * Aᵀ - B) = -eps • B := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hMeps_mul_inv, Matrix.one_mul]
        dsimp only [Meps]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hAtAB, neg_smul]
        abel
      have h1eq : Meps⁻¹ * Aᵀ - B = -eps • (Meps⁻¹ * B) := by
        calc Meps⁻¹ * Aᵀ - B
            = (Meps⁻¹ * Meps) * (Meps⁻¹ * Aᵀ - B) := by rw [hMeps_inv_mul, Matrix.one_mul]
          _ = Meps⁻¹ * (Meps * (Meps⁻¹ * Aᵀ - B)) := Matrix.mul_assoc _ _ _
          _ = Meps⁻¹ * (-eps • B) := by rw [hMeps_diff]
          _ = -eps • (Meps⁻¹ * B) := Matrix.mul_smul _ _ _
      have h2eq : Meps⁻¹ * (Aᵀ * A) = 1 - eps • Meps⁻¹ := by
        have hsum : Meps⁻¹ * (Aᵀ * A) + eps • Meps⁻¹ = 1 := by
          calc Meps⁻¹ * (Aᵀ * A) + eps • Meps⁻¹
              = Meps⁻¹ * (Aᵀ * A) + Meps⁻¹ * (eps • 1) := by
                  rw [Matrix.mul_smul, Matrix.mul_one]
            _ = Meps⁻¹ * (Aᵀ * A + eps • 1) := (Matrix.mul_add _ _ _).symm
            _ = 1 := hMeps_inv_mul
        exact eq_sub_of_add_eq hsum
      calc Meps⁻¹ * Aᵀ - B
          = -eps • (Meps⁻¹ * B) := h1eq
        _ = -eps • (Meps⁻¹ * ((Aᵀ * A) * (B * Bᵀ * B))) := by rw [hMB]
        _ = -eps • ((Meps⁻¹ * (Aᵀ * A)) * (B * Bᵀ * B)) := by simp only [Matrix.mul_assoc]
        _ = -eps • ((1 - eps • Meps⁻¹) * (B * Bᵀ * B)) := by rw [h2eq]
    set z : Fin p → ℝ := (eps • Meps⁻¹) *ᵥ v
    have hz_le : vecNorm z ≤ vecNorm v := by
      have hMeps_z : Meps *ᵥ z = eps • v := by
        simp only [z, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMeps_mul_inv,
          Matrix.one_mulVec]
      have hpsd_z : 0 ≤ dotProduct z ((Aᵀ * A) *ᵥ z) := hM_psd.2 z
      have hiden : dotProduct z ((Aᵀ * A) *ᵥ z) + eps * vecSq z = eps * dotProduct z v := by
        calc dotProduct z ((Aᵀ * A) *ᵥ z) + eps * vecSq z
            = dotProduct z ((Aᵀ * A + eps • 1) *ᵥ z) := by
                simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                  dotProduct_add, dotProduct_smul, smul_eq_mul, vecSq]
          _ = dotProduct z (eps • v) := by rw [hMeps_z]
          _ = eps * dotProduct z v := by rw [dotProduct_smul, smul_eq_mul]
      have hsq_le : vecSq z ≤ vecNorm z * vecNorm v := by
        have h1 : eps * vecSq z ≤ eps * dotProduct z v := by linarith
        have h2 : vecSq z ≤ dotProduct z v := le_of_mul_le_mul_left h1 heps
        exact le_trans h2 (le_trans (le_abs_self _) (abs_dotProduct_le_vecNorm_mul z v))
      rw [← vecNorm_sq z] at hsq_le
      nlinarith [vecNorm_nonneg z, vecNorm_nonneg v]
    have hcol : ((Meps⁻¹ * Aᵀ - B) *ᵥ Pi.single j (1 : ℝ)) i = (Meps⁻¹ * Aᵀ - B) i j := by
      simp
    have hcol_eq : (Meps⁻¹ * Aᵀ - B) *ᵥ Pi.single j (1 : ℝ) = (-eps) • (v - z) := by
      rw [hdiff_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      change (-eps) • ((1 - eps • Meps⁻¹) *ᵥ v) = (-eps) • (v - z)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hvn_sub : vecNorm (v - z) ≤ 2 * vecNorm v := by
      have hneg : vecNorm (-z) = vecNorm z := by
        have := vecNorm_smul (-1 : ℝ) z
        simpa using this
      have htri : vecNorm (v - z) ≤ vecNorm v + vecNorm z := by
        calc vecNorm (v - z) = vecNorm (v + (-z)) := by rw [sub_eq_add_neg]
          _ ≤ vecNorm v + vecNorm (-z) := vecNorm_add_le v (-z)
          _ = vecNorm v + vecNorm z := by rw [hneg]
      linarith
    calc |(Meps⁻¹ * Aᵀ - B) i j|
        = |((Meps⁻¹ * Aᵀ - B) *ᵥ Pi.single j (1 : ℝ)) i| := by rw [hcol]
      _ ≤ vecNorm ((Meps⁻¹ * Aᵀ - B) *ᵥ Pi.single j (1 : ℝ)) := abs_apply_le_vecNorm _ i
      _ = vecNorm ((-eps) • (v - z)) := by rw [hcol_eq]
      _ = |-eps| * vecNorm (v - z) := vecNorm_smul (-eps) (v - z)
      _ = eps * vecNorm (v - z) := by rw [abs_neg, abs_of_pos heps]
      _ ≤ eps * (2 * vecNorm v) := mul_le_mul_of_nonneg_left hvn_sub heps.le
      _ = 2 * eps * vecNorm v := by ring
  have hzero : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)⁻¹ * vecNorm v) atTop (nhds 0) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.mul hinv).mul_const (vecNorm v)
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hzero δ hδ
  refine ⟨N, fun k hk => ?_⟩
  have hNk := hN k hk
  have hnonneg : 0 ≤ 2 * ((k : ℝ) + 1)⁻¹ * vecNorm v :=
    mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (vecNorm_nonneg v)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hNk
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound k) hNk

/-- Continuity of each Tikhonov approximant (showing `moorePenrose` is Baire class 1). -/
theorem continuous_tikhonov_approx {p : ℕ} (k : ℕ) :
    Continuous (fun A : Matrix (Fin p) (Fin p) ℝ =>
      (Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Aᵀ) := by
  have hcont_M : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ =>
      Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    (continuous_matrix_mul.comp (continuous_matrix_transpose.prodMk continuous_id)).add
      continuous_const
  have hunit : ∀ A : Matrix (Fin p) (Fin p) ℝ,
      IsUnit (Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).det := fun A =>
    ((isPosSemidef_transpose_mul_self A).add_isPosDef (isPosDef_smul_one (by
      positivity))).isUnit_det
  have hcont_inv : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ =>
      (Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹) := by
    have hinv_eq : (fun A : Matrix (Fin p) (Fin p) ℝ =>
        (Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹) =
        fun A =>
          ((Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).det)⁻¹ •
            (Aᵀ * A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).adjugate := by
      ext A i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact Continuous.smul
      (Continuous.inv₀ (continuous_matrix_det.comp hcont_M) fun A =>
        isUnit_iff_ne_zero.mp (hunit A))
      (continuous_matrix_adjugate.comp hcont_M)
  exact continuous_matrix_mul.comp (hcont_inv.prodMk continuous_matrix_transpose)

/-- Sample covariance matrix `S_n = (1 / n) ∑_{i=1}^n X_i X_iᵀ`. -/
noncomputable def sampleCov {n p : ℕ} (X : Fin n → (Fin p → ℝ)) : Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i)

lemma sampleCov_apply {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (j k : Fin p) :
    sampleCov X j k = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k := by
  simp [sampleCov, Matrix.vecMulVec_apply, Matrix.sum_apply, smul_eq_mul]

lemma sampleCov_isPosSemidef {n p : ℕ} (X : Fin n → (Fin p → ℝ)) :
    IsPosSemidef (sampleCov X) :=
  (isPosSemidef_sum Finset.univ (fun i => Matrix.vecMulVec (X i) (X i))
    fun i _ => isPosSemidef_vecMulVec_self (X i)).smul (by positivity)

/-- Deterministic singularity in the high-dimensional regime `p > n`:
`det (sampleCov X) = 0` for every realization `X : Fin n → (Fin p → ℝ)`. -/
theorem det_sampleCov_eq_zero_of_lt {n p : ℕ} (hnp : n < p) (X : Fin n → (Fin p → ℝ)) :
    (sampleCov X).det = 0 := by
  let M : Matrix (Fin n) (Fin p) ℝ := Matrix.of X
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  have hrange_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M)) ≤ n := by
    calc Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M))
        ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun ℝ
  have hdom : Module.finrank ℝ (Fin p → ℝ) = p := Module.finrank_fin_fun ℝ
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin M)) := by omega
  have hker_ne : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hMv : M *ᵥ v = 0 := hv_ker
  have hSv : sampleCov X *ᵥ v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, sampleCov_apply, Pi.zero_apply]
    calc ∑ k : Fin p, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k) * v k
        = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ∑ k : Fin p, X i k * v k := by
          simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = 0 := by
          have hrow : ∀ i : Fin n, ∑ k : Fin p, X i k * v k = 0 := fun i => by
            simpa [M, Matrix.mulVec, dotProduct] using congrFun hMv i
          simp [hrow]
  by_contra hdet
  have hunit : IsUnit (sampleCov X).det := isUnit_iff_ne_zero.mpr hdet
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((sampleCov X)⁻¹ * sampleCov X) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (sampleCov X)⁻¹ *ᵥ (sampleCov X *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (sampleCov X)⁻¹ *ᵥ 0 := by rw [hSv]
      _ = 0 := Matrix.mulVec_zero _
  exact hv_ne hv0

/-- Spectral class condition at dimension `p`: `m I ⪯ Sig ⪯ M I` (equivalently, `Sig` is symmetric
with Rayleigh quotient and all eigenvalues in `[m, M]`). -/
def InSpectralBounds (m M : ℝ) {p : ℕ} (Sig : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsPosSemidef (Sig - m • (1 : Matrix (Fin p) (Fin p) ℝ)) ∧
  IsPosSemidef (M • (1 : Matrix (Fin p) (Fin p) ℝ) - Sig)

/-- Spectral class `𝒞_{[m, M]}` of covariance matrix sequences `(Sig_n)_{n ∈ ℕ}`. -/
def InSpectralClass (p : ℕ → ℕ) (m M : ℝ)
    (Sig : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) : Prop :=
  ∀ n, InSpectralBounds m M (Sig n)

lemma inSpectralBounds_isPosDef {p : ℕ} {m M : ℝ} (hm : 0 < m)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (h : InSpectralBounds m M Sig) : IsPosDef Sig := by
  have heq : Sig =
    (Sig - m • (1 : Matrix (Fin p) (Fin p) ℝ)) + m • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    (sub_add_cancel Sig _).symm
  rw [heq]
  exact h.1.add_isPosDef (isPosDef_smul_one hm)

/-- Every real eigenvalue of a matrix in `InSpectralBounds m M` lies in `[m, M]`. -/
lemma inSpectralBounds_eigenvalue_mem {p : ℕ} {m M lam : ℝ}
    {Sig : Matrix (Fin p) (Fin p) ℝ} (h : InSpectralBounds m M Sig)
    {v : Fin p → ℝ} (hv : v ≠ 0) (heig : Sig *ᵥ v = lam • v) :
    m ≤ lam ∧ lam ≤ M := by
  have hvp : 0 < dotProduct v v := vecSq_pos_of_ne_zero hv
  have hlo := h.1.2 v
  have hhi := h.2.2 v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    heig, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hlo hhi
  constructor <;> nlinarith

lemma inSpectralBounds_diagonal {p : ℕ} {m M : ℝ}
    {d : Fin p → ℝ} (hd : ∀ i, m ≤ d i ∧ d i ≤ M) :
    InSpectralBounds m M (Matrix.diagonal d) := by
  have h1 : Matrix.diagonal d - m • (1 : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun i => d i - m) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : M • (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.diagonal d =
      Matrix.diagonal (fun i => M - d i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [InSpectralBounds, h1, h2]
  exact ⟨isPosSemidef_diagonal fun i => sub_nonneg.mpr (hd i).1,
    isPosSemidef_diagonal fun i => sub_nonneg.mpr (hd i).2⟩

lemma inSpectralBounds_smul_one {p : ℕ} {m M s : ℝ} (hms : m ≤ s) (hsM : s ≤ M) :
    InSpectralBounds m M (s • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  have hdiag : s • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ : Fin p => s) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag]
  exact inSpectralBounds_diagonal fun _ => ⟨hms, hsM⟩

/-! ### Section 2: Finite Probability Spaces, Mutual Independence, and Exact Le Cam /
Bhattacharyya Engine -/

/-- Expectation of a real-valued function under a finite probability weight `w`. -/
def finExpect {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω

lemma finExpect_le_const {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1) {f : Ω → ℝ} {C : ℝ}
    (hf : ∀ ω, f ω ≤ C) : finExpect w f ≤ C := by
  unfold finExpect
  calc ∑ ω : Ω, w ω * f ω
      ≤ ∑ ω : Ω, w ω * C := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hf ω) (hw ω)
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Exact mutual independence of a finite family of random variables `X : ∀ i : ι, Ω → E i`
under probability weights `w : Ω → ℝ`: for every collection of predicates `P i : E i → Prop`,
`ℙ(∀ i, P i (X i)) = ∏ i, ℙ(P i (X i))`. -/
def FinMutuallyIndep {Ω ι : Type*} [Fintype Ω] [Fintype ι] (w : Ω → ℝ)
    {E : ι → Type*} (X : ∀ i : ι, Ω → E i) : Prop :=
  ∀ (P : ∀ i : ι, E i → Prop) [∀ i, DecidablePred (P i)],
    (∑ ω : Ω, if (∀ i, P i (X i ω)) then w ω else 0) =
    ∏ i : ι, (∑ ω : Ω, if P i (X i ω) then w ω else 0)

/-- Coordinate functions on a finite product probability space are mutually independent. -/
theorem finMutuallyIndep_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a : α i, w i a = 1)
    {E : ι → Type*} (f : ∀ i, α i → E i) :
    FinMutuallyIndep (fun x : ∀ i, α i => ∏ i, w i (x i)) (fun i x => f i (x i)) := by
  intro P _
  -- First compute the marginal probability for a single coordinate `i₀`.
  have hmarg : ∀ i₀ : ι,
      (∑ x : ∀ i, α i, if P i₀ (f i₀ (x i₀)) then ∏ i, w i (x i) else 0) =
      ∑ a : α i₀, if P i₀ (f i₀ a) then w i₀ a else 0 := by
    intro i₀
    let g : ∀ i, α i → ℝ := fun i a =>
      if h : i = i₀ then (if P i₀ (f i₀ (h ▸ a)) then w i a else 0) else w i a
    have hprod : ∀ x : ∀ i, α i,
        (if P i₀ (f i₀ (x i₀)) then ∏ i, w i (x i) else 0) = ∏ i, g i (x i) := by
      intro x
      by_cases hP : P i₀ (f i₀ (x i₀))
      · rw [ite_eq_left hP]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [g]
        split_ifs with hi hPi
        · rfl
        · subst hi; exact (hPi hP).elim
        · rfl
      · rw [ite_eq_right hP]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [g, hP]
    simp_rw [hprod, ← Fintype.prod_sum]
    rw [Finset.prod_eq_single i₀]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [g]
    · intro i _ hi
      have hgi : ∀ a : α i, g i a = w i a := fun a => by simp [g, hi]
      simp_rw [hgi]
      exact hsum i
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  simp_rw [hmarg]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hall : ∀ i, P i (f i (x i))
  · rw [ite_eq_left hall]
    symm
    refine Finset.prod_congr rfl fun i _ => ite_eq_left (hall i)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- Product weights sum to 1 when each factor weight sums to 1. -/
lemma sum_prod_weights_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a : α i, w i a = 1) :
    ∑ x : ∀ i, α i, ∏ i, w i (x i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hsum]

/-- Marginal expectation of a function of a single coordinate on a product space. -/
lemma finExpect_pi_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a : α i, w i a = 1)
    (i₀ : ι) (g : α i₀ → ℝ) :
    finExpect (fun x : ∀ i, α i => ∏ i, w i (x i)) (fun x => g (x i₀)) =
    finExpect (w i₀) g := by
  unfold finExpect
  let h : ∀ i, α i → ℝ := fun i a =>
    if e : i = i₀ then w i a * g (e ▸ a) else w i a
  have hterm : ∀ x : ∀ i, α i, (∏ i, w i (x i)) * g (x i₀) = ∏ i, h i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (x i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => h i (x i)) (Finset.mem_univ i₀)]
    have h0 : h i₀ (x i₀) = w i₀ (x i₀) * g (x i₀) := by simp [h]
    rw [h0]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, w i (x i) =
        ∏ i ∈ Finset.univ.erase i₀, h i (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [h, hne]
    rw [hrest]
    ring
  simp_rw [hterm, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single i₀]
  · refine Finset.sum_congr rfl fun a _ => by simp [h]
  · intro i _ hi
    have hhi : ∀ a : α i, h i a = w i a := fun a => by simp [h, hi]
    simp_rw [hhi]
    exact hsum i
  · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

/-- Expectation of a product of two distinct coordinate functions factors on a product space. -/
lemma finExpect_pi_mul_distinct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hsum : ∀ i, ∑ a : α i, w i a = 1)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (g₁ : α i₁ → ℝ) (g₂ : α i₂ → ℝ) :
    finExpect (fun x : ∀ i, α i => ∏ i, w i (x i)) (fun x => g₁ (x i₁) * g₂ (x i₂)) =
    finExpect (w i₁) g₁ * finExpect (w i₂) g₂ := by
  unfold finExpect
  let h : ∀ i, α i → ℝ := fun i a =>
    if e1 : i = i₁ then w i a * g₁ (e1 ▸ a)
    else if e2 : i = i₂ then w i a * g₂ (e2 ▸ a)
    else w i a
  have hterm : ∀ x : ∀ i, α i,
      (∏ i, w i (x i)) * (g₁ (x i₁) * g₂ (x i₂)) = ∏ i, h i (x i) := by
    intro x
    have hi2_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (x i)) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => w i (x i)) hi2_mem,
      ← Finset.mul_prod_erase Finset.univ (fun i => h i (x i)) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => h i (x i)) hi2_mem]
    have h1 : h i₁ (x i₁) = w i₁ (x i₁) * g₁ (x i₁) := by simp [h]
    have h2 : h i₂ (x i₂) = w i₂ (x i₂) * g₂ (x i₂) := by simp [h, hne.symm]
    have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w i (x i) =
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, h i (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
      have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [h, hne1, hne2]
    rw [h1, h2, hrest]
    ring
  simp_rw [hterm, ← Fintype.prod_sum]
  have hi2_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi2_mem]
  have hs1 : ∑ a : α i₁, h i₁ a = ∑ a : α i₁, w i₁ a * g₁ a :=
    Finset.sum_congr rfl fun a _ => by simp [h]
  have hs2 : ∑ a : α i₂, h i₂ a = ∑ a : α i₂, w i₂ a * g₂ a :=
    Finset.sum_congr rfl fun a _ => by simp [h, hne.symm]
  have hsrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ∑ a : α i, h i a = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
    have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hhi : ∀ a : α i, h i a = w i a := fun a => by simp [h, hne1, hne2]
    simp_rw [hhi]
    exact hsum i
  rw [hs1, hs2, hsrest, mul_one]

/-- Pointwise scalar completing-the-square inequality:
`a * (u - v₀)^2 + b * (u - v₁)^2 ≥ (a * b / (a + b)) * (v₀ - v₁)^2` for `a, b ≥ 0`. -/
lemma weighted_sq_lower_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v₀ v₁ : ℝ) :
    (a * b / (a + b)) * (v₀ - v₁) ^ 2 ≤ a * (u - v₀) ^ 2 + b * (u - v₁) ^ 2 := by
  by_cases hab : a + b = 0
  · rw [hab, div_zero, zero_mul]
    exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    rw [div_mul_eq_mul_div, div_le_iff₀ hab_pos]
    have hid : (a * (u - v₀) ^ 2 + b * (u - v₁) ^ 2) * (a + b) - a * b * (v₀ - v₁) ^ 2 =
        (a * (u - v₀) + b * (u - v₁)) ^ 2 := by ring
    nlinarith [sq_nonneg (a * (u - v₀) + b * (u - v₁))]

/-- Pointwise Frobenius completing-the-square inequality:
`a * frobSq (X - Θ₀) + b * frobSq (X - Θ₁) ≥ (a * b / (a + b)) * frobSq (Θ₀ - Θ₁)`. -/
lemma weighted_frobSq_lower_bound {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X Θ₀ Θ₁ : Matrix (Fin p) (Fin p) ℝ) :
    (a * b / (a + b)) * frobSq (Θ₀ - Θ₁) ≤ a * frobSq (X - Θ₀) + b * frobSq (X - Θ₁) := by
  unfold frobSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa [Matrix.sub_apply] using weighted_sq_lower_bound ha hb (X i j) (Θ₀ i j) (Θ₁ i j)

/-- Pointwise AM-GM inequality linking harmonic mean to geometric mean:
`2 * √(a * b) ≤ t * (a * b / (a + b)) + t⁻¹ * (a + b)` for `a, b ≥ 0` and `t > 0`. -/
lemma two_sqrt_le_harmonic_amgm {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    2 * Real.sqrt (a * b) ≤ t * (a * b / (a + b)) + t⁻¹ * (a + b) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    set r : ℝ := Real.sqrt (a * b)
    have hr2 : r ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
    have hts : 0 < t * (a + b) := mul_pos ht hab_pos
    have hdiff : t * (a * b / (a + b)) + t⁻¹ * (a + b) - 2 * r =
        (t * r - (a + b)) ^ 2 / (t * (a + b)) := by
      rw [← hr2]
      field_simp [ht.ne', hab_pos.ne']
      ring
    have hnonneg : 0 ≤ (t * r - (a + b)) ^ 2 / (t * (a + b)) :=
      div_nonneg (sq_nonneg _) hts.le
    linarith

/-- Finite Cauchy-Schwarz harmonic-to-Bhattacharyya lower bound:
for any two probability distributions `p₀, p₁` on a finite type `α`,
`(1/2) * (∑ x, √(p₀ x * p₁ x))^2 ≤ ∑ x, p₀ x * p₁ x / (p₀ x + p₁ x)`. -/
lemma harmonic_sum_ge_half_bhattacharyya_sq {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) (hp₁ : ∀ x, 0 ≤ p₁ x)
    (hs₀ : ∑ x : α, p₀ x = 1) (hs₁ : ∑ x : α, p₁ x = 1) :
    (1 / 2 : ℝ) * (∑ x : α, Real.sqrt (p₀ x * p₁ x)) ^ 2 ≤
    ∑ x : α, p₀ x * p₁ x / (p₀ x + p₁ x) := by
  set B : ℝ := ∑ x : α, Real.sqrt (p₀ x * p₁ x)
  set H : ℝ := ∑ x : α, p₀ x * p₁ x / (p₀ x + p₁ x)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
  have hH_nonneg : 0 ≤ H := Finset.sum_nonneg fun x _ =>
    div_nonneg (mul_nonneg (hp₀ x) (hp₁ x)) (add_nonneg (hp₀ x) (hp₁ x))
  by_cases hB0 : B = 0
  · rw [hB0]; norm_num; exact hH_nonneg
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
    set t : ℝ := 2 / B
    have ht_pos : 0 < t := div_pos (by norm_num) hB_pos
    have hsum : 2 * B ≤ t * H + 2 * t⁻¹ := by
      have h1 : ∑ x : α, 2 * Real.sqrt (p₀ x * p₁ x) ≤
          ∑ x : α, (t * (p₀ x * p₁ x / (p₀ x + p₁ x)) + t⁻¹ * (p₀ x + p₁ x)) :=
        Finset.sum_le_sum fun x _ => two_sqrt_le_harmonic_amgm (hp₀ x) (hp₁ x) ht_pos
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, hs₀, hs₁] at h1
      have h2 : t⁻¹ * (1 + 1) = 2 * t⁻¹ := by ring
      linarith
    have hcalc : t * H + 2 * t⁻¹ = (2 / B) * H + B := by
      dsimp only [t]
      field_simp [hB_pos.ne']
    rw [hcalc] at hsum
    have h3 : B ≤ (2 / B) * H := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hB_pos.le
    have h5 : B * ((2 / B) * H) = 2 * H := by field_simp [hB_pos.ne']
    rw [h5, ← sq] at h4
    linarith

/-- Finite 2-point Le Cam lower bound under Frobenius squared loss. -/
theorem leCam_frob_lower_bound {α : Type*} [Fintype α] {p : ℕ}
    {p₀ p₁ : α → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) (hp₁ : ∀ x, 0 ≤ p₁ x)
    (hs₀ : ∑ x : α, p₀ x = 1) (hs₁ : ∑ x : α, p₁ x = 1)
    (Ψ : α → Matrix (Fin p) (Fin p) ℝ) (Θ₀ Θ₁ : Matrix (Fin p) (Fin p) ℝ) :
    (1 / 2 : ℝ) * frobSq (Θ₀ - Θ₁) * (∑ x : α, Real.sqrt (p₀ x * p₁ x)) ^ 2 ≤
    finExpect p₀ (fun x => frobSq (Ψ x - Θ₀)) + finExpect p₁ (fun x => frobSq (Ψ x - Θ₁)) := by
  unfold finExpect
  rw [← Finset.sum_add_distrib]
  calc (1 / 2 : ℝ) * frobSq (Θ₀ - Θ₁) * (∑ x : α, Real.sqrt (p₀ x * p₁ x)) ^ 2
      = frobSq (Θ₀ - Θ₁) * ((1 / 2 : ℝ) * (∑ x : α, Real.sqrt (p₀ x * p₁ x)) ^ 2) := by ring
    _ ≤ frobSq (Θ₀ - Θ₁) * (∑ x : α, p₀ x * p₁ x / (p₀ x + p₁ x)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_ge_half_bhattacharyya_sq hp₀ hp₁ hs₀ hs₁)
          (frobSq_nonneg _)
    _ = ∑ x : α, (p₀ x * p₁ x / (p₀ x + p₁ x)) * frobSq (Θ₀ - Θ₁) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ x : α, (p₀ x * frobSq (Ψ x - Θ₀) + p₁ x * frobSq (Ψ x - Θ₁)) :=
        Finset.sum_le_sum fun x _ => weighted_frobSq_lower_bound (hp₀ x) (hp₁ x) (Ψ x) Θ₀ Θ₁

/-- Finite 2-point Le Cam lower bound under scalar squared loss. -/
theorem leCam_sq_lower_bound {α : Type*} [Fintype α]
    {p₀ p₁ : α → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) (hp₁ : ∀ x, 0 ≤ p₁ x)
    (hs₀ : ∑ x : α, p₀ x = 1) (hs₁ : ∑ x : α, p₁ x = 1)
    (ψ : α → ℝ) (θ₀ θ₁ : ℝ) :
    (1 / 2 : ℝ) * (θ₀ - θ₁) ^ 2 * (∑ x : α, Real.sqrt (p₀ x * p₁ x)) ^ 2 ≤
    finExpect p₀ (fun x => (ψ x - θ₀) ^ 2) + finExpect p₁ (fun x => (ψ x - θ₁) ^ 2) := by
  unfold finExpect
  rw [← Finset.sum_add_distrib]
  calc (1 / 2 : ℝ) * (θ₀ - θ₁) ^ 2 * (∑ x : α, Real.sqrt (p₀ x * p₁ x)) ^ 2
      = (θ₀ - θ₁) ^ 2 * ((1 / 2 : ℝ) * (∑ x : α, Real.sqrt (p₀ x * p₁ x)) ^ 2) := by ring
    _ ≤ (θ₀ - θ₁) ^ 2 * (∑ x : α, p₀ x * p₁ x / (p₀ x + p₁ x)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_ge_half_bhattacharyya_sq hp₀ hp₁ hs₀ hs₁)
          (sq_nonneg _)
    _ = ∑ x : α, (p₀ x * p₁ x / (p₀ x + p₁ x)) * (θ₀ - θ₁) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ x : α, (p₀ x * (ψ x - θ₀) ^ 2 + p₁ x * (ψ x - θ₁) ^ 2) :=
        Finset.sum_le_sum fun x _ => weighted_sq_lower_bound (hp₀ x) (hp₁ x) (ψ x) θ₀ θ₁

/-- Tensorization of Bhattacharyya affinity on `n`-fold i.i.d. product spaces. -/
lemma bhattacharyya_pi {n : ℕ} {α : Type*} [Fintype α]
    {q₀ q₁ : α → ℝ} (hq₀ : ∀ a, 0 ≤ q₀ a) (hq₁ : ∀ a, 0 ≤ q₁ a) :
    ∑ x : Fin n → α, Real.sqrt ((∏ i, q₀ (x i)) * (∏ i, q₁ (x i))) =
    (∑ a : α, Real.sqrt (q₀ a * q₁ a)) ^ n := by
  have hterm : ∀ x : Fin n → α,
      Real.sqrt ((∏ i, q₀ (x i)) * (∏ i, q₁ (x i))) = ∏ i : Fin n,
        Real.sqrt (q₀ (x i) * q₁ (x i)) := by
    intro x
    rw [← Finset.prod_mul_distrib]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ q₀ (x i) * q₁ (x i) :=
      fun i _ => mul_nonneg (hq₀ (x i)) (hq₁ (x i))
    have hsq1 : (Real.sqrt (∏ i : Fin n, q₀ (x i) * q₁ (x i))) ^ 2 =
        ∏ i : Fin n, q₀ (x i) * q₁ (x i) :=
      Real.sq_sqrt (Finset.prod_nonneg hnonneg)
    have hsq2 : (∏ i : Fin n, Real.sqrt (q₀ (x i) * q₁ (x i))) ^ 2 =
        ∏ i : Fin n, q₀ (x i) * q₁ (x i) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i hi => Real.sq_sqrt (hnonneg i hi)
    have hn1 : 0 ≤ Real.sqrt (∏ i : Fin n, q₀ (x i) * q₁ (x i)) := Real.sqrt_nonneg _
    have hn2 : 0 ≤ ∏ i : Fin n, Real.sqrt (q₀ (x i) * q₁ (x i)) :=
      Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    nlinarith
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => Real.sqrt (q₀ a * q₁ a)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Section 3: Triangular Scale Distribution, Exact Affinity, and Uniform `L^∞` Bounds -/

/-- Bernoulli's inequality for `x ≤ 1`: `(1 - x)^k ≥ 1 - k * x`. -/
lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    calc 1 - ((k + 1 : ℕ) : ℝ) * x
        = 1 - (k : ℝ) * x - x := by push_cast; ring
      _ ≤ (1 - (k : ℝ) * x) * (1 - x) := by
          have : (1 - (k : ℝ) * x) * (1 - x) - (1 - (k : ℝ) * x - x) = (k : ℝ) * x ^ 2 := by ring
          nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1mx
      _ = (1 - x) ^ (k + 1) := (pow_succ (1 - x) k).symm

/-- Elementary bound `2^(j - 1) ≤ j!` for all `j ≥ 1`. -/
lemma two_pow_pred_le_factorial (j : ℕ) (hj : 1 ≤ j) : 2 ^ (j - 1) ≤ Nat.factorial j := by
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have h1 := ih hm
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ m + 2 := by omega
      nlinarith

/-- Elementary bound `(1 + 1 / M)^M ≤ 3` for all `M ≥ 1` (no `Real.exp` needed). -/
lemma one_add_inv_pow_le_three {M : ℕ} (hM : 1 ≤ M) :
    (1 + (M : ℝ)⁻¹) ^ M ≤ 3 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  -- Bound each binomial term `C(M, j) / M^j ≤ 1 / j!`.
  have hterm : ∀ j ∈ Finset.range (M + 1),
      ((M : ℝ)⁻¹) ^ j * (Nat.choose M j : ℝ) ≤ ((Nat.factorial j : ℝ))⁻¹ := by
    intro j hj
    have hdesc : Nat.choose M j * Nat.factorial j ≤ M ^ j := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow M j
    have hdesc_r : (Nat.choose M j : ℝ) * (Nat.factorial j : ℝ) ≤ (M : ℝ) ^ j := by
      exact_mod_cast hdesc
    have hfj : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hMj : (0 : ℝ) < (M : ℝ) ^ j := pow_pos hM_pos j
    rw [inv_pow, inv_mul_eq_div, div_le_iff₀ hMj]
    have h1 : (Nat.choose M j : ℝ) ≤ (M : ℝ) ^ j / (Nat.factorial j : ℝ) :=
      (le_div_iff₀ hfj).mpr hdesc_r
    simpa [div_eq_inv_mul, mul_comm] using h1
  have hsum1 : ∑ j ∈ Finset.range (M + 1), ((M : ℝ)⁻¹) ^ j * (Nat.choose M j : ℝ) ≤
      ∑ j ∈ Finset.range (M + 1), ((Nat.factorial j : ℝ))⁻¹ :=
    Finset.sum_le_sum hterm
  -- Split `j = 0` and bound `1 / j! ≤ (1/2)^(j - 1)` for `j ≥ 1`.
  have hsum2 : ∑ j ∈ Finset.range (M + 1), ((Nat.factorial j : ℝ))⁻¹ ≤ 3 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one]
    have hgeom : ∀ k ∈ Finset.range M,
        ((Nat.factorial (k + 1) : ℝ))⁻¹ ≤ ((2 : ℝ)⁻¹) ^ k := by
      intro k _
      have hfac : (2 : ℝ) ^ k ≤ (Nat.factorial (k + 1) : ℝ) := by
        have := two_pow_pred_le_factorial (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        simpa using (Nat.cast_le (α := ℝ)).mpr this
      rw [inv_pow]
      exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k) hfac
    have hle : ∑ k ∈ Finset.range M, ((Nat.factorial (k + 1) : ℝ))⁻¹ ≤
        ∑ k ∈ Finset.range M, ((2 : ℝ)⁻¹) ^ k := Finset.sum_le_sum hgeom
    have hgeo_sum : ∑ k ∈ Finset.range M, ((2 : ℝ)⁻¹) ^ k = 2 * (1 - ((2 : ℝ)⁻¹) ^ M) := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      ring
    have hpow_nonneg : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ M := by positivity
    linarith
  exact le_trans hsum1 hsum2

/-- Triangular amplitude `ψ_M(k) = min(k, 2 M - k)` on `{0, ..., 2 M}`. -/
def triAmp (M k : ℕ) : ℕ := min k (2 * M - k)

/-- Exact discrete energy identity: `3 * ∑_{k=0}^{2M-1} ψ_M(k)^2 = M * (2 M^2 + 1)`. -/
lemma three_mul_sum_triAmp_sq (M : ℕ) :
    3 * ∑ k ∈ Finset.range (2 * M), (triAmp M k) ^ 2 = M * (2 * M ^ 2 + 1) := by
  induction M with
  | zero => simp [triAmp]
  | succ m ih =>
    -- Split `range (2*(m+1))` as `0`, `1 .. 2m`, `2m+1`; notice `triAmp (m+1) (k+1) = triAmp m k
    -- + 1` for `k < 2m`!
    -- Even simpler: prove directly via `∑_{k=0}^{M} k^2` symmetry!
    have hsplit : ∀ N : ℕ,
        ∑ k ∈ Finset.range (2 * N), (triAmp N k) ^ 2 =
        (∑ k ∈ Finset.range N, k ^ 2) + N ^ 2 + ∑ k ∈ Finset.range N, (N - 1 - k) ^ 2 := by
      intro N
      have h1 : 2 * N = N + N := two_mul N
      rw [h1, Finset.sum_range_add]
      have hleft : ∑ k ∈ Finset.range N, (triAmp N k) ^ 2 = ∑ k ∈ Finset.range N, k ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < N := Finset.mem_range.mp hk
        have : triAmp N k = k := min_eq_left (by omega)
        rw [this]
      rw [hleft]
      cases N with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ' (fun x => (triAmp (n + 1) (n + 1 + x)) ^ 2)]
        have h0 : triAmp (n + 1) (n + 1 + 0) = n + 1 := by
          unfold triAmp; omega
        rw [h0]
        have hright : ∑ k ∈ Finset.range n, (triAmp (n + 1) (n + 1 + (k + 1))) ^ 2 =
            ∑ k ∈ Finset.range (n + 1), (n + 1 - 1 - k) ^ 2 := by
          rw [Finset.sum_range_succ]
          simp only [Nat.add_sub_cancel, Nat.sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k < n := Finset.mem_range.mp hk
          have : triAmp (n + 1) (n + 1 + (k + 1)) = n - k := by
            unfold triAmp; omega
          rw [this]
        rw [hright]
        ring
    have hrev : ∀ N : ℕ, ∑ k ∈ Finset.range N, (N - 1 - k) ^ 2 = ∑ k ∈ Finset.range N, k ^ 2 := by
      intro N
      rw [← Finset.sum_range_reflect (fun k => k ^ 2) N]
    have hsum_sq : ∀ N : ℕ, 6 * ∑ k ∈ Finset.range N, k ^ 2 = N * (N - 1) * (2 * N - 1) := by
      intro N
      induction N with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add, ihn]
        cases n with
        | zero => simp
        | succ r =>
          have h1 : r + 1 - 1 = r := by omega
          have h2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
          have h3 : r + 1 + 1 - 1 = r + 1 := by omega
          have h4 : 2 * (r + 1 + 1) - 1 = 2 * r + 3 := by omega
          rw [h1, h2, h3, h4]
          ring
    have htotal := hsplit (m + 1)
    rw [hrev (m + 1)] at htotal
    have h6 := hsum_sq (m + 1)
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub1, hsub2] at h6
    have h2eq : 6 * ∑ k ∈ Finset.range (2 * (m + 1)), (triAmp (m + 1) k) ^ 2 =
        2 * ((m + 1) * (2 * (m + 1) ^ 2 + 1)) := by
      calc 6 * ∑ k ∈ Finset.range (2 * (m + 1)), (triAmp (m + 1) k) ^ 2
          = 2 * (6 * ∑ k ∈ Finset.range (m + 1), k ^ 2) + 6 * (m + 1) ^ 2 := by
              rw [htotal]; ring
        _ = 2 * ((m + 1) * m * (2 * m + 1)) + 6 * (m + 1) ^ 2 := by rw [h6]
        _ = 2 * ((m + 1) * (2 * (m + 1) ^ 2 + 1)) := by ring
    omega

/-- Normalization constant `S_M = ∑_{k=0}^{2M-1} ψ_M(k)^2 = M(2M^2 + 1)/3` (in `ℝ`). -/
noncomputable def triNorm (M : ℕ) : ℝ :=
  ((M * (2 * M ^ 2 + 1) : ℕ) : ℝ) / 3

lemma triNorm_pos {M : ℕ} (hM : 1 ≤ M) : 0 < triNorm M := by
  unfold triNorm
  have : 0 < M * (2 * M ^ 2 + 1) := Nat.mul_pos hM (Nat.succ_pos _)
  exact div_pos (Nat.cast_pos.mpr this) (by norm_num)

/-- Unshifted triangular PMF on `Fin (2 * M)`: `p₀(k) = ψ_M(k + 1)^2 / S_M`. -/
noncomputable def triWeight₀ (M : ℕ) (k : Fin (2 * M)) : ℝ :=
  ((triAmp M (k.val + 1) : ℝ) ^ 2) / triNorm M

/-- One-step shifted triangular PMF on `Fin (2 * M)`: `p₁(k) = ψ_M(k)^2 / S_M`. -/
noncomputable def triWeight₁ (M : ℕ) (k : Fin (2 * M)) : ℝ :=
  ((triAmp M k.val : ℝ) ^ 2) / triNorm M

lemma triWeight₀_nonneg {M : ℕ} (hM : 1 ≤ M) (k : Fin (2 * M)) : 0 ≤ triWeight₀ M k :=
  div_nonneg (sq_nonneg _) (triNorm_pos hM).le

lemma triWeight₁_nonneg {M : ℕ} (hM : 1 ≤ M) (k : Fin (2 * M)) : 0 ≤ triWeight₁ M k :=
  div_nonneg (sq_nonneg _) (triNorm_pos hM).le

lemma sum_triAmp_sq_real (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), (triAmp M k : ℝ) ^ 2 = triNorm M := by
  have h := three_mul_sum_triAmp_sq M
  have hr : (3 : ℝ) * ∑ k ∈ Finset.range (2 * M), (triAmp M k : ℝ) ^ 2 =
      ((M * (2 * M ^ 2 + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  unfold triNorm
  linarith

lemma sum_triWeight₁_eq_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ k : Fin (2 * M), triWeight₁ M k = 1 := by
  unfold triWeight₁
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv,
    Fin.sum_univ_eq_sum_range (fun k => (triAmp M k : ℝ) ^ 2),
    sum_triAmp_sq_real, div_self (triNorm_pos hM).ne']

lemma sum_triWeight₀_eq_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ k : Fin (2 * M), triWeight₀ M k = 1 := by
  unfold triWeight₀
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv,
    Fin.sum_univ_eq_sum_range (fun k => (triAmp M (k + 1) : ℝ) ^ 2)]
  -- Note `triAmp M 0 = 0` and `triAmp M (2 * M) = 0`, so shifting by `+1` preserves the sum!
  have hshift : ∑ k ∈ Finset.range (2 * M), (triAmp M (k + 1) : ℝ) ^ 2 =
      ∑ k ∈ Finset.range (2 * M), (triAmp M k : ℝ) ^ 2 := by
    have h1 := Finset.sum_range_succ (fun k => (triAmp M k : ℝ) ^ 2) (2 * M)
    have h2 := Finset.sum_range_succ' (fun k => (triAmp M k : ℝ) ^ 2) (2 * M)
    have hz0 : triAmp M 0 = 0 := by simp [triAmp]
    have hz2 : triAmp M (2 * M) = 0 := by simp [triAmp]
    rw [hz0] at h2
    rw [hz2] at h1
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h1 h2
    linarith
  rw [hshift, sum_triAmp_sq_real, div_self (triNorm_pos hM).ne']

/-- Exact coupling between `triWeight₀` (shifted index `k + 1`) and `triWeight₁`:
for any function `g : Fin (2 * M) → ℝ`,
`∑ k : Fin (2 * M), triWeight₀ M k * g' (k.1 + 1) = ∑ k : Fin (2 * M), triWeight₁ M k * g' k.1`. -/
lemma sum_triWeight₀_shift {M : ℕ} (g : ℕ → ℝ) :
    ∑ k : Fin (2 * M), triWeight₀ M k * g (k.val + 1) =
    ∑ k : Fin (2 * M), triWeight₁ M k * g k.val := by
  unfold triWeight₀ triWeight₁
  rw [Fin.sum_univ_eq_sum_range (fun k => ((triAmp M (k + 1) : ℝ) ^ 2) / triNorm M * g (k + 1)),
    Fin.sum_univ_eq_sum_range (fun k => ((triAmp M k : ℝ) ^ 2) / triNorm M * g k)]
  have h1 := Finset.sum_range_succ (fun k => ((triAmp M k : ℝ) ^ 2) / triNorm M * g k) (2 * M)
  have h2 := Finset.sum_range_succ' (fun k => ((triAmp M k : ℝ) ^ 2) / triNorm M * g k) (2 * M)
  have hz0 : triAmp M 0 = 0 := by simp [triAmp]
  have hz2 : triAmp M (2 * M) = 0 := by simp [triAmp]
  rw [hz0] at h2
  rw [hz2] at h1
  simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, add_zero] at h1 h2
  linarith

/-- Exact Bhattacharyya affinity between `triWeight₀ M` and `triWeight₁ M`:
`∑ k, √(triWeight₀ M k * triWeight₁ M k) = 1 - 3 / (2 M^2 + 1)`. -/
lemma tri_bhattacharyya_exact {M : ℕ} (hM : 1 ≤ M) :
    ∑ k : Fin (2 * M), Real.sqrt (triWeight₀ M k * triWeight₁ M k) =
    1 - 3 / (2 * (M : ℝ) ^ 2 + 1) := by
  have hS : 0 < triNorm M := triNorm_pos hM
  have hterm : ∀ k : Fin (2 * M),
      Real.sqrt (triWeight₀ M k * triWeight₁ M k) =
      ((triAmp M (k.val + 1) : ℝ) * (triAmp M k.val : ℝ)) / triNorm M := by
    intro k
    unfold triWeight₀ triWeight₁
    have ha : 0 ≤ (triAmp M (k.val + 1) : ℝ) := Nat.cast_nonneg _
    have hb : 0 ≤ (triAmp M k.val : ℝ) := Nat.cast_nonneg _
    have hprod : ((triAmp M (k.val + 1) : ℝ) ^ 2 / triNorm M) *
        ((triAmp M k.val : ℝ) ^ 2 / triNorm M) =
        (((triAmp M (k.val + 1) : ℝ) * (triAmp M k.val : ℝ)) / triNorm M) ^ 2 := by
      field_simp [hS.ne']
    rw [hprod, Real.sqrt_sq (div_nonneg (mul_nonneg ha hb) hS.le)]
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv,
    Fin.sum_univ_eq_sum_range (fun k => (triAmp M (k + 1) : ℝ) * (triAmp M k : ℝ))]
  -- Key discrete gradient identity: `(ψ_M(k+1) - ψ_M(k))^2 = 1` for every `k < 2 * M`.
  have hstep_sq : ∀ k ∈ Finset.range (2 * M),
      ((triAmp M (k + 1) : ℝ) - (triAmp M k : ℝ)) ^ 2 = 1 := by
    intro k hk
    have hlt : k < 2 * M := Finset.mem_range.mp hk
    unfold triAmp
    by_cases hkm : k < M
    · have h1 : min (k + 1) (2 * M - (k + 1)) = k + 1 := min_eq_left (by omega)
      have h2 : min k (2 * M - k) = k := min_eq_left (by omega)
      rw [h1, h2]; push_cast; ring
    · have h1 : min (k + 1) (2 * M - (k + 1)) = 2 * M - (k + 1) := min_eq_right (by omega)
      have h2 : min k (2 * M - k) = 2 * M - k := min_eq_right (by omega)
      rw [h1, h2]
      have hle1 : k + 1 ≤ 2 * M := by omega
      have hle2 : k ≤ 2 * M := by omega
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
      push_cast; ring
  have hsum_diff : ∑ k ∈ Finset.range (2 * M),
      ((triAmp M (k + 1) : ℝ) - (triAmp M k : ℝ)) ^ 2 = 2 * (M : ℝ) := by
    rw [Finset.sum_congr rfl hstep_sq, Finset.sum_const, Finset.card_range]
    simp
  have hshift : ∑ k ∈ Finset.range (2 * M), (triAmp M (k + 1) : ℝ) ^ 2 = triNorm M := by
    have h1 := Finset.sum_range_succ (fun k => (triAmp M k : ℝ) ^ 2) (2 * M)
    have h2 := Finset.sum_range_succ' (fun k => (triAmp M k : ℝ) ^ 2) (2 * M)
    have hz0 : triAmp M 0 = 0 := by simp [triAmp]
    have hz2 : triAmp M (2 * M) = 0 := by simp [triAmp]
    rw [hz0] at h2; rw [hz2] at h1
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h1 h2
    linarith [sum_triAmp_sq_real M]
  have hexp : ∑ k ∈ Finset.range (2 * M), ((triAmp M (k + 1) : ℝ) - (triAmp M k : ℝ)) ^ 2 =
      (∑ k ∈ Finset.range (2 * M), (triAmp M (k + 1) : ℝ) ^ 2) +
      (∑ k ∈ Finset.range (2 * M), (triAmp M k : ℝ) ^ 2) -
      2 * ∑ k ∈ Finset.range (2 * M), (triAmp M (k + 1) : ℝ) * (triAmp M k : ℝ) := by
    have hpt : ∀ k : ℕ, ((triAmp M (k + 1) : ℝ) - (triAmp M k : ℝ)) ^ 2 =
        ((triAmp M (k + 1) : ℝ) ^ 2 + (triAmp M k : ℝ) ^ 2) -
        2 * ((triAmp M (k + 1) : ℝ) * (triAmp M k : ℝ)) := fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : ∑ k ∈ Finset.range (2 * M), (triAmp M (k + 1) : ℝ) * (triAmp M k : ℝ) =
      triNorm M - (M : ℝ) := by
    linarith [sum_triAmp_sq_real M]
  rw [hcross]
  unfold triNorm
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hden : (0 : ℝ) < 2 * (M : ℝ) ^ 2 + 1 := by positivity
  push_cast
  field_simp [hMpos.ne', hden.ne']

/-- Choosing `M_n = 2 * (Nat.sqrt n + 1)` ensures `(tri_bhattacharyya)^ (2 * n) ≥ 1 / 4` for all
`n ≥ 1`. -/
def triGridSize (n : ℕ) : ℕ := 2 * (Nat.sqrt n + 1)

lemma triGridSize_ge_two (n : ℕ) : 2 ≤ triGridSize n := by
  unfold triGridSize; omega

lemma triGridSize_ge_one (n : ℕ) : 1 ≤ triGridSize n :=
  le_trans (by norm_num) (triGridSize_ge_two n)

lemma four_mul_lt_triGridSize_sq (n : ℕ) : 4 * n < (triGridSize n) ^ 2 := by
  unfold triGridSize
  have h := Nat.lt_succ_sqrt n
  nlinarith

lemma tri_bhattacharyya_pow_ge_quarter {n : ℕ} (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ≤ (∑ k : Fin (2 * triGridSize n),
      Real.sqrt (triWeight₀ (triGridSize n) k * triWeight₁ (triGridSize n) k)) ^ (2 * n) := by
  set M := triGridSize n
  have hM1 : 1 ≤ M := triGridSize_ge_one n
  rw [tri_bhattacharyya_exact hM1]
  have hlt : 4 * n < M ^ 2 := four_mul_lt_triGridSize_sq n
  have hden : (8 * (n : ℝ)) ≤ 2 * (M : ℝ) ^ 2 + 1 := by
    have : (4 * n : ℝ) < (M : ℝ) ^ 2 := by exact_mod_cast hlt
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_le : 3 / (2 * (M : ℝ) ^ 2 + 1) ≤ 3 / (8 * (n : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hbase_le : 1 - 3 / (8 * (n : ℝ)) ≤ 1 - 3 / (2 * (M : ℝ) ^ 2 + 1) := by linarith
  have hbase_nonneg : 0 ≤ 1 - 3 / (8 * (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h2 : 3 / (8 * (n : ℝ)) ≤ 3 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hbern := one_sub_mul_le_pow (x := 3 / (8 * (n : ℝ))) (by linarith) (2 * n)
  have hcalc : 1 - ((2 * n : ℕ) : ℝ) * (3 / (8 * (n : ℝ))) = 1 / 4 := by
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [hcalc] at hbern
  exact le_trans hbern (pow_le_pow_left₀ hbase_nonneg hbase_le (2 * n))

/-- Normalized geometric scale random variable `W(k) = c(M, r) * r^k` on `Fin (2 * M)`,
normalized so that `∑ k, triWeight₀ M k * W(k) = 1`. -/
noncomputable def triScaleNorm (M : ℕ) (r : ℝ) : ℝ :=
  ∑ k : Fin (2 * M), triWeight₀ M k * r ^ k.val

/-- Auxiliary definition `triScale`. -/
noncomputable def triScale (M : ℕ) (r : ℝ) (k : Fin (2 * M)) : ℝ :=
  r ^ k.val / triScaleNorm M r

lemma triScaleNorm_ge_one {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ triScaleNorm M r := by
  unfold triScaleNorm
  calc (1 : ℝ) = ∑ k : Fin (2 * M), triWeight₀ M k * 1 := by
        simp [sum_triWeight₀_eq_one hM]
    _ ≤ ∑ k : Fin (2 * M), triWeight₀ M k * r ^ k.val :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (one_le_pow₀ hr) (triWeight₀_nonneg hM k)

lemma triScaleNorm_le_pow {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 1 ≤ r) :
    triScaleNorm M r ≤ r ^ (2 * M) := by
  unfold triScaleNorm
  calc ∑ k : Fin (2 * M), triWeight₀ M k * r ^ k.val
      ≤ ∑ k : Fin (2 * M), triWeight₀ M k * r ^ (2 * M) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr k.isLt.le) (triWeight₀_nonneg hM k)
    _ = r ^ (2 * M) := by
        rw [← Finset.sum_mul, sum_triWeight₀_eq_one hM, one_mul]

lemma triScale_pos {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 1 ≤ r) (k : Fin (2 * M)) :
    0 < triScale M r k :=
  div_pos (pow_pos (by linarith) k.val) (lt_of_lt_of_le zero_lt_one (triScaleNorm_ge_one hM hr))

lemma triScale_le_pow {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 1 ≤ r) (k : Fin (2 * M)) :
    triScale M r k ≤ r ^ (2 * M) := by
  unfold triScale
  have hnorm : 1 ≤ triScaleNorm M r := triScaleNorm_ge_one hM hr
  calc r ^ k.val / triScaleNorm M r
      ≤ r ^ k.val / 1 := div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) zero_lt_one hnorm
    _ = r ^ k.val := div_one _
    _ ≤ r ^ (2 * M) := pow_le_pow_right₀ hr k.isLt.le

lemma expect_triScale_eq_one {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 1 ≤ r) :
    finExpect (triWeight₀ M) (triScale M r) = 1 := by
  unfold finExpect triScale
  have hpos : 0 < triScaleNorm M r := lt_of_lt_of_le zero_lt_one (triScaleNorm_ge_one hM hr)
  simp_rw [mul_div_assoc', div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self hpos.ne'

/-- Exact multiplicative shift law: `r * triScale M r k = r^(k + 1) / triScaleNorm M r`. -/
lemma mul_triScale_eq {M : ℕ} (r : ℝ) (k : Fin (2 * M)) :
    r * triScale M r k = r ^ (k.val + 1) / triScaleNorm M r := by
  unfold triScale
  rw [pow_succ, mul_div_assoc', mul_comm r (r ^ k.val)]

/-- `n`-fold product shift coupling between `∏ i, triWeight₀ M (ks i)` and `∏ i, triWeight₁ M (ks
i)`. -/
lemma sum_pi_triWeight₀_shift {n M : ℕ} (F : (Fin n → ℕ) → ℝ) :
    ∑ ks : Fin n → Fin (2 * M), (∏ i, triWeight₀ M (ks i)) * F (fun i => (ks i).val + 1) =
    ∑ ks : Fin n → Fin (2 * M), (∏ i, triWeight₁ M (ks i)) * F (fun i => (ks i).val) := by
  induction n with
  | zero =>
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      let e : Fin (2 * M) × (Fin n → Fin (2 * M)) ≃ (Fin (n + 1) → Fin (2 * M)) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun ⟨a, rest⟩ => by
            ext <;> simp
          right_inv := fun f => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hlhs : ∀ a : Fin (2 * M), ∀ rest : Fin n → Fin (2 * M),
          (∏ i : Fin (n + 1), triWeight₀ M (e (a, rest) i)) *
            F (fun i => (e (a, rest) i).val + 1) =
          triWeight₀ M a * ((∏ j : Fin n, triWeight₀ M (rest j)) *
            F (Fin.cons (a.val + 1) (fun j => (rest j).val + 1))) := by
        intro a rest
        rw [Fin.prod_univ_succ]
        have h0 : e (a, rest) 0 = a := rfl
        have hs : ∀ j : Fin n, e (a, rest) j.succ = rest j := fun j => by simp [e]
        have hfun : (fun i : Fin (n + 1) => (e (a, rest) i).val + 1) =
            Fin.cons (a.val + 1) (fun j => (rest j).val + 1) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [h0, hs]
        rw [h0, hfun]
        simp_rw [hs]
        ring
      have hrhs : ∀ a : Fin (2 * M), ∀ rest : Fin n → Fin (2 * M),
          (∏ i : Fin (n + 1), triWeight₁ M (e (a, rest) i)) *
            F (fun i => (e (a, rest) i).val) =
          triWeight₁ M a * ((∏ j : Fin n, triWeight₁ M (rest j)) *
            F (Fin.cons a.val (fun j => (rest j).val))) := by
        intro a rest
        rw [Fin.prod_univ_succ]
        have h0 : e (a, rest) 0 = a := rfl
        have hs : ∀ j : Fin n, e (a, rest) j.succ = rest j := fun j => by simp [e]
        have hfun : (fun i : Fin (n + 1) => (e (a, rest) i).val) =
            Fin.cons a.val (fun j => (rest j).val) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [h0, hs]
        rw [h0, hfun]
        simp_rw [hs]
        ring
      simp_rw [hlhs, hrhs, ← Finset.mul_sum]
      have hinner : ∀ a : Fin (2 * M),
          ∑ rest : Fin n → Fin (2 * M), (∏ j, triWeight₀ M (rest j)) *
            F (Fin.cons (a.val + 1) (fun j => (rest j).val + 1)) =
          ∑ rest : Fin n → Fin (2 * M), (∏ j, triWeight₁ M (rest j)) *
            F (Fin.cons (a.val + 1) (fun j => (rest j).val)) := fun a =>
        ih (fun v => F (Fin.cons (a.val + 1) v))
      simp_rw [hinner]
      exact sum_triWeight₀_shift (fun m => ∑ rest : Fin n → Fin (2 * M),
        (∏ j, triWeight₁ M (rest j)) * F (Fin.cons m (fun j => (rest j).val)))

/-- Asymptotic scaling of the grid size: `((triGridSize n + 1 : ℝ)^2) / n → 4` as `n → ∞`. -/
lemma tendsto_triGridSize_succ_sq_div :
    Tendsto (fun n : ℕ => ((triGridSize n + 1 : ℝ) ^ 2) / (n : ℝ)) atTop (nhds 4) := by
  -- Squeeze: for `n ≥ 1`, `4 < ((2 (⌊√n⌋ + 1) + 1)^2) / n ≤ 4 + 12 / √n + 9 / n`.
  have hlo : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ ((triGridSize n + 1 : ℝ) ^ 2) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos]
    have hlt : 4 * n < (triGridSize n) ^ 2 := four_mul_lt_triGridSize_sq n
    have hlt_r : 4 * (n : ℝ) < (triGridSize n : ℝ) ^ 2 := by exact_mod_cast hlt
    have hge : (triGridSize n : ℝ) ≤ (triGridSize n : ℝ) + 1 := by linarith
    have hnn : (0 : ℝ) ≤ (triGridSize n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hhi : ∀ᶠ n : ℕ in atTop,
      ((triGridSize n + 1 : ℝ) ^ 2) / (n : ℝ) ≤ 4 + 12 / Real.sqrt (n : ℝ) + 9 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1 : (Nat.sqrt n) ^ 2 ≤ n := by
        simpa [sq] using Nat.sqrt_le n
      have h1r : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h1
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
      exact Real.sqrt_le_sqrt h1r
    have hM_le : (triGridSize n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) + 3 := by
      unfold triGridSize
      push_cast
      linarith
    have hsq_le : ((triGridSize n : ℝ) + 1) ^ 2 ≤ (2 * Real.sqrt (n : ℝ) + 3) ^ 2 := by
      have hnn : 0 ≤ (triGridSize n : ℝ) + 1 := by positivity
      nlinarith
    have hexp : (2 * Real.sqrt (n : ℝ) + 3) ^ 2 = 4 * (n : ℝ) + 12 * Real.sqrt (n : ℝ) + 9 := by
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      nlinarith
    rw [hexp] at hsq_le
    rw [div_le_iff₀ hn_pos]
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hcalc : (4 + 12 / Real.sqrt (n : ℝ) + 9 / (n : ℝ)) * (n : ℝ) =
        4 * (n : ℝ) + 12 * Real.sqrt (n : ℝ) + 9 := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', hsqrt_pos.ne']
      nlinarith
    linarith
  have hlim_hi : Tendsto (fun n : ℕ => (4 : ℝ) + 12 / Real.sqrt (n : ℝ) + 9 / (n : ℝ))
      atTop (nhds 4) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Filter.tendsto_atTop.mpr fun b => by
          obtain ⟨K, hK⟩ := exists_nat_gt (max b 0)
          filter_upwards [eventually_ge_atTop (K ^ 2)] with n hn
          have h1 : (K : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
          have h2 : (K : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg K)]
            exact Real.sqrt_le_sqrt h1
          exact le_trans (le_trans (le_max_left b 0) hK.le) h2
      exact tendsto_inv_atTop_zero.comp hsq
    have h3 : Tendsto (fun n : ℕ => (4 : ℝ) + 12 * (Real.sqrt (n : ℝ))⁻¹ + 9 * (n : ℝ)⁻¹)
        atTop (nhds (4 + 12 * 0 + 9 * 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul h2)).add (tendsto_const_nhds.mul h1)
    simpa [div_eq_mul_inv] using h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- Rademacher sign valuation `Bool → {±1}`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_sq (b : Bool) : (signVal b) ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

lemma abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

lemma sum_rademacher_prob : ∑ _b : Bool, (2 : ℝ)⁻¹ = 1 := by
  norm_num

lemma sum_rademacher_signVal : ∑ b : Bool, (2 : ℝ)⁻¹ * signVal b = 0 := by
  simp [signVal]

lemma sum_rademacher_signVal_sq : ∑ b : Bool, (2 : ℝ)⁻¹ * (signVal b) ^ 2 = 1 := by
  simp [signVal]


end SolveAll.MoorePenroseUniformRiskDominance

end

end Papers.moore_penrose_risk
