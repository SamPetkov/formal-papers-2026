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

public import Papers.moore_penrose_risk.Part02

/-!
# Counterexamples to Uniform Frobenius Risk Dominance for Transformed Moore–Penrose Precision
Estimators (Part 3)

Part 3 of 4 of the Lean 4 formalization of Hexagon `2612.01043v1`.
-/

namespace Papers.moore_penrose_risk

@[expose] public section

namespace SolveAll.MoorePenroseUniformRiskDominance
open scoped BigOperators Matrix ENNReal NNReal
open Matrix Filter Topology

/-! ### Section 4: Verbatim Problem Formalization (`NoiseModel`, `frobRisk`, Benchmarks,
`UniformRiskDominates`) -/

/-- Exact finite-probability noise model `(Z_{i,n})` satisfying every verbatim requirement of the
upstream problem statement:
  - independent random vectors `Z_{1,n}, ..., Z_{n,n} ∈ ℝ^{p_n}` (`indep_Z`),
  - zero mean `E[(Z_{i,n})_j] = 0` (`mean_zero`),
  - identity covariance `E[Z_{i,n} Z_{i,n}ᵀ] = I_{p_n}` (`cov_eq_id`),
  - uniformly bounded `(4 + δ)`-th moments (`moment_bound`, with `δ = 2`, i.e., `6`-th moment). -/
structure NoiseModel (p : ℕ → ℕ) where
  /-- Field `Ω` of `NoiseModel`. -/
  Ω : ℕ → Type
  instFin : ∀ n, Fintype (Ω n)
  /-- Field `prob` of `NoiseModel`. -/
  prob : ∀ n, Ω n → ℝ
  prob_nonneg : ∀ n ω, 0 ≤ prob n ω
  sum_prob : ∀ n, ∑ ω : Ω n, prob n ω = 1
  /-- Field `Z` of `NoiseModel`. -/
  Z : ∀ n, Fin n → Ω n → (Fin (p n) → ℝ)
  indep_Z : ∀ n, FinMutuallyIndep (prob n) (Z n)
  mean_zero : ∀ n (i : Fin n) (j : Fin (p n)),
    finExpect (prob n) (fun ω => Z n i ω j) = 0
  cov_eq_id : ∀ n (i : Fin n) (j k : Fin (p n)),
    finExpect (prob n) (fun ω => Z n i ω j * Z n i ω k) = if j = k then 1 else 0
  moment_bound : ∃ C : ℝ, ∀ n (i : Fin n) (j : Fin (p n)),
    finExpect (prob n) (fun ω => |Z n i ω j| ^ 6) ≤ C

attribute [instance] NoiseModel.instFin

/-- Observed data vectors `X_{i,n} = Σ_n^{1/2} Z_{i,n}` for a positive-definite covariance `Sig`. -/
noncomputable def obs {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    (Sig : Matrix (Fin (p n)) (Fin (p n)) ℝ) (hSig : IsPosDef Sig)
    (ω : M.Ω n) : Fin n → (Fin (p n) → ℝ) :=
  fun i => (posDefSqrt Sig hSig) *ᵥ (M.Z n i ω)

/-- Exact Frobenius risk `R_n(Est; Sig) = E_Sig[‖Est(X) - Sig⁻¹‖_F^2]`. -/
noncomputable def frobRisk {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    (Sig : Matrix (Fin (p n)) (Fin (p n)) ℝ) (hSig : IsPosDef Sig)
    (Est : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ) : ℝ :=
  finExpect (M.prob n) (fun ω => frobSq (Est (obs M n Sig hSig ω) - Sig⁻¹))

lemma frobRisk_nonneg {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    (Sig : Matrix (Fin (p n)) (Fin (p n)) ℝ) (hSig : IsPosDef Sig)
    (Est : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    0 ≤ frobRisk M n Sig hSig Est :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (M.prob_nonneg n ω) (frobSq_nonneg _)

lemma frobRisk_congr_sig {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    {Sig₁ Sig₂ : Matrix (Fin (p n)) (Fin (p n)) ℝ} (hEq : Sig₁ = Sig₂)
    (h₁ : IsPosDef Sig₁) (h₂ : IsPosDef Sig₂)
    (Est : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    frobRisk M n Sig₁ h₁ Est = frobRisk M n Sig₂ h₂ Est := by
  subst hEq; rfl

/-- Worst-case nonnegative excess Frobenius risk at sample size `n` in `ℝ≥0∞` (avoiding real `sSup`
truncation on unbounded sets):
`sup_{Σ ∈ 𝒞_{[m, M]}} sup_{b ∈ B} max(0, R_n(T_n(S_n†); Σ_n) - R_n(b; Σ_n))`. -/
noncomputable def worstCaseRegret {p : ℕ → ℕ} (M : NoiseModel p) (m M_hi : ℝ) (hm : 0 < m)
    (B : Type*)
    (bench : B → ∀ n, (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  ⨆ (Sig : { S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ // InSpectralClass p m M_hi S }),
  ⨆ (b : B),
    ENNReal.ofReal
      (frobRisk M n (Sig.val n) (inSpectralBounds_isPosDef hm (Sig.property n))
         (fun X => T n (moorePenrose (sampleCov X))) -
       frobRisk M n (Sig.val n) (inSpectralBounds_isPosDef hm (Sig.property n)) (bench b n))

/-- Exact formalization of the SolveAll uniform risk dominance condition:
`limsup_{n → ∞} sup_{Σ ∈ 𝒞_{[m, M]}} sup_{b ∈ B} { R_n(T_n(S_n†); Σ_n) - R_n(b; Σ_n) } ≤ 0`. -/
def UniformRiskDominates {p : ℕ → ℕ} (M : NoiseModel p) (m M_hi : ℝ) (hm : 0 < m)
    (B : Type*)
    (bench : B → ∀ n, (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ) : Prop :=
  Filter.limsup (worstCaseRegret M m M_hi hm B bench T) Filter.atTop ≤ 0

/-- Exact `ε-N` equivalence certifying that `UniformRiskDominates` agrees identically with the
analytic definition of `limsup_{n → ∞} sup_{Σ ∈ 𝒞} sup_{b ∈ B} (R_n(T_n; Σ_n) - R_n(b; Σ_n)) ≤ 0`.
-/
theorem uniformRiskDominates_iff_forall_eps {p : ℕ → ℕ} (M : NoiseModel p) (m M_hi : ℝ) (hm : 0 < m)
    (B : Type*)
    (bench : B → ∀ n, (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    UniformRiskDominates M m M_hi hm B bench T ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (Sig : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) (hSig : InSpectralClass p m M_hi Sig)
        (b : B),
        frobRisk M n (Sig n) (inSpectralBounds_isPosDef hm (hSig n))
          (fun X => T n (moorePenrose (sampleCov X))) -
        frobRisk M n (Sig n) (inSpectralBounds_isPosDef hm (hSig n)) (bench b n) ≤ ε := by
  constructor
  · intro hdom ε hε
    have hlt : Filter.limsup (worstCaseRegret M m M_hi hm B bench T) Filter.atTop <
      ENNReal.ofReal ε :=
      lt_of_le_of_lt hdom (ENNReal.ofReal_pos.mpr hε)
    have hev : ∀ᶠ n in Filter.atTop, worstCaseRegret M m M_hi hm B bench T n < ENNReal.ofReal ε :=
      Filter.eventually_lt_of_limsup_lt hlt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn Sig hSig b => ?_⟩
    have hle1 : ENNReal.ofReal
        (frobRisk M n (Sig n) (inSpectralBounds_isPosDef hm (hSig n))
           (fun X => T n (moorePenrose (sampleCov X))) -
         frobRisk M n (Sig n) (inSpectralBounds_isPosDef hm (hSig n)) (bench b n)) ≤
        worstCaseRegret M m M_hi hm B bench T n := by
      unfold worstCaseRegret
      exact le_iSup_of_le ⟨Sig, hSig⟩ (le_iSup_of_le b le_rfl)
    have hle2 : ENNReal.ofReal
        (frobRisk M n (Sig n) (inSpectralBounds_isPosDef hm (hSig n))
           (fun X => T n (moorePenrose (sampleCov X))) -
         frobRisk M n (Sig n) (inSpectralBounds_isPosDef hm (hSig n)) (bench b n)) ≤
        ENNReal.ofReal ε := le_trans hle1 (hN n hn).le
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle2
  · intro hall
    unfold UniformRiskDominates
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ δ := by
      by_cases htop : δ = ⊤
      · exact ⟨1, zero_lt_one, by simp [htop]⟩
      · refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' htop, ?_⟩
        rw [ENNReal.ofReal_toReal htop]
    obtain ⟨ε, hε_pos, hε_le⟩ := hε_ex
    obtain ⟨N, hN⟩ := hall ε hε_pos
    have hev : ∀ᶠ n in Filter.atTop, worstCaseRegret M m M_hi hm B bench T n ≤ δ := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      unfold worstCaseRegret
      refine iSup_le fun ⟨Sig, hSig⟩ => iSup_le fun b => ?_
      exact le_trans (ENNReal.ofReal_le_ofReal (hN n hn Sig hSig b)) hε_le
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev

/-- Helper: if `worstCaseRegret n ≥ ENNReal.ofReal (lb n)` eventually and `lb n → L > 0`,
then `ENNReal.ofReal L ≤ liminf (worstCaseRegret) ≤ limsup (worstCaseRegret)` and
`¬ UniformRiskDominates`. -/
lemma not_uniformRiskDominates_of_tendsto_lower_bound {p : ℕ → ℕ} (M : NoiseModel p)
    (m M_hi L : ℝ) (hm : 0 < m) (hL : 0 < L)
    (B : Type*)
    (bench : B → ∀ n, (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (lb : ℕ → ℝ) (hlb_lim : Tendsto lb atTop (nhds L))
    (hlb_le : ∀ᶠ n in atTop, ENNReal.ofReal (lb n) ≤ worstCaseRegret M m M_hi hm B bench T n) :
    ENNReal.ofReal L ≤ Filter.liminf (worstCaseRegret M m M_hi hm B bench T) atTop ∧
    ENNReal.ofReal L ≤ Filter.limsup (worstCaseRegret M m M_hi hm B bench T) atTop ∧
    ¬ UniformRiskDominates M m M_hi hm B bench T := by
  have hlim_enn : Tendsto (fun n => ENNReal.ofReal (lb n)) atTop (nhds (ENNReal.ofReal L)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlb_lim
  have hliminf : ENNReal.ofReal L ≤ Filter.liminf (worstCaseRegret M m M_hi hm B bench T) atTop :=
    by
    rw [← hlim_enn.liminf_eq]
    exact Filter.liminf_le_liminf hlb_le
  have hlimsup : ENNReal.ofReal L ≤ Filter.limsup (worstCaseRegret M m M_hi hm B bench T) atTop :=
    le_trans hliminf Filter.liminf_le_limsup
  refine ⟨hliminf, hlimsup, fun hdom => ?_⟩
  have hle0 : ENNReal.ofReal L ≤ 0 := le_trans hlimsup hdom
  exact not_lt_of_ge hle0 (ENNReal.ofReal_pos.mpr hL)

/-! #### Benchmark Classes (Verbatim Line 18 of Upstream Statement) -/

/-- Canonical linear-shrinkage benchmark class `ℬ_lin = { (α_n, β_n) ↦ α_n S_n† + β_n I }`. -/
def LinearShrinkageBench : Type := ∀ _n : ℕ, ℝ × ℝ

/-- Auxiliary definition `linearShrinkageEst`. -/
noncomputable def linearShrinkageEst (p : ℕ → ℕ) (b : LinearShrinkageBench) (n : ℕ)
    (X : Fin n → (Fin (p n) → ℝ)) : Matrix (Fin (p n)) (Fin (p n)) ℝ :=
  (b n).1 • moorePenrose (sampleCov X) + (b n).2 • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)

/-- Strictly positive linear-shrinkage benchmark class `ℬ_lin⁺ = { (α_n, β_n) : α_n > 0 }`. -/
def PosLinearShrinkageBench : Type := ∀ _n : ℕ, { α : ℝ // 0 < α } × ℝ

/-- Auxiliary definition `posLinearShrinkageEst`. -/
noncomputable def posLinearShrinkageEst (p : ℕ → ℕ) (b : PosLinearShrinkageBench) (n : ℕ)
    (X : Fin n → (Fin (p n) → ℝ)) : Matrix (Fin (p n)) (Fin (p n)) ℝ :=
  (b n).1.val • moorePenrose (sampleCov X) + (b n).2 • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)

/-- Strictly positive scaled ridge benchmark class
`ℬ_ridge_scaled = { (α_n, λ_n) : α_n > 0, λ_n > 0 ↦ α_n (S_n + λ_n I)⁻¹ }`. -/
def ScaledRidgeBench : Type := ∀ _n : ℕ, { α : ℝ // 0 < α } × { lam : ℝ // 0 < lam }

/-- Auxiliary definition `scaledRidgeEst`. -/
noncomputable def scaledRidgeEst (p : ℕ → ℕ) (b : ScaledRidgeBench) (n : ℕ)
    (X : Fin n → (Fin (p n) → ℝ)) : Matrix (Fin (p n)) (Fin (p n)) ℝ :=
  (b n).1.val • (sampleCov X + (b n).2.val • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))⁻¹

/-- Constant-estimator benchmark class `ℬ_const ⊆ ℬ_all` (all deterministic target sequences). -/
def ConstBench (p : ℕ → ℕ) : Type := ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ

/-- Auxiliary definition `constEst`. -/
def constEst (p : ℕ → ℕ) (b : ConstBench p) (n : ℕ)
    (_X : Fin n → (Fin (p n) → ℝ)) : Matrix (Fin (p n)) (Fin (p n)) ℝ :=
  b n

/-- Exact inverse of a positive scalar multiple of the identity: `(s • 1)⁻¹ = s⁻¹ • 1`. -/
lemma inv_smul_one {p : ℕ} {s : ℝ} (hs : s ≠ 0) :
    (s • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = s⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hs, mul_one, one_smul]

/-- Exact inverse of a diagonal matrix with nonzero entries. -/
lemma inv_diagonal {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

/-- For `ℬ_lin`, at any isotropic covariance `s • 1` (`s > 0`), choosing `(0, s⁻¹)` achieves
exact zero Frobenius risk. -/
lemma frobRisk_linearShrinkage_zero_at_isotropic {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    {s : ℝ} (hs : 0 < s) (hS : IsPosDef (s • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))) :
    frobRisk M n (s • 1) hS (linearShrinkageEst p (fun _ => (0, s⁻¹)) n) = 0 := by
  unfold frobRisk finExpect linearShrinkageEst
  simp [inv_smul_one hs.ne']

/-- For `ℬ_lin⁺` (strictly positive `α > 0`), at any isotropic `s • 1` (`s > 0`), the infimum
benchmark risk is `0` (for every `ε > 0`, some `α > 0` has risk `≤ ε`). -/
lemma exists_posLinearShrinkage_risk_le {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hS : IsPosDef (s • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))) :
    ∃ b : PosLinearShrinkageBench,
      frobRisk M n (s • 1) hS (posLinearShrinkageEst p b n) ≤ ε := by
  set K : ℝ := finExpect (M.prob n)
    (fun ω => frobSq (moorePenrose (sampleCov (obs M n (s • 1) hS ω))))
  have hK_nonneg : 0 ≤ K :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (M.prob_nonneg n ω) (frobSq_nonneg _)
  set α : ℝ := Real.sqrt (ε / (K + 1))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hε (by linarith))
  refine ⟨fun _ => (⟨α, hα_pos⟩, s⁻¹), ?_⟩
  have hrisk : frobRisk M n (s • 1) hS (posLinearShrinkageEst p (fun _ => (⟨α, hα_pos⟩, s⁻¹)) n) =
      α ^ 2 * K := by
    dsimp only [K]
    unfold frobRisk finExpect posLinearShrinkageEst
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [inv_smul_one hs.ne', add_sub_cancel_right, frobSq_smul]
    ring
  rw [hrisk]
  have hα2 : α ^ 2 = ε / (K + 1) := Real.sq_sqrt (div_nonneg hε.le (by linarith))
  rw [hα2]
  have hKp : 0 < K + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hKp]
  nlinarith

/-- For `ℬ_ridge_scaled` (strictly positive `α, λ > 0`), at any isotropic `s • 1` (`s > 0`),
taking `α = λ / s` drives Frobenius risk to `0` as `λ → ∞`. -/
lemma exists_scaledRidge_risk_le {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hS : IsPosDef (s • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))) :
    ∃ b : ScaledRidgeBench,
      frobRisk M n (s • 1) hS (scaledRidgeEst p b n) ≤ ε := by
  -- First establish the pointwise bound for any PSD matrix `A` and `lam > 0`:
  -- `frobSq ((lam / s) • (A + lam • 1)⁻¹ - s⁻¹ • 1) ≤ s⁻² * (p n) * lam⁻² * frobSq A`.
  have hpt : ∀ (A : Matrix (Fin (p n)) (Fin (p n)) ℝ) (hA : IsPosSemidef A)
      (lam : ℝ) (hlam : 0 < lam),
      frobSq ((lam / s) • (A + lam • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))⁻¹ - s⁻¹ • 1) ≤
      s⁻¹ ^ 2 * (p n : ℝ) * lam⁻¹ ^ 2 * frobSq A := by
    intro A hA lam hlam
    set Mlam : Matrix (Fin (p n)) (Fin (p n)) ℝ := A + lam • 1
    have hMlam_pd : IsPosDef Mlam := hA.add_isPosDef (isPosDef_smul_one hlam)
    have hMlam_mul_inv : Mlam * Mlam⁻¹ = 1 := Matrix.mul_nonsing_inv Mlam hMlam_pd.isUnit_det
    have hdiff : (lam / s) • Mlam⁻¹ - s⁻¹ • 1 = (-s⁻¹) • (A * Mlam⁻¹) := by
      have h1 : lam • Mlam⁻¹ - 1 = -(A * Mlam⁻¹) := by
        have hsum : A * Mlam⁻¹ + lam • Mlam⁻¹ = 1 := by
          calc A * Mlam⁻¹ + lam • Mlam⁻¹
              = A * Mlam⁻¹ + (lam • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)) * Mlam⁻¹ := by
                  rw [Matrix.smul_mul, Matrix.one_mul]
            _ = (A + lam • 1) * Mlam⁻¹ := (Matrix.add_mul _ _ _).symm
            _ = 1 := hMlam_mul_inv
        rw [← hsum]
        abel
      calc (lam / s) • Mlam⁻¹ - s⁻¹ • 1
          = s⁻¹ • (lam • Mlam⁻¹ - 1) := by
              rw [smul_sub, smul_smul, div_eq_inv_mul, mul_comm s⁻¹ lam]
        _ = s⁻¹ • (-(A * Mlam⁻¹)) := by rw [h1]
        _ = (-s⁻¹) • (A * Mlam⁻¹) := by rw [smul_neg, neg_smul]
    rw [hdiff, frobSq_smul, neg_sq]
    -- Bound `frobSq (A * Mlam⁻¹) ≤ p n * lam⁻² * frobSq A` column by column.
    have hfrob_le : frobSq (A * Mlam⁻¹) ≤ (p n : ℝ) * lam⁻¹ ^ 2 * frobSq A := by
      -- For every vector `v`, `vecNorm (Mlam⁻¹ *ᵥ v) ≤ lam⁻¹ * vecNorm v`.
      have hinv_norm : ∀ v : Fin (p n) → ℝ, vecNorm (Mlam⁻¹ *ᵥ v) ≤ lam⁻¹ * vecNorm v := by
        intro v
        set z := Mlam⁻¹ *ᵥ v
        have hMz : Mlam *ᵥ z = v := by
          simp only [z, Matrix.mulVec_mulVec, hMlam_mul_inv, Matrix.one_mulVec]
        have hAz : 0 ≤ dotProduct z (A *ᵥ z) := hA.2 z
        have hiden : dotProduct z (A *ᵥ z) + lam * vecSq z = dotProduct z v := by
          calc dotProduct z (A *ᵥ z) + lam * vecSq z
              = dotProduct z (Mlam *ᵥ z) := by
                  simp only [Mlam, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                    dotProduct_add, dotProduct_smul, smul_eq_mul, vecSq]
            _ = dotProduct z v := by rw [hMz]
        have hle : lam * vecSq z ≤ vecNorm z * vecNorm v := by
          have h1 : lam * vecSq z ≤ dotProduct z v := by linarith
          exact le_trans h1 (le_trans (le_abs_self _) (abs_dotProduct_le_vecNorm_mul z v))
        rw [← vecNorm_sq z] at hle
        have h1 : lam * vecNorm z ≤ vecNorm v := by nlinarith [vecNorm_nonneg z, vecNorm_nonneg v]
        calc vecNorm z = lam⁻¹ * (lam * vecNorm z) := by field_simp [hlam.ne']
          _ ≤ lam⁻¹ * vecNorm v := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
      -- For each column `j`, `vecSq (A *ᵥ (Mlam⁻¹ *ᵥ e_j)) ≤ frobSq A * lam⁻²`.
      have hcol_le : ∀ j : Fin (p n),
          ∑ i : Fin (p n), ((A * Mlam⁻¹) i j) ^ 2 ≤ lam⁻¹ ^ 2 * frobSq A := by
        intro j
        set z := Mlam⁻¹ *ᵥ Pi.single j (1 : ℝ)
        have hcol_eq : ∀ i : Fin (p n), (A * Mlam⁻¹) i j = dotProduct (A i) z := fun i => by
          have h1 : ((A * Mlam⁻¹) *ᵥ Pi.single j (1 : ℝ)) i = (A * Mlam⁻¹) i j := by simp
          rw [← h1, ← Matrix.mulVec_mulVec]
          rfl
        have hz_norm : vecNorm z ≤ lam⁻¹ := by
          have h1 := hinv_norm (Pi.single j (1 : ℝ))
          rw [vecNorm_single, mul_one] at h1
          exact h1
        have hz_sq : vecSq z ≤ lam⁻¹ ^ 2 := by
          rw [← vecNorm_sq z]
          nlinarith [vecNorm_nonneg z, inv_nonneg.mpr hlam.le]
        calc ∑ i : Fin (p n), ((A * Mlam⁻¹) i j) ^ 2
            = ∑ i : Fin (p n), (dotProduct (A i) z) ^ 2 :=
                Finset.sum_congr rfl fun i _ => by rw [hcol_eq i]
          _ ≤ ∑ i : Fin (p n), vecSq (A i) * vecSq z :=
                Finset.sum_le_sum fun i _ => dotProduct_sq_le_vecSq_mul (A i) z
          _ = frobSq A * vecSq z := by
                rw [← Finset.sum_mul]
                congr 1
                unfold frobSq vecSq dotProduct
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
          _ ≤ frobSq A * lam⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hz_sq (frobSq_nonneg A)
          _ = lam⁻¹ ^ 2 * frobSq A := mul_comm _ _
      unfold frobSq
      rw [Finset.sum_comm]
      calc ∑ j : Fin (p n), ∑ i : Fin (p n), ((A * Mlam⁻¹) i j) ^ 2
          ≤ ∑ _j : Fin (p n), (lam⁻¹ ^ 2 * frobSq A) := Finset.sum_le_sum fun j _ => hcol_le j
        _ = (p n : ℝ) * lam⁻¹ ^ 2 * frobSq A := by simp [mul_assoc]
    calc s⁻¹ ^ 2 * frobSq (A * Mlam⁻¹)
        ≤ s⁻¹ ^ 2 * ((p n : ℝ) * lam⁻¹ ^ 2 * frobSq A) :=
          mul_le_mul_of_nonneg_left hfrob_le (sq_nonneg _)
      _ = s⁻¹ ^ 2 * (p n : ℝ) * lam⁻¹ ^ 2 * frobSq A := by ring
  set K : ℝ := finExpect (M.prob n) (fun ω => frobSq (sampleCov (obs M n (s • 1) hS ω)))
  have hK_nonneg : 0 ≤ K :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (M.prob_nonneg n ω) (frobSq_nonneg _)
  set C : ℝ := s⁻¹ ^ 2 * (p n : ℝ) * K
  have hC_nonneg : 0 ≤ C := by positivity
  set lam : ℝ := Real.sqrt ((C + 1) / ε)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) hε)
  refine ⟨fun _ => (⟨lam / s, div_pos hlam_pos hs⟩, ⟨lam, hlam_pos⟩), ?_⟩
  have hrisk_le : frobRisk M n (s • 1) hS
      (scaledRidgeEst p (fun _ => (⟨lam / s, div_pos hlam_pos hs⟩, ⟨lam, hlam_pos⟩)) n) ≤
      lam⁻¹ ^ 2 * C := by
    unfold frobRisk finExpect scaledRidgeEst
    calc ∑ ω : M.Ω n, M.prob n ω *
            frobSq ((lam / s) • (sampleCov (obs M n (s • 1) hS ω) + lam • 1)⁻¹ - (s • 1)⁻¹)
        ≤ ∑ ω : M.Ω n, M.prob n ω *
            (s⁻¹ ^ 2 * (p n : ℝ) * lam⁻¹ ^ 2 * frobSq (sampleCov (obs M n (s • 1) hS ω))) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (M.prob_nonneg n ω)
          rw [inv_smul_one hs.ne']
          exact hpt _ (sampleCov_isPosSemidef _) lam hlam_pos
      _ = lam⁻¹ ^ 2 * C := by
          dsimp only [C, K]
          unfold finExpect
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
  have hlam2 : lam ^ 2 = (C + 1) / ε := Real.sq_sqrt (div_nonneg (by linarith) hε.le)
  have hinv2 : lam⁻¹ ^ 2 = ε / (C + 1) := by
    rw [inv_pow, hlam2, inv_div]
  have hbound : lam⁻¹ ^ 2 * C ≤ ε := by
    rw [hinv2, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < C + 1)]
    nlinarith
  exact le_trans hrisk_le hbound

/-- For `ℬ_const`, any covariance `Sig` achieves exact zero benchmark risk via `b n = Sig⁻¹`. -/
lemma frobRisk_const_zero {p : ℕ → ℕ} (M : NoiseModel p) (n : ℕ)
    (Sig : Matrix (Fin (p n)) (Fin (p n)) ℝ) (hSig : IsPosDef Sig) :
    frobRisk M n Sig hSig (constEst p (fun k => if h : k = n then h ▸ Sig⁻¹ else 0) n) = 0 := by
  unfold frobRisk finExpect constEst
  simp

/-! ### Section 5: Route A — Verbatim Elliptical Witness and Disproof against `ℬ_lin`, `ℬ_lin⁺`,
and `ℬ_ridge_scaled` -/

/-- Uniform Rademacher probability weight on `Fin p → Bool`. -/
noncomputable def rademacherVecProb (p : ℕ) (_g : Fin p → Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ p

lemma rademacherVecProb_eq_prod (p : ℕ) (g : Fin p → Bool) :
    rademacherVecProb p g = ∏ _j : Fin p, (2 : ℝ)⁻¹ := by
  simp [rademacherVecProb]

lemma sum_rademacherVecProb (p : ℕ) :
    ∑ g : Fin p → Bool, rademacherVecProb p g = 1 := by
  simp_rw [rademacherVecProb_eq_prod]
  exact sum_prod_weights_eq_one (fun (_ : Fin p) (_ : Bool) => (2 : ℝ)⁻¹)
    (fun _ => sum_rademacher_prob)

lemma expect_rademacherVec_coord (p : ℕ) (j : Fin p) :
    finExpect (rademacherVecProb p) (fun g => signVal (g j)) = 0 := by
  have h1 : finExpect (rademacherVecProb p) (fun g => signVal (g j)) =
      finExpect (fun g : Fin p → Bool => ∏ _ : Fin p, (2 : ℝ)⁻¹) (fun g => signVal (g j)) := by
    unfold finExpect
    refine Finset.sum_congr rfl fun g _ => by rw [rademacherVecProb_eq_prod]
  rw [h1, finExpect_pi_coord (fun _ _ => (2 : ℝ)⁻¹) (fun _ => sum_rademacher_prob) j signVal]
  exact sum_rademacher_signVal

lemma expect_rademacherVec_mul (p : ℕ) (j k : Fin p) :
    finExpect (rademacherVecProb p) (fun g => signVal (g j) * signVal (g k)) =
    if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    unfold finExpect
    have hsq : ∀ g : Fin p → Bool, signVal (g j) * signVal (g j) = 1 := fun g => by
      rw [← sq, signVal_sq]
    simp_rw [hsq, mul_one]
    exact sum_rademacherVecProb p
  · simp only [hjk, ↓reduceIte]
    have h1 : finExpect (rademacherVecProb p) (fun g => signVal (g j) * signVal (g k)) =
        finExpect (fun g : Fin p → Bool => ∏ _ : Fin p, (2 : ℝ)⁻¹)
          (fun g => signVal (g j) * signVal (g k)) := by
      unfold finExpect
      refine Finset.sum_congr rfl fun g _ => by rw [rademacherVecProb_eq_prod]
    rw [h1, finExpect_pi_mul_distinct (fun _ _ => (2 : ℝ)⁻¹) (fun _ => sum_rademacher_prob)
      hjk signVal signVal]
    unfold finExpect
    rw [sum_rademacher_signVal, zero_mul]

/-- Step ratio `r_n = 1 + 1 / M_n` for the triangular grid of size `M_n = triGridSize n`. -/
noncomputable def ellRatio (n : ℕ) : ℝ :=
  1 + (triGridSize n : ℝ)⁻¹

lemma one_lt_ellRatio (n : ℕ) : 1 < ellRatio n := by
  unfold ellRatio
  have hM : (0 : ℝ) < (triGridSize n : ℝ) := Nat.cast_pos.mpr (triGridSize_ge_one n)
  linarith [inv_pos.mpr hM]

lemma ellRatio_pow_le_nine (n : ℕ) :
    (ellRatio n) ^ (2 * triGridSize n) ≤ 9 := by
  set M := triGridSize n
  have hM1 : 1 ≤ M := triGridSize_ge_one n
  have h3 : (1 + (M : ℝ)⁻¹) ^ M ≤ 3 := one_add_inv_pow_le_three hM1
  have hnn : 0 ≤ (1 + (M : ℝ)⁻¹) ^ M := by positivity
  calc (ellRatio n) ^ (2 * M)
      = ((1 + (M : ℝ)⁻¹) ^ M) ^ 2 := by unfold ellRatio; rw [mul_comm, pow_mul]
    _ ≤ 3 ^ 2 := by nlinarith
    _ = 9 := by norm_num

/-- Factor probability weight for a single elliptical observation `(k, g)`. -/
noncomputable def ellFactorProb (p : ℕ → ℕ) (n : ℕ)
    (x : Fin (2 * triGridSize n) × (Fin (p n) → Bool)) : ℝ :=
  triWeight₀ (triGridSize n) x.1 * rademacherVecProb (p n) x.2

lemma ellFactorProb_nonneg (p : ℕ → ℕ) (n : ℕ)
    (x : Fin (2 * triGridSize n) × (Fin (p n) → Bool)) :
    0 ≤ ellFactorProb p n x :=
  mul_nonneg (triWeight₀_nonneg (triGridSize_ge_one n) x.1) (by
    unfold rademacherVecProb; positivity)

lemma sum_ellFactorProb (p : ℕ → ℕ) (n : ℕ) :
    ∑ x : Fin (2 * triGridSize n) × (Fin (p n) → Bool), ellFactorProb p n x = 1 := by
  rw [Fintype.sum_prod_type]
  unfold ellFactorProb
  simp_rw [← Finset.mul_sum, sum_rademacherVecProb, mul_one]
  exact sum_triWeight₀_eq_one (triGridSize_ge_one n)

/-- Concrete elliptical noise model `Z_{i,n} = √W_{i,n} · g_{i,n}` satisfying every verbatim
hypothesis of the SolveAll problem (independent vectors `Z_{1,n}, ..., Z_{n,n}`, zero mean,
identity covariance, and uniform `L^∞` bound `|(Z_{i,n})_j| ≤ 3`, hence 6th moment `≤ 729`). -/
noncomputable def ellipticalNoiseModel (p : ℕ → ℕ) : NoiseModel p where
  Ω n := Fin n → (Fin (2 * triGridSize n) × (Fin (p n) → Bool))
  instFin n := inferInstance
  prob n ω := ∏ i : Fin n, ellFactorProb p n (ω i)
  prob_nonneg n ω := Finset.prod_nonneg fun i _ => ellFactorProb_nonneg p n (ω i)
  sum_prob n :=
    sum_prod_weights_eq_one (fun _ => ellFactorProb p n) (fun _ => sum_ellFactorProb p n)
  Z n i ω j := Real.sqrt (triScale (triGridSize n) (ellRatio n) (ω i).1) * signVal ((ω i).2 j)
  indep_Z n := finMutuallyIndep_pi (fun _ => ellFactorProb p n) (fun _ => sum_ellFactorProb p n)
    (fun _ x j => Real.sqrt (triScale (triGridSize n) (ellRatio n) x.1) * signVal (x.2 j))
  mean_zero n i j := by
    have h1 := finExpect_pi_coord (fun _ : Fin n => ellFactorProb p n)
      (fun _ => sum_ellFactorProb p n) i
      (fun x => Real.sqrt (triScale (triGridSize n) (ellRatio n) x.1) * signVal (x.2 j))
    rw [h1]
    unfold finExpect ellFactorProb
    rw [Fintype.sum_prod_type]
    have hfact : ∀ k : Fin (2 * triGridSize n),
        ∑ g : Fin (p n) → Bool,
          triWeight₀ (triGridSize n) k * rademacherVecProb (p n) g *
            (Real.sqrt (triScale (triGridSize n) (ellRatio n) k) * signVal (g j)) =
        (triWeight₀ (triGridSize n) k * Real.sqrt (triScale (triGridSize n) (ellRatio n) k)) *
          finExpect (rademacherVecProb (p n)) (fun g => signVal (g j)) := by
      intro k
      unfold finExpect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    simp_rw [hfact, expect_rademacherVec_coord, mul_zero, Finset.sum_const_zero]
  cov_eq_id n i j k := by
    have h1 := finExpect_pi_coord (fun _ : Fin n => ellFactorProb p n)
      (fun _ => sum_ellFactorProb p n) i
      (fun x => (Real.sqrt (triScale (triGridSize n) (ellRatio n) x.1) * signVal (x.2 j)) *
                (Real.sqrt (triScale (triGridSize n) (ellRatio n) x.1) * signVal (x.2 k)))
    rw [h1]
    unfold finExpect ellFactorProb
    rw [Fintype.sum_prod_type]
    have hfact : ∀ a : Fin (2 * triGridSize n),
        ∑ g : Fin (p n) → Bool,
          triWeight₀ (triGridSize n) a * rademacherVecProb (p n) g *
            ((Real.sqrt (triScale (triGridSize n) (ellRatio n) a) * signVal (g j)) *
             (Real.sqrt (triScale (triGridSize n) (ellRatio n) a) * signVal (g k))) =
        (triWeight₀ (triGridSize n) a * triScale (triGridSize n) (ellRatio n) a) *
          finExpect (rademacherVecProb (p n)) (fun g => signVal (g j) * signVal (g k)) := by
      intro a
      unfold finExpect
      rw [Finset.mul_sum]
      have hpos : 0 ≤ triScale (triGridSize n) (ellRatio n) a :=
        (triScale_pos (triGridSize_ge_one n) (one_lt_ellRatio n).le a).le
      refine Finset.sum_congr rfl fun g _ => ?_
      have hsq : Real.sqrt (triScale (triGridSize n) (ellRatio n) a) *
          Real.sqrt (triScale (triGridSize n) (ellRatio n) a) =
          triScale (triGridSize n) (ellRatio n) a := Real.mul_self_sqrt hpos
      calc triWeight₀ (triGridSize n) a * rademacherVecProb (p n) g *
              ((Real.sqrt (triScale (triGridSize n) (ellRatio n) a) * signVal (g j)) *
               (Real.sqrt (triScale (triGridSize n) (ellRatio n) a) * signVal (g k)))
          = triWeight₀ (triGridSize n) a * rademacherVecProb (p n) g *
              ((Real.sqrt (triScale (triGridSize n) (ellRatio n) a) *
                Real.sqrt (triScale (triGridSize n) (ellRatio n) a)) *
               (signVal (g j) * signVal (g k))) := by ring
        _ = triWeight₀ (triGridSize n) a * triScale (triGridSize n) (ellRatio n) a *
              (rademacherVecProb (p n) g * (signVal (g j) * signVal (g k))) := by
              rw [hsq]; ring
    simp_rw [hfact, ← Finset.sum_mul, expect_rademacherVec_mul]
    have he := expect_triScale_eq_one (triGridSize_ge_one n) (one_lt_ellRatio n).le
    unfold finExpect at he
    rw [he, one_mul]
  moment_bound := by
    refine ⟨729, fun n i j => ?_⟩
    refine finExpect_le_const
      (fun ω => Finset.prod_nonneg fun r _ => ellFactorProb_nonneg p n (ω r))
      (sum_prod_weights_eq_one (fun _ => ellFactorProb p n) (fun _ => sum_ellFactorProb p n))
      fun ω => ?_
    rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hle9 : triScale (triGridSize n) (ellRatio n) (ω i).1 ≤ 9 :=
      le_trans (triScale_le_pow (triGridSize_ge_one n) (one_lt_ellRatio n).le _)
        (ellRatio_pow_le_nine n)
    have hle3 : Real.sqrt (triScale (triGridSize n) (ellRatio n) (ω i).1) ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by norm_num; exact hle9)
    calc (Real.sqrt (triScale (triGridSize n) (ellRatio n) (ω i).1)) ^ 6
        ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle3 6
      _ = 729 := by norm_num

/-- Uniform `L^∞` bound for `ellipticalNoiseModel`: every entry satisfies `|(Z_{i,n})_j| ≤ 3`
deterministically (so moments of EVERY order are uniformly bounded). -/
lemma ellipticalNoiseModel_Linf_bound (p : ℕ → ℕ) (n : ℕ) (i : Fin n) (j : Fin (p n))
    (ω : (ellipticalNoiseModel p).Ω n) :
    |(ellipticalNoiseModel p).Z n i ω j| ≤ 3 := by
  change |Real.sqrt (triScale (triGridSize n) (ellRatio n) (ω i).1) * signVal ((ω i).2 j)| ≤ 3
  rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hle9 : triScale (triGridSize n) (ellRatio n) (ω i).1 ≤ 9 :=
    le_trans (triScale_le_pow (triGridSize_ge_one n) (one_lt_ellRatio n).le _)
      (ellRatio_pow_le_nine n)
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_le_sqrt (by norm_num; exact hle9)

/-- Exact non-asymptotic Le Cam lower bound for `ellipticalNoiseModel` on the isotropic pair
`Sig₀ = m • 1` vs. `Sig₁ = (m * r_n) • 1`: for EVERY `n ≥ 1`, EVERY `m > 0`, and EVERY
estimator `Est : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ`,
`max(R_n(Est; m I), R_n(Est; m r_n I)) ≥ p_n / (16 * m^2 * (triGridSize n + 1)^2)`. -/
theorem elliptical_nonasymptotic_lower_bound (p : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m)
    (Est : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    let s₀ : ℝ := m
    let s₁ : ℝ := m * ellRatio n
    let h₀ : IsPosDef (s₀ • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)) := isPosDef_smul_one hm
    let h₁ : IsPosDef (s₁ • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)) :=
      isPosDef_smul_one (mul_pos hm (lt_trans zero_lt_one (one_lt_ellRatio n)))
    (p n : ℝ) / (16 * m ^ 2 * ((triGridSize n : ℝ) + 1) ^ 2) ≤
      max (frobRisk (ellipticalNoiseModel p) n (s₀ • 1) h₀ Est)
          (frobRisk (ellipticalNoiseModel p) n (s₁ • 1) h₁ Est) := by
  intro s₀ s₁ h₀ h₁
  set M := triGridSize n
  set r := ellRatio n
  have hM1 : 1 ≤ M := triGridSize_ge_one n
  have hr1 : 1 < r := one_lt_ellRatio n
  have hs₁_pos : 0 < s₁ := mul_pos hm (lt_trans zero_lt_one hr1)
  -- Equivalence splitting `ω : Fin n → (Fin (2 * M) × (Fin (p n) → Bool))` into `(ks, G)`.
  let e : ((Fin n → Fin (2 * M)) × (Fin n → Fin (p n) → Bool)) ≃ (ellipticalNoiseModel p).Ω n :=
    { toFun := fun q i => (q.1 i, q.2 i)
      invFun := fun ω => (fun i => (ω i).1, fun i => (ω i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  -- Parametrized observation map `phi G exps`.
  let phi : (Fin n → Fin (p n) → Bool) → (Fin n → ℕ) → (Fin n → (Fin (p n) → ℝ)) :=
    fun G exps i j =>
      Real.sqrt (m * (r ^ (exps i) / triScaleNorm M r)) * signVal (G i j)
  have hobs₀ : ∀ ks G,
      obs (ellipticalNoiseModel p) n (s₀ • 1) h₀ (e (ks, G)) =
      phi G (fun i => (ks i).val) := by
    intro ks G
    funext i j
    unfold obs phi
    rw [posDefSqrt_smul_one hm h₀, Matrix.smul_mulVec, Matrix.one_mulVec]
    change Real.sqrt m * (Real.sqrt (triScale M r (ks i)) * signVal (G i j)) =
      Real.sqrt (m * (r ^ (ks i).val / triScaleNorm M r)) * signVal (G i j)
    rw [← mul_assoc, ← Real.sqrt_mul hm.le]
    rfl
  have hobs₁ : ∀ ks G,
      obs (ellipticalNoiseModel p) n (s₁ • 1) h₁ (e (ks, G)) =
      phi G (fun i => (ks i).val + 1) := by
    intro ks G
    funext i j
    unfold obs phi
    rw [posDefSqrt_smul_one hs₁_pos h₁, Matrix.smul_mulVec, Matrix.one_mulVec]
    change Real.sqrt (m * r) * (Real.sqrt (triScale M r (ks i)) * signVal (G i j)) =
      Real.sqrt (m * (r ^ ((ks i).val + 1) / triScaleNorm M r)) * signVal (G i j)
    rw [← mul_assoc, ← Real.sqrt_mul hs₁_pos.le, mul_assoc, mul_triScale_eq r (ks i)]
  -- Factor `prob n (e (ks, G))` as `(∏ i, triWeight₀ M (ks i)) * (∏ i, rademacherVecProb (p n) (G
  -- i))`.
  have hprob : ∀ ks G,
      (ellipticalNoiseModel p).prob n (e (ks, G)) =
      (∏ i : Fin n, triWeight₀ M (ks i)) * (∏ i : Fin n, rademacherVecProb (p n) (G i)) := by
    intro ks G
    change ∏ i : Fin n, triWeight₀ M (ks i) * rademacherVecProb (p n) (G i) = _
    exact Finset.prod_mul_distrib
  -- Rewrite both risks as sums over `G` of inner sums over `ks`.
  have hR₀ : frobRisk (ellipticalNoiseModel p) n (s₀ • 1) h₀ Est =
      ∑ G : Fin n → Fin (p n) → Bool, (∏ i, rademacherVecProb (p n) (G i)) *
        finExpect (fun ks : Fin n → Fin (2 * M) => ∏ i, triWeight₀ M (ks i))
          (fun ks => frobSq (Est (phi G (fun i => (ks i).val)) - (s₀ • 1)⁻¹)) := by
    unfold frobRisk finExpect
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ks _ => ?_
    dsimp only
    rw [hprob, hobs₀]
    ring
  have hR₁ : frobRisk (ellipticalNoiseModel p) n (s₁ • 1) h₁ Est =
      ∑ G : Fin n → Fin (p n) → Bool, (∏ i, rademacherVecProb (p n) (G i)) *
        finExpect (fun ks : Fin n → Fin (2 * M) => ∏ i, triWeight₁ M (ks i))
          (fun ks => frobSq (Est (phi G (fun i => (ks i).val)) - (s₁ • 1)⁻¹)) := by
    unfold frobRisk finExpect
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun G _ => ?_
    have hinner : ∑ ks : Fin n → Fin (2 * M),
        (ellipticalNoiseModel p).prob n (e (ks, G)) *
          frobSq (Est (obs (ellipticalNoiseModel p) n (s₁ • 1) h₁ (e (ks, G))) - (s₁ • 1)⁻¹) =
        (∏ i, rademacherVecProb (p n) (G i)) *
          ∑ ks : Fin n → Fin (2 * M), (∏ i, triWeight₀ M (ks i)) *
            frobSq (Est (phi G (fun i => (ks i).val + 1)) - (s₁ • 1)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ks _ => ?_
      rw [hprob, hobs₁]
      ring
    rw [hinner, sum_pi_triWeight₀_shift (fun exps => frobSq (Est (phi G exps) - (s₁ • 1)⁻¹))]
  -- Apply 2-point Le Cam lower bound inside each `G`.
  have hp₀_nn : ∀ ks : Fin n → Fin (2 * M), 0 ≤ ∏ i, triWeight₀ M (ks i) :=
    fun ks => Finset.prod_nonneg fun i _ => triWeight₀_nonneg hM1 (ks i)
  have hp₁_nn : ∀ ks : Fin n → Fin (2 * M), 0 ≤ ∏ i, triWeight₁ M (ks i) :=
    fun ks => Finset.prod_nonneg fun i _ => triWeight₁_nonneg hM1 (ks i)
  have hs₀_1 : ∑ ks : Fin n → Fin (2 * M), ∏ i, triWeight₀ M (ks i) = 1 :=
    sum_prod_weights_eq_one (fun _ => triWeight₀ M) (fun _ => sum_triWeight₀_eq_one hM1)
  have hs₁_1 : ∑ ks : Fin n → Fin (2 * M), ∏ i, triWeight₁ M (ks i) = 1 :=
    sum_prod_weights_eq_one (fun _ => triWeight₁ M) (fun _ => sum_triWeight₁_eq_one hM1)
  have hbhat : (1 / 4 : ℝ) ≤ (∑ ks : Fin n → Fin (2 * M),
      Real.sqrt ((∏ i, triWeight₀ M (ks i)) * (∏ i, triWeight₁ M (ks i)))) ^ 2 := by
    rw [bhattacharyya_pi (triWeight₀_nonneg hM1) (triWeight₁_nonneg hM1), ← pow_mul, mul_comm n 2]
    exact tri_bhattacharyya_pow_ge_quarter hn
  -- Compute exact Frobenius separation `frobSq ((s₀ • 1)⁻¹ - (s₁ • 1)⁻¹)`.
  have hfrob_sep : frobSq ((s₀ • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))⁻¹ -
      (s₁ • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ))⁻¹) =
      (p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2) := by
    rw [inv_smul_one hm.ne', inv_smul_one hs₁_pos.ne', ← sub_smul, frobSq_smul_one]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hdiff : s₀⁻¹ - s₁⁻¹ = 1 / (m * ((M : ℝ) + 1)) := by
      change m⁻¹ - (m * (1 + (M : ℝ)⁻¹))⁻¹ = 1 / (m * ((M : ℝ) + 1))
      field_simp [hm.ne', hMpos.ne', hM1pos.ne']
      ring
    rw [hdiff, div_pow, one_pow, mul_pow]
    ring
  have hsum_ge : (1 / 8 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2)) ≤
      frobRisk (ellipticalNoiseModel p) n (s₀ • 1) h₀ Est +
      frobRisk (ellipticalNoiseModel p) n (s₁ • 1) h₁ Est := by
    rw [hR₀, hR₁, ← Finset.sum_add_distrib]
    have hG_sum : ∑ G : Fin n → Fin (p n) → Bool, ∏ i, rademacherVecProb (p n) (G i) = 1 :=
      sum_prod_weights_eq_one (fun _ => rademacherVecProb (p n)) (fun _ =>
        sum_rademacherVecProb (p n))
    have hG_nn : ∀ G : Fin n → Fin (p n) → Bool, 0 ≤ ∏ i, rademacherVecProb (p n) (G i) :=
      fun G => Finset.prod_nonneg fun i _ => by unfold rademacherVecProb; positivity
    have hG_bound : ∀ G : Fin n → Fin (p n) → Bool,
        (1 / 8 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2)) ≤
        finExpect (fun ks : Fin n → Fin (2 * M) => ∏ i, triWeight₀ M (ks i))
          (fun ks => frobSq (Est (phi G (fun i => (ks i).val)) - (s₀ • 1)⁻¹)) +
        finExpect (fun ks : Fin n → Fin (2 * M) => ∏ i, triWeight₁ M (ks i))
          (fun ks => frobSq (Est (phi G (fun i => (ks i).val)) - (s₁ • 1)⁻¹)) := by
      intro G
      have hlc := leCam_frob_lower_bound hp₀_nn hp₁_nn hs₀_1 hs₁_1
        (fun ks => Est (phi G (fun i => (ks i).val))) (s₀ • 1)⁻¹ (s₁ • 1)⁻¹
      rw [hfrob_sep] at hlc
      calc (1 / 8 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2))
          = (1 / 2 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2)) * (1 / 4 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2)) *
            (∑ ks : Fin n → Fin (2 * M),
              Real.sqrt ((∏ i, triWeight₀ M (ks i)) * (∏ i, triWeight₁ M (ks i)))) ^ 2 :=
            mul_le_mul_of_nonneg_left hbhat (by positivity)
        _ ≤ _ := hlc
    have hle_sum : ∑ G : Fin n → Fin (p n) → Bool,
        (∏ i, rademacherVecProb (p n) (G i)) *
          ((1 / 8 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2))) ≤
        ∑ G : Fin n → Fin (p n) → Bool,
          ((∏ i, rademacherVecProb (p n) (G i)) *
            finExpect (fun ks : Fin n → Fin (2 * M) => ∏ i, triWeight₀ M (ks i))
              (fun ks => frobSq (Est (phi G (fun i => (ks i).val)) - (s₀ • 1)⁻¹)) +
           (∏ i, rademacherVecProb (p n) (G i)) *
            finExpect (fun ks : Fin n → Fin (2 * M) => ∏ i, triWeight₁ M (ks i))
              (fun ks => frobSq (Est (phi G (fun i => (ks i).val)) - (s₁ • 1)⁻¹))) := by
      refine Finset.sum_le_sum fun G _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hG_bound G) (hG_nn G)
    rw [← Finset.sum_mul, hG_sum, one_mul] at hle_sum
    exact hle_sum
  have hmax : (1 / 16 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2)) ≤
      max (frobRisk (ellipticalNoiseModel p) n (s₀ • 1) h₀ Est)
          (frobRisk (ellipticalNoiseModel p) n (s₁ • 1) h₁ Est) := by
    have hle0 := le_max_left (frobRisk (ellipticalNoiseModel p) n (s₀ • 1) h₀ Est)
      (frobRisk (ellipticalNoiseModel p) n (s₁ • 1) h₁ Est)
    have hle1 := le_max_right (frobRisk (ellipticalNoiseModel p) n (s₀ • 1) h₀ Est)
      (frobRisk (ellipticalNoiseModel p) n (s₁ • 1) h₁ Est)
    linarith
  have hrew : (p n : ℝ) / (16 * m ^ 2 * ((M : ℝ) + 1) ^ 2) =
      (1 / 16 : ℝ) * ((p n : ℝ) / (m ^ 2 * ((M : ℝ) + 1) ^ 2)) := by
    have hM1p : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    field_simp [hm.ne', hM1p.ne']
  rw [hrew]
  exact hmax

/-- Helper: if a benchmark class achieves arbitrarily small risk at `Sig`, then the supremum over
`b : B` of `ENNReal.ofReal (R_n(T_n; Sig) - R_n(b; Sig))` is at least `ENNReal.ofReal (R_n(T_n;
Sig))`. -/
lemma ofReal_le_iSup_of_forall_pos_exists_risk_le {B : Type*}
    {R : ℝ} {rb : B → ℝ} (hinf : ∀ ε : ℝ, 0 < ε → ∃ b : B, rb b ≤ ε) :
    ENNReal.ofReal R ≤ ⨆ b : B, ENNReal.ofReal (R - rb b) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  by_cases htop : δ = ⊤
  · simp [htop]
  · set ε : ℝ := δ.toReal
    have hε : 0 < ε := ENNReal.toReal_pos hδ.ne' htop
    obtain ⟨b, hb⟩ := hinf ε hε
    have hR : R ≤ (R - rb b) + ε := by linarith
    calc ENNReal.ofReal R
        ≤ ENNReal.ofReal ((R - rb b) + ε) := ENNReal.ofReal_le_ofReal hR
      _ ≤ ENNReal.ofReal (R - rb b) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ ≤ (⨆ b' : B, ENNReal.ofReal (R - rb b')) + δ := by
          gcongr
          · exact le_iSup (fun b' : B => ENNReal.ofReal (R - rb b')) b
          · exact (ENNReal.ofReal_toReal htop).le

/-- Helper: for any `m < M_hi`, eventually `m * ellRatio n ≤ M_hi`. -/
lemma eventually_mul_ellRatio_le {m M_hi : ℝ} (hmM : m < M_hi) :
    ∀ᶠ n : ℕ in atTop, m * ellRatio n ≤ M_hi := by
  obtain ⟨K, hK⟩ := exists_nat_gt (m / (M_hi - m))
  filter_upwards [eventually_ge_atTop (K ^ 2)] with n hn
  have hsqrt : K ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hM : (K : ℝ) < (triGridSize n : ℝ) := by
    have : K < triGridSize n := by unfold triGridSize; omega
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (triGridSize n : ℝ) := Nat.cast_pos.mpr (triGridSize_ge_one n)
  have hdiff : 0 < M_hi - m := sub_pos.mpr hmM
  have hdiv : m / (M_hi - m) < (triGridSize n : ℝ) := lt_trans hK hM
  have h1 : m < (triGridSize n : ℝ) * (M_hi - m) := (div_lt_iff₀ hdiff).mp hdiv
  have h2 : m * (triGridSize n : ℝ)⁻¹ < M_hi - m := by
    rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hMpos]
    linarith
  unfold ellRatio
  linarith

/-- Helper: asymptotic limit of the Route A lower bound `(p n) / (16 m^2 (M_n + 1)^2) → c / (64
m^2)`. -/
lemma tendsto_routeA_lb {p : ℕ → ℕ} {c m : ℝ} (hm : 0 < m)
    (hp : Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n : ℕ => (p n : ℝ) / (16 * m ^ 2 * ((triGridSize n : ℝ) + 1) ^ 2))
      atTop (nhds (c / (64 * m ^ 2))) := by
  have hden : Tendsto (fun n : ℕ => 16 * m ^ 2 * (((triGridSize n : ℝ) + 1) ^ 2 / (n : ℝ)))
      atTop (nhds (16 * m ^ 2 * 4)) :=
    tendsto_const_nhds.mul tendsto_triGridSize_succ_sq_div
  have hden_ne : 16 * m ^ 2 * 4 ≠ 0 := by positivity
  have hquot : Tendsto
      (fun n : ℕ =>
        ((p n : ℝ) / (n : ℝ)) / (16 * m ^ 2 * (((triGridSize n : ℝ) + 1) ^ 2 / (n : ℝ))))
      atTop (nhds (c / (16 * m ^ 2 * 4))) := hp.div hden hden_ne
  have hnorm : c / (16 * m ^ 2 * 4) = c / (64 * m ^ 2) := by ring
  rw [hnorm] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM1 : (0 : ℝ) < (triGridSize n : ℝ) + 1 := by positivity
  field_simp [hn_pos.ne', hm.ne', hM1.ne']

/-- **Route A Master Theorem (Verbatim Model vs. `ℬ_lin`, `ℬ_lin⁺`, and `ℬ_ridge_scaled`)**:
For EVERY `c > 1`, EVERY dimension sequence `p_n / n → c`, EVERY spectral interval `0 < m < M_hi`,
and EVERY sequence of transformations `T_n` of `S_n†`, under `ellipticalNoiseModel p` (which
satisfies
every verbatim assumption of the SolveAll problem, including `|(Z_{i,n})_j| ≤ 3` deterministically):
  - Against canonical linear shrinkage `ℬ_lin`, strictly positive linear shrinkage `ℬ_lin⁺`, AND
    strictly positive scaled ridge `ℬ_ridge_scaled`, the worst-case excess Frobenius risk has
    `liminf ≥ c / (64 * m^2) > 0` and `limsup ≥ c / (64 * m^2) > 0`.
  - Consequently, uniform risk dominance is FALSE for all three benchmark families. -/
theorem disproof_verbatim_elliptical_all_benchmarks {p : ℕ → ℕ} {c m M_hi : ℝ}
    (hc : 1 < c) (hp : Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hm : 0 < m) (hmM : m < M_hi)
    (T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    (ENNReal.ofReal (c / (64 * m ^ 2)) ≤
        Filter.liminf (worstCaseRegret (ellipticalNoiseModel p) m M_hi hm
          LinearShrinkageBench (linearShrinkageEst p) T) atTop ∧
     ¬ UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm
          LinearShrinkageBench (linearShrinkageEst p) T) ∧
    (ENNReal.ofReal (c / (64 * m ^ 2)) ≤
        Filter.liminf (worstCaseRegret (ellipticalNoiseModel p) m M_hi hm
          PosLinearShrinkageBench (posLinearShrinkageEst p) T) atTop ∧
     ¬ UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm
          PosLinearShrinkageBench (posLinearShrinkageEst p) T) ∧
    (ENNReal.ofReal (c / (64 * m ^ 2)) ≤
        Filter.liminf (worstCaseRegret (ellipticalNoiseModel p) m M_hi hm
          ScaledRidgeBench (scaledRidgeEst p) T) atTop ∧
     ¬ UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm
          ScaledRidgeBench (scaledRidgeEst p) T) := by
  have hL : 0 < c / (64 * m ^ 2) := div_pos (lt_trans zero_lt_one hc) (by positivity)
  have hlb_lim := tendsto_routeA_lb hm hp
  -- Show the eventual `worstCaseRegret` lower bound uniformly for any benchmark class with
  -- infimum risk `0` at every isotropic covariance `s • 1` (`s > 0`).
  have hgen : ∀ (B : Type)
      (bench : B → ∀ n, (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ),
      (∀ (n : ℕ) (s : ℝ) (hs : 0 < s) (hS : IsPosDef (s • (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)))
          (ε : ℝ) (hε : 0 < ε),
        ∃ b : B, frobRisk (ellipticalNoiseModel p) n (s • 1) hS (bench b n) ≤ ε) →
      ENNReal.ofReal (c / (64 * m ^ 2)) ≤
        Filter.liminf (worstCaseRegret (ellipticalNoiseModel p) m M_hi hm B bench T) atTop ∧
      ¬ UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm B bench T := by
    intro B bench hinf
    have hev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((p n : ℝ) / (16 * m ^ 2 * ((triGridSize n : ℝ) + 1) ^ 2)) ≤
        worstCaseRegret (ellipticalNoiseModel p) m M_hi hm B bench T n := by
      filter_upwards [eventually_ge_atTop 1, eventually_mul_ellRatio_le hmM] with n hn hs1_le
      set s₀ : ℝ := m
      set s₁ : ℝ := m * ellRatio n
      have hs₁_pos : 0 < s₁ := mul_pos hm (lt_trans zero_lt_one (one_lt_ellRatio n))
      have hms₁ : m ≤ s₁ := by
        dsimp only [s₁]; nlinarith [one_lt_ellRatio n]
      -- Construct two valid covariance sequences in `InSpectralClass p m M_hi` hitting `s₀ • 1`
      -- and `s₁ • 1` at `n`.
      let seq₀ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ := fun _ => m • 1
      have hseq₀ : InSpectralClass p m M_hi seq₀ :=
        fun _ => inSpectralBounds_smul_one le_rfl hmM.le
      let seq₁ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ :=
        fun k => if h : k = n then h ▸ (s₁ • 1) else m • 1
      have hseq₁ : InSpectralClass p m M_hi seq₁ := fun k => by
        dsimp only [seq₁]
        split_ifs with h
        · subst h; exact inSpectralBounds_smul_one hms₁ hs1_le
        · exact inSpectralBounds_smul_one le_rfl hmM.le
      have hseq₁_n : seq₁ n = s₁ • 1 := by simp [seq₁]
      let Est_n : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ :=
        fun X => T n (moorePenrose (sampleCov X))
      have hmax := elliptical_nonasymptotic_lower_bound p hn hm Est_n
      dsimp only at hmax
      -- Bound `worstCaseRegret n` below by `ENNReal.ofReal (R₀)` and `ENNReal.ofReal (R₁)`.
      have hge₀ :
        ENNReal.ofReal (frobRisk (ellipticalNoiseModel p) n (s₀ • 1) (isPosDef_smul_one hm) Est_n) ≤
          worstCaseRegret (ellipticalNoiseModel p) m M_hi hm B bench T n := by
        unfold worstCaseRegret
        refine le_trans ?_ (le_iSup_of_le ⟨seq₀, hseq₀⟩ le_rfl)
        exact ofReal_le_iSup_of_forall_pos_exists_risk_le fun ε hε =>
          hinf n s₀ hm (inSpectralBounds_isPosDef hm (hseq₀ n)) ε hε
      have hge₁ :
        ENNReal.ofReal
        (frobRisk (ellipticalNoiseModel p) n (s₁ • 1) (isPosDef_smul_one hs₁_pos) Est_n) ≤
          worstCaseRegret (ellipticalNoiseModel p) m M_hi hm B bench T n := by
        unfold worstCaseRegret
        refine le_trans ?_ (le_iSup_of_le ⟨seq₁, hseq₁⟩ le_rfl)
        have heq_frob : ∀ E,
            frobRisk (ellipticalNoiseModel p) n (seq₁ n) (inSpectralBounds_isPosDef hm (hseq₁ n)) E
              =
            frobRisk (ellipticalNoiseModel p) n (s₁ • 1) (isPosDef_smul_one hs₁_pos) E := fun E =>
          frobRisk_congr_sig (ellipticalNoiseModel p) n hseq₁_n _ _ E
        simp_rw [heq_frob]
        exact ofReal_le_iSup_of_forall_pos_exists_risk_le fun ε hε =>
          hinf n s₁ hs₁_pos (isPosDef_smul_one hs₁_pos) ε hε
      rcases le_total
          (frobRisk (ellipticalNoiseModel p) n (s₀ • 1) (isPosDef_smul_one hm) Est_n)
          (frobRisk (ellipticalNoiseModel p) n (s₁ • 1) (isPosDef_smul_one hs₁_pos) Est_n) with hle
            | hle
      · rw [max_eq_right hle] at hmax
        exact le_trans (ENNReal.ofReal_le_ofReal hmax) hge₁
      · rw [max_eq_left hle] at hmax
        exact le_trans (ENNReal.ofReal_le_ofReal hmax) hge₀
    have hres := not_uniformRiskDominates_of_tendsto_lower_bound (ellipticalNoiseModel p)
      m M_hi (c / (64 * m ^ 2)) hm hL B bench T _ hlb_lim hev
    exact ⟨hres.1, hres.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hgen LinearShrinkageBench (linearShrinkageEst p) fun n s hs hS ε hε =>
      ⟨fun _ => (0, s⁻¹), by rw [frobRisk_linearShrinkage_zero_at_isotropic _ n hs hS]; exact hε.le⟩
  · exact hgen PosLinearShrinkageBench (posLinearShrinkageEst p) fun n s hs hS ε hε =>
      exists_posLinearShrinkage_risk_le _ n hs hε hS
  · exact hgen ScaledRidgeBench (scaledRidgeEst p) fun n s hs hS ε hε =>
      exists_scaledRidge_risk_le _ n hs hε hS

/-- Direct corollary: no transformed Moore-Penrose estimator sequence uniformly dominates
`ℬ_lin` under the verbatim SolveAll model. -/
theorem disproof_verbatim_linear_shrinkage {p : ℕ → ℕ} {c m M_hi : ℝ}
    (hc : 1 < c) (hp : Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hm : 0 < m) (hmM : m < M_hi) :
    ¬ ∃ T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ,
        UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm
          LinearShrinkageBench (linearShrinkageEst p) T := by
  rintro ⟨T, hT⟩
  exact (disproof_verbatim_elliptical_all_benchmarks hc hp hm hmM T).1.2 hT

/-! ### Section 6: Route B1 — Strict i.i.d. Scalar-Entry Noise Model (Bodnar-Parolya
Independent-Entries Regime) and Assouad Hypercube Disproof -/

/-- Squared step ratio `r2_n = (1 + 1 / M_n)^2` used for the i.i.d. scalar-entry model. -/
noncomputable def iidRatioSq (n : ℕ) : ℝ := (ellRatio n) ^ 2

lemma one_lt_iidRatioSq (n : ℕ) : 1 < iidRatioSq n := by
  unfold iidRatioSq
  have h1 : 1 < ellRatio n := one_lt_ellRatio n
  nlinarith

lemma iidRatioSq_pow_le_81 (n : ℕ) :
    (iidRatioSq n) ^ (2 * triGridSize n) ≤ 81 := by
  unfold iidRatioSq
  have h9 : (ellRatio n) ^ (2 * triGridSize n) ≤ 9 := ellRatio_pow_le_nine n
  have hnn : 0 ≤ (ellRatio n) ^ (2 * triGridSize n) :=
    pow_nonneg (lt_trans zero_lt_one (one_lt_ellRatio n)).le _
  calc ((ellRatio n) ^ 2) ^ (2 * triGridSize n)
      = ((ellRatio n) ^ (2 * triGridSize n)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ 9 ^ 2 := by nlinarith
    _ = 81 := by norm_num

/-- Single scalar-entry probability weight on `Fin (2 * M_n) × Bool`. -/
noncomputable def iidScalarProb (n : ℕ) (x : Fin (2 * triGridSize n) × Bool) : ℝ :=
  triWeight₀ (triGridSize n) x.1 * (2 : ℝ)⁻¹

lemma iidScalarProb_nonneg (n : ℕ) (x : Fin (2 * triGridSize n) × Bool) :
    0 ≤ iidScalarProb n x :=
  mul_nonneg (triWeight₀_nonneg (triGridSize_ge_one n) x.1) (by positivity)

lemma sum_iidScalarProb (n : ℕ) :
    ∑ x : Fin (2 * triGridSize n) × Bool, iidScalarProb n x = 1 := by
  rw [Fintype.sum_prod_type]
  unfold iidScalarProb
  simp_rw [← Finset.mul_sum, sum_rademacher_prob, mul_one]
  exact sum_triWeight₀_eq_one (triGridSize_ge_one n)

/-- Single scalar entry random variable `z(k, b) = √(triScale M_n r2_n k) * signVal b`. -/
noncomputable def iidScalarVal (n : ℕ) (x : Fin (2 * triGridSize n) × Bool) : ℝ :=
  Real.sqrt (triScale (triGridSize n) (iidRatioSq n) x.1) * signVal x.2

lemma expect_iidScalarVal (n : ℕ) :
    finExpect (iidScalarProb n) (iidScalarVal n) = 0 := by
  unfold finExpect iidScalarProb iidScalarVal
  rw [Fintype.sum_prod_type]
  have hfact : ∀ k : Fin (2 * triGridSize n),
      ∑ b : Bool, triWeight₀ (triGridSize n) k * (2 : ℝ)⁻¹ *
        (Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) * signVal b) =
      (triWeight₀ (triGridSize n) k * Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k)) *
        (∑ b : Bool, (2 : ℝ)⁻¹ * signVal b) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hfact, sum_rademacher_signVal, mul_zero, Finset.sum_const_zero]

lemma expect_iidScalarVal_sq (n : ℕ) :
    finExpect (iidScalarProb n) (fun x => iidScalarVal n x * iidScalarVal n x) = 1 := by
  unfold finExpect iidScalarProb iidScalarVal
  rw [Fintype.sum_prod_type]
  have hfact : ∀ k : Fin (2 * triGridSize n),
      ∑ b : Bool, triWeight₀ (triGridSize n) k * (2 : ℝ)⁻¹ *
        ((Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) * signVal b) *
         (Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) * signVal b)) =
      triWeight₀ (triGridSize n) k * triScale (triGridSize n) (iidRatioSq n) k := by
    intro k
    have hpos : 0 ≤ triScale (triGridSize n) (iidRatioSq n) k :=
      (triScale_pos (triGridSize_ge_one n) (one_lt_iidRatioSq n).le k).le
    have hsq : Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) *
        Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) =
        triScale (triGridSize n) (iidRatioSq n) k := Real.mul_self_sqrt hpos
    have hterm : ∀ b : Bool,
        triWeight₀ (triGridSize n) k * (2 : ℝ)⁻¹ *
          ((Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) * signVal b) *
           (Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) * signVal b)) =
        (triWeight₀ (triGridSize n) k * triScale (triGridSize n) (iidRatioSq n) k) *
          ((2 : ℝ)⁻¹ * (signVal b) ^ 2) := fun b => by
      calc triWeight₀ (triGridSize n) k * (2 : ℝ)⁻¹ *
              ((Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) * signVal b) *
               (Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) * signVal b))
          = triWeight₀ (triGridSize n) k * (2 : ℝ)⁻¹ *
              ((Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k) *
                Real.sqrt (triScale (triGridSize n) (iidRatioSq n) k)) * (signVal b) ^ 2) := by ring
        _ = (triWeight₀ (triGridSize n) k * triScale (triGridSize n) (iidRatioSq n) k) *
              ((2 : ℝ)⁻¹ * (signVal b) ^ 2) := by rw [hsq]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_rademacher_signVal_sq, mul_one]
  simp_rw [hfact]
  exact expect_triScale_eq_one (triGridSize_ge_one n) (one_lt_iidRatioSq n).le

lemma abs_iidScalarVal_le_nine (n : ℕ) (x : Fin (2 * triGridSize n) × Bool) :
    |iidScalarVal n x| ≤ 9 := by
  unfold iidScalarVal
  rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hle81 : triScale (triGridSize n) (iidRatioSq n) x.1 ≤ 81 :=
    le_trans (triScale_le_pow (triGridSize_ge_one n) (one_lt_iidRatioSq n).le _)
      (iidRatioSq_pow_le_81 n)
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
  exact Real.sqrt_le_sqrt (by norm_num; exact hle81)

/-- Vector probability weight for one observation `Fin (p n) → (Fin (2 * M_n) × Bool)` with
i.i.d. coordinates. -/
noncomputable def iidVecProb (p : ℕ → ℕ) (n : ℕ)
    (v : Fin (p n) → (Fin (2 * triGridSize n) × Bool)) : ℝ :=
  ∏ j : Fin (p n), iidScalarProb n (v j)

lemma iidVecProb_nonneg (p : ℕ → ℕ) (n : ℕ)
    (v : Fin (p n) → (Fin (2 * triGridSize n) × Bool)) :
    0 ≤ iidVecProb p n v :=
  Finset.prod_nonneg fun j _ => iidScalarProb_nonneg n (v j)

lemma sum_iidVecProb (p : ℕ → ℕ) (n : ℕ) :
    ∑ v : Fin (p n) → (Fin (2 * triGridSize n) × Bool), iidVecProb p n v = 1 :=
  sum_prod_weights_eq_one (fun _ => iidScalarProb n) (fun _ => sum_iidScalarProb n)

/-- Tightened noise model `iidEntryNoiseModel p` with **mutually independent scalar entries**
across BOTH observations `i ∈ Fin n` AND coordinates `j ∈ Fin (p n)` (satisfying Bodnar-Parolya's
strengthened independent-entries assumption (A2)), zero mean, identity covariance, and uniform
`L^∞` bound `|(Z_{i,n})_j| ≤ 9`. -/
noncomputable def iidEntryNoiseModel (p : ℕ → ℕ) : NoiseModel p where
  Ω n := Fin n → Fin (p n) → (Fin (2 * triGridSize n) × Bool)
  instFin n := inferInstance
  prob n ω := ∏ i : Fin n, iidVecProb p n (ω i)
  prob_nonneg n ω := Finset.prod_nonneg fun i _ => iidVecProb_nonneg p n (ω i)
  sum_prob n := sum_prod_weights_eq_one (fun _ => iidVecProb p n) (fun _ => sum_iidVecProb p n)
  Z n i ω j := iidScalarVal n (ω i j)
  indep_Z n := finMutuallyIndep_pi (fun _ => iidVecProb p n) (fun _ => sum_iidVecProb p n)
    (fun _ v j => iidScalarVal n (v j))
  mean_zero n i j := by
    rw [finExpect_pi_coord (fun _ : Fin n => iidVecProb p n) (fun _ => sum_iidVecProb p n) i
      (fun v => iidScalarVal n (v j))]
    exact (finExpect_pi_coord (fun _ : Fin (p n) => iidScalarProb n)
      (fun _ => sum_iidScalarProb n) j (iidScalarVal n)).trans (expect_iidScalarVal n)
  cov_eq_id n i j k := by
    rw [finExpect_pi_coord (fun _ : Fin n => iidVecProb p n) (fun _ => sum_iidVecProb p n) i
      (fun v => iidScalarVal n (v j) * iidScalarVal n (v k))]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      exact (finExpect_pi_coord (fun _ : Fin (p n) => iidScalarProb n)
        (fun _ => sum_iidScalarProb n) j (fun x => iidScalarVal n x * iidScalarVal n x)).trans
        (expect_iidScalarVal_sq n)
    · simp only [hjk, ↓reduceIte]
      unfold iidVecProb
      rw [finExpect_pi_mul_distinct (fun _ : Fin (p n) => iidScalarProb n)
        (fun _ => sum_iidScalarProb n) hjk (iidScalarVal n) (iidScalarVal n),
        expect_iidScalarVal n, zero_mul]
  moment_bound := by
    refine ⟨9 ^ 6, fun n i j => ?_⟩
    refine finExpect_le_const
      (fun ω => Finset.prod_nonneg fun r _ => iidVecProb_nonneg p n (ω r))
      (sum_prod_weights_eq_one (fun _ => iidVecProb p n) (fun _ => sum_iidVecProb p n))
      fun ω => pow_le_pow_left₀ (abs_nonneg _) (abs_iidScalarVal_le_nine n (ω i j)) 6

/-- Certification that ALL `n * p_n` scalar entries `(Z_{i,n})_j` of `iidEntryNoiseModel p` are
jointly mutually independent across `(i, j) : Fin n × Fin (p n)`. -/
theorem iidEntryNoiseModel_indep_entries (p : ℕ → ℕ) (n : ℕ) :
    FinMutuallyIndep ((iidEntryNoiseModel p).prob n)
      (fun (ij : Fin n × Fin (p n)) ω => (iidEntryNoiseModel p).Z n ij.1 ω ij.2) := by
  -- Transport `finMutuallyIndep_pi` across `Equiv.curry : (Fin n × Fin (p n) → α) ≃ (Fin n → Fin
  -- (p n) → α)`.
  let e : (Fin n × Fin (p n) → (Fin (2 * triGridSize n) × Bool)) ≃ (iidEntryNoiseModel p).Ω n :=
    Equiv.curry (Fin n) (Fin (p n)) (Fin (2 * triGridSize n) × Bool)
  have hprob : ∀ u : Fin n × Fin (p n) → (Fin (2 * triGridSize n) × Bool),
      (iidEntryNoiseModel p).prob n (e u) = ∏ ij : Fin n × Fin (p n), iidScalarProb n (u ij) := by
    intro u
    change ∏ i : Fin n, ∏ j : Fin (p n), iidScalarProb n (u (i, j)) = _
    exact (Fintype.prod_prod_type (fun ij : Fin n × Fin (p n) => iidScalarProb n (u ij))).symm
  have hind := finMutuallyIndep_pi (fun (_ : Fin n × Fin (p n)) => iidScalarProb n)
    (fun _ => sum_iidScalarProb n) (fun (_ : Fin n × Fin (p n)) => iidScalarVal n)
  intro P _
  rw [← Equiv.sum_comp e]
  have h1 : ∀ ij : Fin n × Fin (p n),
      (∑ ω : (iidEntryNoiseModel p).Ω n,
        if P ij ((iidEntryNoiseModel p).Z n ij.1 ω ij.2) then (iidEntryNoiseModel p).prob n ω else
          0) =
      ∑ u : Fin n × Fin (p n) → (Fin (2 * triGridSize n) × Bool),
        if P ij (iidScalarVal n (u ij)) then ∏ q, iidScalarProb n (u q) else 0 := by
    intro ij
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hprob u]
    rfl
  simp_rw [h1]
  have hlhs : (∑ u : Fin n × Fin (p n) → (Fin (2 * triGridSize n) × Bool),
        if ∀ ij : Fin n × Fin (p n), P ij ((iidEntryNoiseModel p).Z n ij.1 (e u) ij.2)
        then (iidEntryNoiseModel p).prob n (e u) else 0) =
      ∑ u : Fin n × Fin (p n) → (Fin (2 * triGridSize n) × Bool),
        if ∀ ij : Fin n × Fin (p n), P ij (iidScalarVal n (u ij))
        then ∏ q, iidScalarProb n (u q) else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hprob u]
    rfl
  rw [hlhs]
  exact hind P

/-- Uniform `L^∞` bound for `iidEntryNoiseModel p`: every entry satisfies `|(Z_{i,n})_j| ≤ 9`. -/
lemma iidEntryNoiseModel_Linf_bound (p : ℕ → ℕ) (n : ℕ) (i : Fin n) (j : Fin (p n))
    (ω : (iidEntryNoiseModel p).Ω n) :
    |(iidEntryNoiseModel p).Z n i ω j| ≤ 9 :=
  abs_iidScalarVal_le_nine n (ω i j)


end SolveAll.MoorePenroseUniformRiskDominance

end

end Papers.moore_penrose_risk
