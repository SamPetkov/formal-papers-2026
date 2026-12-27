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

public import Papers.moore_penrose_risk.Part03

/-!
# Counterexamples to Uniform Frobenius Risk Dominance for Transformed Moore–Penrose Precision
Estimators (Main Theorems)

Part 4 of 4 of the Lean 4 formalization of Hexagon `2612.01043v1`.
-/

namespace Papers.moore_penrose_risk

@[expose] public section

namespace SolveAll.MoorePenroseUniformRiskDominance
open scoped BigOperators Matrix ENNReal NNReal
open Matrix Filter Topology

/-- Hypercube pairing identity: averaging over `σ : Fin p → Bool` equals half the average of
`g (Function.update σ k false) + g (Function.update σ k true)`. -/
lemma sum_bool_update_pair {p : ℕ} (k : Fin p) (g : (Fin p → Bool) → ℝ) :
    ∑ σ : Fin p → Bool, g σ =
    (1 / 2 : ℝ) * ∑ σ : Fin p →
      Bool, (g (Function.update σ k false) + g (Function.update σ k true)) := by
  let flip : (Fin p → Bool) ≃ (Fin p → Bool) :=
    { toFun := fun σ => Function.update σ k (!(σ k))
      invFun := fun σ => Function.update σ k (!(σ k))
      left_inv := fun σ => by
        funext j; by_cases h : j = k
        · subst h; simp
        · simp [Function.update_of_ne h]
      right_inv := fun σ => by
        funext j; by_cases h : j = k
        · subst h; simp
        · simp [Function.update_of_ne h] }
  have htwice : (2 : ℝ) * ∑ σ : Fin p → Bool, g σ =
      ∑ σ : Fin p → Bool, (g (Function.update σ k false) + g (Function.update σ k true)) := by
    have h1 : ∑ σ : Fin p → Bool, g σ = ∑ σ : Fin p → Bool, g (flip σ) :=
      (Equiv.sum_comp flip g).symm
    have hpair : ∀ σ : Fin p → Bool,
        g σ + g (flip σ) = g (Function.update σ k false) + g (Function.update σ k true) := by
      intro σ
      cases hσk : σ k with
      | false =>
        have hf : Function.update σ k false = σ := by
          funext j; by_cases h : j = k
          · subst h; simp [hσk]
          · simp [Function.update_of_ne h]
        have ht : flip σ = Function.update σ k true := by simp [flip, hσk]
        rw [hf, ht]
      | true =>
        have ht : Function.update σ k true = σ := by
          funext j; by_cases h : j = k
          · subst h; simp [hσk]
          · simp [Function.update_of_ne h]
        have hf : flip σ = Function.update σ k false := by simp [flip, hσk]
        rw [ht, hf, add_comm]
    calc (2 : ℝ) * ∑ σ : Fin p → Bool, g σ
        = (∑ σ : Fin p → Bool, g σ) + (∑ σ : Fin p → Bool, g (flip σ)) := by rw [← h1]; ring
      _ = ∑ σ : Fin p → Bool, (g σ + g (flip σ)) := (Finset.sum_add_distrib).symm
      _ = ∑ σ : Fin p → Bool, (g (Function.update σ k false) + g (Function.update σ k true)) :=
          Finset.sum_congr rfl fun σ _ => hpair σ
  linarith

/-- Finite pigeonhole / averaging principle: if a probability-weighted average is `≥ L`,
at least one point achieves `≥ L`. -/
lemma exists_ge_of_finExpect_ge {α : Type*} [Fintype α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1)
    {g : α → ℝ} {L : ℝ} (havg : L ≤ finExpect w g) :
    ∃ a : α, L ≤ g a := by
  by_contra h
  push Not at h
  have hlt : finExpect w g < L := by
    unfold finExpect
    -- Some `a₀` has `w a₀ > 0` since `∑ w = 1`.
    have hex : ∃ a₀ : α, 0 < w a₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a : α, w a ≤ 0 := Finset.sum_nonpos fun a _ => hall a
      linarith
    obtain ⟨a₀, ha₀⟩ := hex
    have hstrict : ∑ a : α, w a * g a < ∑ a : α, w a * L :=
      Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (h a).le (hw a))
        ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (h a₀) ha₀⟩
    rwa [← Finset.sum_mul, hsum, one_mul] at hstrict
  linarith

/-- Diagonal hypercube covariance matrices for Route B1:
`d_σ(j) = if σ j then s₀ * r_n else s₀ / r_n`, where `s₀ = (m + M_hi) / 2`. -/
noncomputable def hypercubeDiag (m M_hi : ℝ) (p : ℕ → ℕ) (n : ℕ)
    (σ : Fin (p n) → Bool) (j : Fin (p n)) : ℝ :=
  if σ j then ((m + M_hi) / 2) * ellRatio n else ((m + M_hi) / 2) / ellRatio n

/-- Auxiliary definition `hypercubeCov`. -/
noncomputable def hypercubeCov (m M_hi : ℝ) (p : ℕ → ℕ) (n : ℕ)
    (σ : Fin (p n) → Bool) : Matrix (Fin (p n)) (Fin (p n)) ℝ :=
  Matrix.diagonal (hypercubeDiag m M_hi p n σ)

lemma hypercubeDiag_pos {m M_hi : ℝ} (hm : 0 < m) (hmM : m < M_hi) (p : ℕ → ℕ) (n : ℕ)
    (σ : Fin (p n) → Bool) (j : Fin (p n)) :
    0 < hypercubeDiag m M_hi p n σ j := by
  unfold hypercubeDiag
  have hs₀ : 0 < (m + M_hi) / 2 := by linarith
  have hr : 0 < ellRatio n := lt_trans zero_lt_one (one_lt_ellRatio n)
  split_ifs
  · exact mul_pos hs₀ hr
  · exact div_pos hs₀ hr

lemma hypercubeCov_isPosDef {m M_hi : ℝ} (hm : 0 < m) (hmM : m < M_hi) (p : ℕ → ℕ) (n : ℕ)
    (σ : Fin (p n) → Bool) :
    IsPosDef (hypercubeCov m M_hi p n σ) :=
  isPosDef_diagonal (hypercubeDiag_pos hm hmM p n σ)

/-- Exact non-asymptotic Assouad hypercube lower bound for `iidEntryNoiseModel p`:
for EVERY `n ≥ 1`, EVERY `0 < m < M_hi`, and EVERY estimator `Est`, there exists a corner
`σ₀ : Fin (p n) → Bool` of the diagonal hypercube such that
`R_n(Est; hypercubeCov m M_hi p n σ₀) ≥ p_n / ((triGridSize n + 1)^2 * (m + M_hi)^2)`. -/
theorem iid_entry_nonasymptotic_assouad_bound (p : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    {m M_hi : ℝ} (hm : 0 < m) (hmM : m < M_hi)
    (Est : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    ∃ σ₀ : Fin (p n) → Bool,
      (p n : ℝ) / (((triGridSize n : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2) ≤
      frobRisk (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₀)
        (hypercubeCov_isPosDef hm hmM p n σ₀) Est := by
  set M := triGridSize n
  set r := ellRatio n
  set r2 := iidRatioSq n
  set s₀ : ℝ := (m + M_hi) / 2
  set vminus : ℝ := s₀ / r
  set vplus : ℝ := s₀ * r
  have hM1 : 1 ≤ M := triGridSize_ge_one n
  have hr1 : 1 < r := one_lt_ellRatio n
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have hr2_gt1 : 1 < r2 := one_lt_iidRatioSq n
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; linarith
  have hvm_pos : 0 < vminus := div_pos hs₀_pos hr_pos
  have hvp_pos : 0 < vplus := mul_pos hs₀_pos hr_pos
  have hv_ratio : vplus = vminus * r2 := by
    dsimp only [vplus, vminus, r2, iidRatioSq, r]
    field_simp [hr_pos.ne']
  -- Step 1: Coordinate-k Le Cam lower bound for a fixed `σ` and fixed `k : Fin (p n)`.
  have hcoord_leCam : ∀ (k : Fin (p n)) (σ : Fin (p n) → Bool),
      (1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2 ≤
      finExpect ((iidEntryNoiseModel p).prob n)
        (fun ω =>
          (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n (Function.update σ k false))
            (hypercubeCov_isPosDef hm hmM p n _) ω) k k - vminus⁻¹) ^ 2) +
      finExpect ((iidEntryNoiseModel p).prob n)
        (fun ω =>
          (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n (Function.update σ k true))
            (hypercubeCov_isPosDef hm hmM p n _) ω) k k - vplus⁻¹) ^ 2) := by
    intro k σ
    set σ₀ := Function.update σ k false
    set σ₁ := Function.update σ k true
    -- Equivalence splitting `ω : Fin n → Fin (p n) → (Fin (2 * M) × Bool)` into:
    --   `ks_k : Fin n → Fin (2 * M)` (scales at coord `k`),
    --   `bs_k : Fin n → Bool` (signs at coord `k`),
    --   `rest : {j : Fin (p n) // j ≠ k} → Fin n → (Fin (2 * M) × Bool)` (all other coords).
    let eCoord :
        ((Fin n → Fin (2 * M)) × ((Fin n → Bool) ×
          ({ j : Fin (p n) // j ≠ k } → Fin n → (Fin (2 * M) × Bool)))) ≃
        (iidEntryNoiseModel p).Ω n :=
      { toFun := fun q i j =>
          if h : j = k then (q.1 i, q.2.1 i) else q.2.2 ⟨j, h⟩ i
        invFun := fun ω =>
          (fun i => (ω i k).1, (fun i => (ω i k).2, fun j i => ω i j.val))
        left_inv := fun ⟨ks_k, bs_k, rest⟩ =>
          Prod.ext (funext fun i => by simp)
            (Prod.ext (funext fun i => by simp)
              (funext fun j => funext fun i => by simp [j.property]))
        right_inv := fun ω => by
          funext i j
          by_cases h : j = k
          · subst h; simp
          · simp [h] }
    -- Weight of the nuisance block `(bs_k, rest)`:
    let wNuis : ((Fin n → Bool) ×
        ({ j : Fin (p n) // j ≠ k } → Fin n → (Fin (2 * M) × Bool))) → ℝ :=
      fun nu => (∏ _i : Fin n, (2 : ℝ)⁻¹) *
        ∏ j : { j : Fin (p n) // j ≠ k }, ∏ i : Fin n, iidScalarProb n (nu.2 j i)
    have hwNuis_nn : ∀ nu, 0 ≤ wNuis nu := fun nu =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => iidScalarProb_nonneg n _)
    have hwNuis_sum : ∑ nu, wNuis nu = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∑ _bs : Fin n → Bool, ∏ _i : Fin n, (2 : ℝ)⁻¹ = 1 :=
        sum_prod_weights_eq_one (fun (_ : Fin n) (_ : Bool) => (2 : ℝ)⁻¹)
          (fun _ => sum_rademacher_prob)
      have h2 : ∑ rest : { j : Fin (p n) // j ≠ k } → Fin n → (Fin (2 * M) × Bool),
          ∏ j : { j : Fin (p n) // j ≠ k }, ∏ i : Fin n, iidScalarProb n (rest j i) = 1 :=
        sum_prod_weights_eq_one
          (fun (_ : { j : Fin (p n) // j ≠ k }) (col : Fin n → (Fin (2 * M) × Bool)) =>
            ∏ i : Fin n, iidScalarProb n (col i))
          (fun _ =>
            sum_prod_weights_eq_one (fun _ => iidScalarProb n) (fun _ => sum_iidScalarProb n))
      have hrow : ∀ _bs : Fin n → Bool,
          ∑ rest : { j : Fin (p n) // j ≠ k } → Fin n → (Fin (2 * M) × Bool),
            wNuis (_bs, rest) = ∏ _i : Fin n, (2 : ℝ)⁻¹ := fun _ => by
        dsimp only [wNuis]
        rw [← Finset.mul_sum, h2, mul_one]
      simp_rw [hrow]
      exact h1
    have heCoord_eq : ∀ ks_k nu i, eCoord (ks_k, nu) i k = (ks_k i, nu.1 i) :=
      fun _ _ _ => dite_eq_left rfl
    have heCoord_ne : ∀ ks_k nu i j (h : j ≠ k), eCoord (ks_k, nu) i j = nu.2 ⟨j, h⟩ i :=
      fun _ _ _ _ h => dite_eq_right h
    have hprob_split : ∀ ks_k nu,
        (iidEntryNoiseModel p).prob n (eCoord (ks_k, nu)) =
        (∏ i : Fin n, triWeight₀ M (ks_k i)) * wNuis nu := by
      intro ks_k nu
      change ∏ i : Fin n, ∏ j : Fin (p n), iidScalarProb n (eCoord (ks_k, nu) i j) = _
      rw [Finset.prod_comm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk_term : ∏ i : Fin n, iidScalarProb n (eCoord (ks_k, nu) i k) =
          (∏ i : Fin n, triWeight₀ M (ks_k i)) * (∏ _i : Fin n, (2 : ℝ)⁻¹) := by
        have hpt : ∀ i : Fin n, iidScalarProb n (eCoord (ks_k, nu) i k) =
            triWeight₀ M (ks_k i) * (2 : ℝ)⁻¹ := fun i => by
          rw [heCoord_eq]; simp [iidScalarProb, M]
        simp_rw [hpt]
        exact Finset.prod_mul_distrib
      have hrest_term :
          ∏ j ∈ Finset.univ.erase k, ∏ i : Fin n, iidScalarProb n (eCoord (ks_k, nu) i j) =
          ∏ j : { j : Fin (p n) // j ≠ k }, ∏ i : Fin n, iidScalarProb n (nu.2 j i) := by
        refine Finset.prod_bij (fun j hj =>
          (⟨j, Finset.ne_of_mem_erase hj⟩ : { j : Fin (p n) // j ≠ k }))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => congrArg Subtype.val hab)
          (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => ?_)
        have hne : j ≠ k := Finset.ne_of_mem_erase hj
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [heCoord_ne _ _ _ _ hne]
      rw [hk_term, hrest_term]
      dsimp only [wNuis]
      ring
    -- Parametrized observation map `psi nu exps` depending on `k`-th coordinate exponents `exps :
    -- Fin n → ℕ`.
    let psi : ((Fin n → Bool) × ({ j : Fin (p n) // j ≠ k } → Fin n → (Fin (2 * M) × Bool))) →
        (Fin n → ℕ) → (Fin n → (Fin (p n) → ℝ)) :=
      fun nu exps i j =>
        if h : j = k then
          Real.sqrt (vminus * (r2 ^ (exps i) / triScaleNorm M r2)) * signVal (nu.1 i)
        else
          Real.sqrt (hypercubeDiag m M_hi p n σ j) * iidScalarVal n (nu.2 ⟨j, h⟩ i)
    have hobs_sig₀ : ∀ ks_k nu,
        obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₀)
          (hypercubeCov_isPosDef hm hmM p n σ₀) (eCoord (ks_k, nu)) =
        psi nu (fun i => (ks_k i).val) := by
      intro ks_k nu
      funext i j
      unfold obs psi hypercubeCov
      rw [posDefSqrt_diagonal (hypercubeDiag_pos hm hmM p n σ₀)
        (hypercubeCov_isPosDef hm hmM p n σ₀), Matrix.mulVec_diagonal]
      by_cases h : j = k
      · subst h
        simp only [↓reduceDIte]
        have hd : hypercubeDiag m M_hi p n σ₀ j = vminus := by
          simp [hypercubeDiag, σ₀, vminus, s₀, r]
        rw [hd]
        have hZ : (iidEntryNoiseModel p).Z n i (eCoord (ks_k, nu)) j =
            Real.sqrt (triScale M r2 (ks_k i)) * signVal (nu.1 i) := by
          change iidScalarVal n (eCoord (ks_k, nu) i j) = _
          rw [heCoord_eq]; simp [iidScalarVal, M, r2]
        rw [hZ, ← mul_assoc, ← Real.sqrt_mul hvm_pos.le]
        rfl
      · simp only [h, ↓reduceDIte]
        have hd : hypercubeDiag m M_hi p n σ₀ j = hypercubeDiag m M_hi p n σ j := by
          simp [hypercubeDiag, σ₀, Function.update_of_ne h]
        rw [hd]
        change Real.sqrt (hypercubeDiag m M_hi p n σ j) *
          iidScalarVal n (eCoord (ks_k, nu) i j) = _
        rw [heCoord_ne _ _ _ _ h]
    have hobs_sig₁ : ∀ ks_k nu,
        obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₁)
          (hypercubeCov_isPosDef hm hmM p n σ₁) (eCoord (ks_k, nu)) =
        psi nu (fun i => (ks_k i).val + 1) := by
      intro ks_k nu
      funext i j
      unfold obs psi hypercubeCov
      rw [posDefSqrt_diagonal (hypercubeDiag_pos hm hmM p n σ₁)
        (hypercubeCov_isPosDef hm hmM p n σ₁), Matrix.mulVec_diagonal]
      by_cases h : j = k
      · subst h
        simp only [↓reduceDIte]
        have hd : hypercubeDiag m M_hi p n σ₁ j = vplus := by
          simp [hypercubeDiag, σ₁, vplus, s₀, r]
        rw [hd]
        have hZ : (iidEntryNoiseModel p).Z n i (eCoord (ks_k, nu)) j =
            Real.sqrt (triScale M r2 (ks_k i)) * signVal (nu.1 i) := by
          change iidScalarVal n (eCoord (ks_k, nu) i j) = _
          rw [heCoord_eq]; simp [iidScalarVal, M, r2]
        rw [hZ, ← mul_assoc, ← Real.sqrt_mul hvp_pos.le, hv_ratio, mul_assoc,
          mul_triScale_eq r2 (ks_k i)]
      · simp only [h, ↓reduceDIte]
        have hd : hypercubeDiag m M_hi p n σ₁ j = hypercubeDiag m M_hi p n σ j := by
          simp [hypercubeDiag, σ₁, Function.update_of_ne h]
        rw [hd]
        change Real.sqrt (hypercubeDiag m M_hi p n σ j) *
          iidScalarVal n (eCoord (ks_k, nu) i j) = _
        rw [heCoord_ne _ _ _ _ h]
    -- Rewrite both coordinate-`k` expectations via `eCoord` and `sum_pi_triWeight₀_shift`.
    have hE₀ :
        finExpect ((iidEntryNoiseModel p).prob n)
          (fun ω => (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₀)
            (hypercubeCov_isPosDef hm hmM p n σ₀) ω) k k - vminus⁻¹) ^ 2) =
        ∑ nu, wNuis nu *
          finExpect (fun ks_k : Fin n → Fin (2 * M) => ∏ i, triWeight₀ M (ks_k i))
            (fun ks_k => (Est (psi nu (fun i => (ks_k i).val)) k k - vminus⁻¹) ^ 2) := by
      unfold finExpect
      rw [← Equiv.sum_comp eCoord, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun nu _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ks_k _ => ?_
      dsimp only
      rw [hprob_split, hobs_sig₀]
      ring
    have hE₁ :
        finExpect ((iidEntryNoiseModel p).prob n)
          (fun ω => (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₁)
            (hypercubeCov_isPosDef hm hmM p n σ₁) ω) k k - vplus⁻¹) ^ 2) =
        ∑ nu, wNuis nu *
          finExpect (fun ks_k : Fin n → Fin (2 * M) => ∏ i, triWeight₁ M (ks_k i))
            (fun ks_k => (Est (psi nu (fun i => (ks_k i).val)) k k - vplus⁻¹) ^ 2) := by
      unfold finExpect
      rw [← Equiv.sum_comp eCoord, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun nu _ => ?_
      have hinner : ∑ ks_k : Fin n → Fin (2 * M),
          (iidEntryNoiseModel p).prob n (eCoord (ks_k, nu)) *
            (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₁)
              (hypercubeCov_isPosDef hm hmM p n σ₁) (eCoord (ks_k, nu))) k k - vplus⁻¹) ^ 2 =
          wNuis nu * ∑ ks_k : Fin n → Fin (2 * M),
            (∏ i, triWeight₀ M (ks_k i)) *
              (Est (psi nu (fun i => (ks_k i).val + 1)) k k - vplus⁻¹) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ks_k _ => ?_
        rw [hprob_split, hobs_sig₁]
        ring
      rw [hinner, sum_pi_triWeight₀_shift (fun exps => (Est (psi nu exps) k k - vplus⁻¹) ^ 2)]
    -- Apply scalar 2-point Le Cam inside each `nu`.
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
    rw [hE₀, hE₁, ← Finset.sum_add_distrib]
    have hnu_bound : ∀ nu,
        (1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2 ≤
        finExpect (fun ks_k : Fin n → Fin (2 * M) => ∏ i, triWeight₀ M (ks_k i))
          (fun ks_k => (Est (psi nu (fun i => (ks_k i).val)) k k - vminus⁻¹) ^ 2) +
        finExpect (fun ks_k : Fin n → Fin (2 * M) => ∏ i, triWeight₁ M (ks_k i))
          (fun ks_k => (Est (psi nu (fun i => (ks_k i).val)) k k - vplus⁻¹) ^ 2) := by
      intro nu
      have hlc := leCam_sq_lower_bound hp₀_nn hp₁_nn hs₀_1 hs₁_1
        (fun ks_k => Est (psi nu (fun i => (ks_k i).val)) k k) vminus⁻¹ vplus⁻¹
      calc (1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2
          = (1 / 2 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2 * (1 / 4 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2 *
            (∑ ks : Fin n → Fin (2 * M),
              Real.sqrt ((∏ i, triWeight₀ M (ks i)) * (∏ i, triWeight₁ M (ks i)))) ^ 2 :=
            mul_le_mul_of_nonneg_left hbhat (by positivity)
        _ ≤ _ := hlc
    have hsum_nu := Finset.sum_le_sum (s := Finset.univ) fun nu _ =>
      mul_le_mul_of_nonneg_left (hnu_bound nu) (hwNuis_nn nu)
    simp_rw [mul_add] at hsum_nu
    rw [← Finset.sum_mul, hwNuis_sum, one_mul] at hsum_nu
    exact hsum_nu
  -- Step 2: Average `frobRisk` uniformly over `σ : Fin (p n) → Bool` and drop off-diagonal entries.
  have hdiag_drop : ∀ σ : Fin (p n) → Bool,
      ∑ k : Fin (p n), finExpect ((iidEntryNoiseModel p).prob n)
        (fun ω =>
          (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
            (hypercubeCov_isPosDef hm hmM p n σ) ω) k k - (hypercubeDiag m M_hi p n σ k)⁻¹) ^ 2) ≤
      frobRisk (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
        (hypercubeCov_isPosDef hm hmM p n σ) Est := by
    intro σ
    unfold frobRisk finExpect
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ((iidEntryNoiseModel p).prob_nonneg n ω)
    have hinv : (hypercubeCov m M_hi p n σ)⁻¹ =
        Matrix.diagonal (fun k => (hypercubeDiag m M_hi p n σ k)⁻¹) :=
      inv_diagonal fun k => (hypercubeDiag_pos hm hmM p n σ k).ne'
    have hsub_diag : ∀ k : Fin (p n),
        (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
          (hypercubeCov_isPosDef hm hmM p n σ) ω) - (hypercubeCov m M_hi p n σ)⁻¹) k k =
        Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
          (hypercubeCov_isPosDef hm hmM p n σ) ω) k k - (hypercubeDiag m M_hi p n σ k)⁻¹ := by
      intro k
      rw [Matrix.sub_apply, hinv, Matrix.diagonal_apply_eq]
    have hsum_eq :
        ∑ k : Fin (p n),
          (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
            (hypercubeCov_isPosDef hm hmM p n σ) ω) k k - (hypercubeDiag m M_hi p n σ k)⁻¹) ^ 2 =
        ∑ k : Fin (p n),
          ((Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
            (hypercubeCov_isPosDef hm hmM p n σ) ω) - (hypercubeCov m M_hi p n σ)⁻¹) k k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [hsub_diag k]
    rw [hsum_eq]
    exact sum_diag_sq_le_frobSq _
  -- Step 3: Average over `σ : Fin (p n) → Bool` with uniform weight `rademacherVecProb (p n)`.
  have havg_ge : (p n : ℝ) * ((1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2) ≤
      finExpect (rademacherVecProb (p n))
        (fun σ => frobRisk (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
          (hypercubeCov_isPosDef hm hmM p n σ) Est) := by
    have h1 : finExpect (rademacherVecProb (p n))
        (fun σ => ∑ k : Fin (p n), finExpect ((iidEntryNoiseModel p).prob n)
          (fun ω =>
            (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
              (hypercubeCov_isPosDef hm hmM p n σ) ω) k k -
                (hypercubeDiag m M_hi p n σ k)⁻¹) ^ 2)) ≤
        finExpect (rademacherVecProb (p n))
          (fun σ => frobRisk (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ)
            (hypercubeCov_isPosDef hm hmM p n σ) Est) :=
      Finset.sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (hdiag_drop σ) (by unfold rademacherVecProb; positivity)
    refine le_trans ?_ h1
    unfold finExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hconst : (p n : ℝ) * ((1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2) =
        ∑ _k : Fin (p n), ((1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2) := by
      simp
    rw [hconst]
    refine Finset.sum_le_sum fun k _ => ?_
    have hrad_const : ∀ σ : Fin (p n) → Bool, rademacherVecProb (p n) σ = (2 : ℝ)⁻¹ ^ (p n) :=
      fun _ => rfl
    simp_rw [hrad_const, ← Finset.mul_sum]
    rw [sum_bool_update_pair k]
    have hinner_ge : ∀ σ : Fin (p n) → Bool,
        (1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2 ≤
        finExpect ((iidEntryNoiseModel p).prob n)
          (fun ω =>
            (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n (Function.update σ k false))
              (hypercubeCov_isPosDef hm hmM p n _) ω) k k -
              (hypercubeDiag m M_hi p n (Function.update σ k false) k)⁻¹) ^ 2) +
        finExpect ((iidEntryNoiseModel p).prob n)
          (fun ω =>
            (Est (obs (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n (Function.update σ k true))
              (hypercubeCov_isPosDef hm hmM p n _) ω) k k -
              (hypercubeDiag m M_hi p n (Function.update σ k true) k)⁻¹) ^ 2) := by
      intro σ
      have hf : hypercubeDiag m M_hi p n (Function.update σ k false) k = vminus := by
        simp [hypercubeDiag, vminus, s₀, r]
      have ht : hypercubeDiag m M_hi p n (Function.update σ k true) k = vplus := by
        simp [hypercubeDiag, vplus, s₀, r]
      rw [hf, ht]
      exact hcoord_leCam k σ
    have hsum_sig := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hinner_ge σ
    have hcard : (∑ _σ : Fin (p n) → Bool, ((1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2)) =
        (2 : ℝ) ^ (p n) * ((1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2) := by
      simp
    rw [hcard] at hsum_sig
    have hmul := mul_le_mul_of_nonneg_left hsum_sig (by
      positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (p n) * (1 / 2 : ℝ))
    have hcancel : (2 : ℝ)⁻¹ ^ (p n) * (1 / 2 : ℝ) *
      ((2 : ℝ) ^ (p n) * ((1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2)) =
        (1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2 := by
      have hp2 : (2 : ℝ)⁻¹ ^ (p n) * (2 : ℝ) ^ (p n) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      calc (2 : ℝ)⁻¹ ^ (p n) * (1 / 2 : ℝ) *
        ((2 : ℝ) ^ (p n) * ((1 / 8 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2))
          = ((2 : ℝ)⁻¹ ^ (p n) * (2 : ℝ) ^ (p n)) * ((1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2) := by
            ring
        _ = (1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2 := by rw [hp2, one_mul]
    rw [← mul_assoc]
    exact le_trans hcancel.ge hmul
  -- Step 4: Lower bound `(vminus⁻¹ - vplus⁻¹)^2 ≥ 16 / ((M + 1)^2 * (m + M_hi)^2)`.
  have hsep : (p n : ℝ) / (((M : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2) ≤
      (p n : ℝ) * ((1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hmM_pos : 0 < m + M_hi := by linarith
    have hdiff : vminus⁻¹ - vplus⁻¹ =
      2 * (2 * (M : ℝ) + 1) / ((M : ℝ) * ((M : ℝ) + 1) * (m + M_hi)) := by
      change ((m + M_hi) / 2 / (1 + (M : ℝ)⁻¹))⁻¹ - ((m + M_hi) / 2 * (1 + (M : ℝ)⁻¹))⁻¹ = _
      field_simp [hMpos.ne', hM1pos.ne', hmM_pos.ne']
      ring
    have hge_lin : 4 / (((M : ℝ) + 1) * (m + M_hi)) ≤ vminus⁻¹ - vplus⁻¹ := by
      rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hge_sq : 16 / (((M : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2) ≤ (vminus⁻¹ - vplus⁻¹) ^ 2 := by
      have h1 : (4 / (((M : ℝ) + 1) * (m + M_hi))) ^ 2 ≤ (vminus⁻¹ - vplus⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge_lin 2
      have h2 : (4 / (((M : ℝ) + 1) * (m + M_hi))) ^ 2 =
        16 / (((M : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2) := by
        rw [div_pow, mul_pow]; norm_num
      linarith
    calc (p n : ℝ) / (((M : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2)
        = (p n : ℝ) * ((1 / 16 : ℝ) * (16 / (((M : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2))) := by ring
      _ ≤ (p n : ℝ) * ((1 / 16 : ℝ) * (vminus⁻¹ - vplus⁻¹) ^ 2) := by
          gcongr
  -- Step 5: Pick a corner `σ₀` achieving at least the average.
  exact exists_ge_of_finExpect_ge
    (fun _ => by unfold rademacherVecProb; positivity)
    (sum_rademacherVecProb (p n))
    (le_trans hsep havg_ge)

/-- Helper: for `0 < m < M_hi`, eventually every corner of the diagonal hypercube lies in `[m,
M_hi]`. -/
lemma eventually_hypercube_inSpectralBounds {m M_hi : ℝ} (hm : 0 < m) (hmM : m < M_hi)
    (p : ℕ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : Fin (p n) →
      Bool, InSpectralBounds m M_hi (hypercubeCov m M_hi p n σ) := by
  have hlt1 : (m + M_hi) / 2 < M_hi := by linarith
  have hlt2 : m < (m + M_hi) / 2 := by linarith
  filter_upwards [eventually_mul_ellRatio_le hlt1, eventually_mul_ellRatio_le hlt2] with n h1 h2 σ
  unfold hypercubeCov
  refine inSpectralBounds_diagonal fun j => ?_
  unfold hypercubeDiag
  have hr : 1 < ellRatio n := one_lt_ellRatio n
  have hr_pos : 0 < ellRatio n := lt_trans zero_lt_one hr
  split_ifs
  · constructor
    · calc m ≤ (m + M_hi) / 2 := hlt2.le
        _ ≤ ((m + M_hi) / 2) * ellRatio n := le_mul_of_one_le_right (by linarith) hr.le
    · exact h1
  · constructor
    · exact (le_div_iff₀ hr_pos).mpr h2
    · exact le_trans (div_le_self (by linarith) hr.le) hlt1.le

/-- Helper: asymptotic limit of the Route B1 Assouad lower bound:
`(p n) / ((triGridSize n + 1)^2 * (m + M_hi)^2) → c / (4 * (m + M_hi)^2)`. -/
lemma tendsto_routeB1_lb {p : ℕ → ℕ} {c m M_hi : ℝ} (hm : 0 < m) (hmM : m < M_hi)
    (hp : Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n : ℕ => (p n : ℝ) / (((triGridSize n : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2))
      atTop (nhds (c / (4 * (m + M_hi) ^ 2))) := by
  have hmM_pos : 0 < m + M_hi := by linarith
  have hden : Tendsto (fun n : ℕ => (((triGridSize n : ℝ) + 1) ^ 2 / (n : ℝ)) * (m + M_hi) ^ 2)
      atTop (nhds (4 * (m + M_hi) ^ 2)) :=
    tendsto_triGridSize_succ_sq_div.mul tendsto_const_nhds
  have hden_ne : 4 * (m + M_hi) ^ 2 ≠ 0 := by positivity
  have hquot : Tendsto
      (fun n : ℕ => ((p n : ℝ) / (n : ℝ)) /
        ((((triGridSize n : ℝ) + 1) ^ 2 / (n : ℝ)) * (m + M_hi) ^ 2))
      atTop (nhds (c / (4 * (m + M_hi) ^ 2))) := hp.div hden hden_ne
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM1 : (0 : ℝ) < (triGridSize n : ℝ) + 1 := by positivity
  field_simp [hn_pos.ne', hmM_pos.ne', hM1.ne']

/-- **Route B1 Master Theorem (Tightened Independent-Entries Model vs. Unrestricted Measurable
`ℬ`)**:
Even when strengthening the data model beyond the verbatim SolveAll statement so that ALL `n * p_n`
scalar entries `(Z_{i,n})_j` are jointly mutually independent (`iidEntryNoiseModel_indep_entries`)
with zero mean, unit variance, and `|(Z_{i,n})_j| ≤ 9` deterministically:
for EVERY `c > 1`, EVERY `p_n / n → c`, EVERY `0 < m < M_hi`, and EVERY sequence `T_n`:
  - Against `ConstBench p` (hence against the unrestricted benchmark class of all measurable
    estimators), the worst-case excess Frobenius risk has
    `liminf ≥ c / (4 * (m + M_hi)^2) > 0` and `limsup ≥ c / (4 * (m + M_hi)^2) > 0`.
  - Consequently, uniform risk dominance is FALSE. -/
theorem disproof_iid_entries_unrestricted {p : ℕ → ℕ} {c m M_hi : ℝ}
    (hc : 1 < c) (hp : Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hm : 0 < m) (hmM : m < M_hi)
    (T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    ENNReal.ofReal (c / (4 * (m + M_hi) ^ 2)) ≤
      Filter.liminf (worstCaseRegret (iidEntryNoiseModel p) m M_hi hm
        (ConstBench p) (constEst p) T) atTop ∧
    ENNReal.ofReal (c / (4 * (m + M_hi) ^ 2)) ≤
      Filter.limsup (worstCaseRegret (iidEntryNoiseModel p) m M_hi hm
        (ConstBench p) (constEst p) T) atTop ∧
    ¬ UniformRiskDominates (iidEntryNoiseModel p) m M_hi hm
        (ConstBench p) (constEst p) T := by
  have hmM_pos : 0 < m + M_hi := by linarith
  have hL : 0 < c / (4 * (m + M_hi) ^ 2) := div_pos (lt_trans zero_lt_one hc) (by positivity)
  have hlb_lim := tendsto_routeB1_lb hm hmM hp
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((p n : ℝ) / (((triGridSize n : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2)) ≤
      worstCaseRegret (iidEntryNoiseModel p) m M_hi hm (ConstBench p) (constEst p) T n := by
    filter_upwards [eventually_ge_atTop 1, eventually_hypercube_inSpectralBounds hm hmM p]
      with n hn hspec
    let Est_n : (Fin n → (Fin (p n) → ℝ)) → Matrix (Fin (p n)) (Fin (p n)) ℝ :=
      fun X => T n (moorePenrose (sampleCov X))
    obtain ⟨σ₀, hσ₀⟩ := iid_entry_nonasymptotic_assouad_bound p hn hm hmM Est_n
    let seq : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ :=
      fun k => if h : k = n then h ▸ hypercubeCov m M_hi p n σ₀ else m • 1
    have hseq : InSpectralClass p m M_hi seq := fun k => by
      dsimp only [seq]
      split_ifs with h
      · subst h; exact hspec σ₀
      · exact inSpectralBounds_smul_one le_rfl hmM.le
    have hseq_n : seq n = hypercubeCov m M_hi p n σ₀ := by simp [seq]
    let b₀ : ConstBench p := fun k => if h : k = n then h ▸ (hypercubeCov m M_hi p n σ₀)⁻¹ else 0
    have hbench0 : frobRisk (iidEntryNoiseModel p) n (seq n) (inSpectralBounds_isPosDef hm (hseq n))
        (constEst p b₀ n) = 0 := by
      rw [frobRisk_congr_sig (iidEntryNoiseModel p) n hseq_n _
        (hypercubeCov_isPosDef hm hmM p n σ₀)]
      exact frobRisk_const_zero (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₀)
        (hypercubeCov_isPosDef hm hmM p n σ₀)
    have hT_eq :
      frobRisk (iidEntryNoiseModel p) n (seq n) (inSpectralBounds_isPosDef hm (hseq n)) Est_n =
        frobRisk (iidEntryNoiseModel p) n (hypercubeCov m M_hi p n σ₀)
          (hypercubeCov_isPosDef hm hmM p n σ₀) Est_n :=
      frobRisk_congr_sig (iidEntryNoiseModel p) n hseq_n _ _ Est_n
    unfold worstCaseRegret
    refine le_trans ?_ (le_iSup_of_le ⟨seq, hseq⟩ (le_iSup_of_le b₀ le_rfl))
    change ENNReal.ofReal ((p n : ℝ) / (((triGridSize n : ℝ) + 1) ^ 2 * (m + M_hi) ^ 2)) ≤
      ENNReal.ofReal
        (frobRisk (iidEntryNoiseModel p) n (seq n) (inSpectralBounds_isPosDef hm (hseq n)) Est_n -
         frobRisk (iidEntryNoiseModel p) n (seq n) (inSpectralBounds_isPosDef hm (hseq n))
           (constEst p b₀ n))
    rw [hT_eq, hbench0, sub_zero]
    exact ENNReal.ofReal_le_ofReal hσ₀
  exact not_uniformRiskDominates_of_tendsto_lower_bound (iidEntryNoiseModel p)
    m M_hi (c / (4 * (m + M_hi) ^ 2)) hm hL (ConstBench p) (constEst p) T _ hlb_lim hev

/-- **Master Combined Disproof (`SolveAll.MoorePenroseUniformRiskDominance.main_disproof`)**:
For EVERY aspect ratio `c ∈ (1, ∞)`, EVERY sequence `(p_n)` with `p_n / n → c`, and EVERY spectral
interval `0 < m < M_hi`:
  1. Under the verbatim SolveAll noise assumptions (realized by `ellipticalNoiseModel p`, with
     independent vectors, zero mean, identity covariance, and deterministic `L^∞` bound `≤ 3`),
     NO sequence `(T_n)` uniformly dominates canonical linear shrinkage `ℬ_lin`, strictly positive
     linear shrinkage `ℬ_lin⁺`, OR strictly positive scaled ridge `ℬ_ridge_scaled`; for every
     `(T_n)`,
     the worst-case excess Frobenius risk has `liminf ≥ c / (64 * m^2) > 0`.
  2. Under the strengthened Bodnar-Parolya independent-entries assumption (realized by
     `iidEntryNoiseModel p`, with ALL `n * p_n` scalar entries jointly mutually independent, zero
     mean, unit variance, and deterministic `L^∞` bound `≤ 9`), NO sequence `(T_n)` uniformly
     dominates the benchmark class of constant estimators `ℬ_const` (and hence any unrestricted
     benchmark class of measurable estimators); for every `(T_n)`, the worst-case excess Frobenius
     risk has `liminf ≥ c / (4 * (m + M_hi)^2) > 0`. -/
theorem main_disproof {p : ℕ → ℕ} {c m M_hi : ℝ}
    (hc : 1 < c) (hp : Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hm : 0 < m) (hmM : m < M_hi) :
    (¬ ∃ T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ,
        UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm
          LinearShrinkageBench (linearShrinkageEst p) T) ∧
    (¬ ∃ T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ,
        UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm
          PosLinearShrinkageBench (posLinearShrinkageEst p) T) ∧
    (¬ ∃ T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ,
        UniformRiskDominates (ellipticalNoiseModel p) m M_hi hm
          ScaledRidgeBench (scaledRidgeEst p) T) ∧
    (¬ ∃ T : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ → Matrix (Fin (p n)) (Fin (p n)) ℝ,
        UniformRiskDominates (iidEntryNoiseModel p) m M_hi hm
          (ConstBench p) (constEst p) T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨T, hT⟩; exact (disproof_verbatim_elliptical_all_benchmarks hc hp hm hmM T).1.2 hT
  · rintro ⟨T, hT⟩; exact (disproof_verbatim_elliptical_all_benchmarks hc hp hm hmM T).2.1.2 hT
  · rintro ⟨T, hT⟩; exact (disproof_verbatim_elliptical_all_benchmarks hc hp hm hmM T).2.2.2 hT
  · rintro ⟨T, hT⟩; exact (disproof_iid_entries_unrestricted hc hp hm hmM T).2.2 hT

end SolveAll.MoorePenroseUniformRiskDominance

end

end Papers.moore_penrose_risk
