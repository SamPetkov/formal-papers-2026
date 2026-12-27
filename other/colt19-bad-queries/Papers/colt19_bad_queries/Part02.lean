module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic
Least Squares",
Hexagon 2612.01041v1 (3 December 2026), https://hexagonmath.org/2612.01041v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/colt19-bad-queries-lean/tree/6737e036469fe5648da26345795f108d07ab140e
-/

public import Papers.colt19_bad_queries.Part01

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 2)

Part 2 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- Exact bias-variance orthogonality for an affine function of i.i.d. zero-mean variables
under `trajProb P t`. -/
lemma sum_trajProb_affine_sq {d : ℕ} (P : StochConvexProblem d) (t : ℕ)
    (a0 : ℝ) (f : Fin t → P.Xi → ℝ)
    (hmean : ∀ j : Fin t, ∑ ξ : P.Xi, P.prob ξ * f j ξ = 0) :
    ∑ ξs : Fin t → P.Xi, trajProb P t ξs * (a0 + ∑ j : Fin t, f j (ξs j)) ^ 2 =
      a0 ^ 2 + ∑ j : Fin t, ∑ ξ : P.Xi, P.prob ξ * (f j ξ) ^ 2 := by
  have hexp : ∀ ξs : Fin t → P.Xi,
      (a0 + ∑ j : Fin t, f j (ξs j)) ^ 2 =
        a0 ^ 2 + 2 * a0 * (∑ j : Fin t, f j (ξs j)) +
          ∑ j₁ : Fin t, ∑ j₂ : Fin t, f j₁ (ξs j₁) * f j₂ (ξs j₂) := by
    intro ξs
    rw [add_sq, sq (∑ j : Fin t, f j (ξs j)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hexp, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ ξs : Fin t → P.Xi, trajProb P t ξs * a0 ^ 2 = a0 ^ 2 := by
    rw [← Finset.sum_mul, sum_trajProb, one_mul]
  have h2 : ∑ ξs : Fin t → P.Xi, trajProb P t ξs * (2 * a0 * ∑ j : Fin t, f j (ξs j)) = 0 := by
    have hrw : ∀ ξs : Fin t → P.Xi,
        trajProb P t ξs * (2 * a0 * ∑ j : Fin t, f j (ξs j)) =
          ∑ j : Fin t, (2 * a0) * (trajProb P t ξs * f j (ξs j)) := by
      intro ξs; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrw]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, sum_trajProb_coord P t j (f j), hmean j, mul_zero]
  have h3 : ∑ ξs : Fin t → P.Xi,
      trajProb P t ξs * ∑ j₁ : Fin t, ∑ j₂ : Fin t, f j₁ (ξs j₁) * f j₂ (ξs j₂) =
      ∑ j : Fin t, ∑ ξ : P.Xi, P.prob ξ * (f j ξ) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j₂ : Fin t,
        ∑ ξs : Fin t → P.Xi, trajProb P t ξs * (f j₁ (ξs j₁) * f j₂ (ξs j₂)) =
          if j₂ = j₁ then ∑ ξ : P.Xi, P.prob ξ * (f j₁ ξ) ^ 2 else 0 := by
      intro j₂
      by_cases hjj : j₂ = j₁
      · subst hjj
        simp only [↓reduceIte, ← sq]
        exact sum_trajProb_coord P t j₂ (fun ξ => (f j₂ ξ) ^ 2)
      · simp only [hjj, ↓reduceIte]
        rw [sum_trajProb_two_coords P t (Ne.symm hjj) (f j₁) (f j₂), hmean j₁, zero_mul]
    simp_rw [hinner]
    simp
  rw [h1, h2, h3, add_zero]

/-- Constant-step Polyak-Ruppert averaged SGD with stepsize `η = 1 / L`:
queries `z_k = -(1/L) ∑_{j < k} g_j` and outputs `ŵ_t = (1/t) ∑_{m=1}^t z_m`. -/
noncomputable def polyakRuppertSGD (d t : ℕ) (L : ℝ) : FirstOrderAlgorithm d t where
  query := fun k grads i => -(1 / L) * ∑ j : Fin k.val, grads j i
  output := fun grads i =>
    -(1 / (L * (t : ℝ))) * ∑ j : Fin t, (((t - j.val : ℕ) : ℝ) * grads j i)

/-- Auxiliary SGD iterate sequence `z_0 = 0`, `z_{m+1} = z_m - (1/L) * g_m` along `ξs`. -/
noncomputable def prIter {d t : ℕ} (L : ℝ) (P : StochConvexProblem d)
    (ξs : Fin t → P.Xi) : ∀ m : ℕ, m ≤ t → Fin d → ℝ
  | 0, _ => 0
  | m + 1, hm =>
      let z_m := prIter L P ξs m (Nat.le_of_succ_le hm)
      let g_m := P.gradSample z_m (ξs ⟨m, hm⟩)
      fun i => z_m i - (1 / L) * g_m i

/-- The gradients observed by `polyakRuppertSGD` match `prIter`. -/
lemma execGrads_polyakRuppertSGD {d t : ℕ} (L : ℝ) (P : StochConvexProblem d)
    (ξs : Fin t → P.Xi) :
    ∀ (n : ℕ) (hn : n ≤ t),
      (∀ j : Fin n,
        execGrads (polyakRuppertSGD d t L) P ξs n hn j =
          P.gradSample (prIter L P ξs j.val (le_trans (Nat.le_of_lt j.isLt) hn))
            (ξs ⟨j.val, lt_of_lt_of_le j.isLt hn⟩)) ∧
      (∀ i : Fin d,
        prIter L P ξs n hn i =
          -(1 / L) * ∑ j : Fin n, execGrads (polyakRuppertSGD d t L) P ξs n hn j i) := by
  intro n
  induction n with
  | zero =>
      intro hn
      refine ⟨fun j => Fin.elim0 j, fun i => ?_⟩
      simp [prIter]
  | succ n ih =>
      intro hn
      have hn' : n ≤ t := Nat.le_of_succ_le hn
      obtain ⟨ih_g, ih_z⟩ := ih hn'
      have hquery : (polyakRuppertSGD d t L).query ⟨n, hn⟩
          (execGrads (polyakRuppertSGD d t L) P ξs n hn') = prIter L P ξs n hn' := by
        ext i
        exact (ih_z i).symm
      have hg_step : ∀ j : Fin (n + 1),
          execGrads (polyakRuppertSGD d t L) P ξs (n + 1) hn j =
            P.gradSample (prIter L P ξs j.val (le_trans (Nat.le_of_lt j.isLt) hn))
              (ξs ⟨j.val, lt_of_lt_of_le j.isLt hn⟩) := by
        intro j
        unfold execGrads
        dsimp only
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last, Fin.val_last, hquery]
        · intro j0
          simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact ih_g j0
      refine ⟨hg_step, fun i => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [prIter, mul_add]
      have hprev : -(1 / L) * ∑ j : Fin n,
          execGrads (polyakRuppertSGD d t L) P ξs (n + 1) hn j.castSucc i =
          prIter L P ξs n hn' i := by
        rw [ih_z i]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hg_step j.castSucc, ih_g j]
        rfl
      have hlast : execGrads (polyakRuppertSGD d t L) P ξs (n + 1) hn (Fin.last n) i =
          P.gradSample (prIter L P ξs n hn') (ξs ⟨n, hn⟩) i := by
        simpa using congrFun (hg_step (Fin.last n)) i
      rw [hprev, hlast]
      ring

/-- The output of `polyakRuppertSGD` equals the average `(1/t) ∑_{m=0}^{t-1} z_{m+1}`. -/
lemma execOutput_polyakRuppertSGD {d t : ℕ} {L : ℝ} (ht : 0 < t) (P : StochConvexProblem d)
    (ξs : Fin t → P.Xi) (i : Fin d) :
    execOutput (polyakRuppertSGD d t L) P ξs i =
      (1 / (t : ℝ)) * ∑ m : Fin t, prIter L P ξs (m.val + 1) m.isLt i := by
  have ⟨hg_all, _⟩ := execGrads_polyakRuppertSGD L P ξs t le_rfl
  have hz_sum : ∀ m : Fin t,
      prIter L P ξs (m.val + 1) m.isLt i =
        -(1 / L) * ∑ j : Fin t, if j.val ≤ m.val then
          execGrads (polyakRuppertSGD d t L) P ξs t le_rfl j i else 0 := by
    intro m
    have ⟨hg_m, hz_m⟩ := execGrads_polyakRuppertSGD L P ξs (m.val + 1) m.isLt
    rw [hz_m i]
    congr 1
    have hmatch : ∀ j : Fin (m.val + 1),
        execGrads (polyakRuppertSGD d t L) P ξs (m.val + 1) m.isLt j i =
          execGrads (polyakRuppertSGD d t L) P ξs t le_rfl
            ⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩ i := by
      intro j
      rw [hg_m j, hg_all ⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (j : Fin t) (hj :
      j ∈ Finset.univ.filter (fun j : Fin t => j.val ≤ m.val)) =>
        (⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (m.val + 1))) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k _
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt m.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩, by simp⟩
    · intro j hj
      exact (hmatch ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩).symm
  simp_rw [hz_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcount : ∀ j : Fin t,
      (∑ m : Fin t, if j.val ≤ m.val then
        execGrads (polyakRuppertSGD d t L) P ξs t le_rfl j i else 0) =
      ((t - j.val : ℕ) : ℝ) * execGrads (polyakRuppertSGD d t L) P ξs t le_rfl j i := by
    intro j
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun m : Fin t => j.val ≤ m.val)).card = t - j.val := by
      have hbij : (Finset.univ.filter (fun m : Fin t => j.val ≤ m.val)).card =
          (Finset.Ico j.val t).card := by
        refine Finset.card_bij (fun (m : Fin t) _ => m.val) ?_ ?_ ?_
        · intro m hm
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, m.isLt⟩
        · intro m₁ _ m₂ _ h; exact Fin.ext h
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    rw [hcard]
  simp_rw [hcount]
  unfold execOutput
  change -(1 / (L * (t : ℝ))) * ∑ j : Fin t, (((t - j.val : ℕ) : ℝ) *
      execGrads (polyakRuppertSGD d t L) P ξs t le_rfl j i) =
    1 / (t : ℝ) * (-(1 / L) * ∑ j : Fin t, (((t - j.val : ℕ) : ℝ) *
      execGrads (polyakRuppertSGD d t L) P ξs t le_rfl j i))
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [← mul_assoc]
  congr 1
  field_simp

/-- Closed-form eigenbasis coordinates of `prIter` on any `InLSClass` instance. -/
lemma prIter_eigen_formula {d t : ℕ} {L : ℝ} (P : StochConvexProblem d)
    (H Q : Matrix (Fin d) (Fin d) ℝ) (eig : Fin d → ℝ) (eps : P.Xi → Fin d → ℝ)
    (hQQT : Q * Q.transpose = 1)
    (hH : H = Q.transpose * Matrix.diagonal eig * Q)
    (hgrad : ∀ w ξ, P.gradSample w ξ = H *ᵥ (w - P.wStar) - eps ξ)
    (ξs : Fin t → P.Xi) (r : Fin d) :
    ∀ (m : ℕ) (hm : m ≤ t),
      (Q *ᵥ (prIter L P ξs m hm - P.wStar)) r =
        (1 - eig r / L) ^ m * (Q *ᵥ (-P.wStar)) r +
          (1 / L) * ∑ j ∈ Finset.range m,
            (1 - eig r / L) ^ (m - 1 - j) *
              (if hj : j < t then (Q *ᵥ eps (ξs ⟨j, hj⟩)) r else 0) := by
  intro m
  induction m with
  | zero =>
      intro hm
      simp [prIter]
  | succ m ih =>
      intro hm
      have hm' : m ≤ t := Nat.le_of_succ_le hm
      have hrec : prIter L P ξs (m + 1) hm - P.wStar =
          (prIter L P ξs m hm' - P.wStar) -
            (1 / L) • (H *ᵥ (prIter L P ξs m hm' - P.wStar)) +
            (1 / L) • eps (ξs ⟨m, hm⟩) := by
        ext i
        simp only [prIter, hgrad, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hQH : Q * H = Matrix.diagonal eig * Q := by
        rw [hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQT, Matrix.one_mul]
      have hstep : (Q *ᵥ (prIter L P ξs (m + 1) hm - P.wStar)) r =
          (1 - eig r / L) * (Q *ᵥ (prIter L P ξs m hm' - P.wStar)) r +
            (1 / L) * (Q *ᵥ eps (ξs ⟨m, hm⟩)) r := by
        rw [hrec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, hQH, ← Matrix.mulVec_mulVec]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
        ring
      have hm_lt : m < t := Nat.lt_of_succ_le hm
      rw [hstep, ih hm', Finset.sum_range_succ]
      simp only [hm_lt, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hshift :
          (1 - eig r / L) * ((1 / L) * ∑ j ∈ Finset.range m,
            (1 - eig r / L) ^ (m - 1 - j) *
              (if hj : j < t then (Q *ᵥ eps (ξs ⟨j, hj⟩)) r else 0)) =
          (1 / L) * ∑ j ∈ Finset.range m,
            (1 - eig r / L) ^ (m - j) *
              (if hj : j < t then (Q *ᵥ eps (ξs ⟨j, hj⟩)) r else 0) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hpow : m - j = (m - 1 - j) + 1 := by omega
        rw [hpow, pow_succ]
        ring
      rw [mul_add, hshift]
      rw [pow_succ']
      ring

/-- Unified risk bound for `polyakRuppertSGD d t L` on any instance `P ∈ InLSClass d μ L D σ`:
returns both the uniform `μ = 0` bound `(L D² + σ² d) / (2 t)` and (when `0 < μ`)
the strongly convex bound `σ² d / (2 t) + L² D² / (2 μ t²)`. -/
theorem polyakRuppertSGD_risk_bound {d t : ℕ} {μ L D σ : ℝ}
    (ht : 0 < t) (hL : 0 < L)
    {P : StochConvexProblem d} (hP : InLSClass d μ L D σ P) :
    detAlgoRisk (polyakRuppertSGD d t L) P ≤ (L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (2 * (t : ℝ)) ∧
    (0 < μ → detAlgoRisk (polyakRuppertSGD d t L) P ≤
      σ ^ 2 * (d : ℝ) / (2 * (t : ℝ)) + L ^ 2 * D ^ 2 / (2 * μ * (t : ℝ) ^ 2)) := by
  rcases hP with ⟨H, Q, eig, eps, hQTQ, hQQT, heig, hH, hwstar, hexcess, hgrad, hmean, hcov⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  -- Express `Q *ᵥ (execOutput - w*)` coordinate-wise via geometric sums
  let q : Fin d → ℝ := fun r => 1 - eig r / L
  let bcoef : Fin d → ℝ := fun r => (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, (q r) ^ (m + 1)
  let ccoef : Fin d → Fin t → ℝ := fun r j =>
    (1 / (L * (t : ℝ))) * ∑ k ∈ Finset.range (t - j.val), (q r) ^ k
  have hout_coord : ∀ (ξs : Fin t → P.Xi) (r : Fin d),
      (Q *ᵥ (execOutput (polyakRuppertSGD d t L) P ξs - P.wStar)) r =
        bcoef r * (Q *ᵥ (-P.wStar)) r +
          ∑ j : Fin t, ccoef r j * (Q *ᵥ eps (ξs j)) r := by
    intro ξs r
    have havg : execOutput (polyakRuppertSGD d t L) P ξs - P.wStar =
        (1 / (t : ℝ)) • ∑ m : Fin t, (prIter L P ξs (m.val + 1) m.isLt - P.wStar) := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        execOutput_polyakRuppertSGD ht P ξs i, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ht_pos.ne']
      simp [Pi.mul_apply]
    rw [havg, Matrix.mulVec_smul]
    have hlin : (Q *ᵥ ∑ m : Fin t, (prIter L P ξs (m.val + 1) m.isLt - P.wStar)) r =
        ∑ m : Fin t, (Q *ᵥ (prIter L P ξs (m.val + 1) m.isLt - P.wStar)) r := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp only [Pi.smul_apply, smul_eq_mul, hlin]
    have hform : ∀ m : Fin t,
        (Q *ᵥ (prIter L P ξs (m.val + 1) m.isLt - P.wStar)) r =
          (q r) ^ (m.val + 1) * (Q *ᵥ (-P.wStar)) r +
            (1 / L) * ∑ j : Fin t,
              if j.val ≤ m.val then (q r) ^ (m.val - j.val) * (Q *ᵥ eps (ξs j)) r else 0 := by
      intro m
      rw [prIter_eigen_formula P H Q eig eps hQQT hH hgrad ξs r (m.val + 1) m.isLt]
      congr 1
      congr 1
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (j : Fin t) _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        have hkm : k ≤ m.val := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        exact ⟨⟨k, lt_of_le_of_lt hkm m.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
      · intro j _
        simp only [q, Nat.add_sub_cancel, j.isLt, ↓reduceDIte, Fin.eta]
    simp_rw [hform, Finset.sum_add_distrib]
    rw [mul_add]
    congr 1
    · rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun m => (q r) ^ (m + 1))]
      simp only [bcoef]
      ring
    · rw [← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hgeom :
        (∑ m : Fin t, if j.val ≤ m.val then (q r) ^ (m.val - j.val) * (Q *ᵥ eps (ξs j)) r else 0) =
          (∑ k ∈ Finset.range (t - j.val), (q r) ^ k) * (Q *ᵥ eps (ξs j)) r := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_bij (fun (m : Fin t) _ => m.val - j.val) ?_ ?_ ?_ ?_
        · intro m hm
          have hjm : j.val ≤ m.val := (Finset.mem_filter.mp hm).2
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ h
          have h1 : j.val ≤ m₁.val := (Finset.mem_filter.mp hm₁).2
          have h2 : j.val ≤ m₂.val := (Finset.mem_filter.mp hm₂).2
          exact Fin.ext (by omega)
        · intro k hk
          have hk' : k < t - j.val := Finset.mem_range.mp hk
          exact ⟨⟨j.val + k, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
            by simp⟩
        · intro m _; rfl
      rw [hgeom]
      simp only [ccoef]
      field_simp [hL.ne', ht_pos.ne']
  -- Excess risk in eigenbasis: `(1/2) ∑ r, eig r * ((Q *ᵥ e) r) ^ 2`
  have hexcess_eig : ∀ v : Fin d → ℝ,
      (1 / 2) * dotProduct v (H *ᵥ v) = (1 / 2) * ∑ r : Fin d, eig r * ((Q *ᵥ v) r) ^ 2 := by
    intro v
    congr 1
    rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [Matrix.mulVec_diagonal, dotProduct, sq]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Mean and variance of `η_r(ξ) = (Q *ᵥ eps ξ) r`
  have hη_mean : ∀ r : Fin d, ∑ ξ : P.Xi, P.prob ξ * (Q *ᵥ eps ξ) r = 0 := by
    intro r
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ ξ : P.Xi, P.prob ξ * (Q r i * eps ξ i) =
        Q r i * ∑ ξ : P.Xi, P.prob ξ * eps ξ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
    rw [this, hmean i, mul_zero]
  have hη_var : ∀ r : Fin d,
      ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2 ≤ σ ^ 2 * eig r := by
    intro r
    let v : Fin d → ℝ := Q.transpose *ᵥ Pi.single r 1
    have hdot_eps : ∀ ξ : P.Xi, (Q *ᵥ eps ξ) r = dotProduct (eps ξ) v := by
      intro ξ
      simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    have hQv : Q *ᵥ v = Pi.single r 1 := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
    have hvHv : dotProduct v (H *ᵥ v) = eig r := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, hQv]
      simp [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
    have hc := hcov v
    rw [hvHv] at hc
    simpa [hdot_eps] using hc
  -- Compute exact `detAlgoRisk`
  have hdet_eq : detAlgoRisk (polyakRuppertSGD d t L) P =
      (1 / 2) * ∑ r : Fin d, eig r *
        ((bcoef r * (Q *ᵥ (-P.wStar)) r) ^ 2 +
          ∑ j : Fin t, (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2) := by
    unfold detAlgoRisk
    simp_rw [hexcess, hexcess_eig, hout_coord]
    have hrw : ∀ ξs : Fin t → P.Xi,
        trajProb P t ξs * ((1 / 2) * ∑ r : Fin d, eig r *
          (bcoef r * (Q *ᵥ (-P.wStar)) r + ∑ j : Fin t, ccoef r j * (Q *ᵥ eps (ξs j)) r) ^ 2) =
        ∑ r : Fin d, ((1 / 2) * eig r) *
          (trajProb P t ξs *
            (bcoef r * (Q *ᵥ (-P.wStar)) r + ∑ j : Fin t, ccoef r j * (Q *ᵥ eps (ξs j)) r) ^ 2) :=
              by
      intro ξs
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hrw]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    have horth := sum_trajProb_affine_sq P t
      (bcoef r * (Q *ᵥ (-P.wStar)) r)
      (fun j ξ => ccoef r j * (Q *ᵥ eps ξ) r)
      (fun j => by
        have : ∑ ξ : P.Xi, P.prob ξ * (ccoef r j * (Q *ᵥ eps ξ) r) =
            ccoef r j * ∑ ξ : P.Xi, P.prob ξ * (Q *ᵥ eps ξ) r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
        rw [this, hη_mean r, mul_zero])
    rw [horth]
    have hsq_pull : ∀ j : Fin t,
        ∑ ξ : P.Xi, P.prob ξ * (ccoef r j * (Q *ᵥ eps ξ) r) ^ 2 =
          (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2 := by
      intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
    simp_rw [hsq_pull]
    ring
  -- Bound variance term and bias term per coordinate `r`
  have hvar_r : ∀ r : Fin d,
      (1 / 2) * eig r * (∑ j : Fin t, (ccoef r j) ^ 2 *
        ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2) ≤ σ ^ 2 / (2 * (t : ℝ)) := by
    intro r
    rcases heig r with ⟨heig_pos, _, heig_le⟩
    have hq0 : 0 ≤ q r := by simp only [q]; rw [sub_nonneg, div_le_one hL]; exact heig_le
    have hq1 : q r < 1 := by simp only [q]; linarith [div_pos heig_pos hL]
    have hccoef_le : ∀ j : Fin t, (ccoef r j) ^ 2 ≤ 1 / (eig r * (t : ℝ)) ^ 2 := by
      intro j
      have hc_nn : 0 ≤ ccoef r j := by
        unfold ccoef
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => pow_nonneg hq0 k)
      have hgeom := one_sub_mul_geom_sum (q r) (t - j.val)
      have h1mq : 1 - q r = eig r / L := by simp [q]
      rw [h1mq] at hgeom
      have hsum_le : ∑ k ∈ Finset.range (t - j.val), (q r) ^ k ≤ L / eig r := by
        have hpow_nn : 0 ≤ (q r) ^ (t - j.val) := pow_nonneg hq0 _
        have h1 : (eig r / L) * ∑ k ∈ Finset.range (t - j.val), (q r) ^ k ≤ 1 := by linarith
        have hpos : 0 < eig r / L := div_pos heig_pos hL
        calc
          ∑ k ∈ Finset.range (t - j.val), (q r) ^ k
            = (L / eig r) * ((eig r / L) * ∑ k ∈ Finset.range (t - j.val), (q r) ^ k) := by
                field_simp [hL.ne', heig_pos.ne']
          _ ≤ (L / eig r) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = L / eig r := mul_one _
      have hc_le : ccoef r j ≤ 1 / (eig r * (t : ℝ)) := by
        calc
          ccoef r j ≤ (1 / (L * (t : ℝ))) * (L / eig r) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 / (eig r * (t : ℝ)) := by field_simp [hL.ne', heig_pos.ne', ht_pos.ne']
      have hsq := mul_self_le_mul_self hc_nn hc_le
      simpa [sq] using hsq
    have hsum_var : ∑ j : Fin t, (ccoef r j) ^ 2 *
        ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2 ≤
        (t : ℝ) * (1 / (eig r * (t : ℝ)) ^ 2 * (σ ^ 2 * eig r)) := by
      have hterm : ∀ j : Fin t,
          (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2 ≤
            1 / (eig r * (t : ℝ)) ^ 2 * (σ ^ 2 * eig r) := by
        intro j
        refine mul_le_mul (hccoef_le j) (hη_var r)
          (Finset.sum_nonneg fun ξ _ => mul_nonneg (P.prob_nonneg ξ) (sq_nonneg _))
          (by positivity)
      calc
        ∑ j : Fin t, (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2
          ≤ ∑ _j : Fin t, (1 / (eig r * (t : ℝ)) ^ 2 * (σ ^ 2 * eig r)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (t : ℝ) * (1 / (eig r * (t : ℝ)) ^ 2 * (σ ^ 2 * eig r)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (1 / 2) * eig r * ∑ j : Fin t, (ccoef r j) ^ 2 *
          ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2
        ≤ (1 / 2) * eig r * ((t : ℝ) * (1 / (eig r * (t : ℝ)) ^ 2 * (σ ^ 2 * eig r))) :=
          mul_le_mul_of_nonneg_left hsum_var (by positivity)
      _ = σ ^ 2 / (2 * (t : ℝ)) := by field_simp [heig_pos.ne', ht_pos.ne']
  have hbias_r : ∀ r : Fin d,
      (1 / 2) * eig r * (bcoef r) ^ 2 ≤ L / (2 * (t : ℝ)) ∧
      (1 / 2) * eig r * (bcoef r) ^ 2 ≤ L ^ 2 / (2 * eig r * (t : ℝ) ^ 2) := by
    intro r
    rcases heig r with ⟨heig_pos, _, heig_le⟩
    have hq0 : 0 ≤ q r := by simp only [q]; rw [sub_nonneg, div_le_one hL]; exact heig_le
    have hq1 : q r ≤ 1 := by simp only [q]; linarith [div_pos heig_pos hL]
    have hgeom := one_sub_mul_geom_sum (q r) t
    have h1mq : 1 - q r = eig r / L := by simp [q]
    rw [h1mq] at hgeom
    have hsum_le1 : ∑ m ∈ Finset.range t, (q r) ^ (m + 1) ≤ (t : ℝ) := by
      calc
        ∑ m ∈ Finset.range t, (q r) ^ (m + 1) ≤ ∑ _m ∈ Finset.range t, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => pow_le_one₀ hq0 hq1
        _ = (t : ℝ) := by simp
    have hsum_le2 : ∑ m ∈ Finset.range t, (q r) ^ (m + 1) ≤ L / eig r := by
      have hfactor : ∑ m ∈ Finset.range t, (q r) ^ (m + 1) =
          q r * ∑ m ∈ Finset.range t, (q r) ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => pow_succ' _ _
      rw [hfactor]
      have hpow_nn : 0 ≤ (q r) ^ t := pow_nonneg hq0 t
      have hS_le : ∑ m ∈ Finset.range t, (q r) ^ m ≤ L / eig r := by
        have h1 : (eig r / L) * ∑ m ∈ Finset.range t, (q r) ^ m ≤ 1 := by linarith
        calc
          ∑ m ∈ Finset.range t, (q r) ^ m
            = (L / eig r) * ((eig r / L) * ∑ m ∈ Finset.range t, (q r) ^ m) := by
                field_simp [hL.ne', heig_pos.ne']
          _ ≤ (L / eig r) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = L / eig r := mul_one _
      calc
        q r * ∑ m ∈ Finset.range t, (q r) ^ m ≤ 1 * (L / eig r) :=
          mul_le_mul hq1 hS_le (Finset.sum_nonneg fun m _ => pow_nonneg hq0 m) zero_le_one
        _ = L / eig r := one_mul _
    have hb_nn : 0 ≤ bcoef r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => pow_nonneg hq0 _)
    have hb_le1 : bcoef r ≤ 1 := by
      calc
        bcoef r ≤ (1 / (t : ℝ)) * (t : ℝ) := mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
        _ = 1 := by field_simp [ht_pos.ne']
    have hb_le2 : bcoef r ≤ L / (eig r * (t : ℝ)) := by
      calc
        bcoef r ≤ (1 / (t : ℝ)) * (L / eig r) := mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
        _ = L / (eig r * (t : ℝ)) := by field_simp [heig_pos.ne', ht_pos.ne']
    constructor
    · have hbsq : (bcoef r) ^ 2 ≤ 1 * (L / (eig r * (t : ℝ))) := by
        rw [sq]; exact mul_le_mul hb_le1 hb_le2 hb_nn zero_le_one
      calc
        (1 / 2) * eig r * (bcoef r) ^ 2
          ≤ (1 / 2) * eig r * (1 * (L / (eig r * (t : ℝ)))) :=
            mul_le_mul_of_nonneg_left hbsq (by positivity)
        _ = L / (2 * (t : ℝ)) := by field_simp [heig_pos.ne', ht_pos.ne']
    · have hbsq : (bcoef r) ^ 2 ≤ (L / (eig r * (t : ℝ))) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self hb_nn hb_le2
      calc
        (1 / 2) * eig r * (bcoef r) ^ 2
          ≤ (1 / 2) * eig r * (L / (eig r * (t : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hbsq (by positivity)
        _ = L ^ 2 / (2 * eig r * (t : ℝ) ^ 2) := by field_simp [heig_pos.ne', ht_pos.ne']
  -- Norm preservation `∑ r, (Q *ᵥ (-w*)) r ^ 2 = normSq w* ≤ D ^ 2`
  have hQnorm : ∑ r : Fin d, ((Q *ᵥ (-P.wStar)) r) ^ 2 ≤ D ^ 2 := by
    have heq : ∑ r : Fin d, ((Q *ᵥ (-P.wStar)) r) ^ 2 = normSq P.wStar := by
      rw [normSq_eq_dotProduct]
      calc
        ∑ r : Fin d, ((Q *ᵥ (-P.wStar)) r) ^ 2
          = dotProduct (Q *ᵥ (-P.wStar)) (Q *ᵥ (-P.wStar)) := by simp [dotProduct, sq]
        _ = dotProduct ((Q *ᵥ (-P.wStar)) ᵥ* Q) (-P.wStar) := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (Q.transpose *ᵥ (Q *ᵥ (-P.wStar))) (-P.wStar) := by
            rw [← Matrix.mulVec_transpose]
        _ = dotProduct ((Q.transpose * Q) *ᵥ (-P.wStar)) (-P.wStar) := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct (-P.wStar) (-P.wStar) := by rw [hQTQ, Matrix.one_mulVec]
        _ = dotProduct P.wStar P.wStar := by simp [dotProduct]
    rw [heq]
    exact hwstar
  -- Assemble both bounds
  rw [hdet_eq]
  have hsplit : (1 / 2) * ∑ r : Fin d, eig r *
      ((bcoef r * (Q *ᵥ (-P.wStar)) r) ^ 2 +
        ∑ j : Fin t, (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2) =
      (∑ r : Fin d, ((1 / 2) * eig r * (bcoef r) ^ 2) * ((Q *ᵥ (-P.wStar)) r) ^ 2) +
      (∑ r : Fin d, (1 / 2) * eig r *
        ∑ j : Fin t, (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit]
  have hvar_sum : ∑ r : Fin d, (1 / 2) * eig r *
      ∑ j : Fin t, (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2 ≤
      σ ^ 2 * (d : ℝ) / (2 * (t : ℝ)) := by
    calc
      ∑ r : Fin d, (1 / 2) * eig r *
          ∑ j : Fin t, (ccoef r j) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * ((Q *ᵥ eps ξ) r) ^ 2
        ≤ ∑ _r : Fin d, (σ ^ 2 / (2 * (t : ℝ))) := Finset.sum_le_sum fun r _ => hvar_r r
      _ = σ ^ 2 * (d : ℝ) / (2 * (t : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  constructor
  · have hbias_sum : ∑ r : Fin d, ((1 / 2) * eig r * (bcoef r) ^ 2) * ((Q *ᵥ (-P.wStar)) r) ^ 2 ≤
        L * D ^ 2 / (2 * (t : ℝ)) := by
      calc
        ∑ r : Fin d, ((1 / 2) * eig r * (bcoef r) ^ 2) * ((Q *ᵥ (-P.wStar)) r) ^ 2
          ≤ ∑ r : Fin d, (L / (2 * (t : ℝ))) * ((Q *ᵥ (-P.wStar)) r) ^ 2 :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hbias_r r).1 (sq_nonneg _)
        _ = (L / (2 * (t : ℝ))) * ∑ r : Fin d, ((Q *ᵥ (-P.wStar)) r) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (L / (2 * (t : ℝ))) * D ^ 2 := mul_le_mul_of_nonneg_left hQnorm (by positivity)
        _ = L * D ^ 2 / (2 * (t : ℝ)) := by ring
    linarith [hbias_sum, hvar_sum,
      show L * D ^ 2 / (2 * (t : ℝ)) + σ ^ 2 * (d : ℝ) / (2 * (t : ℝ)) =
      (L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (2 * (t : ℝ)) by ring]
  · intro hμ
    have hbias_sum : ∑ r : Fin d, ((1 / 2) * eig r * (bcoef r) ^ 2) * ((Q *ᵥ (-P.wStar)) r) ^ 2 ≤
        L ^ 2 * D ^ 2 / (2 * μ * (t : ℝ) ^ 2) := by
      calc
        ∑ r : Fin d, ((1 / 2) * eig r * (bcoef r) ^ 2) * ((Q *ᵥ (-P.wStar)) r) ^ 2
          ≤ ∑ r : Fin d, (L ^ 2 / (2 * μ * (t : ℝ) ^ 2)) * ((Q *ᵥ (-P.wStar)) r) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rcases heig r with ⟨heig_pos, hμ_le, _⟩
            calc
              (1 / 2) * eig r * (bcoef r) ^ 2 ≤ L ^ 2 / (2 * eig r * (t : ℝ) ^ 2) := (hbias_r r).2
              _ ≤ L ^ 2 / (2 * μ * (t : ℝ) ^ 2) := by
                gcongr
        _ = (L ^ 2 / (2 * μ * (t : ℝ) ^ 2)) * ∑ r : Fin d, ((Q *ᵥ (-P.wStar)) r) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (L ^ 2 / (2 * μ * (t : ℝ) ^ 2)) * D ^ 2 :=
            mul_le_mul_of_nonneg_left hQnorm (by positivity)
        _ = L ^ 2 * D ^ 2 / (2 * μ * (t : ℝ) ^ 2) := by ring
    linarith

lemma minimaxRate_le_smooth {d t : ℕ} {L D σ : ℝ} (ht : 0 < t) (hL : 0 < L) :
    minimaxRate d (InLSClass d 0 L D σ) t ≤
      ENNReal.ofReal ((L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (2 * (t : ℝ))) := by
  refine iInf_le_of_le (polyakRuppertSGD d t L).toRand ?_
  refine iSup₂_le fun P hP => ?_
  rw [randAlgoRisk_toRand]
  exact ENNReal.ofReal_le_ofReal (polyakRuppertSGD_risk_bound ht hL hP).1

lemma minimaxRate_le_stronglyConvex {d t : ℕ} {μ L D σ : ℝ}
    (ht : 0 < t) (hμ : 0 < μ) (hL : 0 < L) :
    minimaxRate d (InLSClass d μ L D σ) t ≤
      ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * (t : ℝ)) + L ^ 2 * D ^ 2 / (2 * μ * (t : ℝ) ^ 2)) := by
  refine iInf_le_of_le (polyakRuppertSGD d t L).toRand ?_
  refine iSup₂_le fun P hP => ?_
  rw [randAlgoRisk_toRand]
  exact ENNReal.ofReal_le_ofReal ((polyakRuppertSGD_risk_bound ht hL hP).2 hμ)

/-! ### Section 3B: Elementary 2-Point Bernoulli Le Cam Lower Bound on `minimaxRate` -/

/-- Elementary pointwise Le Cam completing-the-square inequality:
`(a - δ)² p₊ + (a + δ)² p₋ ≥ 4 δ² p₊ p₋ / (p₊ + p₋)` for `p₊, p₋ > 0`. -/
lemma leCam_pointwise (a δ p_pos p_neg : ℝ) (hpos : 0 < p_pos) (hneg : 0 < p_neg) :
    4 * δ ^ 2 * (p_pos * p_neg / (p_pos + p_neg)) ≤
      (a - δ) ^ 2 * p_pos + (a + δ) ^ 2 * p_neg := by
  have hsum : 0 < p_pos + p_neg := by linarith
  have hsq : 0 ≤ ((p_pos + p_neg) * a - (p_pos - p_neg) * δ) ^ 2 := sq_nonneg _
  have hid : (p_pos + p_neg) * ((a - δ) ^ 2 * p_pos + (a + δ) ^ 2 * p_neg) -
      4 * δ ^ 2 * (p_pos * p_neg) =
      ((p_pos + p_neg) * a - (p_pos - p_neg) * δ) ^ 2 := by ring
  have hmul : 4 * δ ^ 2 * (p_pos * p_neg) ≤
      (p_pos + p_neg) * ((a - δ) ^ 2 * p_pos + (a + δ) ^ 2 * p_neg) := by linarith
  have hdiv := (div_le_iff₀ hsum).mpr (by linarith :
    4 * δ ^ 2 * (p_pos * p_neg) ≤ ((a - δ) ^ 2 * p_pos + (a + δ) ^ 2 * p_neg) * (p_pos + p_neg))
  simpa [mul_div_assoc] using hdiv

/-- 1D two-point Bernoulli Le Cam lower bound over `t` i.i.d. bits:
for any estimator `a : (Fin t → Bool) → ℝ` and `0 < δ < 1/2`,
`(1/2) ∑_x (P_{+δ}(x) (a x - δ)² + P_{-δ}(x) (a x + δ)²) ≥ δ² (1 - 4 δ²)^t`. -/
lemma leCam_1d_bernoulli {t : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (a : (Fin t → Bool) → ℝ) :
    δ ^ 2 * (1 - 4 * δ ^ 2) ^ t ≤
      (1 / 2) * ∑ x : Fin t → Bool,
        ((∏ j : Fin t, bernBitProb δ (x j)) * (a x - δ) ^ 2 +
         (∏ j : Fin t, bernBitProb (-δ) (x j)) * (a x + δ) ^ 2) := by
  let pPos : (Fin t → Bool) → ℝ := fun x => ∏ j : Fin t, bernBitProb δ (x j)
  let pNeg : (Fin t → Bool) → ℝ := fun x => ∏ j : Fin t, bernBitProb (-δ) (x j)
  have hpPos_pos : ∀ x, 0 < pPos x := fun x =>
    Finset.prod_pos fun j _ => by cases x j <;> simp [bernBitProb] <;> linarith
  have hpNeg_pos : ∀ x, 0 < pNeg x := fun x =>
    Finset.prod_pos fun j _ => by cases x j <;> simp [bernBitProb] <;> linarith
  have hsum_pos : ∑ x : Fin t → Bool, pPos x = 1 := by
    unfold pPos
    rw [← Fintype.prod_sum (fun (_ : Fin t) b => bernBitProb δ b)]
    refine Finset.prod_eq_one fun _ _ => sum_bernBitProb δ
  have hsum_neg : ∑ x : Fin t → Bool, pNeg x = 1 := by
    unfold pNeg
    rw [← Fintype.prod_sum (fun (_ : Fin t) b => bernBitProb (-δ) b)]
    refine Finset.prod_eq_one fun _ _ => sum_bernBitProb (-δ)
  -- Affinity `∑_x √(pPos x * pNeg x) = (√(1 - 4 δ²))^t`
  have h1m4 : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith
  have haff : ∑ x : Fin t → Bool, Real.sqrt (pPos x * pNeg x) =
      (Real.sqrt (1 - 4 * δ ^ 2)) ^ t := by
    have hprod_sqrt : ∀ x : Fin t → Bool,
        Real.sqrt (pPos x * pNeg x) =
          ∏ j : Fin t, Real.sqrt (bernBitProb δ (x j) * bernBitProb (-δ) (x j)) := by
      intro x
      unfold pPos pNeg
      rw [← Finset.prod_mul_distrib]
      rw [Real.sqrt_prod Finset.univ (fun j _ => mul_nonneg
        (by cases x j <;> simp [bernBitProb] <;> linarith)
        (by cases x j <;> simp [bernBitProb] <;> linarith))]
    simp_rw [hprod_sqrt]
    rw [← Fintype.prod_sum (fun (_ : Fin t) b =>
      Real.sqrt (bernBitProb δ b * bernBitProb (-δ) b))]
    have hstep :
        ∑ b : Bool, Real.sqrt (bernBitProb δ b * bernBitProb (-δ) b) =
          Real.sqrt (1 - 4 * δ ^ 2) := by
      simp only [Fintype.sum_bool, bernBitProb, ↓reduceIte, Bool.false_eq_true]
      have hprod_eq : (1 / 2 + δ) * (1 / 2 + -δ) = (1 - 4 * δ ^ 2) / 4 := by ring
      have hprod_eq2 : (1 / 2 - δ) * (1 / 2 - -δ) = (1 - 4 * δ ^ 2) / 4 := by ring
      rw [hprod_eq, hprod_eq2, Real.sqrt_div h1m4, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rw [Finset.prod_congr rfl fun _ _ => hstep]
    simp
  -- Cauchy-Schwarz: `(∑ √(pPos * pNeg))² ≤ (∑ pPos*pNeg/(pPos+pNeg)) * (∑ (pPos+pNeg))`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : Fin t → Bool => Real.sqrt (pPos x * pNeg x / (pPos x + pNeg x)))
    (fun x : Fin t → Bool => Real.sqrt (pPos x + pNeg x))
  have hlhs_cs : (∑ x : Fin t → Bool,
      Real.sqrt (pPos x * pNeg x / (pPos x + pNeg x)) * Real.sqrt (pPos x + pNeg x)) =
      ∑ x : Fin t → Bool, Real.sqrt (pPos x * pNeg x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp : 0 < pPos x + pNeg x := add_pos (hpPos_pos x) (hpNeg_pos x)
    have hnn : 0 ≤ pPos x * pNeg x / (pPos x + pNeg x) :=
      div_nonneg (mul_nonneg (hpPos_pos x).le (hpNeg_pos x).le) hp.le
    rw [← Real.sqrt_mul hnn, div_mul_cancel₀ _ hp.ne']
  have hrhs1_cs : (∑ x : Fin t → Bool,
      Real.sqrt (pPos x * pNeg x / (pPos x + pNeg x)) ^ 2) =
      ∑ x : Fin t → Bool, pPos x * pNeg x / (pPos x + pNeg x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp : 0 < pPos x + pNeg x := add_pos (hpPos_pos x) (hpNeg_pos x)
    exact Real.sq_sqrt (div_nonneg (mul_nonneg (hpPos_pos x).le (hpNeg_pos x).le) hp.le)
  have hrhs2_cs : (∑ x : Fin t → Bool, Real.sqrt (pPos x + pNeg x) ^ 2) = 2 := by
    have h1 : (∑ x : Fin t → Bool, Real.sqrt (pPos x + pNeg x) ^ 2) =
        ∑ x : Fin t → Bool, (pPos x + pNeg x) :=
      Finset.sum_congr rfl fun x _ =>
        Real.sq_sqrt (add_pos (hpPos_pos x) (hpNeg_pos x)).le
    rw [h1, Finset.sum_add_distrib, hsum_pos, hsum_neg]
    norm_num
  rw [hlhs_cs, hrhs1_cs, hrhs2_cs, haff, ← pow_mul, mul_comm t 2, pow_mul,
    Real.sq_sqrt h1m4] at hcs
  have hpoint : ∑ x : Fin t → Bool, 4 * δ ^ 2 * (pPos x * pNeg x / (pPos x + pNeg x)) ≤
      ∑ x : Fin t → Bool, (pPos x * (a x - δ) ^ 2 + pNeg x * (a x + δ) ^ 2) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hpt := leCam_pointwise (a x) δ (pPos x) (pNeg x) (hpPos_pos x) (hpNeg_pos x)
    linarith
  rw [← Finset.mul_sum] at hpoint
  have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith

/-- Splitting a tuple `Fin d → α` at a single coordinate `i : Fin d`. -/
def splitCoordEquiv {d : ℕ} {α : Type*} (i : Fin d) :
    (Fin d → α) ≃ α × ({r : Fin d // r ≠ i} → α) where
  toFun := fun f => (f i, fun r => f r.val)
  invFun := fun p r => if h : r = i then p.1 else p.2 ⟨r, h⟩
  left_inv := fun f => by ext r; by_cases h : r = i <;> simp [h]
  right_inv := fun ⟨a, f⟩ => by
    apply Prod.ext
    · simp
    · funext ⟨r, hr⟩
      simp [hr]

/-- `execGrads` on `bernoulliLSInstance` does NOT depend on the bias vector `u`
(because `gradSample` is independent of `u`). -/
lemma execOutput_bernoulli_indep {d t : ℕ} {lam : ℝ} (hlam : 0 < lam) (σ : ℝ)
    {u₁ u₂ : Fin d → ℝ} (hu₁ : ∀ i, |u₁ i| ≤ 1 / 2) (hu₂ : ∀ i, |u₂ i| ≤ 1 / 2)
    (A : FirstOrderAlgorithm d t) (ξs : Fin t → Fin d → Bool) :
    execOutput A (bernoulliLSInstance d hlam σ hu₁) ξs =
      execOutput A (bernoulliLSInstance d hlam σ hu₂) ξs := by
  have hgrads : ∀ (n : ℕ) (hn : n ≤ t),
      execGrads A (bernoulliLSInstance d hlam σ hu₁) ξs n hn =
        execGrads A (bernoulliLSInstance d hlam σ hu₂) ξs n hn := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn
        simp only [execGrads, ih (Nat.le_of_succ_le hn)]
        rfl
  unfold execOutput
  rw [hgrads t le_rfl]

/-- Deterministic `d`-dimensional Le Cam lower bound on `InLSClass d μ L D σ` for every
`t ≥ 1`, `d ≥ 1`, `0 < L`, `μ ≤ L`, `0 < D`, `0 < σ`. -/
theorem det_minimax_lower_bound {d t : ℕ} {μ L D σ : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hL : 0 < L) (hμL : μ ≤ L) (hD : 0 < D) (hσ : 0 < σ) :
    ∃ (δ : ℝ) (hu : ∀ s : Fin d → Bool, ∀ i : Fin d, |radSign (s i) * δ| ≤ 1 / 2),
      0 < δ ∧
      (∀ s : Fin d → Bool,
        InLSClass d μ L D σ (bernoulliLSInstance d hL σ (hu s))) ∧
      ∀ A : FirstOrderAlgorithm d t,
        σ ^ 2 * (d : ℝ) * δ ^ 2 ≤
          (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
            detAlgoRisk A (bernoulliLSInstance d hL σ (hu s)) := by
  let δ : ℝ := min (1 / (2 * Real.sqrt (2 * (t : ℝ))))
    (Real.sqrt L * D / (2 * σ * Real.sqrt (d : ℝ)))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 / (2 * Real.sqrt (2 * (t : ℝ))) := min_le_left _ _
  have hδ_le2 : δ ≤ Real.sqrt L * D / (2 * σ * Real.sqrt (d : ℝ)) := min_le_right _ _
  have h4δ2_le : 4 * δ ^ 2 ≤ 1 / (2 * (t : ℝ)) := by
    have hsq : δ ^ 2 ≤ (1 / (2 * Real.sqrt (2 * (t : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ hδ_pos.le hδ_le1 2
    have hsqrt2t : Real.sqrt (2 * (t : ℝ)) ^ 2 = 2 * (t : ℝ) := Real.sq_sqrt (by positivity)
    have h1 : (1 / (2 * Real.sqrt (2 * (t : ℝ)))) ^ 2 = 1 / (8 * (t : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, hsqrt2t]; ring
    rw [h1] at hsq
    calc
      4 * δ ^ 2 ≤ 4 * (1 / (8 * (t : ℝ))) := by linarith
      _ = 1 / (2 * (t : ℝ)) := by ring
  have hδ_lt_half : δ < 1 / 2 := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have h4 : 4 * δ ^ 2 ≤ 1 / 2 := by
      calc
        4 * δ ^ 2 ≤ 1 / (2 * (t : ℝ)) := h4δ2_le
        _ ≤ 1 / (2 * 1) := by gcongr
        _ = 1 / 2 := by norm_num
    nlinarith
  have hu_bound : ∀ s : Fin d → Bool, ∀ i : Fin d, |radSign (s i) * δ| ≤ 1 / 2 := by
    intro s i
    rw [abs_mul, show |radSign (s i)| = 1 by cases s i <;> simp [radSign],
      one_mul, abs_of_pos hδ_pos]
    exact hδ_lt_half.le
  have hw_bound : ∀ s : Fin d → Bool,
      normSq (fun i => (2 * σ / Real.sqrt L) * (radSign (s i) * δ)) ≤ D ^ 2 := by
    intro s
    unfold normSq
    have hterm : ∀ i : Fin d,
        ((2 * σ / Real.sqrt L) * (radSign (s i) * δ)) ^ 2 = (4 * σ ^ 2 / L) * δ ^ 2 := by
      intro i
      have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
      have hrad : (radSign (s i)) ^ 2 = 1 := radSign_sq (s i)
      calc
        ((2 * σ / Real.sqrt L) * (radSign (s i) * δ)) ^ 2
          = (4 * σ ^ 2 / Real.sqrt L ^ 2) * (radSign (s i)) ^ 2 * δ ^ 2 := by ring
        _ = (4 * σ ^ 2 / L) * 1 * δ ^ 2 := by rw [hsqL, hrad]
        _ = (4 * σ ^ 2 / L) * δ ^ 2 := by ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hδsq2 : δ ^ 2 ≤ L * D ^ 2 / (4 * σ ^ 2 * (d : ℝ)) := by
      have hsq := pow_le_pow_left₀ hδ_pos.le hδ_le2 2
      have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
      have hsqd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hrw : (Real.sqrt L * D / (2 * σ * Real.sqrt (d : ℝ))) ^ 2 =
          L * D ^ 2 / (4 * σ ^ 2 * (d : ℝ)) := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, hsqL, hsqd]
        ring
      rwa [hrw] at hsq
    calc
      (d : ℝ) * (4 * σ ^ 2 / L * δ ^ 2)
        ≤ (d : ℝ) * (4 * σ ^ 2 / L * (L * D ^ 2 / (4 * σ ^ 2 * (d : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδsq2 (by
            positivity)) hd_pos.le
      _ = D ^ 2 := by field_simp [hL.ne', hσ.ne', hd_pos.ne']
  refine ⟨δ, hu_bound, hδ_pos,
    fun s => bernoulliLSInstance_inLSClass hL hμL le_rfl (hu_bound s) (hw_bound s), ?_⟩
  intro A
  -- Reference output `ŵ(ξs)` independent of `s`
  have hu0 : ∀ _i : Fin d, |(0 : ℝ)| ≤ 1 / 2 := fun _ => by norm_num
  let wHat : (Fin t → Fin d → Bool) → Fin d → ℝ :=
    fun ξs => execOutput A (bernoulliLSInstance d hL σ hu0) ξs
  have hwHat_eq : ∀ (s : Fin d → Bool) (ξs : Fin t → Fin d → Bool),
      execOutput A (bernoulliLSInstance d hL σ (hu_bound s)) ξs = wHat ξs := fun s ξs =>
    execOutput_bernoulli_indep hL σ (hu_bound s) hu0 A ξs
  -- Rewrite excess risk as `2 σ² ∑ i (a_i(ξs) - radSign (s i) δ)²`
  let aHat : (Fin t → Fin d → Bool) → Fin d → ℝ :=
    fun ξs i => (Real.sqrt L / (2 * σ)) * wHat ξs i
  have hexcess_rw : ∀ (s : Fin d → Bool) (ξs : Fin t → Fin d → Bool),
      (bernoulliLSInstance d hL σ (hu_bound s)).excess (wHat ξs) =
        2 * σ ^ 2 * ∑ i : Fin d, (aHat ξs i - radSign (s i) * δ) ^ 2 := by
    intro s ξs
    rw [bernoulliLSInstance_excess]
    unfold normSq
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, aHat]
    have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
    have h3 : Real.sqrt L ^ 3 = L * Real.sqrt L := by rw [pow_succ, hsqL]
    have h4 : Real.sqrt L ^ 4 = L ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqL]
    have hrtL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    field_simp [hσ.ne', hrtL]
    ring_nf
    simp only [hsqL, h3, h4]
    ring
  -- Factor `trajProb` by coordinate `i : Fin d`
  let colProb : Bool → (Fin t → Bool) → ℝ :=
    fun b x => ∏ j : Fin t, bernBitProb (radSign b * δ) (x j)
  have htraj_factor : ∀ (s : Fin d → Bool) (ξs : Fin t → Fin d → Bool),
      trajProb (bernoulliLSInstance d hL σ (hu_bound s)) t ξs =
        ∏ r : Fin d, colProb (s r) (fun j => ξs j r) := by
    intro s ξs
    unfold trajProb bernoulliLSInstance bernVecProb colProb
    dsimp only
    exact Finset.prod_comm
  -- Coordinate-wise lower bound
  have hcoord_lb : ∀ i : Fin d,
      δ ^ 2 * (1 - 4 * δ ^ 2) ^ t ≤
        (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, ∑ ξs : Fin t → Fin d → Bool,
          (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) * (aHat ξs i - radSign (s i) * δ) ^ 2 := by
    intro i
    -- Split `s` via `splitCoordEquiv i` and `ξs` via transpose + `splitCoordEquiv i`
    let eS := splitCoordEquiv (α := Bool) i
    let eX : (Fin t → Fin d → Bool) ≃ (Fin t → Bool) × ({r : Fin d // r ≠ i} → Fin t → Bool) :=
      (Equiv.piComm (fun _ _ => Bool)).trans (splitCoordEquiv (α := Fin t → Bool) i)
    -- Rewrite the double sum over `(s_i, s')` and `(x_i, x')`
    have hsum_split :
        ∑ s : Fin d → Bool, ∑ ξs : Fin t → Fin d → Bool,
          (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
            (aHat ξs i - radSign (s i) * δ) ^ 2 =
        ∑ s' : {r : Fin d // r ≠ i} → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
          (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
          ∑ s_i : Bool, ∑ x_i : Fin t → Bool,
            colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2 := by
      rw [← Equiv.sum_comp eS.symm]
      simp_rw [← Equiv.sum_comp eX.symm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      -- Pull `s'` and `x'` to the outside
      calc
        ∑ s_i : Bool, ∑ s' : {r : Fin d // r ≠ i} → Bool,
            ∑ x_i : Fin t → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
              (∏ r : Fin d, colProb (eS.symm (s_i, s') r) (fun j => eX.symm (x_i, x') j r)) *
                (aHat (eX.symm (x_i, x')) i - radSign (eS.symm (s_i, s') i) * δ) ^ 2
          = ∑ s_i : Bool, ∑ s' : {r : Fin d // r ≠ i} → Bool,
              ∑ x_i : Fin t → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
                  (colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2) := by
            refine Finset.sum_congr rfl fun s_i _ => Finset.sum_congr rfl fun s' _ =>
              Finset.sum_congr rfl fun x_i _ => Finset.sum_congr rfl fun x' _ => ?_
            have hsi : eS.symm (s_i, s') i = s_i := by simp [eS, splitCoordEquiv]
            have hprod : ∏ r : Fin d, colProb (eS.symm (s_i, s') r)
                (fun j => eX.symm (x_i, x') j r) =
                colProb s_i x_i * ∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              congr 1
              · have hxi : (fun j => eX.symm (x_i, x') j i) = x_i := by
                  ext j; simp [eX, splitCoordEquiv, Function.swap]
                rw [hsi, hxi]
              · refine Finset.prod_bij (fun (r : Fin d) hr =>
                    (⟨r, Finset.ne_of_mem_erase hr⟩ : {r : Fin d // r ≠ i})) ?_ ?_ ?_ ?_
                · intro r _; exact Finset.mem_univ _
                · intro r₁ _ r₂ _ h; exact congrArg Subtype.val h
                · intro r _;
                    exact ⟨r.val, Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩, rfl⟩
                · intro r hr
                  have hri : r ≠ i := Finset.ne_of_mem_erase hr
                  have hsr : eS.symm (s_i, s') r = s' ⟨r, hri⟩ := by
                    simp [eS, splitCoordEquiv, hri]
                  have hxr : (fun j => eX.symm (x_i, x') j r) = x' ⟨r, hri⟩ := by
                    ext j; simp [eX, splitCoordEquiv, Function.swap, hri]
                  rw [hsr, hxr]
            rw [hsi, hprod]
            ring
        _ = ∑ s' : {r : Fin d // r ≠ i} → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
              (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
              ∑ s_i : Bool, ∑ x_i : Fin t → Bool,
                colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ => ?_
            simp_rw [Finset.mul_sum]
            calc
              ∑ s_i : Bool, ∑ x_i : Fin t → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                  (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
                    (colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2)
                = ∑ s_i : Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool, ∑ x_i : Fin t → Bool,
                    (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
                      (colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool, ∑ s_i : Bool, ∑ x_i : Fin t → Bool,
                    (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
                      (colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2) :=
                  Finset.sum_comm
    rw [hsum_split]
    -- Apply 1D Le Cam to the inner `(s_i, x_i)` sum for every `(s', x')`
    have hinner : ∀ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
        2 * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t) ≤
          ∑ s_i : Bool, ∑ x_i : Fin t → Bool,
            colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2 := by
      intro x'
      have h1d := leCam_1d_bernoulli hδ_pos.le hδ_lt_half (fun x_i => aHat (eX.symm (x_i, x')) i)
      simp only [Fintype.sum_bool, radSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul,
        sub_neg_eq_add, colProb]
      rw [← Finset.sum_add_distrib]
      linarith
    have hrest_nn : ∀ (s' : {r : Fin d // r ≠ i} → Bool)
        (x' : {r : Fin d // r ≠ i} → Fin t → Bool),
        0 ≤ ∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r) := fun s' x' =>
      Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun j _ =>
        bernBitProb_nonneg (hu_bound (fun _ => s' r) i) (x' r j)
    have hsum_x' : ∀ s' : {r : Fin d // r ≠ i} → Bool,
        ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
          ∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r) = 1 := by
      intro s'
      rw [← Fintype.prod_sum (fun r x => colProb (s' r) x)]
      refine Finset.prod_eq_one fun r _ => ?_
      unfold colProb
      rw [← Fintype.prod_sum (fun (_ : Fin t) b => bernBitProb (radSign (s' r) * δ) b)]
      refine Finset.prod_eq_one fun _ _ => sum_bernBitProb _
    have hcard_s' : (Fintype.card ({r : Fin d // r ≠ i} → Bool) : ℝ) = (2 : ℝ) ^ (d - 1) := by
      have hcard_ne : Fintype.card {r : Fin d // r ≠ i} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have h1 : Fintype.card {r : Fin d // r = i} = 1 := Fintype.card_unique
        omega
      rw [Fintype.card_fun, Fintype.card_bool, hcard_ne]
      push_cast
      rfl
    have hpow_d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      conv_lhs => rw [hd1]
      rw [pow_succ']
    calc
      δ ^ 2 * (1 - 4 * δ ^ 2) ^ t
        = (1 / (2 : ℝ) ^ d) * ((2 : ℝ) ^ (d - 1) * (2 * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t))) := by
            rw [hpow_d]; field_simp [pow_ne_zero (d - 1) (two_ne_zero (α := ℝ))]
      _ = (1 / (2 : ℝ) ^ d) * ∑ s' : {r : Fin d // r ≠ i} → Bool,
            ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
              (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
                (2 * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t)) := by
            congr 1
            symm
            have hinner_eq : ∀ s' : {r : Fin d // r ≠ i} → Bool,
                ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                  (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
                    (2 * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t)) =
                2 * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t) := fun s' => by
              rw [← Finset.sum_mul, hsum_x' s', one_mul]
            simp_rw [hinner_eq]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_s']
      _ ≤ (1 / (2 : ℝ) ^ d) * ∑ s' : {r : Fin d // r ≠ i} → Bool,
            ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
              (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) *
                ∑ s_i : Bool, ∑ x_i : Fin t → Bool,
                  colProb s_i x_i * (aHat (eX.symm (x_i, x')) i - radSign s_i * δ) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
              Finset.sum_le_sum fun x' _ =>
                mul_le_mul_of_nonneg_left (hinner x') (hrest_nn s' x')) (by positivity)
  -- Sum over all coordinates `i : Fin d` and apply Bernoulli `(1 - 4 δ²)^t ≥ 1/2`
  have htotal : 2 * σ ^ 2 * (d : ℝ) * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t) ≤
      (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
        detAlgoRisk A (bernoulliLSInstance d hL σ (hu_bound s)) := by
    have hdet_rw : (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
        detAlgoRisk A (bernoulliLSInstance d hL σ (hu_bound s)) =
        (2 * σ ^ 2) * ∑ i : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ s : Fin d → Bool, ∑ ξs : Fin t → Fin d → Bool,
            (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
              (aHat ξs i - radSign (s i) * δ) ^ 2 := by
      unfold detAlgoRisk
      change (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, ∑ ξs : Fin t → Fin d → Bool,
          trajProb (bernoulliLSInstance d hL σ (hu_bound s)) t ξs *
            (bernoulliLSInstance d hL σ (hu_bound s)).excess
              (execOutput A (bernoulliLSInstance d hL σ (hu_bound s)) ξs) = _
      simp_rw [hwHat_eq, hexcess_rw, htraj_factor]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun ξs _ => by ring
    rw [hdet_rw]
    calc
      2 * σ ^ 2 * (d : ℝ) * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t)
        = (2 * σ ^ 2) * ∑ _i : Fin d, (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (2 * σ ^ 2) * ∑ i : Fin d, (1 / (2 : ℝ) ^ d) *
            ∑ s : Fin d → Bool, ∑ ξs : Fin t → Fin d → Bool,
              (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
                (aHat ξs i - radSign (s i) * δ) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcoord_lb i) (by positivity)
  have hbern : 1 / 2 ≤ (1 - 4 * δ ^ 2) ^ t := by
    have h4le1 : 4 * δ ^ 2 ≤ 1 := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      have h1 : 1 / (2 * (t : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hb := one_sub_mul_le_pow_self (show 0 ≤ 4 * δ ^ 2 by positivity) h4le1 t
    have ht_mul : (t : ℝ) * (4 * δ ^ 2) ≤ 1 / 2 := by
      calc
        (t : ℝ) * (4 * δ ^ 2) ≤ (t : ℝ) * (1 / (2 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left h4δ2_le ht_pos.le
        _ = 1 / 2 := by field_simp [ht_pos.ne']
    linarith
  have hstep : σ ^ 2 * (d : ℝ) * δ ^ 2 ≤
      2 * σ ^ 2 * (d : ℝ) * (δ ^ 2 * (1 - 4 * δ ^ 2) ^ t) := by
    have hnn : 0 ≤ 2 * σ ^ 2 * (d : ℝ) * δ ^ 2 := by positivity
    nlinarith
  exact le_trans hstep htotal


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
