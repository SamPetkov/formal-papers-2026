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

public import Papers.colt19_bad_queries.Part03

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 4)

Part 4 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- Step-`k` trace inequality for the Tier 1 elementary obstruction. -/
lemma trace_obstruction_step_k {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ L η : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hμL : μ < L) (hη : 0 < η)
    {k₁ : ℕ} (hk1_2 : 2 ≤ k₁)
    (hΔ_bound : ∀ m ≥ k₁,
      ∑ j ∈ Finset.range m, frobSq (DeltaMat alg μ m j) ≤ η * (d : ℝ) / (m : ℝ) ∧
      ∑ j ∈ Finset.range m, frobSq (DeltaMat alg L m j) ≤ η * (d : ℝ) / (m : ℝ))
    {k : ℕ} (hk : k₁ ≤ k) :
    let κ := L / μ
    let M₁ := ∑ m ∈ Finset.range k₁, Real.sqrt (frobSq (RMat alg L m))
    let M₂ := ∑ m ∈ Finset.range k₁, frobSq (RMat alg L m)
    (κ - 1) / 4 ≤
      (2 * κ / Real.sqrt 3) * Real.sqrt η + ((κ - 1) / 3) * η +
      (κ - 1) * M₁ / (Real.sqrt (d : ℝ) * (k : ℝ) ^ 2) +
      (κ - 1) * Real.sqrt (η * M₂) / (Real.sqrt (d : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ)) := by
  intro κ M₁ M₂
  have hL : 0 < L := lt_trans hμ hμL
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hκ1 : 1 < κ := (one_lt_div hμ).mpr hμL
  have hκm1_pos : 0 < κ - 1 := by linarith
  have hk2 : 2 ≤ k := le_trans hk1_2 hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ => frobSq_nonneg _
  have hres_V := trace_resolvent_V_identity alg hμ hL k
  -- LHS trace lower bound
  have htr_lhs : ((κ - 1) / 4) * ((d : ℝ) * (k : ℝ)) ≤
      Matrix.trace ((κ - 1) • (UVMat d k - ∑ m ∈ Finset.range k, UMat d k m * UVMat d m)) := by
    rw [UV_mat_eq d hk1, UUV_mat_eq d hk1, ← sub_smul, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hfrac_k : (k : ℝ) / 4 ≤
        ((k : ℝ) - 1) / 2 - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (4 * (k : ℝ)) := by
      have hdiff : ((k : ℝ) - 1) / 2 - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (4 * (k : ℝ)) - (k : ℝ) / 4 =
          ((k : ℝ) - 2) / (4 * (k : ℝ)) := by field_simp [hk_pos.ne']; ring
      have hnn : 0 ≤ ((k : ℝ) - 2) / (4 * (k : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
    have hpos : 0 ≤ (κ - 1) * (d : ℝ) := mul_nonneg hκm1_pos.le hd_pos.le
    have hmul := mul_le_mul_of_nonneg_left hfrac_k hpos
    linarith
  -- Term 1
  have htr1 : |Matrix.trace (RMat alg L k)| ≤ Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
    have h1 := abs_trace_le_sqrt_mul_frob (RMat alg L k)
    have h2 := R_mat_frob_bound alg hη.le hk1 (hΔ_bound k hk).2
    have h3 : Real.sqrt (d : ℝ) * (Real.sqrt (η * (d : ℝ) / 3) * (k : ℝ)) =
        Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
      rw [show η * (d : ℝ) / 3 = (η / 3) * (d : ℝ) by ring, Real.sqrt_mul (by positivity)]
      have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      calc
        Real.sqrt (d : ℝ) * (Real.sqrt (η / 3) * Real.sqrt (d : ℝ) * (k : ℝ))
          = Real.sqrt (η / 3) * ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (k : ℝ)) := by ring
        _ = Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by rw [hsqd]
    calc
      |Matrix.trace (RMat alg L k)| ≤ Real.sqrt (d : ℝ) * Real.sqrt (frobSq (RMat alg L k)) := h1
      _ ≤ Real.sqrt (d : ℝ) * (Real.sqrt (η * (d : ℝ) / 3) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := h3
  -- Term 2
  have htr2 : |Matrix.trace (κ • RMat alg μ k)| ≤ κ * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
    rw [Matrix.trace_smul, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < κ)]
    have h1 := abs_trace_le_sqrt_mul_frob (RMat alg μ k)
    have h2 := R_mat_frob_bound alg hη.le hk1 (hΔ_bound k hk).1
    have h3 : Real.sqrt (d : ℝ) * (Real.sqrt (η * (d : ℝ) / 3) * (k : ℝ)) =
        Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
      rw [show η * (d : ℝ) / 3 = (η / 3) * (d : ℝ) by ring, Real.sqrt_mul (by positivity)]
      have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      calc
        Real.sqrt (d : ℝ) * (Real.sqrt (η / 3) * Real.sqrt (d : ℝ) * (k : ℝ))
          = Real.sqrt (η / 3) * ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (k : ℝ)) := by ring
        _ = Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by rw [hsqd]
    calc
      κ * |Matrix.trace (RMat alg μ k)| ≤
        κ * (Real.sqrt (d : ℝ) * Real.sqrt (frobSq (RMat alg μ k))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ κ * (Real.sqrt (d : ℝ) * (Real.sqrt (η * (d : ℝ) / 3) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (by linarith)
      _ = κ * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by rw [h3]; ring
  -- Term 3
  have htr3 : |Matrix.trace (∑ m ∈ Finset.range k, UMat d k m * RMat alg L m)| ≤
      Real.sqrt (d : ℝ) * M₁ / (k : ℝ) + (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
    have hsum_tr : Matrix.trace (∑ m ∈ Finset.range k, UMat d k m * RMat alg L m) =
        (1 / (k : ℝ)) * ∑ m ∈ Finset.range k, Matrix.trace (RMat alg L m) := by
      rw [Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [UMat, Finset.mem_range.mp hm, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    rw [hsum_tr, abs_mul, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
    have habs_sum : |∑ m ∈ Finset.range k, Matrix.trace (RMat alg L m)| ≤
        Real.sqrt (d : ℝ) * ∑ m ∈ Finset.range k, Real.sqrt (frobSq (RMat alg L m)) := by
      rw [Finset.mul_sum]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun m _ => abs_trace_le_sqrt_mul_frob (RMat alg L m))
    have hsplit_sum : ∑ m ∈ Finset.range k, Real.sqrt (frobSq (RMat alg L m)) ≤
        M₁ + Real.sqrt (η * (d : ℝ) / 3) * ((k : ℝ) ^ 2 / 2) := by
      have hpt : ∀ m ∈ Finset.range k,
          Real.sqrt (frobSq (RMat alg L m)) ≤
            (if m < k₁ then Real.sqrt (frobSq (RMat alg L m)) else 0) +
            Real.sqrt (η * (d : ℝ) / 3) * (m : ℝ) := by
        intro m _
        by_cases hmk1 : m < k₁
        · simp only [hmk1, ↓reduceIte]
          have : 0 ≤ Real.sqrt (η * (d : ℝ) / 3) * (m : ℝ) := by positivity
          linarith
        · simp only [hmk1, ↓reduceIte, zero_add]
          have hm_ge : k₁ ≤ m := not_lt.mp hmk1
          exact R_mat_frob_bound alg hη.le (by omega) (hΔ_bound m hm_ge).2
      have h1 : ∑ m ∈ Finset.range k, Real.sqrt (frobSq (RMat alg L m)) ≤
          (∑ m ∈ Finset.range k, if m < k₁ then Real.sqrt (frobSq (RMat alg L m)) else 0) +
          Real.sqrt (η * (d : ℝ) / 3) * ∑ m ∈ Finset.range k, (m : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt
      have hpref : ∑ m ∈ Finset.range k,
        (if m < k₁ then Real.sqrt (frobSq (RMat alg L m)) else 0) = M₁ := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range k).filter (fun m => m < k₁) = Finset.range k₁ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      have hsum_m : ∑ m ∈ Finset.range k, (m : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
        rw [sum_range_nat_real]; nlinarith
      rw [hpref] at h1
      have h2 := mul_le_mul_of_nonneg_left hsum_m (Real.sqrt_nonneg (η * (d : ℝ) / 3))
      linarith
    have h3 : Real.sqrt (d : ℝ) * (Real.sqrt (η * (d : ℝ) / 3) * ((k : ℝ) ^ 2 / 2)) =
        (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ) ^ 2) := by
      rw [show η * (d : ℝ) / 3 = (η / 3) * (d : ℝ) by ring, Real.sqrt_mul (by positivity)]
      have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      calc
        Real.sqrt (d : ℝ) * (Real.sqrt (η / 3) * Real.sqrt (d : ℝ) * ((k : ℝ) ^ 2 / 2))
          = (1 / 2) * Real.sqrt (η / 3) *
            ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (k : ℝ) ^ 2) := by ring
        _ = (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ) ^ 2) := by rw [hsqd]
    calc
      1 / (k : ℝ) * |∑ m ∈ Finset.range k, Matrix.trace (RMat alg L m)|
        ≤ 1 / (k : ℝ) *
          (Real.sqrt (d : ℝ) * (M₁ + Real.sqrt (η * (d : ℝ) / 3) * ((k : ℝ) ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left (le_trans habs_sum
            (mul_le_mul_of_nonneg_left hsplit_sum (Real.sqrt_nonneg _))) (by positivity)
      _ = 1 / (k : ℝ) *
        (Real.sqrt (d : ℝ) * M₁ + (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ) ^ 2)) := by
          rw [mul_add, h3]
      _ = Real.sqrt (d : ℝ) * M₁ / (k : ℝ) + (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
          field_simp [hk_pos.ne']
  -- Term 4
  have htr4 : |Matrix.trace (∑ m ∈ Finset.range k, DeltaMat alg μ k m * UVMat d m)| ≤
      (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
    have hUV0 : UVMat d 0 = 0 := by simp [UVMat]
    have hterm : ∀ m ∈ Finset.range k,
        |Matrix.trace (DeltaMat alg μ k m * UVMat d m)| ≤
          ((m : ℝ) / 2) * Real.sqrt (d : ℝ) * Real.sqrt (frobSq (DeltaMat alg μ k m)) := by
      intro m _
      by_cases hm0 : m = 0
      · subst hm0; simp [hUV0]
      · rw [UV_mat_eq d (Nat.pos_of_ne_zero hm0), Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul, abs_mul]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
        have hcoef : |((m : ℝ) - 1) / 2| ≤ (m : ℝ) / 2 := by
          rw [abs_of_nonneg (by linarith)]; linarith
        calc
          |((m : ℝ) - 1) / 2| * |Matrix.trace (DeltaMat alg μ k m)|
            ≤ ((m : ℝ) / 2) * (Real.sqrt (d : ℝ) * Real.sqrt (frobSq (DeltaMat alg μ k m))) :=
              mul_le_mul hcoef (abs_trace_le_sqrt_mul_frob _) (abs_nonneg _) (by positivity)
          _ = (m : ℝ) / 2 * Real.sqrt (d : ℝ) * Real.sqrt (frobSq (DeltaMat alg μ k m)) := by ring
    have hsum_le : |Matrix.trace (∑ m ∈ Finset.range k, DeltaMat alg μ k m * UVMat d m)| ≤
        ((1 / 2) * Real.sqrt (d : ℝ)) *
          ∑ m ∈ Finset.range k, (m : ℝ) * Real.sqrt (frobSq (DeltaMat alg μ k m)) := by
      rw [Matrix.trace_sum, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
      linarith [hterm m hm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun m : ℕ => (m : ℝ)) (fun m : ℕ => Real.sqrt (frobSq (DeltaMat alg μ k m)))
    have hsq_f : ∑ m ∈ Finset.range k, Real.sqrt (frobSq (DeltaMat alg μ k m)) ^ 2 =
        ∑ m ∈ Finset.range k, frobSq (DeltaMat alg μ k m) :=
      Finset.sum_congr rfl fun m _ => Real.sq_sqrt (frobSq_nonneg _)
    rw [hsq_f] at hcs
    have hprod : (∑ m ∈ Finset.range k, (m : ℝ) ^ 2) * ∑ m ∈ Finset.range k,
      frobSq (DeltaMat alg μ k m) ≤
        (η * (d : ℝ) / 3) * (k : ℝ) ^ 2 := by
      calc
        (∑ m ∈ Finset.range k, (m : ℝ) ^ 2) * ∑ m ∈ Finset.range k, frobSq (DeltaMat alg μ k m)
          ≤ ((k : ℝ) ^ 3 / 3) * (η * (d : ℝ) / (k : ℝ)) :=
            mul_le_mul (sum_range_sq_le_cube_div_three k) (hΔ_bound k hk).1
              (Finset.sum_nonneg fun _ _ => frobSq_nonneg _) (by positivity)
        _ = (η * (d : ℝ) / 3) * (k : ℝ) ^ 2 := by field_simp [hk_pos.ne']
    have hcs_sqrt : ∑ m ∈ Finset.range k, (m : ℝ) * Real.sqrt (frobSq (DeltaMat alg μ k m)) ≤
        Real.sqrt (η * (d : ℝ) / 3) * (k : ℝ) := by
      have h1 : (∑ m ∈ Finset.range k, (m : ℝ) * Real.sqrt (frobSq (DeltaMat alg μ k m))) ^ 2 ≤
          (Real.sqrt (η * (d : ℝ) / 3) * (k : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact le_trans hcs hprod
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun m _ =>
        mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _)),
        Real.sqrt_sq (by positivity)] at h2
    have h3 : ((1 / 2) * Real.sqrt (d : ℝ)) * (Real.sqrt (η * (d : ℝ) / 3) * (k : ℝ)) =
        (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by
      rw [show η * (d : ℝ) / 3 = (η / 3) * (d : ℝ) by ring, Real.sqrt_mul (by positivity)]
      have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      calc
        1 / 2 * Real.sqrt (d : ℝ) * (Real.sqrt (η / 3) * Real.sqrt (d : ℝ) * (k : ℝ))
          = 1 / 2 * Real.sqrt (η / 3) * ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (k : ℝ)) := by
            ring
        _ = 1 / 2 * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) := by rw [hsqd]
    exact le_trans hsum_le (by rw [← h3]; exact mul_le_mul_of_nonneg_left hcs_sqrt (by positivity))
  -- Term 5
  have htr5 : |Matrix.trace (∑ m ∈ Finset.range k, DeltaMat alg μ k m * RMat alg L m)| ≤
      Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ) + (η / 3) * ((d : ℝ) * (k : ℝ)) := by
    rw [Matrix.trace_sum]
    have h1 : |∑ m ∈ Finset.range k, Matrix.trace (DeltaMat alg μ k m * RMat alg L m)| ≤
        ∑ m ∈ Finset.range k,
          Real.sqrt (frobSq (DeltaMat alg μ k m)) * Real.sqrt (frobSq (RMat alg L m)) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun m _ => abs_trace_mul_le_frob_mul_frob _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun m : ℕ => Real.sqrt (frobSq (DeltaMat alg μ k m)))
      (fun m : ℕ => Real.sqrt (frobSq (RMat alg L m)))
    have hsq1 : ∑ m ∈ Finset.range k, Real.sqrt (frobSq (DeltaMat alg μ k m)) ^ 2 =
        ∑ m ∈ Finset.range k, frobSq (DeltaMat alg μ k m) :=
      Finset.sum_congr rfl fun m _ => Real.sq_sqrt (frobSq_nonneg _)
    have hsq2 : ∑ m ∈ Finset.range k, Real.sqrt (frobSq (RMat alg L m)) ^ 2 =
        ∑ m ∈ Finset.range k, frobSq (RMat alg L m) :=
      Finset.sum_congr rfl fun m _ => Real.sq_sqrt (frobSq_nonneg _)
    rw [hsq1, hsq2] at hcs
    have hsumR2 : ∑ m ∈ Finset.range k,
      frobSq (RMat alg L m) ≤ M₂ + (η * (d : ℝ) / 9) * (k : ℝ) ^ 3 := by
      have hpt : ∀ m ∈ Finset.range k,
          frobSq (RMat alg L m) ≤
            (if m < k₁ then frobSq (RMat alg L m) else 0) + (η * (d : ℝ) / 3) * (m : ℝ) ^ 2 := by
        intro m _
        by_cases hmk1 : m < k₁
        · simp only [hmk1, ↓reduceIte];
            linarith [show 0 ≤ (η * (d : ℝ) / 3) * (m : ℝ) ^ 2 by positivity]
        · simp only [hmk1, ↓reduceIte, zero_add]
          have hm_ge : k₁ ≤ m := not_lt.mp hmk1
          have hb := R_mat_frob_bound alg hη.le (by omega) (hΔ_bound m hm_ge).2
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
          rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt (by positivity)] at hsq
          exact hsq
      have hle1 : ∑ m ∈ Finset.range k, frobSq (RMat alg L m) ≤
          (∑ m ∈ Finset.range k, if m < k₁ then frobSq (RMat alg L m) else 0) +
          (η * (d : ℝ) / 3) * ∑ m ∈ Finset.range k, (m : ℝ) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt
      have hpref : ∑ m ∈ Finset.range k, (if m < k₁ then frobSq (RMat alg L m) else 0) = M₂ := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range k).filter (fun m => m < k₁) = Finset.range k₁ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      rw [hpref] at hle1
      have hcube := mul_le_mul_of_nonneg_left (sum_range_sq_le_cube_div_three k) (by
        positivity : 0 ≤ η * (d : ℝ) / 3)
      linarith [show (η * (d : ℝ) / 3) * ((k : ℝ) ^ 3 / 3) =
        (η * (d : ℝ) / 9) * (k : ℝ) ^ 3 by ring]
    have hprod : (∑ m ∈ Finset.range k, frobSq (DeltaMat alg μ k m)) *
      (∑ m ∈ Finset.range k, frobSq (RMat alg L m)) ≤
        (Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ) + (η / 3) * ((d : ℝ) * (k : ℝ))) ^ 2 := by
      have hmul : (∑ m ∈ Finset.range k, frobSq (DeltaMat alg μ k m)) *
        (∑ m ∈ Finset.range k, frobSq (RMat alg L m)) ≤
          (η * (d : ℝ) / (k : ℝ)) * (M₂ + (η * (d : ℝ) / 9) * (k : ℝ) ^ 3) :=
        mul_le_mul (hΔ_bound k hk).1 hsumR2 (Finset.sum_nonneg fun _ _ => frobSq_nonneg _) (by
          positivity)
      have hprod_nn : 0 ≤ η * (d : ℝ) * M₂ := mul_nonneg (mul_nonneg hη.le hd_pos.le) hM₂_nn
      have hexp :
        (Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ) + (η / 3) * ((d : ℝ) * (k : ℝ))) ^ 2 =
          η * (d : ℝ) * M₂ / (k : ℝ) + (η / 3) ^ 2 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 +
          2 * (Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ)) *
            ((η / 3) * ((d : ℝ) * (k : ℝ))) := by
        rw [add_sq, div_pow, Real.sq_sqrt hprod_nn, Real.sq_sqrt hk_pos.le]
        ring
      have hcross : 0 ≤ 2 * (Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ)) *
          ((η / 3) * ((d : ℝ) * (k : ℝ))) :=
        mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (mul_nonneg (div_nonneg hη.le (by norm_num)) (mul_nonneg hd_pos.le hk_pos.le))
      have hrhs : (η * (d : ℝ) / (k : ℝ)) * (M₂ + (η * (d : ℝ) / 9) * (k : ℝ) ^ 3) =
          η * (d : ℝ) * M₂ / (k : ℝ) + (η / 3) ^ 2 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']; ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt (le_trans hcs hprod)
    have hrhs_nn : 0 ≤
      Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ) + (η / 3) * ((d : ℝ) * (k : ℝ)) :=
      add_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (div_nonneg hη.le (by norm_num)) (mul_nonneg hd_pos.le hk_pos.le))
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.sqrt_sq hrhs_nn] at hsqrt
    exact le_trans h1 hsqrt
  -- Assemble all 5 trace bounds
  have htr_eq := congrArg Matrix.trace hres_V
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr_eq
  have hsum_abs :
      Matrix.trace ((κ - 1) • (UVMat d k - ∑ m ∈ Finset.range k, UMat d k m * UVMat d m)) ≤
        |Matrix.trace (RMat alg L k)| + |Matrix.trace (κ • RMat alg μ k)| +
        (κ - 1) * |Matrix.trace (∑ m ∈ Finset.range k, UMat d k m * RMat alg L m)| +
        (κ - 1) * |Matrix.trace (∑ m ∈ Finset.range k, DeltaMat alg μ k m * UVMat d m)| +
        (κ - 1) * |Matrix.trace (∑ m ∈ Finset.range k, DeltaMat alg μ k m * RMat alg L m)| := by
    have htr_smul : Matrix.trace (κ • RMat alg μ k) = κ * Matrix.trace (RMat alg μ k) := by
      rw [Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub]
    dsimp only [κ] at htr_eq ⊢
    rw [htr_eq]
    have ha1 := le_abs_self (Matrix.trace (RMat alg L k))
    have ha2 : -(L / μ * Matrix.trace (RMat alg μ k)) ≤
      |Matrix.trace ((L / μ) • RMat alg μ k)| := by
      rw [htr_smul]; exact neg_le_abs _
    have ha3 :=
      mul_le_mul_of_nonneg_left (le_abs_self (Matrix.trace (∑ m ∈ Finset.range k,
      UMat d k m * RMat alg L m))) hκm1_pos.le
    have ha4 :=
      mul_le_mul_of_nonneg_left (le_abs_self (Matrix.trace (∑ m ∈ Finset.range k,
      DeltaMat alg μ k m * UVMat d m))) hκm1_pos.le
    have ha5 :=
      mul_le_mul_of_nonneg_left (le_abs_self (Matrix.trace (∑ m ∈ Finset.range k,
      DeltaMat alg μ k m * RMat alg L m))) hκm1_pos.le
    linarith
  have htotal_dk :
      ((κ - 1) / 4) * ((d : ℝ) * (k : ℝ)) ≤
        ((2 * κ / Real.sqrt 3) * Real.sqrt η + ((κ - 1) / 3) * η +
        (κ - 1) * M₁ / (Real.sqrt (d : ℝ) * (k : ℝ) ^ 2) +
        (κ - 1) * Real.sqrt (η * M₂) / (Real.sqrt (d : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ))) *
        ((d : ℝ) * (k : ℝ)) := by
    have hcomb :
        |Matrix.trace (RMat alg L k)| + |Matrix.trace (κ • RMat alg μ k)| +
        (κ - 1) * |Matrix.trace (∑ m ∈ Finset.range k, UMat d k m * RMat alg L m)| +
        (κ - 1) * |Matrix.trace (∑ m ∈ Finset.range k, DeltaMat alg μ k m * UVMat d m)| +
        (κ - 1) * |Matrix.trace (∑ m ∈ Finset.range k, DeltaMat alg μ k m * RMat alg L m)| ≤
        Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) +
        κ * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) +
        (κ - 1) *
          (Real.sqrt (d : ℝ) * M₁ / (k : ℝ) + (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ))) +
        (κ - 1) * ((1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ))) +
        (κ - 1) *
          (Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ) + (η / 3) * ((d : ℝ) * (k : ℝ))) := by
      have h3' := mul_le_mul_of_nonneg_left htr3 hκm1_pos.le
      have h4' := mul_le_mul_of_nonneg_left htr4 hκm1_pos.le
      have h5' := mul_le_mul_of_nonneg_left htr5 hκm1_pos.le
      linarith [htr1, htr2]
    have hrhs_eq :
        Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) +
        κ * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ)) +
        (κ - 1) *
          (Real.sqrt (d : ℝ) * M₁ / (k : ℝ) + (1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ))) +
        (κ - 1) * ((1 / 2) * Real.sqrt (η / 3) * ((d : ℝ) * (k : ℝ))) +
        (κ - 1) *
          (Real.sqrt (η * (d : ℝ) * M₂) / Real.sqrt (k : ℝ) + (η / 3) * ((d : ℝ) * (k : ℝ))) =
        ((2 * κ / Real.sqrt 3) * Real.sqrt η + ((κ - 1) / 3) * η +
        (κ - 1) * M₁ / (Real.sqrt (d : ℝ) * (k : ℝ) ^ 2) +
        (κ - 1) * Real.sqrt (η * M₂) / (Real.sqrt (d : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ))) *
        ((d : ℝ) * (k : ℝ)) := by
      have hsqrt3 : Real.sqrt (η / 3) = Real.sqrt η / Real.sqrt 3 := Real.sqrt_div hη.le 3
      have hsqd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hrt_d : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hrt_k : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hrt_3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      have hsqrt_M2 : Real.sqrt (η * (d : ℝ) * M₂) = Real.sqrt (d : ℝ) * Real.sqrt (η * M₂) := by
        rw [show η * (d : ℝ) * M₂ = (d : ℝ) * (η * M₂) by ring, Real.sqrt_mul hd_pos.le]
      rw [hsqrt3, hsqrt_M2]
      field_simp [hrt_d, hrt_k, hrt_3, hk_pos.ne']
      ring_nf
      rw [hsqd]
    linarith [htr_lhs, hsum_abs, hcomb]
  exact le_of_mul_le_mul_right htotal_dk (by positivity)

/-- Core Tier 1 elementary trace obstruction (dimension-independent!):
if `∑_{j < k} ‖K_λ(k, j)‖_F² ≤ (1 + ε) d / (k + 1)` and `‖C_λ(k)‖_F² ≤ B² / (k + 1)`
for all `k ≥ k₀` and `λ ∈ {μ, L}` with `0 < μ < L`, then `((1 - μ / L)² / 36) < ε`. -/
theorem trace_obstruction_eps_lower {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ L ε B : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hμL : μ < L) (hε0 : 0 ≤ ε) (hB0 : 0 ≤ B)
    (k₀ : ℕ)
    (hvar_μ : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg μ k j) ≤
      (1 + ε) * (d : ℝ) / ((k : ℝ) + 1))
    (hvar_L : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg L k j) ≤
      (1 + ε) * (d : ℝ) / ((k : ℝ) + 1))
    (hbias_μ : ∀ k ≥ k₀, frobSq (CMat alg μ k) ≤ B ^ 2 / ((k : ℝ) + 1))
    (hbias_L : ∀ k ≥ k₀, frobSq (CMat alg L k) ≤ B ^ 2 / ((k : ℝ) + 1)) :
    (1 - μ / L) ^ 2 / 36 < ε := by
  by_contra hle
  push Not at hle
  have hL : 0 < L := lt_trans hμ hμL
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let κ : ℝ := L / μ
  have hκ1 : 1 < κ := (one_lt_div hμ).mpr hμL
  have hκ_pos : 0 < κ := by linarith
  have hκm1_pos : 0 < κ - 1 := by linarith
  have hε_le : ε ≤ ((κ - 1) / (6 * κ)) ^ 2 := by
    have h1 : (1 - μ / L) ^ 2 / 36 = ((κ - 1) / (6 * κ)) ^ 2 := by
      simp only [κ]; field_simp [hμ.ne', hL.ne']; ring
    linarith
  have hgap_ε : (2 * κ / Real.sqrt 3) * Real.sqrt ε + ((κ - 1) / 3) * ε < (κ - 1) / 4 := by
    have hsqrt_ε : Real.sqrt ε ≤ (κ - 1) / (6 * κ) := by
      calc
        Real.sqrt ε ≤ Real.sqrt (((κ - 1) / (6 * κ)) ^ 2) := Real.sqrt_le_sqrt hε_le
        _ = (κ - 1) / (6 * κ) := Real.sqrt_sq (by positivity)
    have hterm1 : (2 * κ / Real.sqrt 3) * Real.sqrt ε ≤ (κ - 1) / (3 * Real.sqrt 3) := by
      calc
        (2 * κ / Real.sqrt 3) * Real.sqrt ε
          ≤ (2 * κ / Real.sqrt 3) * ((κ - 1) / (6 * κ)) :=
            mul_le_mul_of_nonneg_left hsqrt_ε (by positivity)
        _ = (κ - 1) / (3 * Real.sqrt 3) := by
            field_simp [hκ_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
            ring
    have hε_le_36 : ε ≤ 1 / 36 := by
      have hfrac : (κ - 1) / (6 * κ) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc
        ε ≤ ((κ - 1) / (6 * κ)) ^ 2 := hε_le
        _ ≤ (1 / 6) ^ 2 := pow_le_pow_left₀ (by positivity) hfrac 2
        _ = 1 / 36 := by norm_num
    have hsqrt3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by
      have hsq : ((17 : ℝ) / 10) ^ 2 < 3 := by norm_num
      have h := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at h
    have h13 : (1 : ℝ) / (3 * Real.sqrt 3) < 10 / 51 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hterm1_lt : (κ - 1) / (3 * Real.sqrt 3) < (κ - 1) * (10 / 51) := by
      calc
        (κ - 1) / (3 * Real.sqrt 3) = (κ - 1) * (1 / (3 * Real.sqrt 3)) := by ring
        _ < (κ - 1) * (10 / 51) := mul_lt_mul_of_pos_left h13 hκm1_pos
    have hterm2 : ((κ - 1) / 3) * ε ≤ (κ - 1) * (1 / 108) := by
      calc
        ((κ - 1) / 3) * ε ≤ ((κ - 1) / 3) * (1 / 36) :=
          mul_le_mul_of_nonneg_left hε_le_36 (by linarith)
        _ = (κ - 1) * (1 / 108) := by ring
    have hconst : (κ - 1) * (10 / 51) + (κ - 1) * (1 / 108) < (κ - 1) / 4 := by nlinarith
    linarith
  let gap0 : ℝ := (κ - 1) / 4 - ((2 * κ / Real.sqrt 3) * Real.sqrt ε + ((κ - 1) / 3) * ε)
  have hgap0 : 0 < gap0 := sub_pos.mpr hgap_ε
  let δ : ℝ := min ((gap0 * Real.sqrt 3 / (8 * κ)) ^ 2) (gap0 / (4 * (κ - 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let η : ℝ := ε + δ
  have hη_pos : 0 < η := by linarith
  have hgap_η : (2 * κ / Real.sqrt 3) * Real.sqrt η + ((κ - 1) / 3) * η < (κ - 1) / 4 := by
    have hsqrt_add : Real.sqrt (ε + δ) ≤ Real.sqrt ε + Real.sqrt δ := by
      have h1 : ε + δ ≤ (Real.sqrt ε + Real.sqrt δ) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hε0, Real.sq_sqrt hδ_pos.le]
        have : 0 ≤ 2 * Real.sqrt ε * Real.sqrt δ := by positivity
        linarith
      calc
        Real.sqrt (ε + δ) ≤ Real.sqrt ((Real.sqrt ε + Real.sqrt δ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt ε + Real.sqrt δ := Real.sqrt_sq (by positivity)
    have hsqrt_δ : Real.sqrt δ ≤ gap0 * Real.sqrt 3 / (8 * κ) := by
      calc
        Real.sqrt δ ≤ Real.sqrt ((gap0 * Real.sqrt 3 / (8 * κ)) ^ 2) :=
          Real.sqrt_le_sqrt (min_le_left _ _)
        _ = gap0 * Real.sqrt 3 / (8 * κ) := Real.sqrt_sq (by positivity)
    have h1 : (2 * κ / Real.sqrt 3) * Real.sqrt δ ≤ gap0 / 4 := by
      calc
        (2 * κ / Real.sqrt 3) * Real.sqrt δ
          ≤ (2 * κ / Real.sqrt 3) * (gap0 * Real.sqrt 3 / (8 * κ)) :=
            mul_le_mul_of_nonneg_left hsqrt_δ (by positivity)
        _ = gap0 / 4 := by
            field_simp [hκ_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
            ring
    have h2 : ((κ - 1) / 3) * δ ≤ gap0 / 12 := by
      calc
        ((κ - 1) / 3) * δ ≤ ((κ - 1) / 3) * (gap0 / (4 * (κ - 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = gap0 / 12 := by field_simp [hκm1_pos.ne']; ring
    have h3 : (2 * κ / Real.sqrt 3) * Real.sqrt η ≤
        (2 * κ / Real.sqrt 3) * Real.sqrt ε + (2 * κ / Real.sqrt 3) * Real.sqrt δ := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_add (by positivity : 0 ≤ 2 * κ / Real.sqrt 3)
      linarith
    have h4 : ((κ - 1) / 3) * η = ((κ - 1) / 3) * ε + ((κ - 1) / 3) * δ := by ring
    linarith [show gap0 =
      (κ - 1) / 4 - ((2 * κ / Real.sqrt 3) * Real.sqrt ε + ((κ - 1) / 3) * ε) from rfl]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * B / (δ * Real.sqrt (d : ℝ))) ^ 2)
  let k₁ : ℕ := max (max k₀ 2) N₁
  have hk1_k0 : k₀ ≤ k₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk1_2 : 2 ≤ k₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk1_N1 : N₁ ≤ k₁ := le_max_right _ _
  have hΔ_bound : ∀ m ≥ k₁,
      ∑ j ∈ Finset.range m, frobSq (DeltaMat alg μ m j) ≤ η * (d : ℝ) / (m : ℝ) ∧
      ∑ j ∈ Finset.range m, frobSq (DeltaMat alg L m j) ≤ η * (d : ℝ) / (m : ℝ) := by
    intro m hm
    have hm_k0 : k₀ ≤ m := le_trans hk1_k0 hm
    have hm_1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_1
    have htail : 2 * B * Real.sqrt (d : ℝ) / ((m : ℝ) * Real.sqrt ((m : ℝ) + 1)) ≤
        δ * (d : ℝ) / (m : ℝ) := by
      have hm1_gt : (2 * B / (δ * Real.sqrt (d : ℝ))) ^ 2 < (m : ℝ) + 1 := by
        have : (N₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans hk1_N1 hm)
        linarith
      have hsqrt_gt : 2 * B / (δ * Real.sqrt (d : ℝ)) ≤ Real.sqrt ((m : ℝ) + 1) := by
        calc
          2 * B / (δ * Real.sqrt (d : ℝ))
            = Real.sqrt ((2 * B / (δ * Real.sqrt (d : ℝ))) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt hm1_gt.le
      have hmul : 2 * B ≤ Real.sqrt ((m : ℝ) + 1) * (δ * Real.sqrt (d : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp hsqrt_gt
      have hmul2 : 2 * B * Real.sqrt (d : ℝ) ≤ δ * (d : ℝ) * Real.sqrt ((m : ℝ) + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (d : ℝ))
        have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        calc
          2 * B * Real.sqrt (d : ℝ)
            ≤ Real.sqrt ((m : ℝ) + 1) * (δ * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) := h1
          _ = δ * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * Real.sqrt ((m : ℝ) + 1) := by ring
          _ = δ * (d : ℝ) * Real.sqrt ((m : ℝ) + 1) := by rw [hsqd]
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    have hμb := delta_mat_pythagorean alg hε0 hB0 hm_1 (hvar_μ m hm_k0) (hbias_μ m hm_k0)
    have hLb := delta_mat_pythagorean alg hε0 hB0 hm_1 (hvar_L m hm_k0) (hbias_L m hm_k0)
    have hsum_eq : ε * (d : ℝ) / (m : ℝ) + δ * (d : ℝ) / (m : ℝ) = η * (d : ℝ) / (m : ℝ) := by
      simp only [η]; ring
    exact ⟨by linarith, by linarith⟩
  let M₁ : ℝ := ∑ m ∈ Finset.range k₁, Real.sqrt (frobSq (RMat alg L m))
  let M₂ : ℝ := ∑ m ∈ Finset.range k₁, frobSq (RMat alg L m)
  let margin : ℝ := (κ - 1) / 4 - ((2 * κ / Real.sqrt 3) * Real.sqrt η + ((κ - 1) / 3) * η)
  have hmargin : 0 < margin := sub_pos.mpr hgap_η
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max ((4 * (κ - 1) * M₁) / (Real.sqrt (d : ℝ) * margin))
    ((4 * (κ - 1) * Real.sqrt (η * M₂)) / (Real.sqrt (d : ℝ) * margin)))
  let k : ℕ := max k₁ (max N₂ 1)
  have hk_k1 : k₁ ≤ k := le_max_left _ _
  have hk_N2 : N₂ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_1 : 1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_1
  have hsqrt_k_ge1 : 1 ≤ Real.sqrt (k : ℝ) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hk_ge1
  have hpref1 : (κ - 1) * M₁ / (Real.sqrt (d : ℝ) * (k : ℝ) ^ 2) ≤ margin / 4 := by
    have hgt : 4 * (κ - 1) * M₁ / (Real.sqrt (d : ℝ) * margin) < (k : ℝ) := by
      have : (N₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_N2
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₂ this)
    have hmul : 4 * (κ - 1) * M₁ ≤ (k : ℝ) * (Real.sqrt (d : ℝ) * margin) :=
      ((div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr hd_pos) hmargin)).mp hgt).le
    rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hd_pos) (pow_pos hk_pos 2)) (by norm_num)]
    have hk2_ge : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge1 hk_pos.le
        _ = (k : ℝ) ^ 2 := (sq _).symm
    have hnn : 0 ≤ Real.sqrt (d : ℝ) * margin := mul_nonneg (Real.sqrt_nonneg _) hmargin.le
    calc
      (κ - 1) * M₁ * 4 = 4 * (κ - 1) * M₁ := by ring
      _ ≤ (k : ℝ) * (Real.sqrt (d : ℝ) * margin) := hmul
      _ ≤ (k : ℝ) ^ 2 * (Real.sqrt (d : ℝ) * margin) := mul_le_mul_of_nonneg_right hk2_ge hnn
      _ = margin * (Real.sqrt (d : ℝ) * (k : ℝ) ^ 2) := by ring
  have hpref2 : (κ - 1) * Real.sqrt (η * M₂) / (Real.sqrt (d : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ)) ≤
      margin / 4 := by
    have hgt : 4 * (κ - 1) * Real.sqrt (η * M₂) / (Real.sqrt (d : ℝ) * margin) < (k : ℝ) := by
      have : (N₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_N2
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₂ this)
    have hmul : 4 * (κ - 1) * Real.sqrt (η * M₂) ≤ (k : ℝ) * (Real.sqrt (d : ℝ) * margin) :=
      ((div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr hd_pos) hmargin)).mp hgt).le
    rw [div_le_div_iff₀ (mul_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) hk_pos)
      (Real.sqrt_pos.mpr hk_pos)) (by norm_num)]
    have hkk : (k : ℝ) ≤ (k : ℝ) * Real.sqrt (k : ℝ) := by
      calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_left hsqrt_k_ge1 hk_pos.le
    have hnn : 0 ≤ Real.sqrt (d : ℝ) * margin := mul_nonneg (Real.sqrt_nonneg _) hmargin.le
    calc
      (κ - 1) * Real.sqrt (η * M₂) * 4 = 4 * (κ - 1) * Real.sqrt (η * M₂) := by ring
      _ ≤ (k : ℝ) * (Real.sqrt (d : ℝ) * margin) := hmul
      _ ≤ ((k : ℝ) * Real.sqrt (k : ℝ)) * (Real.sqrt (d : ℝ) * margin) :=
          mul_le_mul_of_nonneg_right hkk hnn
      _ = margin * (Real.sqrt (d : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
  have hk_bound := trace_obstruction_step_k alg hd hμ hμL hη_pos hk1_2 hΔ_bound hk_k1
  dsimp only at hk_bound
  linarith [show margin =
    (κ - 1) / 4 - ((2 * κ / Real.sqrt 3) * Real.sqrt η + ((κ - 1) / 3) * η) from rfl]

/-- **Tier 1 Theorem (Claim (II) `> 1` for EVERY `0 < μ < L` and EVERY `d ≥ 1`):**
For every non-adaptive algorithm `alg` on strongly convex least squares `InLSClass d μ L D σ`,
`limsup_{t→∞} (supNonAdaptiveRisk alg ... (t+1) / minimaxRate ... (t+1)) ≥ 1 + (1 - μ/L)²/36 > 1`.
-/
theorem stronglyConvex_limsup_ge_trace_bound {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ L D σ : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hμL : μ < L) (hD : 0 < D) (hσ : 0 < σ) :
    ENNReal.ofReal (1 + (1 - μ / L) ^ 2 / 36) ≤
      Filter.limsup (fun t : ℕ =>
        supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
          minimaxRate d (InLSClass d μ L D σ) (t + 1)) Filter.atTop := by
  have hL : 0 < L := lt_trans hμ hμL
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_contra hlt
  push Not at hlt
  -- Obtain a real `r < 1 + (1 - μ/L)²/36` strictly above the `limsup`
  let target : ℝ := 1 + (1 - μ / L) ^ 2 / 36
  have htarget_pos : 0 < target := by positivity
  let Lval : ENNReal := Filter.limsup (fun t : ℕ =>
    supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
      minimaxRate d (InLSClass d μ L D σ) (t + 1)) Filter.atTop
  have hLval_ne_top : Lval ≠ ⊤ := ne_top_of_lt hlt
  have htoReal_lt : Lval.toReal < target := by
    have h1 := (ENNReal.toReal_lt_toReal hLval_ne_top ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal htarget_pos.le] at h1
  let r : ℝ := max 1 ((Lval.toReal + target) / 2)
  have hr_ge1 : 1 ≤ r := le_max_left _ _
  have hr_lt_target : r < target := by
    refine max_lt ?_ (by linarith)
    have hgap_pos : 0 < (1 - μ / L) ^ 2 / 36 := by
      have hne : 1 - μ / L ≠ 0 := by
        have : μ / L < 1 := (div_lt_one hL).mpr hμL
        linarith
      positivity
    dsimp only [target]; linarith
  have hLval_lt_r : Lval < ENNReal.ofReal r := by
    have h1 : Lval.toReal < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [← ENNReal.ofReal_toReal hLval_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h1
  -- Eventually `supNonAdaptiveRisk (t+1) / minimaxRate (t+1) < ENNReal.ofReal r`
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
        minimaxRate d (InLSClass d μ L D σ) (t + 1) < ENNReal.ofReal r :=
    Filter.eventually_lt_of_limsup_lt hLval_lt_r
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  -- Pick `ε := (r - 1 + (target - 1)) / 2 < (1 - μ/L)²/36`, so `r < 1 + ε < target`
  let ε : ℝ := ((r - 1) + (1 - μ / L) ^ 2 / 36) / 2
  have hε0 : 0 ≤ ε := by
    have h1 : 0 ≤ r - 1 := by linarith
    have h2 : 0 ≤ (1 - μ / L) ^ 2 / 36 := by positivity
    dsimp only [ε]; linarith
  have hr_lt_1ε : r < 1 + ε := by dsimp only [ε, target] at *; linarith
  have hε_le_gap : ε ≤ (1 - μ / L) ^ 2 / 36 := by dsimp only [ε, target] at *; linarith
  -- Choose `T₂` so that for all `k ≥ T₂`, `r * (1 + L² D² / (μ σ² d (k+1))) ≤ 1 + ε`
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt (r * (L ^ 2 * D ^ 2) / ((1 + ε - r) * (μ * σ ^ 2 * (d : ℝ))))
  let k₀ : ℕ := max T₁ T₂
  have hsup_k : ∀ k ≥ k₀,
      supNonAdaptiveRisk alg (InLSClass d μ L D σ) (k + 1) ≤
        ENNReal.ofReal ((1 + ε) * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1))) := by
    intro k hk
    have hk_T1 : T₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk_T2 : T₂ ≤ k := le_trans (le_max_right _ _) hk
    have hdiv_lt := hT₁ k hk_T1
    have hR_pos := minimaxRate_pos (μ := μ) (L := L) (D := D) (σ := σ)
      hd (Nat.succ_pos k) hL hμL.le hD hσ
    have hR_top := minimaxRate_ne_top_stronglyConvex (d := d) (μ := μ) (L := L) (D := D) (σ := σ)
      (Nat.succ_pos k) hμ hL
    have hmul_le : supNonAdaptiveRisk alg (InLSClass d μ L D σ) (k + 1) ≤
        ENNReal.ofReal r * minimaxRate d (InLSClass d μ L D σ) (k + 1) := by
      exact (ENNReal.div_le_iff hR_pos.ne' hR_top).mp hdiv_lt.le
    have hR_le := minimaxRate_le_stronglyConvex (d := d) (μ := μ) (L := L) (D := D) (σ := σ)
      (Nat.succ_pos k) hμ hL
    have hprod_le : ENNReal.ofReal r * minimaxRate d (InLSClass d μ L D σ) (k + 1) ≤
        ENNReal.ofReal (r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
          L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2))) := by
      calc
        ENNReal.ofReal r * minimaxRate d (InLSClass d μ L D σ) (k + 1)
          ≤ ENNReal.ofReal r * ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) +
              L ^ 2 * D ^ 2 / (2 * μ * ((k + 1 : ℕ) : ℝ) ^ 2)) := mul_le_mul_right hR_le _
        _ = ENNReal.ofReal (r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
              L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2))) := by
            rw [← ENNReal.ofReal_mul (by linarith)]; push_cast; rfl
    have hreal_le :
        r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
          L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2)) ≤
        (1 + ε) * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hgt : r * (L ^ 2 * D ^ 2) / ((1 + ε - r) * (μ * σ ^ 2 * (d : ℝ))) < (k : ℝ) + 1 := by
        have : (T₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_T2
        linarith
      have hden : 0 < (1 + ε - r) * (μ * σ ^ 2 * (d : ℝ)) :=
        mul_pos (sub_pos.mpr hr_lt_1ε) (by positivity)
      have h1 : r * (L ^ 2 * D ^ 2) ≤ ((k : ℝ) + 1) * ((1 + ε - r) * (μ * σ ^ 2 * (d : ℝ))) :=
        ((div_lt_iff₀ hden).mp hgt).le
      have hdiff : (1 + ε) * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) -
          r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
            L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2)) =
          (((k : ℝ) + 1) * ((1 + ε - r) * (μ * σ ^ 2 * (d : ℝ))) - r * (L ^ 2 * D ^ 2)) /
            (2 * μ * ((k : ℝ) + 1) ^ 2) := by
        field_simp [hμ.ne', hk1_pos.ne']; ring
      have hnn : 0 ≤ (((k : ℝ) + 1) * ((1 + ε - r) * (μ * σ ^ 2 * (d : ℝ))) - r * (L ^ 2 * D ^ 2)) /
          (2 * μ * ((k : ℝ) + 1) ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    exact le_trans hmul_le (le_trans hprod_le (ENNReal.ofReal_le_ofReal hreal_le))
  -- Apply `extract_row_and_bias_bounds` and `trace_obstruction_eps_lower`!
  let B : ℝ := Real.sqrt ((1 + ε) * σ ^ 2 * (d : ℝ) ^ 2 / (μ * D ^ 2))
  have hBsq : B ^ 2 = (1 + ε) * σ ^ 2 * (d : ℝ) ^ 2 / (μ * D ^ 2) := Real.sq_sqrt (by positivity)
  have hμ_ext := fun k hk => extract_row_and_bias_bounds alg hd hμ le_rfl hμL.le hD hσ
    (by linarith : 0 ≤ 1 + ε) (hsup_k k hk)
  have hL_ext := fun k hk => extract_row_and_bias_bounds alg hd hL hμL.le le_rfl hD hσ
    (by linarith : 0 ≤ 1 + ε) (hsup_k k hk)
  have hbias_μ : ∀ k ≥ k₀, frobSq (CMat alg μ k) ≤ B ^ 2 / ((k : ℝ) + 1) := by
    intro k hk
    have hb := (hμ_ext k hk).2.2
    rw [hBsq, div_div]
    exact hb
  have hbias_L : ∀ k ≥ k₀, frobSq (CMat alg L k) ≤ B ^ 2 / ((k : ℝ) + 1) := by
    intro k hk
    have hb := (hL_ext k hk).2.2
    rw [hBsq, div_div]
    have hle_div : (1 + ε) * σ ^ 2 * (d : ℝ) ^ 2 / (L * D ^ 2 * ((k : ℝ) + 1)) ≤
        (1 + ε) * σ ^ 2 * (d : ℝ) ^ 2 / (μ * D ^ 2 * ((k : ℝ) + 1)) := by gcongr
    exact le_trans hb hle_div
  have hcontra := trace_obstruction_eps_lower alg hd hμ hμL hε0 (Real.sqrt_nonneg _) k₀
    (fun k hk => (hμ_ext k hk).1) (fun k hk => (hL_ext k hk).1) hbias_μ hbias_L
  linarith

/-! ## Section 6A: Self-Contained Complex Arithmetic, Exponential, Logarithm, and Power -/

/-- Lightweight complex numbers `ℝ × ℝ` (avoids unbuilt `Analysis.Complex` oleans). -/
@[ext]
structure C2 where
  /-- Field `re` of `C2`. -/
  re : ℝ
  /-- Field `im` of `C2`. -/
  im : ℝ

namespace C2

instance : Zero C2 := ⟨⟨0, 0⟩⟩
instance : One C2 := ⟨⟨1, 0⟩⟩
instance : Add C2 := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg C2 := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub C2 := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul C2 := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : SMul ℝ C2 := ⟨fun c z => ⟨c * z.re, c * z.im⟩⟩

@[simp] lemma zero_re : (0 : C2).re = 0 := rfl
@[simp] lemma zero_im : (0 : C2).im = 0 := rfl
@[simp] lemma one_re : (1 : C2).re = 1 := rfl
@[simp] lemma one_im : (1 : C2).im = 0 := rfl
@[simp] lemma add_re (z w : C2) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : C2) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : C2) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : C2) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : C2) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : C2) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : C2) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : C2) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] lemma smul_re (c : ℝ) (z : C2) : (c • z).re = c * z.re := rfl
@[simp] lemma smul_im (c : ℝ) (z : C2) : (c • z).im = c * z.im := rfl

instance : CommRing C2 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ C2 where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Real embedding into `C2`. -/
def ofReal (x : ℝ) : C2 := ⟨x, 0⟩

@[simp] lemma ofReal_re (x : ℝ) : (ofReal x).re = x := rfl
@[simp] lemma ofReal_im (x : ℝ) : (ofReal x).im = 0 := rfl

lemma ofReal_mul (x y : ℝ) : ofReal (x * y) = ofReal x * ofReal y := by ext <;> simp [ofReal]
lemma ofReal_add (x y : ℝ) : ofReal (x + y) = ofReal x + ofReal y := by ext <;> simp [ofReal]
lemma ofReal_smul (c : ℝ) (z : C2) : ofReal c * z = c • z := by ext <;> simp [ofReal]
lemma smul_mul_assoc (c : ℝ) (z w : C2) : (c • z) * w = c • (z * w) := by ext <;> simp <;> ring
lemma mul_smul_comm (c : ℝ) (z w : C2) : z * (c • w) = c • (z * w) := by ext <;> simp <;> ring

lemma sum_re {ι : Type*} (s : Finset ι) (f : ι → C2) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

lemma sum_im {ι : Type*} (s : Finset ι) (f : ι → C2) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Complex conjugation on `C2`. -/
def conj (z : C2) : C2 := ⟨z.re, -z.im⟩

@[simp] lemma conj_re (z : C2) : z.conj.re = z.re := rfl
@[simp] lemma conj_im (z : C2) : z.conj.im = -z.im := rfl

lemma conj_add (z w : C2) : (z + w).conj = z.conj + w.conj := by
  ext
  · simp
  · simp; ring
lemma conj_mul (z w : C2) : (z * w).conj = z.conj * w.conj := by
  ext
  · simp
  · simp; ring
lemma conj_pow (z : C2) : ∀ n : ℕ, (z ^ n).conj = z.conj ^ n
  | 0 => by ext <;> simp
  | n + 1 => by rw [pow_succ, pow_succ, conj_mul, conj_pow z n]

/-- Squared modulus `re² + im²`. -/
def normSq (z : C2) : ℝ := z.re ^ 2 + z.im ^ 2

/-- Modulus `√(re² + im²)`. -/
noncomputable def norm (z : C2) : ℝ := Real.sqrt z.normSq

lemma normSq_nonneg (z : C2) : 0 ≤ z.normSq := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma norm_nonneg (z : C2) : 0 ≤ z.norm := Real.sqrt_nonneg _
lemma norm_sq (z : C2) : z.norm ^ 2 = z.normSq := Real.sq_sqrt (normSq_nonneg z)
lemma normSq_zero : (0 : C2).normSq = 0 := by simp [normSq]
lemma norm_zero : (0 : C2).norm = 0 := by simp [norm, normSq]
lemma norm_one : (1 : C2).norm = 1 := by simp [norm, normSq]
lemma norm_neg (z : C2) : (-z).norm = z.norm := by simp [norm, normSq]
lemma norm_conj (z : C2) : z.conj.norm = z.norm := by simp [norm, normSq]
lemma norm_ofReal (x : ℝ) : (ofReal x).norm = |x| := by
  simp [norm, normSq, ofReal, Real.sqrt_sq_eq_abs]

lemma mul_conj_re (z : C2) : (z * z.conj).re = z.normSq := by simp [normSq]; ring

lemma normSq_mul (z w : C2) : (z * w).normSq = z.normSq * w.normSq := by
  simp only [normSq, mul_re, mul_im]; ring

lemma norm_mul (z w : C2) : (z * w).norm = z.norm * w.norm := by
  simp only [norm, normSq_mul, Real.sqrt_mul (normSq_nonneg z)]

lemma norm_smul (c : ℝ) (z : C2) : (c • z).norm = |c| * z.norm := by
  rw [← ofReal_smul, norm_mul, norm_ofReal]

lemma norm_pow (z : C2) : ∀ n : ℕ, (z ^ n).norm = z.norm ^ n
  | 0 => by simp [norm_one]
  | n + 1 => by rw [pow_succ, pow_succ, norm_mul, norm_pow z n]

lemma abs_re_le_norm (z : C2) : |z.re| ≤ z.norm := by
  have h : z.re ^ 2 ≤ z.normSq := by unfold normSq; linarith [sq_nonneg z.im]
  calc |z.re| = Real.sqrt (z.re ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt z.normSq := Real.sqrt_le_sqrt h

lemma abs_im_le_norm (z : C2) : |z.im| ≤ z.norm := by
  have h : z.im ^ 2 ≤ z.normSq := by unfold normSq; linarith [sq_nonneg z.re]
  calc |z.im| = Real.sqrt (z.im ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt z.normSq := Real.sqrt_le_sqrt h

lemma norm_le_abs_re_add_abs_im (z : C2) : z.norm ≤ |z.re| + |z.im| := by
  have h : z.normSq ≤ (|z.re| + |z.im|) ^ 2 := by
    unfold normSq
    rw [add_sq, sq_abs, sq_abs]
    have : 0 ≤ 2 * |z.re| * |z.im| := by positivity
    linarith
  calc z.norm ≤ Real.sqrt ((|z.re| + |z.im|) ^ 2) := Real.sqrt_le_sqrt h
    _ = |z.re| + |z.im| := Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma norm_add_le (z w : C2) : (z + w).norm ≤ z.norm + w.norm := by
  have hcs : (z.re * w.re + z.im * w.im) ^ 2 ≤ z.normSq * w.normSq := by
    unfold normSq
    have : z.normSq * w.normSq - (z.re * w.re + z.im * w.im) ^ 2 =
        (z.re * w.im - z.im * w.re) ^ 2 := by unfold normSq; ring
    linarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have hdot : z.re * w.re + z.im * w.im ≤ z.norm * w.norm := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (normSq_nonneg z)] at h1
    exact le_trans (le_abs_self _) h1
  have hsq : (z + w).normSq ≤ (z.norm + w.norm) ^ 2 := by
    rw [add_sq, norm_sq, norm_sq]
    unfold normSq
    simp only [add_re, add_im]
    linarith
  calc (z + w).norm ≤ Real.sqrt ((z.norm + w.norm) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = z.norm + w.norm := Real.sqrt_sq (add_nonneg (norm_nonneg z) (norm_nonneg w))

lemma norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → C2) :
    (∑ i ∈ s, f i).norm ≤ ∑ i ∈ s, (f i).norm := by
  induction s using Finset.cons_induction with
  | empty => simp [norm_zero]
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact le_trans (norm_add_le _ _) (add_le_add le_rfl ih)

lemma norm_sub_ge (z w : C2) : z.norm - w.norm ≤ (z - w).norm := by
  have h := norm_add_le (z - w) w
  rw [sub_add_cancel] at h
  linarith

lemma norm_sub_le (z w : C2) : (z - w).norm ≤ z.norm + w.norm := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using norm_add_le z (-w)

end C2

/-- Factorial tail comparison: `∑ n, r^n / n!` is summable for every `r ≥ 0`. -/
lemma summable_pow_div_fact {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => r ^ n / (n.factorial : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * r)
  rw [← summable_nat_add_iff N]
  have hbound : ∀ k : ℕ,
      r ^ (N + k) / ((N + k).factorial : ℝ) ≤ (r ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : r / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          have hpos : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ hpos (by norm_num)]
          have hNk : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + k + 1)
          linarith
        have hfac : (((N + k) + 1).factorial : ℝ) =
          ((N + k + 1 : ℕ) : ℝ) * ((N + k).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have heq : r ^ (N + (k + 1)) / ((N + (k + 1)).factorial : ℝ) =
            (r ^ (N + k) / ((N + k).factorial : ℝ)) * (r / ((N + k + 1 : ℕ) : ℝ)) := by
          rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ, hfac]
          ring
        rw [heq, pow_succ]
        calc
          (r ^ (N + k) / ((N + k).factorial : ℝ)) * (r / ((N + k + 1 : ℕ) : ℝ))
            ≤ ((r ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) * (1 / 2) :=
              mul_le_mul ih hstep (by positivity) (by positivity)
          _ = (r ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ k * (1 / 2)) := by ring
  have hgeom : Summable (fun k : ℕ => (r ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => by simpa [Nat.add_comm] using hbound k) hgeom

lemma summable_cexp_re (z : C2) : Summable (fun n : ℕ => (z ^ n).re / (n.factorial : ℝ)) := by
  refine Summable.of_norm_bounded (summable_pow_div_fact (C2.norm_nonneg z)) fun n => ?_
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (a := (n.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  exact div_le_div_of_nonneg_right (by simpa [C2.norm_pow] using C2.abs_re_le_norm (z ^ n))
    (Nat.cast_nonneg _)

lemma summable_cexp_im (z : C2) : Summable (fun n : ℕ => (z ^ n).im / (n.factorial : ℝ)) := by
  refine Summable.of_norm_bounded (summable_pow_div_fact (C2.norm_nonneg z)) fun n => ?_
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (a := (n.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  exact div_le_div_of_nonneg_right (by simpa [C2.norm_pow] using C2.abs_im_le_norm (z ^ n))
    (Nat.cast_nonneg _)

/-- Self-contained complex exponential `cexp z = ∑' n, z^n / n!`. -/
noncomputable def cexp (z : C2) : C2 :=
  ⟨∑' n : ℕ, (z ^ n).re / (n.factorial : ℝ), ∑' n : ℕ, (z ^ n).im / (n.factorial : ℝ)⟩

/-- Self-contained real exponential `rexp x = ∑' n, x^n / n!`. -/
noncomputable def rexp (x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

lemma cexp_ofReal (x : ℝ) : cexp (C2.ofReal x) = C2.ofReal (rexp x) := by
  have hpow : ∀ n : ℕ, (C2.ofReal x) ^ n = C2.ofReal (x ^ n) := by
    intro n; induction n with
    | zero => ext <;> simp [C2.ofReal]
    | succ n ih => rw [pow_succ, pow_succ, ih, C2.ofReal_mul]
  ext
  · simp [cexp, rexp, hpow]
  · simp [cexp, hpow]

lemma cexp_zero : cexp 0 = 1 := by
  have h0 : ∀ n : ℕ, ((0 : C2) ^ n).re / (n.factorial : ℝ) = if n = 0 then 1 else 0 := by
    intro n; cases n <;> simp
  have h1 : ∀ n : ℕ, ((0 : C2) ^ n).im / (n.factorial : ℝ) = 0 := by
    intro n; cases n <;> simp
  ext
  · simp [cexp, h0]
  · simp [cexp, h1]

lemma rexp_zero : rexp 0 = 1 := by
  have h := congrArg C2.re cexp_zero
  rwa [show (0 : C2) = C2.ofReal 0 by ext <;> simp [C2.ofReal], cexp_ofReal] at h

lemma cexp_conj (z : C2) : (cexp z).conj = cexp z.conj := by
  ext
  · simp only [C2.conj_re, cexp, ← C2.conj_pow, C2.conj_re]
  · simp only [C2.conj_im, cexp, ← C2.conj_pow, C2.conj_im, neg_div, tsum_neg]

/-- Partial sum `S_N(z) = ∑_{n < N} (1/n!) • z^n`. -/
noncomputable def cexpPartial (z : C2) (N : ℕ) : C2 :=
  ∑ n ∈ Finset.range N, ((1 / (n.factorial : ℝ)) • (z ^ n))

lemma tendsto_cexpPartial_re (z : C2) :
    Tendsto (fun N => (cexpPartial z N).re) atTop (nhds (cexp z).re) := by
  have hre : ∀ N : ℕ, (cexpPartial z N).re =
      ∑ n ∈ Finset.range N, (z ^ n).re / (n.factorial : ℝ) := by
    intro N
    simp only [cexpPartial, C2.sum_re, C2.smul_re]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hre]
  exact (summable_cexp_re z).hasSum.tendsto_sum_nat

lemma tendsto_cexpPartial_im (z : C2) :
    Tendsto (fun N => (cexpPartial z N).im) atTop (nhds (cexp z).im) := by
  have him : ∀ N : ℕ, (cexpPartial z N).im =
      ∑ n ∈ Finset.range N, (z ^ n).im / (n.factorial : ℝ) := by
    intro N
    simp only [cexpPartial, C2.sum_im, C2.smul_im]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [him]
  exact (summable_cexp_im z).hasSum.tendsto_sum_nat

/-- Binomial expansion `(z + w)^n / n! = ∑_{k ≤ n} (z^k / k!) * (w^(n-k) / (n-k)!)`. -/
lemma cexp_binom (z w : C2) (n : ℕ) :
    (1 / (n.factorial : ℝ)) • ((z + w) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        ((1 / (k.factorial : ℝ)) • z ^ k) * ((1 / ((n - k).factorial : ℝ)) • w ^ (n - k)) := by
  rw [add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [C2.smul_mul_assoc, C2.mul_smul_comm, smul_smul]
  have hchoose : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff : (1 / (n.factorial : ℝ)) * (n.choose k : ℝ) =
      1 / (k.factorial : ℝ) * (1 / ((n - k).factorial : ℝ)) := by
    field_simp [hfk, hfnk, hfn]
    linarith
  have hnat : (z ^ k * w ^ (n - k) * (n.choose k : C2)) =
      ((n.choose k : ℕ) : ℝ) • (z ^ k * w ^ (n - k)) := by
    have hnat_c : ∀ m : ℕ, (m : C2) = (m : ℝ) • (1 : C2) := by
      intro m; induction m with
      | zero => ext <;> simp
      | succ m ih =>
          rw [Nat.cast_succ, Nat.cast_succ, ih, add_smul, one_smul]
    rw [hnat_c, C2.mul_smul_comm, mul_one]
  rw [hnat, smul_smul, hcoeff]


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
