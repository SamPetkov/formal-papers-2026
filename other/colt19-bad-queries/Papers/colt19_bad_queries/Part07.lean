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

public import Papers.colt19_bad_queries.Part06

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 7)

Part 7 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- Fixed-block Hadamard inequality for `g_m(s) = ⟨U_m, (I + (κ - 1) S_μ(s)) U_m⟩`. -/
lemma mellin_hadamard_block_bound {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ L V B : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hμL : μ < L) (hV : 1 ≤ V) (hB : 0 ≤ B)
    (k₀ m : ℕ) (hm : 1 ≤ m)
    (hv_μ : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg μ k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1))
    (hv_L : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg L k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1))
    (hb_μ : ∀ k ≥ k₀, frobSq (CMat alg μ k) ≤ B ^ 2 / ((k : ℝ) + 1)) :
    let κ : ℝ := L / μ
    let θ : ℝ := (1 / 2 - 1 / 4) / (2 * V * (d : ℝ) - 1 / 4)
    κ - 3 * (κ - 1) * (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) / (∑ a : Fin m, 1 / tVal k₀ a) ≤
      rpowa (κ * Real.sqrt (2 * V * (d : ℝ))) (1 - θ) * rpowa 2 θ := by
  intro κ θ
  have hL : 0 < L := lt_trans hμ hμL
  have hκ_gt1 : 1 < κ := (one_lt_div hμ).mpr hμL
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2Vd_ge2 : (2 : ℝ) ≤ 2 * V * (d : ℝ) := by nlinarith
  have hZ_pos : 0 < ∑ a : Fin m, 1 / tVal k₀ a := by
    let a0 : Fin m := ⟨0, hm⟩
    exact lt_of_lt_of_le (div_pos zero_lt_one (tVal_pos k₀ 0))
      (Finset.single_le_sum (fun a _ =>
        div_nonneg zero_le_one (tVal_pos k₀ a.val).le) (Finset.mem_univ a0))
  let Z_sq : ℝ := ∑ a : Fin m, 1 / tVal k₀ a
  let Z : ℝ := Real.sqrt Z_sq
  have hZ_sq : Z ^ 2 = Z_sq := Real.sq_sqrt hZ_pos.le
  have hZ_gt0 : 0 < Z := Real.sqrt_pos.mpr hZ_pos
  let i0 : Fin d := ⟨0, hd⟩
  let U : Fin m → Fin d → C2 := fun a r =>
    if r = i0 then C2.ofReal (1 / (Real.sqrt (tVal k₀ a.val) * Z)) else 0
  have hU_normSq : cVecNormSq U = 1 := by
    unfold cVecNormSq
    have hinner : ∀ a : Fin m, ∑ r : Fin d, (U a r).normSq = (1 / tVal k₀ a.val) / Z_sq := by
      intro a
      rw [Finset.sum_eq_single i0]
      · simp only [U, ↓reduceIte, C2.normSq, C2.ofReal_re, C2.ofReal_im, zero_pow (by
          norm_num : 2 ≠ 0), add_zero]
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (tVal_pos k₀ a.val).le, hZ_sq]
        ring
      · intro r _ hne; simp [U, hne, C2.normSq_zero]
      · intro h; exact absurd (Finset.mem_univ i0) h
    simp_rw [hinner, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ_pos.ne'
  have hU_norm : cVecNorm U = 1 := by unfold cVecNorm; rw [hU_normSq, Real.sqrt_one]
  -- Define finite exponential sum `g(s) = ∑ idx : Option (Fin m × Fin m), c_idx idx * cexp (ω_idx
  -- idx • s)`
  let c_idx : Option (Fin m × Fin m) → C2 := fun
    | none => 1
    | some p =>
        if p.2.val < p.1.val then
          C2.ofReal ((κ - 1) * KMat alg μ (k₀ + p.1.val) (k₀ + p.2.val) i0 i0 /
            (Real.sqrt (tVal k₀ p.1.val) * Real.sqrt (tVal k₀ p.2.val) * Z_sq))
        else 0
  let ω_idx : Option (Fin m × Fin m) → ℝ := fun
    | none => 0
    | some p => rlog (tVal k₀ p.2.val / tVal k₀ p.1.val)
  have hg_eq : ∀ s : C2,
      ∑ idx : Option (Fin m × Fin m), c_idx idx * cexp (ω_idx idx • s) =
        cVecInner U (fun a i => U a i + C2.ofReal (κ - 1) * SOp alg μ k₀ m s U a i) := by
    intro s
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hnone : c_idx none * cexp (ω_idx none • s) = 1 := by
      simp [c_idx, ω_idx, cexp_zero]
    rw [hnone]
    have hinner_split :
      cVecInner U (fun a i => U a i + C2.ofReal (κ - 1) * SOp alg μ k₀ m s U a i) =
        1 + C2.ofReal (κ - 1) * cVecInner U (SOp alg μ k₀ m s U) := by
      unfold cVecInner
      have hUU : ∑ a : Fin m, ∑ r : Fin d, (U a r).conj * U a r = 1 := by
        have hpt : ∀ a r, (U a r).conj * U a r = C2.ofReal ((U a r).normSq) := by
          intro a r; ext <;> (simp [C2.normSq, C2.ofReal]; ring)
        simp_rw [hpt]
        ext
        · simp only [C2.sum_re, C2.ofReal_re, C2.one_re]; exact hU_normSq
        · simp only [C2.sum_im, C2.ofReal_im, C2.one_im, Finset.sum_const_zero]
      rw [← hUU, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hinner_split]
    congr 1
    unfold cVecInner SOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single i0]
    · have hconj_real : ∀ x : ℝ, (C2.ofReal x).conj = C2.ofReal x := fun x => by
        ext <;> simp [C2.ofReal]
      simp only [U, ↓reduceIte, hconj_real]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hba : b.val < a.val
      · simp only [hba, ↓reduceIte, c_idx, ω_idx]
        rw [Finset.sum_eq_single i0]
        · simp only [↓reduceIte]
          change C2.ofReal ((κ - 1) * KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0 /
              (Real.sqrt (tVal k₀ a.val) * Real.sqrt (tVal k₀ b.val) * Z_sq)) *
              cpowa (tVal k₀ b.val / tVal k₀ a.val) s =
            C2.ofReal (κ - 1) * (C2.ofReal (1 / (Real.sqrt (tVal k₀ a.val) * Z)) *
              (cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
                (C2.ofReal (KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0) *
                  C2.ofReal (1 / (Real.sqrt (tVal k₀ b.val) * Z)))))
          have hcoeff : C2.ofReal ((κ - 1) * KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0 /
                (Real.sqrt (tVal k₀ a.val) * Real.sqrt (tVal k₀ b.val) * Z_sq)) =
              C2.ofReal (κ - 1) * C2.ofReal (1 / (Real.sqrt (tVal k₀ a.val) * Z)) *
                C2.ofReal (KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0) *
                C2.ofReal (1 / (Real.sqrt (tVal k₀ b.val) * Z)) := by
            rw [← C2.ofReal_mul, ← C2.ofReal_mul, ← C2.ofReal_mul]
            congr 1
            have hta := Real.sqrt_pos.mpr (tVal_pos k₀ a.val)
            have htb := Real.sqrt_pos.mpr (tVal_pos k₀ b.val)
            rw [← hZ_sq]
            field_simp [hta.ne', htb.ne', hZ_gt0.ne']
          rw [hcoeff]; ring
        · intro r _ hne; simp only [hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · simp only [hba, ↓reduceIte, c_idx, zero_mul, mul_zero]
    · intro r _ hne
      simp only [U, hne, ↓reduceIte]
      have h0 : (0 : C2).conj = 0 := by ext <;> simp
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i0) h
  -- Verify strip bound and left-line bound: `‖g(x, y)‖ ≤ κ * √(2 V d)` for `x ≥ 1/4`
  have hbound_strip : ∀ x y : ℝ, (1 / 4 : ℝ) ≤ x →
      (∑ idx : Option (Fin m × Fin m), c_idx idx * cexp (ω_idx idx • (⟨x, y⟩ : C2))).norm ≤
        κ * Real.sqrt (2 * V * (d : ℝ)) := by
    intro x y hx
    rw [hg_eq ⟨x, y⟩]
    let w : Fin m → Fin d → C2 :=
      fun a i => U a i + C2.ofReal (κ - 1) * SOp alg μ k₀ m ⟨x, y⟩ U a i
    have hcs := cVecInner_norm_le U w
    rw [hU_norm, one_mul] at hcs
    have htri := cVecNorm_add_le U (fun a i => C2.ofReal (κ - 1) * SOp alg μ k₀ m ⟨x, y⟩ U a i)
    rw [hU_norm, cVecNorm_real_mul, abs_of_pos (by linarith : 0 < κ - 1)] at htri
    have hS := S_op_norm_le alg (by linarith) k₀ m (s := ⟨x, y⟩) (by dsimp only; linarith) hv_μ U
    rw [hU_norm, mul_one] at hS
    have hsqrt_le : Real.sqrt (V * (d : ℝ) / (2 * x)) ≤ Real.sqrt (2 * V * (d : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have h1 : V * (d : ℝ) / (2 * x) ≤ V * (d : ℝ) / (2 * (1 / 4 : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) (Nat.cast_nonneg d)) (by norm_num) (by
          linarith)
      have h2 : V * (d : ℝ) / (2 * (1 / 4 : ℝ)) = 2 * V * (d : ℝ) := by ring
      linarith
    have h1_le : (1 : ℝ) ≤ Real.sqrt (2 * V * (d : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    calc (cVecInner U w).norm
      ≤ cVecNorm w := hcs
      _ ≤ 1 + (κ - 1) * cVecNorm (SOp alg μ k₀ m ⟨x, y⟩ U) := htri
      _ ≤ 1 + (κ - 1) * Real.sqrt (2 * V * (d : ℝ)) := by
          have := le_trans hS hsqrt_le
          linarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ κ - 1)]
      _ ≤ Real.sqrt (2 * V * (d : ℝ)) + (κ - 1) * Real.sqrt (2 * V * (d : ℝ)) := by linarith
      _ = κ * Real.sqrt (2 * V * (d : ℝ)) := by ring
  -- Verify right-line bound at `x = 2 V d`: `‖g(2 V d, y)‖ ≤ 2`
  have hbound_right : ∀ y : ℝ,
      (∑ idx : Option (Fin m × Fin m),
        c_idx idx * cexp (ω_idx idx • (⟨2 * V * (d : ℝ), y⟩ : C2))).norm ≤ 2 := by
    intro y
    rw [hg_eq ⟨2 * V * (d : ℝ), y⟩]
    let w : Fin m → Fin d → C2 := fun a i =>
      U a i + C2.ofReal (κ - 1) * SOp alg μ k₀ m ⟨2 * V * (d : ℝ), y⟩ U a i
    have hinv :
      (fun a i => w a i - C2.ofReal (1 - 1 / κ) * SOp alg L k₀ m ⟨2 * V * (d : ℝ), y⟩ w a i) =
      U := by
      funext a i; exact S_op_inverse_identity alg hμ hL k₀ m ⟨2 * V * (d : ℝ), y⟩ U a i
    have hSL := S_op_norm_le alg (by linarith) k₀ m (s := ⟨2 * V * (d : ℝ), y⟩) (by
      dsimp only; linarith) hv_L w
    have hfrac : V * (d : ℝ) / (2 * (2 * V * (d : ℝ))) = 1 / 4 := by
      have hpos : 0 < V * (d : ℝ) := by positivity
      field_simp [hpos.ne']; ring
    dsimp only at hSL
    rw [hfrac, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hSL
    have hrev :=
      cVecNorm_sub_ge w (fun a i =>
      C2.ofReal (1 - 1 / κ) * SOp alg L k₀ m ⟨2 * V * (d : ℝ), y⟩ w a i)
    rw [hinv, hU_norm, cVecNorm_real_mul] at hrev
    have h1κ_pos : 0 < 1 - 1 / κ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hκ_gt1)
    have h1κ_le1 : 1 - 1 / κ ≤ 1 := by linarith [div_pos zero_lt_one (by linarith : 0 < κ)]
    rw [abs_of_pos h1κ_pos] at hrev
    have hmul_le : (1 - 1 / κ) * cVecNorm (SOp alg L k₀ m ⟨2 * V * (d : ℝ), y⟩ w) ≤
      (1 / 2) * cVecNorm w := by
      calc (1 - 1 / κ) * cVecNorm (SOp alg L k₀ m ⟨2 * V * (d : ℝ), y⟩ w)
        ≤ 1 * ((1 / 2) * cVecNorm w) := mul_le_mul h1κ_le1 hSL (cVecNorm_nonneg _) zero_le_one
        _ = (1 / 2) * cVecNorm w := one_mul _
    have hw_le2 : cVecNorm w ≤ 2 := by linarith
    have hcs := cVecInner_norm_le U w
    rw [hU_norm, one_mul] at hcs
    exact le_trans hcs hw_le2
  -- Apply `hadamard_three_lines_exp_sum` on `[1/4, 2 V d]` at `x₀ = 1/2`!
  have hhad :=
    hadamard_three_lines_exp_sum (Finset.univ : Finset (Option (Fin m × Fin m))) c_idx ω_idx
    (l := 1 / 4) (u := 2 * V * (d : ℝ)) (x₀ := 1 / 2)
    (a := κ * Real.sqrt (2 * V * (d : ℝ))) (b := 2) (M := κ * Real.sqrt (2 * V * (d : ℝ)))
    (by linarith) (by norm_num) (by linarith)
    (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))) (by norm_num)
    (fun x y hx _ => hbound_strip x y hx)
    (fun y => hbound_strip (1 / 4) y le_rfl)
    hbound_right
  -- Lower bound LHS at `s = ⟨1/2, 0⟩` via `mellin_test_at_half_ge`!
  have hlhs_re :
    (∑ idx : Option (Fin m × Fin m), c_idx idx * cexp (ω_idx idx • (⟨1 / 2, 0⟩ : C2))).re =
      1 + (κ - 1) / Z_sq * ∑ a : Fin m, (1 / tVal k₀ a) *
        ∑ b : Fin m, if b.val < a.val then KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0 else 0 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hnone : c_idx none * cexp (ω_idx none • (⟨1 / 2, 0⟩ : C2)) = 1 := by
      simp [c_idx, ω_idx, cexp_zero]
    rw [hnone, C2.add_re, C2.one_re, C2.sum_re]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [C2.sum_re, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hba : b.val < a.val
    · simp only [hba, ↓reduceIte, c_idx, ω_idx]
      have hcp : cexp (rlog (tVal k₀ b.val / tVal k₀ a.val) • (⟨1 / 2, 0⟩ : C2)) =
          C2.ofReal (Real.sqrt (tVal k₀ b.val) / Real.sqrt (tVal k₀ a.val)) := by
        have h1 := cpowa_half (div_pos (tVal_pos k₀ b.val) (tVal_pos k₀ a.val))
        unfold cpowa at h1
        rw [h1, Real.sqrt_div (tVal_pos k₀ b.val).le]
      rw [hcp, ← C2.ofReal_mul, C2.ofReal_re]
      have htb_ne : Real.sqrt (tVal k₀ b.val) ≠ 0 := (Real.sqrt_pos.mpr (tVal_pos k₀ b.val)).ne'
      have hta_ne : Real.sqrt (tVal k₀ a.val) ≠ 0 := (Real.sqrt_pos.mpr (tVal_pos k₀ a.val)).ne'
      have hZ_ne : Z_sq ≠ 0 := hZ_pos.ne'
      field_simp [htb_ne, hta_ne, hZ_ne, (tVal_pos k₀ a.val).ne']
      rw [Real.sq_sqrt (tVal_pos k₀ a.val).le]
    · simp only [hba, ↓reduceIte, c_idx, zero_mul, mul_zero, C2.zero_re]
  have hge_half := mellin_test_at_half_ge alg hd (by linarith) hB k₀ m hv_μ hb_μ
  have hlhs_ge : κ - 3 * (κ - 1) * (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) / Z_sq ≤
      (∑ idx : Option (Fin m × Fin m), c_idx idx * cexp (ω_idx idx • (⟨1 / 2, 0⟩ : C2))).norm := by
    have h1 : κ - 3 * (κ - 1) * (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) / Z_sq ≤
        (∑ idx : Option (Fin m × Fin m), c_idx idx * cexp (ω_idx idx • (⟨1 / 2, 0⟩ : C2))).re := by
      rw [hlhs_re]
      have hmul :=
        mul_le_mul_of_nonneg_left hge_half (div_nonneg (by linarith : 0 ≤ κ - 1) hZ_pos.le)
      have hZ_ne : Z_sq ≠ 0 := hZ_pos.ne'
      have hsimp : 1 + (κ - 1) / Z_sq * (Z_sq - 3 * (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ)))) =
          κ - 3 * (κ - 1) * (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) / Z_sq := by
        field_simp [hZ_ne]; ring
      linarith
    exact le_trans h1 (le_trans (le_abs_self _) (C2.abs_re_le_norm _))
  exact le_trans hlhs_ge hhad

/-- **Tier 2 — Hadamard Three-Lines `κ`-Growth Bound:**
for any non-adaptive algorithm whose row Frobenius norms at `μ` and `L` are `≤ V * d / (k + 1)`
(`1 ≤ V`, `k ≥ k₀`) and whose bias at `μ` decays as `B² / (k + 1)`, the condition number `L / μ`
is bounded above by a finite explicit function of `V * d`:
`L / μ ≤ 2 * (2 * V * d) ^ (4 * V * d - 1)`. -/
theorem hadamard_kappa_bound {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ L V B : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hμL : μ < L) (hV : 1 ≤ V) (hB : 0 ≤ B)
    (k₀ : ℕ)
    (hv_μ : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg μ k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1))
    (hv_L : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg L k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1))
    (hb_μ : ∀ k ≥ k₀, frobSq (CMat alg μ k) ≤ B ^ 2 / ((k : ℝ) + 1)) :
    L / μ ≤ 2 * rpowa (2 * V * (d : ℝ)) (4 * V * (d : ℝ) - 1) := by
  let κ : ℝ := L / μ
  let θ : ℝ := (1 / 2 - 1 / 4) / (2 * V * (d : ℝ) - 1 / 4)
  have hκ_gt1 : 1 < κ := (one_lt_div hμ).mpr hμL
  have hκ_pos : 0 < κ := by linarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2Vd_ge2 : (2 : ℝ) ≤ 2 * V * (d : ℝ) := by nlinarith
  have h2Vd_pos : 0 < 2 * V * (d : ℝ) := by linarith
  have hθ_eq : θ = 1 / (8 * V * (d : ℝ) - 1) := by
    dsimp only [θ]
    have h1 : 2 * V * (d : ℝ) - 1 / 4 ≠ 0 := by linarith
    have h2 : 8 * V * (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact div_pos zero_lt_one (by linarith)
  -- Step 1: send `m → ∞` using `harmonicTail_diverges`
  have hlim_le : κ ≤ rpowa (κ * Real.sqrt (2 * V * (d : ℝ))) (1 - θ) * rpowa 2 θ := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    let C_err : ℝ := 3 * (κ - 1) * (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ)))
    have hCerr_nn : 0 ≤ C_err := mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (add_nonneg hB (Real.sqrt_nonneg _))
    obtain ⟨m, hm1, hmR⟩ := harmonicTail_diverges k₀ (C_err / η)
    have hblock : κ - C_err / (∑ a : Fin m, 1 / tVal k₀ a) ≤
        rpowa (κ * Real.sqrt (2 * V * (d : ℝ))) (1 - θ) * rpowa 2 θ :=
      mellin_hadamard_block_bound alg hd hμ hμL hV hB k₀ m hm1 hv_μ hv_L hb_μ
    have hZ_pos : 0 < ∑ a : Fin m, 1 / tVal k₀ a := lt_of_le_of_lt (div_nonneg hCerr_nn hη.le) hmR
    have hdiv_le : C_err / (∑ a : Fin m, 1 / tVal k₀ a) ≤ η := by
      rw [div_le_iff₀ hZ_pos]
      have h1 : C_err < (∑ a : Fin m, 1 / tVal k₀ a) * η := (div_lt_iff₀ hη).mp hmR
      linarith
    linarith
  -- Step 2: cancel `κ ^ (1 - θ)` and raise to the power `1 / θ = 8 * V * d - 1`!
  have hsplit : rpowa (κ * Real.sqrt (2 * V * (d : ℝ))) (1 - θ) =
      rpowa κ (1 - θ) * rpowa (2 * V * (d : ℝ)) ((1 - θ) / 2) := by
    rw [rpowa_mul_base hκ_pos (Real.sqrt_pos.mpr h2Vd_pos), ← rpowa_half h2Vd_pos, rpowa_mul_exp]
    congr 2; ring
  rw [hsplit] at hlim_le
  have hmul := mul_le_mul_of_nonneg_left hlim_le (rpowa_pos κ (-(1 - θ))).le
  have hlhs_pow : rpowa κ (-(1 - θ)) * κ = rpowa κ θ := by
    conv_lhs => arg 2; rw [← rpowa_one_exp hκ_pos]
    rw [← rpowa_add]
    congr 1; ring
  have hrhs_pow : rpowa κ (-(1 - θ)) *
    (rpowa κ (1 - θ) * rpowa (2 * V * (d : ℝ)) ((1 - θ) / 2) * rpowa 2 θ) =
      rpowa (2 * V * (d : ℝ)) ((1 - θ) / 2) * rpowa 2 θ := by
    have h1 : rpowa κ (-(1 - θ)) * rpowa κ (1 - θ) = 1 := by
      rw [← rpowa_add, neg_add_cancel, rpowa_zero_exp]
    calc rpowa κ (-(1 - θ)) * (rpowa κ (1 - θ) * rpowa (2 * V * (d : ℝ)) ((1 - θ) / 2) * rpowa 2 θ)
      = (rpowa κ (-(1 - θ)) * rpowa κ (1 - θ)) *
        (rpowa (2 * V * (d : ℝ)) ((1 - θ) / 2) * rpowa 2 θ) := by ring
      _ = rpowa (2 * V * (d : ℝ)) ((1 - θ) / 2) * rpowa 2 θ := by rw [h1, one_mul]
  rw [hlhs_pow, hrhs_pow] at hmul
  have hraise := rpowa_le_rpowa (rpowa_pos κ θ) hmul (div_nonneg zero_le_one hθ_pos.le)
  have hlhs_fin : rpowa (rpowa κ θ) (1 / θ) = κ := by
    rw [rpowa_mul_exp, mul_one_div_cancel hθ_pos.ne', rpowa_one_exp hκ_pos]
  have hrhs_fin : rpowa (rpowa (2 * V * (d : ℝ)) ((1 - θ) / 2) * rpowa 2 θ) (1 / θ) =
      2 * rpowa (2 * V * (d : ℝ)) (4 * V * (d : ℝ) - 1) := by
    rw [rpowa_mul_base (rpowa_pos _ _) (rpowa_pos _ _), rpowa_mul_exp, rpowa_mul_exp,
      mul_one_div_cancel hθ_pos.ne', rpowa_one_exp (by norm_num : (0 : ℝ) < 2), mul_comm]
    congr 2
    rw [hθ_eq]
    have hden : 8 * V * (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hden]; ring
  rw [hlhs_fin, hrhs_fin] at hraise
  exact hraise

/-! ## Section 7: Main Theorems (Claim (I), Claim (II), `κ`-Growth, and `κ = 1` Sharpness) -/

/-- **Strongly Convex Hadamard `κ`-Growth Bound:**
for `0 < μ < L`, `1 ≤ V`, if a non-adaptive algorithm has asymptotic excess-risk ratio strictly
below `V` on `InLSClass d μ L D σ`, then `L / μ ≤ 2 * (2 * V * d) ^ (4 * V * d - 1)`. -/
theorem stronglyConvex_hadamard_kappa_bound {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ L D σ V : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hμL : μ < L) (hD : 0 < D) (hσ : 0 < σ)
    (hV : 1 ≤ V)
    (hlim : Filter.limsup (fun t : ℕ =>
      supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
        minimaxRate d (InLSClass d μ L D σ) (t + 1)) Filter.atTop < ENNReal.ofReal V) :
    L / μ ≤ 2 * rpowa (2 * V * (d : ℝ)) (4 * V * (d : ℝ) - 1) := by
  have hL : 0 < L := lt_trans hμ hμL
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let Lval : ENNReal := Filter.limsup (fun t : ℕ =>
    supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
      minimaxRate d (InLSClass d μ L D σ) (t + 1)) Filter.atTop
  have hLval_ne_top : Lval ≠ ⊤ := ne_top_of_lt hlim
  have hLval_lt_V : Lval.toReal < V := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlim
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ V)] at h1
  let r : ℝ := (Lval.toReal + V) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ Lval.toReal := ENNReal.toReal_nonneg
    dsimp only [r]; linarith
  have hr_lt_V : r < V := by dsimp only [r]; linarith
  have hLval_lt_r : Lval < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hLval_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp only [r]; linarith)
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
        minimaxRate d (InLSClass d μ L D σ) (t + 1) < ENNReal.ofReal r :=
    Filter.eventually_lt_of_limsup_lt hLval_lt_r
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt (r * (L ^ 2 * D ^ 2) / ((V - r) * (μ * σ ^ 2 * (d : ℝ))))
  let k₀ : ℕ := max T₁ T₂
  have hsup_k : ∀ k ≥ k₀,
      supNonAdaptiveRisk alg (InLSClass d μ L D σ) (k + 1) ≤
        ENNReal.ofReal (V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1))) := by
    intro k hk
    have hk_T1 : T₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk_T2 : T₂ ≤ k := le_trans (le_max_right _ _) hk
    have hdiv_lt := hT₁ k hk_T1
    have hR_pos := minimaxRate_pos (μ := μ) (L := L) (D := D) (σ := σ)
      hd (Nat.succ_pos k) hL hμL.le hD hσ
    have hR_le := minimaxRate_le_stronglyConvex (d := d) (t := k + 1) (D := D) (σ := σ)
      (Nat.succ_pos k) hμ hL
    have hR_ne_top : minimaxRate d (InLSClass d μ L D σ) (k + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR_le
    have hmul_le : supNonAdaptiveRisk alg (InLSClass d μ L D σ) (k + 1) ≤
        ENNReal.ofReal r * minimaxRate d (InLSClass d μ L D σ) (k + 1) :=
      (ENNReal.div_le_iff hR_pos.ne' hR_ne_top).mp hdiv_lt.le
    have hprod_le : ENNReal.ofReal r * minimaxRate d (InLSClass d μ L D σ) (k + 1) ≤
        ENNReal.ofReal (r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
          L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2))) := by
      calc ENNReal.ofReal r * minimaxRate d (InLSClass d μ L D σ) (k + 1)
        ≤ ENNReal.ofReal r * ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) +
            L ^ 2 * D ^ 2 / (2 * μ * ((k + 1 : ℕ) : ℝ) ^ 2)) := mul_le_mul_right hR_le _
        _ = ENNReal.ofReal (r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
            L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2))) := by
            rw [← ENNReal.ofReal_mul hr_pos.le]; push_cast; rfl
    have hreal_le :
        r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
          L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2)) ≤
        V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hgt : r * (L ^ 2 * D ^ 2) / ((V - r) * (μ * σ ^ 2 * (d : ℝ))) < (k : ℝ) + 1 := by
        have : (T₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_T2
        linarith
      have hden : 0 < (V - r) * (μ * σ ^ 2 * (d : ℝ)) :=
        mul_pos (sub_pos.mpr hr_lt_V) (by positivity)
      have h1 : r * (L ^ 2 * D ^ 2) ≤ ((k : ℝ) + 1) * ((V - r) * (μ * σ ^ 2 * (d : ℝ))) :=
        ((div_lt_iff₀ hden).mp hgt).le
      have hdiff : V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) -
          r * (σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) +
            L ^ 2 * D ^ 2 / (2 * μ * ((k : ℝ) + 1) ^ 2)) =
          (((k : ℝ) + 1) * ((V - r) * (μ * σ ^ 2 * (d : ℝ))) - r * (L ^ 2 * D ^ 2)) /
            (2 * μ * ((k : ℝ) + 1) ^ 2) := by
        field_simp [hμ.ne', hk1_pos.ne']; ring
      have hnn : 0 ≤ (((k : ℝ) + 1) * ((V - r) * (μ * σ ^ 2 * (d : ℝ))) - r * (L ^ 2 * D ^ 2)) /
          (2 * μ * ((k : ℝ) + 1) ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    exact le_trans hmul_le (le_trans hprod_le (ENNReal.ofReal_le_ofReal hreal_le))
  let B : ℝ := Real.sqrt (V * σ ^ 2 * (d : ℝ) ^ 2 / (μ * D ^ 2))
  have hBsq : B ^ 2 = V * σ ^ 2 * (d : ℝ) ^ 2 / (μ * D ^ 2) := Real.sq_sqrt (by positivity)
  have hμ_ext := fun k hk => extract_row_and_bias_bounds alg hd hμ le_rfl hμL.le hD hσ
    (by linarith : 0 ≤ V) (hsup_k k hk)
  have hL_ext := fun k hk => extract_row_and_bias_bounds alg hd hL hμL.le le_rfl hD hσ
    (by linarith : 0 ≤ V) (hsup_k k hk)
  have hbias_μ : ∀ k ≥ k₀, frobSq (CMat alg μ k) ≤ B ^ 2 / ((k : ℝ) + 1) := by
    intro k hk; rw [hBsq, div_div]; exact (hμ_ext k hk).2.2
  exact hadamard_kappa_bound alg hd hμ hμL hV (Real.sqrt_nonneg _) k₀
    (fun k hk => (hμ_ext k hk).1) (fun k hk => (hL_ext k hk).1) hbias_μ

/-- **Claim (I) — Unbounded Suboptimality Gap on Smooth Least Squares (`μ = 0`):**
for every non-adaptive algorithm `alg`, every constant `C ∈ ℝ`, and every horizon `T₀`,
there exists `t ≥ max T₀ 1` with `sup_{P ∈ P_LS(0, L, D, σ)} 𝔼[F(w_t) - F(w*)] > C * R_t*`. -/
theorem smooth_unbounded_gap {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {L D σ : ℝ} (hd : 0 < d) (hL : 0 < L) (hD : 0 < D) (hσ : 0 < σ)
    (C : ℝ) (T₀ : ℕ) :
    ∃ t : ℕ, T₀ ≤ t ∧ 1 ≤ t ∧
      ENNReal.ofReal C * minimaxRate d (InLSClass d 0 L D σ) t <
        supNonAdaptiveRisk alg (InLSClass d 0 L D σ) t := by
  by_contra hno
  push Not at hno
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let Cpos : ℝ := max 1 C
  have hCpos_ge1 : 1 ≤ Cpos := le_max_left _ _
  let V : ℝ := Cpos * ((L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (σ ^ 2 * (d : ℝ)))
  have hratio_ge1 : 1 ≤ (L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (σ ^ 2 * (d : ℝ)) := by
    rw [one_le_div (by positivity)]; nlinarith [sq_pos_of_pos hD]
  have hV_ge1 : 1 ≤ V := by
    dsimp only [V]; nlinarith
  have hsup_k : ∀ k ≥ T₀,
      supNonAdaptiveRisk alg (InLSClass d 0 L D σ) (k + 1) ≤
        ENNReal.ofReal (V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1))) := by
    intro k hk
    have h1 := hno (k + 1) (by omega) (Nat.succ_pos k)
    have hC_le : ENNReal.ofReal C ≤ ENNReal.ofReal Cpos :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hR_le := minimaxRate_le_smooth (d := d) (t := k + 1) (L := L) (D := D) (σ := σ)
      (Nat.succ_pos k) hL
    have heq : Cpos * ((L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ))) =
        V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) := by
      dsimp only [V]
      push_cast
      have hpos : σ ^ 2 * (d : ℝ) ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos, hk1]
    calc supNonAdaptiveRisk alg (InLSClass d 0 L D σ) (k + 1)
      ≤ ENNReal.ofReal C * minimaxRate d (InLSClass d 0 L D σ) (k + 1) := h1
      _ ≤ ENNReal.ofReal Cpos *
        ENNReal.ofReal ((L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul hC_le hR_le (zero_le) (zero_le)
      _ = ENNReal.ofReal (Cpos * ((L * D ^ 2 + σ ^ 2 * (d : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ)))) := by
          rw [ENNReal.ofReal_mul (by linarith)]
      _ = ENNReal.ofReal (V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1))) := by rw [heq]
  -- Pick `κ := 2 * rpowa (2 * V * d) (4 * V * d - 1) + 1 > 1` and `μ := L / κ ∈ (0, L)`!
  let κ : ℝ := 2 * rpowa (2 * V * (d : ℝ)) (4 * V * (d : ℝ) - 1) + 1
  have hκ_gt1 : 1 < κ := by
    have hpos := rpowa_pos (2 * V * (d : ℝ)) (4 * V * (d : ℝ) - 1)
    dsimp only [κ]; linarith
  let μ : ℝ := L / κ
  have hμ_pos : 0 < μ := div_pos hL (by linarith)
  have hμL : μ < L := (div_lt_iff₀ (by linarith : 0 < κ)).mpr (by nlinarith)
  have hL_div_μ : L / μ = κ := by
    dsimp only [μ]; field_simp [hL.ne', (by linarith : κ ≠ 0)]
  let B : ℝ := Real.sqrt (V * σ ^ 2 * (d : ℝ) ^ 2 / (μ * D ^ 2))
  have hBsq : B ^ 2 = V * σ ^ 2 * (d : ℝ) ^ 2 / (μ * D ^ 2) := Real.sq_sqrt (by positivity)
  have hμ_ext := fun k hk => extract_row_and_bias_bounds alg hd hμ_pos hμ_pos.le hμL.le hD hσ
    (by linarith : 0 ≤ V) (hsup_k k hk)
  have hL_ext := fun k hk => extract_row_and_bias_bounds alg hd hL hL.le le_rfl hD hσ
    (by linarith : 0 ≤ V) (hsup_k k hk)
  have hbias_μ : ∀ k ≥ T₀, frobSq (CMat alg μ k) ≤ B ^ 2 / ((k : ℝ) + 1) := by
    intro k hk; rw [hBsq, div_div]; exact (hμ_ext k hk).2.2
  have hcontra := hadamard_kappa_bound alg hd hμ_pos hμL hV_ge1 (Real.sqrt_nonneg _) T₀
    (fun k hk => (hμ_ext k hk).1) (fun k hk => (hL_ext k hk).1) hbias_μ
  rw [hL_div_μ] at hcontra
  dsimp only [κ] at hcontra
  linarith

/-- **Claim (II) — Infinite Asymptotic Ratio on Smooth Least Squares (`μ = 0`):**
for every non-adaptive algorithm `alg`,
`limsup_{t → ∞} (sup_{P ∈ P_LS(0, L, D, σ)} 𝔼[F(w_t) - F(w*)] / R_t*) = ⊤` (in particular `> 1`). -/
theorem smooth_limsup_eq_top {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {L D σ : ℝ} (hd : 0 < d) (hL : 0 < L) (hD : 0 < D) (hσ : 0 < σ) :
    Filter.limsup (fun t : ℕ =>
      supNonAdaptiveRisk alg (InLSClass d 0 L D σ) (t + 1) /
        minimaxRate d (InLSClass d 0 L D σ) (t + 1)) Filter.atTop = ⊤ := by
  by_contra hne
  let Lval : ENNReal := Filter.limsup (fun t : ℕ =>
    supNonAdaptiveRisk alg (InLSClass d 0 L D σ) (t + 1) /
      minimaxRate d (InLSClass d 0 L D σ) (t + 1)) Filter.atTop
  have hLval_ne_top : Lval ≠ ⊤ := hne
  let C : ℝ := Lval.toReal + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Lval.toReal := ENNReal.toReal_nonneg
    dsimp only [C]; linarith
  have hLval_lt : Lval < ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hLval_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp only [C]; linarith)
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      supNonAdaptiveRisk alg (InLSClass d 0 L D σ) (t + 1) /
        minimaxRate d (InLSClass d 0 L D σ) (t + 1) < ENNReal.ofReal C :=
    Filter.eventually_lt_of_limsup_lt hLval_lt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  obtain ⟨t, ht_ge, ht1, hstrict⟩ := smooth_unbounded_gap alg hd hL hD hσ C (T₀ + 1)
  have hk_ge : T₀ ≤ t - 1 := by omega
  have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht1
  have hdiv := hT₀ (t - 1) hk_ge
  rw [ht_eq] at hdiv
  have hR_pos := minimaxRate_pos (μ := 0) (L := L) (D := D) (σ := σ) hd ht1 hL hL.le hD hσ
  have hR_ne_top : minimaxRate d (InLSClass d 0 L D σ) t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minimaxRate_le_smooth ht1 hL)
  have hle : supNonAdaptiveRisk alg (InLSClass d 0 L D σ) t ≤
      ENNReal.ofReal C * minimaxRate d (InLSClass d 0 L D σ) t :=
    (ENNReal.div_le_iff hR_pos.ne' hR_ne_top).mp hdiv.le
  exact not_le_of_gt hstrict hle

/-- Boundary-sharp non-adaptive harmonic-stepsize SGD for well-conditioned least squares (`κ = 1`,
`μ = L`):
`w_k = -(1/L) ∑_{j < k} (1 / (j + 1)) g_j`. -/
noncomputable def sgdHarmonic (d : ℕ) (L : ℝ) : NonAdaptiveAlgorithm d where
  b := fun _ _ => 0
  A := fun k j => if j < k then (-(1 / (L * ((j : ℝ) + 1)))) • (1 : Matrix (Fin d) (Fin d) ℝ) else 0

/-- **Boundary Sharpness at `κ = 1` (`μ = L`):**
when `μ = L`, the explicit non-adaptive algorithm `sgdHarmonic d L` has exact zero bias for every
query `k + 1` (`k ≥ 1`) and worst-case expected excess risk `≤ σ² d / (2 k)` uniformly over
`InLSClass d L L D σ`, proving the condition `μ < L` (`κ > 1`) is sharp. -/
theorem kappa_eq_one_sharpness {d : ℕ} {L D σ : ℝ} (hL : 0 < L) :
    ∀ k : ℕ, 1 ≤ k →
      supNonAdaptiveRisk (sgdHarmonic d L) (InLSClass d L L D σ) (k + 1) ≤
        ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * (k : ℝ))) := by
  intro k hk
  refine iSup₂_le fun P hP => ?_
  apply ENNReal.ofReal_le_ofReal
  rcases hP with ⟨H, Q, eig, eps, hQTQ, _, heig, hH, _, hexcess, hgrad, hmean, hcov⟩
  -- Since `L ≤ eig r ≤ L`, `eig r = L` and `H = L • 1`!
  have heig_eq : ∀ r : Fin d, eig r = L := fun r => le_antisymm (heig r).2.2 (heig r).2.1
  have hH_eq : H = L • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hdiag : Matrix.diagonal eig = L • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal, heig_eq i]
      · simp [Matrix.diagonal, hij]
    rw [hH, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQTQ]
  have hgrad_iso : ∀ w ξ, P.gradSample w ξ = L • (w - P.wStar) - eps ξ := by
    intro w ξ; rw [hgrad w ξ, hH_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hexcess_iso : ∀ w, P.excess w = (L / 2) * normSq (w - P.wStar) := by
    intro w
    rw [hexcess w, hH_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← normSq_eq_dotProduct]
    ring
  have hvar_coord : ∀ i : Fin d, ∑ ξ : P.Xi, P.prob ξ * (eps ξ i) ^ 2 ≤ σ ^ 2 * L := by
    intro i
    have hc := hcov (Pi.single i 1)
    rw [hH_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← normSq_eq_dotProduct, normSq_single, one_pow, mul_one] at hc
    have hdot : ∀ ξ : P.Xi, dotProduct (eps ξ) (Pi.single i (1 : ℝ)) = eps ξ i := by
      intro ξ; simp [dotProduct, Pi.single_apply]
    simp_rw [hdot] at hc
    exact hc
  -- Prove by induction on `m` (`1 ≤ m ≤ k`) that `w_m - w* = (1 / (L * m)) • ∑_{j < m} eps(ξs j)`
  have herr : ∀ (ξs : Fin k → P.Xi) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k),
      nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hmk - P.wStar =
        (1 / (L * (m : ℝ))) • ∑ j : Fin m, eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hmk⟩) := by
    intro ξs m
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
        intro _ hmk
        by_cases hm0 : m = 0
        · subst hm0
          have hw0 : nonAdaptiveQueryFin (sgdHarmonic d L) P ξs 0 (Nat.zero_le k) = 0 := by
            rw [nonAdaptiveQueryFin_eq]; ext r; simp [sgdHarmonic]
          change nonAdaptiveQueryFin (sgdHarmonic d L) P ξs 1 hmk - P.wStar =
            (1 / (L * ((1 : ℕ) : ℝ))) • ∑ j : Fin 1, eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hmk⟩)
          rw [nonAdaptiveQueryFin_eq, Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [Fin.val_zero, hw0, hgrad_iso]
          ext i
          simp only [sgdHarmonic, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Nat.zero_lt_one, ↓reduceIte, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply,
            zero_sub, zero_add, Nat.cast_zero, Nat.cast_one, mul_one]
          field_simp [hL.ne']; ring
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hm_le : m ≤ k := Nat.le_of_succ_le hmk
          have hstep : nonAdaptiveQueryFin (sgdHarmonic d L) P ξs (m + 1) hmk =
              nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le +
                (-(1 / (L * ((m : ℝ) + 1)))) •
                  P.gradSample (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le)
                    (ξs ⟨m, hmk⟩) := by
            rw [nonAdaptiveQueryFin_eq, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            have hprefix : ∑ j : Fin m,
                  (sgdHarmonic d L).A (m + 1) j.val *ᵥ
                    P.gradSample
                      (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs j.val
                      (le_trans (Nat.le_of_lt (lt_trans j.isLt (Nat.lt_succ_self m))) hmk))
                      (ξs ⟨j.val, lt_of_lt_of_le (lt_trans j.isLt (Nat.lt_succ_self m)) hmk⟩) =
                nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le := by
              rw [nonAdaptiveQueryFin_eq]
              have hb0 : (sgdHarmonic d L).b m = 0 := rfl
              rw [hb0, zero_add]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hAeq : (sgdHarmonic d L).A (m + 1) j.val = (sgdHarmonic d L).A m j.val := by
                simp only [sgdHarmonic, j.isLt, lt_trans j.isLt (Nat.lt_succ_self m), ↓reduceIte]
              rw [hAeq]
            have hb0' : (sgdHarmonic d L).b (m + 1) = 0 := rfl
            rw [hb0', zero_add, hprefix]
            congr 1
            simp only [sgdHarmonic, Nat.lt_succ_self, ↓reduceIte, Matrix.smul_mulVec,
              Matrix.one_mulVec]
          rw [hstep, hgrad_iso, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hih := ih hm1 hm_le
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          ext i
          have hihi := congrFun hih i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Nat.cast_add, Nat.cast_one] at hihi ⊢
          have hdiff : nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le i - P.wStar i =
              1 / (L * (m : ℝ)) * ∑ x : Fin m, eps (ξs ⟨x.val, lt_of_lt_of_le x.isLt hm_le⟩) i :=
                hihi
          have hrw_lhs :
              nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le i +
                -(1 / (L * ((m : ℝ) + 1))) *
                  (L * (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le i - P.wStar i) -
                    eps (ξs ⟨m, hmk⟩) i) - P.wStar i =
              (1 - 1 / ((m : ℝ) + 1)) *
                (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le i - P.wStar i) +
                (1 / (L * ((m : ℝ) + 1))) * eps (ξs ⟨m, hmk⟩) i := by
            field_simp [hL.ne', hm1_pos.ne']; ring
          rw [hrw_lhs, hdiff]
          field_simp [hL.ne', hm_pos.ne', hm1_pos.ne']
          ring
  -- Compute expected excess risk via `sum_trajProb_affine_sq`!
  change ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
      P.excess (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs k le_rfl) ≤ _
  have hterm : ∀ ξs : Fin k → P.Xi,
      P.excess (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs k le_rfl) =
        (L / 2) * ∑ i : Fin d,
          (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 := by
    intro ξs
    rw [hexcess_iso, herr ξs k hk le_rfl]
    unfold normSq
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.eta, zero_add, Finset.mul_sum]
  simp_rw [hterm]
  have hpull : ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        ((L / 2) * ∑ i : Fin d, (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2) =
      (L / 2) * ∑ i : Fin d, ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 := by
    have h1 : ∀ ξs : Fin k → P.Xi,
        trajProb P k ξs *
          ((L / 2) * ∑ i : Fin d, (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2) =
        (L / 2) * ∑ i : Fin d,
          trajProb P k ξs * (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 := by
      intro ξs; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hpull]
  have hcoord_le : ∀ i : Fin d,
      ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 ≤
      σ ^ 2 / (L * (k : ℝ)) := by
    intro i
    have hzero : ∀ _j : Fin k, ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) = 0 := by
      intro _
      have h1 : ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) =
          (1 / (L * (k : ℝ))) * ∑ ξ : P.Xi, P.prob ξ * eps ξ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => by ring
      rw [h1, hmean i, mul_zero]
    rw [sum_trajProb_affine_sq P k 0 (fun _ ξ => (1 / (L * (k : ℝ))) * eps ξ i) hzero]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have hsingle : ∀ _j : Fin k,
        ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) ^ 2 ≤
          (1 / (L * (k : ℝ))) ^ 2 * (σ ^ 2 * L) := by
      intro _
      have h1 : ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) ^ 2 =
          (1 / (L * (k : ℝ))) ^ 2 * ∑ ξ : P.Xi, P.prob ξ * (eps ξ i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hvar_coord i) (sq_nonneg _)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    calc ∑ j : Fin k, ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) ^ 2
      ≤ ∑ _j : Fin k, ((1 / (L * (k : ℝ))) ^ 2 * (σ ^ 2 * L)) :=
        Finset.sum_le_sum fun j _ => hsingle j
      _ = (k : ℝ) * ((1 / (L * (k : ℝ))) ^ 2 * (σ ^ 2 * L)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = σ ^ 2 / (L * (k : ℝ)) := by field_simp [hL.ne', hk_pos.ne']
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  calc (L / 2) * ∑ i : Fin d, ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2
    ≤ (L / 2) * ∑ _i : Fin d, (σ ^ 2 / (L * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcoord_le i) (by positivity)
    _ = (L / 2) * ((d : ℝ) * (σ ^ 2 / (L * (k : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = σ ^ 2 * (d : ℝ) / (2 * (k : ℝ)) := by field_simp [hL.ne', hk_pos.ne']

/-! ### Section 7B: Exact `κ = 1` Risk and Elementary Discrete van Trees Lower Bound -/

/-- Exact expected excess risk of `sgdHarmonic d L` on `rademacherLSInstance d hL 0 σ` at query
`k + 1` (`k ≥ 1`): equals `σ² d / (2 k)` with zero bias. -/
lemma sgdHarmonic_rademacher_zero_risk {d : ℕ} {L σ : ℝ} (hL : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) :
    nonAdaptiveQueryRisk (sgdHarmonic d L) (rademacherLSInstance d hL 0 σ) (k + 1) =
      σ ^ 2 * (d : ℝ) / (2 * (k : ℝ)) := by
  let P := rademacherLSInstance d hL 0 σ
  let eps : (Fin d → Bool) → Fin d → ℝ := fun ξ i => σ * Real.sqrt L * radSign (ξ i)
  have hgrad_iso : ∀ w ξ, P.gradSample w ξ = L • (w - P.wStar) - eps ξ := by
    intro w ξ; ext i; simp [P, rademacherLSInstance, eps]
  have hexcess_iso : ∀ w, P.excess w = (L / 2) * normSq (w - P.wStar) :=
    fun w => rademacherLSInstance_excess hL 0 σ w
  have herr : ∀ (ξs : Fin k → P.Xi) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k),
      nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hmk - P.wStar =
        (1 / (L * (m : ℝ))) • ∑ j : Fin m, eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hmk⟩) := by
    intro ξs m
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
        intro _ hmk
        by_cases hm0 : m = 0
        · subst hm0
          have hw0 : nonAdaptiveQueryFin (sgdHarmonic d L) P ξs 0 (Nat.zero_le k) = 0 := by
            rw [nonAdaptiveQueryFin_eq]; ext r; simp [sgdHarmonic]
          change nonAdaptiveQueryFin (sgdHarmonic d L) P ξs 1 hmk - P.wStar =
            (1 / (L * ((1 : ℕ) : ℝ))) • ∑ j : Fin 1, eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hmk⟩)
          rw [nonAdaptiveQueryFin_eq, Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [Fin.val_zero, hw0, hgrad_iso]
          ext i
          simp only [sgdHarmonic, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Nat.zero_lt_one, ↓reduceIte, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply,
            zero_sub, zero_add, Nat.cast_zero, Nat.cast_one, mul_one]
          field_simp [hL.ne']; ring
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hm_le : m ≤ k := Nat.le_of_succ_le hmk
          have hstep : nonAdaptiveQueryFin (sgdHarmonic d L) P ξs (m + 1) hmk =
              nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le +
                (-(1 / (L * ((m : ℝ) + 1)))) •
                  P.gradSample (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le)
                    (ξs ⟨m, hmk⟩) := by
            rw [nonAdaptiveQueryFin_eq, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            have hprefix : ∑ j : Fin m,
                  (sgdHarmonic d L).A (m + 1) j.val *ᵥ
                    P.gradSample (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs j.val
                      (le_trans (Nat.le_of_lt (lt_trans j.isLt (Nat.lt_succ_self m))) hmk))
                      (ξs ⟨j.val, lt_of_lt_of_le (lt_trans j.isLt (Nat.lt_succ_self m)) hmk⟩) =
                nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le := by
              rw [nonAdaptiveQueryFin_eq]
              have hb0 : (sgdHarmonic d L).b m = 0 := rfl
              rw [hb0, zero_add]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hAeq : (sgdHarmonic d L).A (m + 1) j.val = (sgdHarmonic d L).A m j.val := by
                simp only [sgdHarmonic, j.isLt, lt_trans j.isLt (Nat.lt_succ_self m), ↓reduceIte]
              rw [hAeq]
            have hb0' : (sgdHarmonic d L).b (m + 1) = 0 := rfl
            rw [hb0', zero_add, hprefix]
            congr 1
            simp only [sgdHarmonic, Nat.lt_succ_self, ↓reduceIte, Matrix.smul_mulVec,
              Matrix.one_mulVec]
          rw [hstep, hgrad_iso, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hih := ih hm1 hm_le
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          ext i
          have hihi := congrFun hih i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Nat.cast_add, Nat.cast_one] at hihi ⊢
          have hrw_lhs :
              nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le i +
                -(1 / (L * ((m : ℝ) + 1))) *
                  (L * (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le i - P.wStar i) -
                    eps (ξs ⟨m, hmk⟩) i) - P.wStar i =
              (1 - 1 / ((m : ℝ) + 1)) *
                (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs m hm_le i - P.wStar i) +
                (1 / (L * ((m : ℝ) + 1))) * eps (ξs ⟨m, hmk⟩) i := by
            field_simp [hL.ne', hm1_pos.ne']; ring
          rw [hrw_lhs, hihi]
          field_simp [hL.ne', hm_pos.ne', hm1_pos.ne']
          ring
  change ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
      P.excess (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs k le_rfl) = _
  have hterm : ∀ ξs : Fin k → P.Xi,
      P.excess (nonAdaptiveQueryFin (sgdHarmonic d L) P ξs k le_rfl) =
        (L / 2) * ∑ i : Fin d,
          (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 := by
    intro ξs
    rw [hexcess_iso, herr ξs k hk le_rfl]
    unfold normSq
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.eta, zero_add, Finset.mul_sum]
  simp_rw [hterm]
  have hpull : ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        ((L / 2) * ∑ i : Fin d, (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2) =
      (L / 2) * ∑ i : Fin d, ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 := by
    have h1 : ∀ ξs : Fin k → P.Xi,
        trajProb P k ξs *
          ((L / 2) * ∑ i : Fin d, (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2) =
        (L / 2) * ∑ i : Fin d,
          trajProb P k ξs * (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 := by
      intro ξs; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hpull]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoord_eq : ∀ i : Fin d,
      ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        (0 + ∑ j : Fin k, (1 / (L * (k : ℝ))) * eps (ξs j) i) ^ 2 =
      σ ^ 2 / (L * (k : ℝ)) := by
    intro i
    have hzero : ∀ _j : Fin k, ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) = 0 := by
      intro _
      have h1 : ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) =
          (1 / (L * (k : ℝ))) * (σ * Real.sqrt L) *
            ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * radSign (ξ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        dsimp only [P, rademacherLSInstance, eps]; ring
      rw [h1, sum_uniform_radSign, mul_zero]
    rw [sum_trajProb_affine_sq P k 0 (fun _ ξ => (1 / (L * (k : ℝ))) * eps ξ i) hzero]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have hsingle : ∀ _j : Fin k,
        ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) ^ 2 =
          (1 / (L * (k : ℝ))) ^ 2 * (σ ^ 2 * L) := by
      intro _
      have hsq : ∀ ξ : Fin d → Bool, (eps ξ i) ^ 2 = σ ^ 2 * L := by
        intro ξ
        dsimp only [eps]
        rw [mul_pow, mul_pow, Real.sq_sqrt hL.le, radSign_sq, mul_one]
      have h1 : ∑ ξ : P.Xi, P.prob ξ * ((1 / (L * (k : ℝ))) * eps ξ i) ^ 2 =
          ((1 / (L * (k : ℝ))) ^ 2 * (σ ^ 2 * L)) * ∑ ξ : P.Xi, P.prob ξ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [mul_pow, hsq ξ]; ring
      rw [h1, P.prob_sum, mul_one]
    rw [Finset.sum_congr rfl fun j _ => hsingle j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL.ne', hk_pos.ne']
  rw [Finset.sum_congr rfl fun i _ => hcoord_eq i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL.ne', hk_pos.ne']

/-- Exact worst-case risk equality for `sgdHarmonic d L` at `κ = 1` (`μ = L`). -/
theorem kappa_eq_one_risk_eq {d : ℕ} {L D σ : ℝ} (hL : 0 < L) :
    ∀ k : ℕ, 1 ≤ k →
      supNonAdaptiveRisk (sgdHarmonic d L) (InLSClass d L L D σ) (k + 1) =
        ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * (k : ℝ))) := by
  intro k hk
  refine le_antisymm (kappa_eq_one_sharpness hL k hk) ?_
  have hP_in : InLSClass d L L D σ (rademacherLSInstance d hL 0 σ) :=
    rademacherLSInstance_inLSClass hL le_rfl le_rfl (by simpa [normSq] using sq_nonneg D)
  unfold supNonAdaptiveRisk
  refine le_iSup₂_of_le (rademacherLSInstance d hL 0 σ) hP_in ?_
  rw [sgdHarmonic_rademacher_zero_risk hL hk]

/-- Unnormalized discrete van Trees triangular-squared prior weights `w(m)` supported on
`{1, ..., 2M - 1}` with `w(0) = w(2M) = 0`. -/
def vtWeight (M m : ℕ) : ℝ :=
  if m ≤ M then (m : ℝ) ^ 2
  else if m ≤ 2 * M then ((2 * M - m : ℕ) : ℝ) ^ 2
  else 0

lemma vtWeight_nonneg (M m : ℕ) : 0 ≤ vtWeight M m := by
  unfold vtWeight
  split_ifs <;> positivity

lemma vtWeight_zero (M : ℕ) : vtWeight M 0 = 0 := by
  simp [vtWeight]

lemma vtWeight_two_mul (M : ℕ) : vtWeight M (2 * M) = 0 := by
  unfold vtWeight
  by_cases hM : M = 0
  · subst hM; simp
  · have h1 : ¬ (2 * M ≤ M) := by omega
    simp [h1]

lemma vtWeight_pos {M m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 * M) : 0 < vtWeight M m := by
  unfold vtWeight
  split_ifs with h1 h2
  · have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · have : (0 : ℝ) < ((2 * M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · omega

/-- Uniform discrete Fisher score bound for the prior weights:
`(w(m + 1) - w(m))² / w(m) ≤ 9` for all `1 ≤ m < 2M`. -/
lemma vtWeight_diff_sq_div_le {M m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 * M) :
    (vtWeight M (m + 1) - vtWeight M m) ^ 2 / vtWeight M m ≤ 9 := by
  have hpos : 0 < vtWeight M m := vtWeight_pos hm1 hm2
  rw [div_le_iff₀ hpos]
  by_cases h1 : m + 1 ≤ M
  · have hmM : m ≤ M := by omega
    simp only [vtWeight, h1, hmM, ↓reduceIte]
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    push_cast
    nlinarith
  · by_cases h2 : m ≤ M
    · have hm_eq : m = M := by omega
      have h1' : ¬ (M + 1 ≤ M) := by omega
      have hsucc_le : M + 1 ≤ 2 * M := by omega
      rw [hm_eq]
      simp only [vtWeight, h1', le_rfl, hsucc_le, ↓reduceIte]
      have hsub : 2 * M - (M + 1) = M - 1 := by omega
      rw [hsub]
      have hM1 : 1 ≤ M := by omega
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM1, Nat.cast_one]
      rw [hcast]
      have hM_ge : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
      nlinarith
    · have hm_le : m ≤ 2 * M := by omega
      have hsucc_le : m + 1 ≤ 2 * M := by omega
      simp only [vtWeight, h1, h2, hm_le, hsucc_le, ↓reduceIte]
      have hsub : 2 * M - (m + 1) = (2 * M - m) - 1 := by omega
      rw [hsub]
      have hge1 : 1 ≤ 2 * M - m := by omega
      have hcast : (((2 * M - m) - 1 : ℕ) : ℝ) = ((2 * M - m : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hge1, Nat.cast_one]
      rw [hcast]
      have hr_ge : (1 : ℝ) ≤ ((2 * M - m : ℕ) : ℝ) := Nat.one_le_cast.mpr hge1
      nlinarith

/-- Elementary sum-of-squares lower bound `M³ / 3 ≤ ∑_{k < M} (k + 1)²`. -/
lemma sum_sq_ge_cube_div_three (M : ℕ) :
    (M : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ]
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      push_cast
      nlinarith

lemma sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-- Normalization constant `Z_M = ∑_{m=1}^{2M-1} w(m)`. -/
def vtZ (M : ℕ) : ℝ := ∑ k ∈ Finset.range (2 * M - 1), vtWeight M (k + 1)

lemma vtZ_ge {M : ℕ} (hM : 1 ≤ M) : (M : ℝ) ^ 3 / 3 ≤ vtZ M := by
  unfold vtZ
  have hsub : Finset.range M ⊆ Finset.range (2 * M - 1) :=
    Finset.range_mono (by omega)
  calc
    (M : ℝ) ^ 3 / 3
      ≤ ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 := sum_sq_ge_cube_div_three M
    _ = ∑ k ∈ Finset.range M, vtWeight M (k + 1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k + 1 ≤ M := by
          have := Finset.mem_range.mp hk; omega
        simp [vtWeight, hle]
    _ ≤ ∑ k ∈ Finset.range (2 * M - 1), vtWeight M (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => vtWeight_nonneg M (k + 1)

lemma vtZ_pos {M : ℕ} (hM : 1 ≤ M) : 0 < vtZ M := by
  have h1 := vtZ_ge hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have : (0 : ℝ) < (M : ℝ) ^ 3 / 3 := by positivity
  linarith

/-- Normalized discrete van Trees prior `π(m) = w(m) / Z_M`. -/
noncomputable def vtPi (M m : ℕ) : ℝ := vtWeight M m / vtZ M

/-- Exact 1-bit Bernoulli `χ²` divergence identity:
`∑_{b : Bool} bernBitProb(u + h, b)² / bernBitProb(u, b) = 1 + 4 h² / (1 - 4 u²)`. -/
lemma bernBitProb_chi2_step {u h : ℝ} (hu : |u| < 1 / 2) :
    ∑ b : Bool, (bernBitProb (u + h) b) ^ 2 / bernBitProb u b =
      1 + 4 * h ^ 2 / (1 - 4 * u ^ 2) := by
  have h1 : -1 / 2 < u ∧ u < 1 / 2 := by
    have := abs_lt.mp hu; constructor <;> linarith
  have hp : (0 : ℝ) < 1 / 2 + u := by linarith
  have hq : (0 : ℝ) < 1 / 2 - u := by linarith
  have h1m4 : (0 : ℝ) < 1 - 4 * u ^ 2 := by nlinarith
  rw [Fintype.sum_bool]
  unfold bernBitProb
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [div_add_div _ _ hp.ne' hq.ne']
  have hrhs : 1 + 4 * h ^ 2 / (1 - 4 * u ^ 2) = (1 - 4 * u ^ 2 + 4 * h ^ 2) / (1 - 4 * u ^ 2) := by
    rw [add_div, div_self h1m4.ne']
  rw [hrhs, div_eq_div_iff (mul_ne_zero hp.ne' hq.ne') h1m4.ne']
  ring

/-- Elementary binomial upper bound without calculus:
for `0 ≤ α` and `t * α < 1`, `(1 + α)^t - 1 ≤ t * α / (1 - t * α)`. -/
lemma one_add_pow_sub_one_le {t : ℕ} {α : ℝ} (ht : 1 ≤ t) (hα0 : 0 ≤ α)
    (htα : (t : ℝ) * α < 1) :
    (1 + α) ^ t - 1 ≤ (t : ℝ) * α / (1 - (t : ℝ) * α) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hα1 : α ≤ 1 := by nlinarith
  have hbern := one_sub_mul_le_pow_self hα0 hα1 t
  have h1m_pos : 0 < 1 - (t : ℝ) * α := by linarith
  have hprod_le1 : (1 - (t : ℝ) * α) * (1 + α) ^ t ≤ 1 := by
    calc
      (1 - (t : ℝ) * α) * (1 + α) ^ t
        ≤ (1 - α) ^ t * (1 + α) ^ t :=
            mul_le_mul_of_nonneg_right hbern (pow_nonneg (by linarith) t)
      _ = ((1 - α) * (1 + α)) ^ t := (mul_pow _ _ t).symm
      _ = (1 - α ^ 2) ^ t := by ring_nf
      _ ≤ 1 ^ t := pow_le_pow_left₀ (by nlinarith) (by nlinarith) t
      _ = 1 := one_pow t
  have hpow_le : (1 + α) ^ t ≤ 1 / (1 - (t : ℝ) * α) :=
    (le_div_iff₀ h1m_pos).mpr (by linarith)
  have hrw : 1 / (1 - (t : ℝ) * α) - 1 = (t : ℝ) * α / (1 - (t : ℝ) * α) := by
    field_simp [h1m_pos.ne']; ring
  linarith


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
