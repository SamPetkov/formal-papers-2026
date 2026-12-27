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

public import Papers.colt19_bad_queries.Part07

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 8)

Part 8 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- **1D Elementary Discrete van Trees Inequality for `t` i.i.d. Bernoulli bits:**
for `t ≥ 1`, `0 < δ₀ < 1/2`, `M ≥ 2`, `h = δ₀ / M`, and `α = 4 h² / (1 - 4 δ₀²)` with `t α < 1`,
every estimator `a : (Fin t → Bool) → ℝ` has Bayes MSE under the normalized probability prior
`π̃(k) = (π(k+1) + 1_{k=0} π(1)) / (1 + π(1))` on `Fin (2M - 1)` bounded below by the sharp
Fisher-information van Trees rate. -/
theorem discrete_van_trees_1d_bernoulli {t M : ℕ} {δ₀ : ℝ}
    (ht : 1 ≤ t) (hM : 2 ≤ M) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2)
    (htα : (t : ℝ) * (4 * (δ₀ / (M : ℝ)) ^ 2 / (1 - 4 * δ₀ ^ 2)) < 1)
    (a : (Fin t → Bool) → ℝ) :
    let h := δ₀ / (M : ℝ)
    let α := 4 * h ^ 2 / (1 - 4 * δ₀ ^ 2)
    let u : ℕ → ℝ := fun m => ((m : ℝ) - (M : ℝ)) * h
    let piTilde : Fin (2 * M - 1) → ℝ :=
      fun k => (vtPi M (k.val + 1) + (if k.val = 0 then vtPi M 1 else 0)) / (1 + vtPi M 1)
    (1 - vtPi M 1) ^ 2 /
      ((1 + vtPi M 1) *
        (vtPi M 1 / h ^ 2 + 54 / δ₀ ^ 2 +
          (1 + 54 / (M : ℝ) ^ 2) * (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α))))) ≤
      ∑ k : Fin (2 * M - 1), piTilde k *
        ∑ x : Fin t → Bool, (∏ j : Fin t, bernBitProb (u (k.val + 1)) (x j)) *
          (a x - u (k.val + 1)) ^ 2 := by
  intro h α u piTilde
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hZ_pos : 0 < vtZ M := vtZ_pos hM1
  have hZ_ge : (M : ℝ) ^ 3 / 3 ≤ vtZ M := vtZ_ge hM1
  have hh_pos : 0 < h := div_pos hδ0 hM_pos
  have h1m4 : 0 < 1 - 4 * δ₀ ^ 2 := by nlinarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have h1mtα : 0 < 1 - (t : ℝ) * α := by linarith
  -- Basic properties of `u`, `P`, `vtPi`, `g`, `v`, `den`
  have hu_step : ∀ m : ℕ, u (m + 1) = u m + h := fun m => by
    dsimp only [u]; push_cast; ring
  have hu_abs_le : ∀ m : ℕ, m ≤ 2 * M → |u m| ≤ δ₀ := by
    intro m hm
    dsimp only [u]
    rw [abs_mul, abs_of_pos hh_pos]
    have hdiff : |(m : ℝ) - (M : ℝ)| ≤ (M : ℝ) := by
      rw [abs_le]
      have hm_le : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      constructor <;> linarith
    calc |(m : ℝ) - (M : ℝ)| * h ≤ (M : ℝ) * (δ₀ / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiff hh_pos.le
      _ = δ₀ := mul_div_cancel₀ δ₀ hM_pos.ne'
  have hu_abs_lt : ∀ m : ℕ, m ≤ 2 * M → |u m| < 1 / 2 :=
    fun m hm => lt_of_le_of_lt (hu_abs_le m hm) hδ1
  let P : ℕ → (Fin t → Bool) → ℝ := fun m x => ∏ j : Fin t, bernBitProb (u m) (x j)
  have hP_pos : ∀ m : ℕ, m ≤ 2 * M → ∀ x : Fin t → Bool, 0 < P m x := by
    intro m hm x
    refine Finset.prod_pos fun j _ => ?_
    have hlt := abs_lt.mp (hu_abs_lt m hm)
    cases x j <;> simp [bernBitProb] <;> linarith
  have hP_sum : ∀ m : ℕ, ∑ x : Fin t → Bool, P m x = 1 := by
    intro m
    dsimp only [P]
    rw [← Fintype.prod_sum (fun (_ : Fin t) b => bernBitProb (u m) b)]
    exact Finset.prod_eq_one fun _ _ => sum_bernBitProb (u m)
  have hpi_zero : vtPi M 0 = 0 := by simp [vtPi, vtWeight_zero]
  have hpi_top : vtPi M (2 * M) = 0 := by simp [vtPi, vtWeight_two_mul]
  have hpi_pos : ∀ m : ℕ, 1 ≤ m → m < 2 * M → 0 < vtPi M m := fun m h1 h2 =>
    div_pos (vtWeight_pos h1 h2) hZ_pos
  have hpi_sum : ∑ k : Fin (2 * M - 1), vtPi M (k.val + 1) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => vtPi M (k + 1))]
    unfold vtPi
    rw [← sum_div_const]
    exact div_self hZ_pos.ne'
  have hpi1_pos : 0 < vtPi M 1 := hpi_pos 1 le_rfl (by omega)
  let g : ℕ → (Fin t → Bool) → ℝ := fun m x => vtPi M m * P m x
  let v : Fin (2 * M) → ℝ := fun m => if m.val = 0 then u 1 else u m.val
  let den : Fin (2 * M) → (Fin t → Bool) → ℝ := fun m x => if m.val = 0 then g 1 x else g m.val x
  have hden_pos : ∀ (m : Fin (2 * M)) (x : Fin t → Bool), 0 < den m x := by
    intro m x
    dsimp only [den, g]
    split_ifs with h0
    · exact mul_pos hpi1_pos (hP_pos 1 (by omega) x)
    · exact mul_pos (hpi_pos m.val (by omega) m.isLt) (hP_pos m.val (by omega) x)
  -- Step 1: Exact telescoping summation by parts for each fixed `x`
  have htelescope : ∀ x : Fin t → Bool,
      ∑ m : Fin (2 * M), (a x - v m) * (g (m.val + 1) x - g m.val x) =
        h * ∑ k : Fin (2 * M - 1), (if k.val = 0 then 0 else g (k.val + 1) x) := by
    intro x
    -- Switch to `Finset.range (2 * M)` and split off `m = 0`
    rw [Fin.sum_univ_eq_sum_range (fun m =>
      (a x - (if m = 0 then u 1 else u m)) * (g (m + 1) x - g m x))]
    have h2M_eq : 2 * M = (2 * M - 1) + 1 := by omega
    rw [h2M_eq, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero]
    have hg0 : g 0 x = 0 := by simp [g, hpi_zero]
    have hg2M : g (2 * M) x = 0 := by simp [g, hpi_top]
    rw [hg0, sub_zero]
    -- Expand `∑ k ∈ range (2M-1), (a x - u (k+1)) * (g (k+2) x - g (k+1) x)`
    -- using exact finite-difference telescoping:
    have hsplit : ∑ k ∈ Finset.range (2 * M - 1),
          (a x - u (k + 1)) * (g (k + 2) x - g (k + 1) x) =
        (∑ k ∈ Finset.range (2 * M - 1), ((a x - u (k + 2)) * g (k + 2) x -
          (a x - u (k + 1)) * g (k + 1) x)) +
        ∑ k ∈ Finset.range (2 * M - 1), h * g (k + 2) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hu_step (k + 1)]; ring
    rw [hsplit, Finset.sum_range_sub (fun k => (a x - u (k + 1)) * g (k + 1) x) (2 * M - 1)]
    have hidx : (2 * M - 1) + 1 = 2 * M := by omega
    rw [hidx, hg2M, mul_zero, zero_sub]
    -- Now cancel `(a x - u 1) * g 1 x` and re-index `∑ k ∈ range (2M-1), h * g (k+2) x`
    have hcancel :
        (-(a x - u 1) * g 1 x + ∑ k ∈ Finset.range (2 * M - 1), h * g (k + 2) x) +
          (a x - u 1) * g 1 x =
        h * ∑ k ∈ Finset.range (2 * M - 1), g (k + 2) x := by
      rw [Finset.mul_sum]; ring
    have hcancel' :
        (-((a x - u (0 + 1)) * g (0 + 1) x) + ∑ k ∈ Finset.range (2 * M - 1), h * g (k + 2) x) +
          (a x - u 1) * g 1 x =
        h * ∑ k ∈ Finset.range (2 * M - 1), g (k + 2) x := by
      simp only [zero_add]; linarith
    rw [hcancel']
    congr 1
    -- Show `∑ k ∈ range (2M-1), g (k+2) x = ∑ k : Fin (2M-1), if k.1 = 0 then 0 else g (k.1+1) x`
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = 0 then 0 else g (k + 1) x)]
    have h2M1_eq : 2 * M - 1 = (2 * M - 2) + 1 := by omega
    conv_lhs => rw [h2M1_eq, Finset.sum_range_succ]
    conv_rhs => rw [h2M1_eq, Finset.sum_range_succ']
    have hidx2 : (2 * M - 2) + 2 = 2 * M := by omega
    rw [hidx2, hg2M, add_zero]
    simp only [↓reduceIte, Nat.succ_ne_zero, add_zero]
  -- Sum telescoping identity over `x`
  have hS_sum :
      ∑ p : Fin (2 * M) × (Fin t → Bool),
        (a p.2 - v p.1) * (g (p.1.val + 1) p.2 - g p.1.val p.2) =
      h * (1 - vtPi M 1) := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [htelescope, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin (2 * M - 1),
        ∑ x : Fin t → Bool, (if k.val = 0 then (0 : ℝ) else g (k.val + 1) x) =
          if k.val = 0 then 0 else vtPi M (k.val + 1) := by
      intro k
      split_ifs with h0
      · simp
      · dsimp only [g]; rw [← Finset.mul_sum, hP_sum, mul_one]
    simp_rw [hinner]
    have hsub : ∑ k : Fin (2 * M - 1), (if k.val = 0 then (0 : ℝ) else vtPi M (k.val + 1)) +
        vtPi M 1 = ∑ k : Fin (2 * M - 1), vtPi M (k.val + 1) := by
      have h0mem : (⟨0, by omega⟩ : Fin (2 * M - 1)) ∈ Finset.univ := Finset.mem_univ _
      have hdiff : ∑ k : Fin (2 * M - 1),
          (vtPi M (k.val + 1) - (if k.val = 0 then 0 else vtPi M (k.val + 1))) = vtPi M 1 := by
        have hpt : ∀ k : Fin (2 * M - 1),
            vtPi M (k.val + 1) - (if k.val = 0 then 0 else vtPi M (k.val + 1)) =
              if k = ⟨0, by omega⟩ then vtPi M 1 else 0 := by
          intro k
          by_cases hk0 : k.val = 0
          · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
            simp [hkeq]
          · have hkne : k ≠ ⟨0, by omega⟩ := fun hc => hk0 (congrArg Fin.val hc)
            simp [hk0, hkne]
        simp_rw [hpt]
        simp
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    linarith [hpi_sum]
  -- Step 2: Cauchy-Schwarz on `Fin (2*M) × (Fin t → Bool)`
  let A_mse : ℝ := ∑ p : Fin (2 * M) × (Fin t → Bool), (a p.2 - v p.1) ^ 2 * den p.1 p.2
  let J : ℝ := ∑ p : Fin (2 * M) × (Fin t → Bool),
    (g (p.1.val + 1) p.2 - g p.1.val p.2) ^ 2 / den p.1 p.2
  have hcs_ineq : (h * (1 - vtPi M 1)) ^ 2 ≤ A_mse * J := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * M) × (Fin t → Bool)))
      (fun p => (a p.2 - v p.1) * Real.sqrt (den p.1 p.2))
      (fun p => (g (p.1.val + 1) p.2 - g p.1.val p.2) / Real.sqrt (den p.1 p.2))
    have hlhs : ∑ p : Fin (2 * M) × (Fin t → Bool),
        ((a p.2 - v p.1) * Real.sqrt (den p.1 p.2)) *
          ((g (p.1.val + 1) p.2 - g p.1.val p.2) / Real.sqrt (den p.1 p.2)) =
        h * (1 - vtPi M 1) := by
      rw [← hS_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hrt : Real.sqrt (den p.1 p.2) ≠ 0 := (Real.sqrt_pos.mpr (hden_pos p.1 p.2)).ne'
      field_simp [hrt]
    have hA : ∑ p : Fin (2 * M) × (Fin t → Bool),
        ((a p.2 - v p.1) * Real.sqrt (den p.1 p.2)) ^ 2 = A_mse := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, Real.sq_sqrt (hden_pos p.1 p.2).le]
    have hJ : ∑ p : Fin (2 * M) × (Fin t → Bool),
        ((g (p.1.val + 1) p.2 - g p.1.val p.2) / Real.sqrt (den p.1 p.2)) ^ 2 = J := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [div_pow, Real.sq_sqrt (hden_pos p.1 p.2).le]
    rw [hlhs, hA, hJ] at hcs
    exact hcs
  -- Step 3: Rewrite `A_mse` in terms of `piTilde`
  have hA_eq : A_mse = (1 + vtPi M 1) *
      ∑ k : Fin (2 * M - 1), piTilde k *
        ∑ x : Fin t → Bool, P (k.val + 1) x * (a x - u (k.val + 1)) ^ 2 := by
    dsimp only [A_mse, piTilde]
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun m => ∑ x : Fin t → Bool,
      (a x - (if m = 0 then u 1 else u m)) ^ 2 * (if m = 0 then g 1 x else g m x))]
    have h2M_eq : 2 * M = (2 * M - 1) + 1 := by omega
    conv_lhs => rw [h2M_eq, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero]
    conv_rhs =>
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k =>
        (1 + vtPi M 1) * ((vtPi M (k + 1) + (if k = 0 then vtPi M 1 else 0)) / (1 + vtPi M 1) *
          ∑ x : Fin t → Bool, P (k + 1) x * (a x - u (k + 1)) ^ 2))]
    have h1pi : (1 + vtPi M 1) ≠ 0 := by linarith
    have h2M1_eq : 2 * M - 1 = (2 * M - 2) + 1 := by omega
    conv_lhs => rw [h2M1_eq, Finset.sum_range_succ']
    conv_rhs => rw [h2M1_eq, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, zero_add, add_zero]
    have htail :
        ∑ k ∈ Finset.range (2 * M - 2), ∑ x : Fin t → Bool,
          (a x - u (k + 1 + 1)) ^ 2 * g (k + 1 + 1) x =
        ∑ k ∈ Finset.range (2 * M - 2), (1 + vtPi M 1) *
          (vtPi M (k + 1 + 1) / (1 + vtPi M 1) *
            ∑ x : Fin t → Bool, P (k + 1 + 1) x * (a x - u (k + 1 + 1)) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ h1pi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]; ring
    have hhead :
        (∑ x : Fin t → Bool, (a x - u 1) ^ 2 * g 1 x) +
          (∑ x : Fin t → Bool, (a x - u 1) ^ 2 * g 1 x) =
        (1 + vtPi M 1) * ((vtPi M 1 + vtPi M 1) / (1 + vtPi M 1) *
          ∑ x : Fin t → Bool, P 1 x * (a x - u 1) ^ 2) := by
      rw [← mul_assoc, mul_div_cancel₀ _ h1pi, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]; ring
    linarith only [htail, hhead]
  -- Step 4: Upper bound `J`
  have hJ_le : J ≤ vtPi M 1 + 54 / (M : ℝ) ^ 2 +
      (1 + 54 / (M : ℝ) ^ 2) * ((t : ℝ) * α / (1 - (t : ℝ) * α)) := by
    dsimp only [J]
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun m => ∑ x : Fin t → Bool,
      (g (m + 1) x - g m x) ^ 2 / (if m = 0 then g 1 x else g m x))]
    have h2M_eq : 2 * M = (2 * M - 1) + 1 := by omega
    rw [h2M_eq, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero]
    have hg0 : ∀ x, g 0 x = 0 := fun x => by simp [g, hpi_zero]
    have hterm0 : ∑ x : Fin t → Bool, (g 1 x - g 0 x) ^ 2 / g 1 x = vtPi M 1 := by
      have h1 : ∀ x : Fin t → Bool, (g 1 x - g 0 x) ^ 2 / g 1 x = g 1 x := by
        intro x
        rw [hg0 x, sub_zero, sq]
        have hg1_pos : 0 < g 1 x := mul_pos hpi1_pos (hP_pos 1 (by omega) x)
        exact mul_div_cancel_right₀ (g 1 x) hg1_pos.ne'
      simp_rw [h1]
      dsimp only [g]
      rw [← Finset.mul_sum, hP_sum 1, mul_one]
    rw [hterm0]
    -- Decompose each `m = k + 1` (`k < 2M - 1`) term
    have hterm_m : ∀ k ∈ Finset.range (2 * M - 1),
        ∑ x : Fin t → Bool, (g (k + 2) x - g (k + 1) x) ^ 2 / g (k + 1) x ≤
          (vtPi M (k + 2) - vtPi M (k + 1)) ^ 2 / vtPi M (k + 1) +
          ((vtPi M (k + 2)) ^ 2 / vtPi M (k + 1)) * ((t : ℝ) * α / (1 - (t : ℝ) * α)) := by
      intro k hk
      have hk_lt : k < 2 * M - 1 := Finset.mem_range.mp hk
      have hpm_pos : 0 < vtPi M (k + 1) := hpi_pos (k + 1) (by omega) (by omega)
      have hexp : ∑ x : Fin t → Bool, (g (k + 2) x - g (k + 1) x) ^ 2 / g (k + 1) x =
          (vtPi M (k + 2) - vtPi M (k + 1)) ^ 2 / vtPi M (k + 1) +
          ((vtPi M (k + 2)) ^ 2 / vtPi M (k + 1)) *
            ((∑ x : Fin t → Bool, (P (k + 2) x) ^ 2 / P (k + 1) x) - 1) := by
        have hpt : ∀ x : Fin t → Bool,
            (g (k + 2) x - g (k + 1) x) ^ 2 / g (k + 1) x =
              ((vtPi M (k + 2)) ^ 2 / vtPi M (k + 1)) * ((P (k + 2) x) ^ 2 / P (k + 1) x) -
              2 * vtPi M (k + 2) * P (k + 2) x + vtPi M (k + 1) * P (k + 1) x := by
          intro x
          have hPx : 0 < P (k + 1) x := hP_pos (k + 1) (by omega) x
          dsimp only [g]
          field_simp [hpm_pos.ne', hPx.ne']
          ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hP_sum (k + 2), hP_sum (k + 1), mul_one]
        field_simp [hpm_pos.ne']
        ring
      rw [hexp]
      -- Compute `∑ x, P(k+2, x)² / P(k+1, x)` via `Fintype.prod_sum`
      have hchi2 : ∑ x : Fin t → Bool, (P (k + 2) x) ^ 2 / P (k + 1) x =
          (1 + 4 * h ^ 2 / (1 - 4 * (u (k + 1)) ^ 2)) ^ t := by
        have hprod_pt : ∀ x : Fin t → Bool,
            (P (k + 2) x) ^ 2 / P (k + 1) x =
              ∏ j : Fin t,
                (bernBitProb (u (k + 1) + h) (x j)) ^ 2 / bernBitProb (u (k + 1)) (x j) := by
          intro x
          dsimp only [P]
          rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hu_step (k + 1)]
        simp_rw [hprod_pt]
        rw [← Fintype.prod_sum (fun (_ : Fin t) b =>
          (bernBitProb (u (k + 1) + h) b) ^ 2 / bernBitProb (u (k + 1)) b)]
        have hstep := bernBitProb_chi2_step (u := u (k + 1)) (h := h) (hu_abs_lt (k + 1) (by omega))
        simp_rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hchi2]
      have hu_sq : (u (k + 1)) ^ 2 ≤ δ₀ ^ 2 := by
        have habs := hu_abs_le (k + 1) (by omega)
        exact sq_le_sq.mpr (by rw [abs_of_pos hδ0]; exact habs)
      have hden_ge : 1 - 4 * δ₀ ^ 2 ≤ 1 - 4 * (u (k + 1)) ^ 2 := by linarith only [hu_sq]
      have hden_pos : 0 < 1 - 4 * (u (k + 1)) ^ 2 := by linarith only [h1m4, hden_ge]
      have hbase_le : 1 + 4 * h ^ 2 / (1 - 4 * (u (k + 1)) ^ 2) ≤ 1 + α := by
        dsimp only [α]
        have hdiv : 4 * h ^ 2 / (1 - 4 * (u (k + 1)) ^ 2) ≤ 4 * h ^ 2 / (1 - 4 * δ₀ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) h1m4 hden_ge
        linarith only [hdiv]
      have hpow_le : (1 + 4 * h ^ 2 / (1 - 4 * (u (k + 1)) ^ 2)) ^ t - 1 ≤
          (t : ℝ) * α / (1 - (t : ℝ) * α) := by
        have hbase_nn : 0 ≤ 1 + 4 * h ^ 2 / (1 - 4 * (u (k + 1)) ^ 2) :=
          add_nonneg zero_le_one (div_nonneg (by positivity) hden_pos.le)
        have h1 : (1 + 4 * h ^ 2 / (1 - 4 * (u (k + 1)) ^ 2)) ^ t ≤ (1 + α) ^ t :=
          pow_le_pow_left₀ hbase_nn hbase_le t
        have h2 := one_add_pow_sub_one_le ht hα_pos.le htα
        linarith only [h1, h2]
      have hcoeff_nn : 0 ≤ (vtPi M (k + 2)) ^ 2 / vtPi M (k + 1) :=
        div_nonneg (sq_nonneg _) hpm_pos.le
      have hmul := mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
      linarith only [hmul]
    have hsum_le :
        ∑ k ∈ Finset.range (2 * M - 1),
          ∑ x : Fin t → Bool, (g (k + 2) x - g (k + 1) x) ^ 2 / g (k + 1) x ≤
        (∑ k ∈ Finset.range (2 * M - 1), (vtPi M (k + 2) - vtPi M (k + 1)) ^ 2 / vtPi M (k + 1)) +
        (∑ k ∈ Finset.range (2 * M - 1), (vtPi M (k + 2)) ^ 2 / vtPi M (k + 1)) *
          ((t : ℝ) * α / (1 - (t : ℝ) * α)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm_m
    -- Bound the two prior sums via `vtWeight_diff_sq_div_le` and `vtZ_ge`
    have hprior1 : ∑ k ∈ Finset.range (2 * M - 1),
        (vtPi M (k + 2) - vtPi M (k + 1)) ^ 2 / vtPi M (k + 1) ≤ 54 / (M : ℝ) ^ 2 := by
      have hrw : ∀ k ∈ Finset.range (2 * M - 1),
          (vtPi M (k + 2) - vtPi M (k + 1)) ^ 2 / vtPi M (k + 1) =
            ((vtWeight M (k + 2) - vtWeight M (k + 1)) ^ 2 / vtWeight M (k + 1)) / vtZ M := by
        intro k hk
        have hwk : 0 < vtWeight M (k + 1) :=
          vtWeight_pos (by omega) (by have := Finset.mem_range.mp hk; omega)
        dsimp only [vtPi]
        field_simp [hZ_pos.ne', hwk.ne']
      rw [Finset.sum_congr rfl hrw, ← sum_div_const]
      have hnum : ∑ k ∈ Finset.range (2 * M - 1),
          (vtWeight M (k + 2) - vtWeight M (k + 1)) ^ 2 / vtWeight M (k + 1) ≤ 18 * (M : ℝ) := by
        calc
          ∑ k ∈ Finset.range (2 * M - 1),
              (vtWeight M (k + 2) - vtWeight M (k + 1)) ^ 2 / vtWeight M (k + 1)
            ≤ ∑ _k ∈ Finset.range (2 * M - 1), (9 : ℝ) :=
              Finset.sum_le_sum fun k hk =>
                vtWeight_diff_sq_div_le (by omega) (by have := Finset.mem_range.mp hk; omega)
          _ = ((2 * M - 1 : ℕ) : ℝ) * 9 := by simp
          _ ≤ (2 * (M : ℝ)) * 9 := by
              have hle : ((2 * M - 1 : ℕ) : ℝ) ≤ (2 * (M : ℝ)) := by
                have : 2 * M - 1 ≤ 2 * M := Nat.sub_le _ _
                exact_mod_cast this
              linarith
          _ = 18 * (M : ℝ) := by ring
      calc
        (∑ k ∈ Finset.range (2 * M - 1),
            (vtWeight M (k + 2) - vtWeight M (k + 1)) ^ 2 / vtWeight M (k + 1)) / vtZ M
          ≤ (18 * (M : ℝ)) / ((M : ℝ) ^ 3 / 3) :=
              div_le_div₀ (by positivity) hnum (by positivity) hZ_ge
        _ = 54 / (M : ℝ) ^ 2 := by field_simp [hM_pos.ne']; ring
    have hprior2 : ∑ k ∈ Finset.range (2 * M - 1),
        (vtPi M (k + 2)) ^ 2 / vtPi M (k + 1) ≤ 1 + 54 / (M : ℝ) ^ 2 := by
      have hid : ∀ k ∈ Finset.range (2 * M - 1),
          (vtPi M (k + 2)) ^ 2 / vtPi M (k + 1) =
            vtPi M (k + 1) + 2 * (vtPi M (k + 2) - vtPi M (k + 1)) +
              (vtPi M (k + 2) - vtPi M (k + 1)) ^ 2 / vtPi M (k + 1) := by
        intro k hk
        have hpm : 0 < vtPi M (k + 1) :=
          hpi_pos (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)
        field_simp [hpm.ne']; ring
      rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_range_sub (fun k => vtPi M (k + 1)) (2 * M - 1)]
      have hidx : (2 * M - 1) + 1 = 2 * M := by omega
      have hsum1 : ∑ k ∈ Finset.range (2 * M - 1), vtPi M (k + 1) = 1 := by
        rw [← Fin.sum_univ_eq_sum_range]; exact hpi_sum
      rw [hsum1, hidx, hpi_top, zero_add]
      linarith [hprior1, hpi1_pos]
    have hfrac_nn : 0 ≤ (t : ℝ) * α / (1 - (t : ℝ) * α) := div_nonneg (by positivity) h1mtα.le
    have hmul_p2 := mul_le_mul_of_nonneg_right hprior2 hfrac_nn
    linarith only [hsum_le, hprior1, hmul_p2]
  -- Step 5: Combine `hcs_ineq`, `hA_eq`, and `hJ_le`, dividing through by `h²`
  let Jbar : ℝ := vtPi M 1 / h ^ 2 + 54 / δ₀ ^ 2 +
    (1 + 54 / (M : ℝ) ^ 2) * (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α)))
  have hJbar_pos : 0 < Jbar := by
    dsimp only [Jbar]
    have h1 : 0 < 54 / δ₀ ^ 2 := by positivity
    have h2 : 0 ≤ vtPi M 1 / h ^ 2 := by positivity
    have h3 : 0 ≤ (1 + 54 / (M : ℝ) ^ 2) *
        (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α))) := by positivity
    linarith
  have hJ_le_h2 : J ≤ h ^ 2 * Jbar := by
    have hrw : h ^ 2 * Jbar = vtPi M 1 + 54 / (M : ℝ) ^ 2 +
        (1 + 54 / (M : ℝ) ^ 2) * ((t : ℝ) * α / (1 - (t : ℝ) * α)) := by
      dsimp only [Jbar, α, h]
      field_simp [hh_pos.ne', hδ0.ne', hM_pos.ne', h1m4.ne', h1mtα.ne']
    linarith [hJ_le]
  have hA_nn : 0 ≤ A_mse :=
    Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (hden_pos p.1 p.2).le
  have hprod : (h * (1 - vtPi M 1)) ^ 2 ≤ A_mse * (h ^ 2 * Jbar) :=
    le_trans hcs_ineq (mul_le_mul_of_nonneg_left hJ_le_h2 hA_nn)
  have hcancel_h2 : (1 - vtPi M 1) ^ 2 ≤ A_mse * Jbar := by
    have h1 : h ^ 2 * (1 - vtPi M 1) ^ 2 ≤ h ^ 2 * (A_mse * Jbar) := by
      linarith [mul_pow h (1 - vtPi M 1) 2]
    exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hh_pos)
  rw [hA_eq] at hcancel_h2
  have hden_pos' : 0 < (1 + vtPi M 1) * Jbar := mul_pos (by linarith) hJbar_pos
  rw [div_le_iff₀ hden_pos']
  linarith

/-- Deterministic `d`-dimensional discrete van Trees lower bound on `InLSClass d μ L D σ`
for any fixed grid size `M ≥ 2` satisfying `t * α < 1`. -/
theorem det_minimax_lower_bound_van_trees {d t M : ℕ} {μ L D σ δ₀ : ℝ}
    (_hd : 0 < d) (ht : 1 ≤ t) (hM : 2 ≤ M) (hL : 0 < L) (hμL : μ ≤ L) (hσ : 0 < σ)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2)
    (hδD : 4 * σ ^ 2 * (d : ℝ) / L * δ₀ ^ 2 ≤ D ^ 2)
    (htα : (t : ℝ) * (4 * (δ₀ / (M : ℝ)) ^ 2 / (1 - 4 * δ₀ ^ 2)) < 1) :
    let h := δ₀ / (M : ℝ)
    let α := 4 * h ^ 2 / (1 - 4 * δ₀ ^ 2)
    let u : ℕ → ℝ := fun m => ((m : ℝ) - (M : ℝ)) * h
    let piTilde : Fin (2 * M - 1) → ℝ :=
      fun k => (vtPi M (k.val + 1) + (if k.val = 0 then vtPi M 1 else 0)) / (1 + vtPi M 1)
    let c := (1 - vtPi M 1) ^ 2 /
      ((1 + vtPi M 1) *
        (vtPi M 1 / h ^ 2 + 54 / δ₀ ^ 2 +
          (1 + 54 / (M : ℝ) ^ 2) * (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α)))))
    ∃ (hu : ∀ s : Fin d → Fin (2 * M - 1), ∀ i : Fin d, |u ((s i).val + 1)| ≤ 1 / 2),
      (∀ s : Fin d → Fin (2 * M - 1),
        InLSClass d μ L D σ (bernoulliLSInstance d hL σ (hu s))) ∧
      (∀ s : Fin d → Fin (2 * M - 1), 0 ≤ ∏ r : Fin d, piTilde (s r)) ∧
      (∑ s : Fin d → Fin (2 * M - 1), ∏ r : Fin d, piTilde (s r) = 1) ∧
      ∀ A : FirstOrderAlgorithm d t,
        2 * σ ^ 2 * (d : ℝ) * c ≤
          ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
            detAlgoRisk A (bernoulliLSInstance d hL σ (hu s)) := by
  intro h α u piTilde c
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hZ_pos : 0 < vtZ M := vtZ_pos hM1
  have hh_pos : 0 < h := div_pos hδ0 hM_pos
  have hpi1_pos : 0 < vtPi M 1 := div_pos (vtWeight_pos le_rfl (by omega)) hZ_pos
  have hpi_sum : ∑ k : Fin (2 * M - 1), vtPi M (k.val + 1) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => vtPi M (k + 1))]
    unfold vtPi; rw [← sum_div_const]; exact div_self hZ_pos.ne'
  have hpiTilde_nn : ∀ k : Fin (2 * M - 1), 0 ≤ piTilde k := by
    intro k
    dsimp only [piTilde]
    refine div_nonneg (add_nonneg (div_nonneg (vtWeight_nonneg _ _) hZ_pos.le) ?_) (by linarith)
    split_ifs <;> linarith
  have hpiTilde_sum : ∑ k : Fin (2 * M - 1), piTilde k = 1 := by
    dsimp only [piTilde]
    rw [← sum_div_const, Finset.sum_add_distrib, hpi_sum]
    have hite : ∑ k : Fin (2 * M - 1), (if k.val = 0 then vtPi M 1 else (0 : ℝ)) = vtPi M 1 := by
      have hpt : ∀ k : Fin (2 * M - 1),
          (if k.val = 0 then vtPi M 1 else (0 : ℝ)) =
            if k = ⟨0, by omega⟩ then vtPi M 1 else 0 := by
        intro k
        by_cases hk0 : k.val = 0
        · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0; simp [hkeq]
        · have hkne : k ≠ ⟨0, by omega⟩ := fun hc => hk0 (congrArg Fin.val hc); simp [hk0, hkne]
      simp_rw [hpt]
      simp
    rw [hite]
    exact div_self (by linarith)
  have hu_le_δ0 : ∀ k : Fin (2 * M - 1), |u (k.val + 1)| ≤ δ₀ := by
    intro k
    dsimp only [u]
    rw [abs_mul, abs_of_pos hh_pos]
    have hdiff : |((k.val + 1 : ℕ) : ℝ) - (M : ℝ)| ≤ (M : ℝ) := by
      rw [abs_le]
      have hle : ((k.val + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
        have : k.val + 1 ≤ 2 * M := by omega
        exact_mod_cast this
      have hnn : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    calc |((k.val + 1 : ℕ) : ℝ) - (M : ℝ)| * h ≤ (M : ℝ) * (δ₀ / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiff hh_pos.le
      _ = δ₀ := mul_div_cancel₀ δ₀ hM_pos.ne'
  have hu_bound : ∀ s : Fin d → Fin (2 * M - 1), ∀ i : Fin d, |u ((s i).val + 1)| ≤ 1 / 2 :=
    fun s i => le_trans (hu_le_δ0 (s i)) hδ1.le
  have hw_bound : ∀ s : Fin d → Fin (2 * M - 1),
      normSq (fun i => (2 * σ / Real.sqrt L) * u ((s i).val + 1)) ≤ D ^ 2 := by
    intro s
    unfold normSq
    have hterm : ∀ i : Fin d,
        ((2 * σ / Real.sqrt L) * u ((s i).val + 1)) ^ 2 ≤ (4 * σ ^ 2 / L) * δ₀ ^ 2 := by
      intro i
      have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
      have husq : (u ((s i).val + 1)) ^ 2 ≤ δ₀ ^ 2 := by
        have habs := hu_le_δ0 (s i)
        nlinarith [abs_le.mp habs]
      have hrew : ((2 * σ / Real.sqrt L) * u ((s i).val + 1)) ^ 2 =
          (4 * σ ^ 2 / L) * (u ((s i).val + 1)) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, hsqL]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left husq (by positivity)
    calc
      ∑ i : Fin d, ((2 * σ / Real.sqrt L) * u ((s i).val + 1)) ^ 2
        ≤ ∑ _i : Fin d, ((4 * σ ^ 2 / L) * δ₀ ^ 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * σ ^ 2 * (d : ℝ) / L * δ₀ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ D ^ 2 := hδD
  have hW_nn : ∀ s : Fin d → Fin (2 * M - 1), 0 ≤ ∏ r : Fin d, piTilde (s r) :=
    fun s => Finset.prod_nonneg fun r _ => hpiTilde_nn (s r)
  have hW_sum : ∑ s : Fin d → Fin (2 * M - 1), ∏ r : Fin d, piTilde (s r) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) k => piTilde k)]
    exact Finset.prod_eq_one fun _ _ => hpiTilde_sum
  refine ⟨hu_bound,
    fun s => bernoulliLSInstance_inLSClass hL hμL le_rfl (hu_bound s) (hw_bound s),
    hW_nn, hW_sum, ?_⟩
  intro A
  have hu0 : ∀ _i : Fin d, |(0 : ℝ)| ≤ 1 / 2 := fun _ => by norm_num
  let wHat : (Fin t → Fin d → Bool) → Fin d → ℝ :=
    fun ξs => execOutput A (bernoulliLSInstance d hL σ hu0) ξs
  have hwHat_eq : ∀ (s : Fin d → Fin (2 * M - 1)) (ξs : Fin t → Fin d → Bool),
      execOutput A (bernoulliLSInstance d hL σ (hu_bound s)) ξs = wHat ξs := fun s ξs =>
    execOutput_bernoulli_indep hL σ (hu_bound s) hu0 A ξs
  let aHat : (Fin t → Fin d → Bool) → Fin d → ℝ :=
    fun ξs i => (Real.sqrt L / (2 * σ)) * wHat ξs i
  have hexcess_rw : ∀ (s : Fin d → Fin (2 * M - 1)) (ξs : Fin t → Fin d → Bool),
      (bernoulliLSInstance d hL σ (hu_bound s)).excess (wHat ξs) =
        2 * σ ^ 2 * ∑ i : Fin d, (aHat ξs i - u ((s i).val + 1)) ^ 2 := by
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
  let colProb : Fin (2 * M - 1) → (Fin t → Bool) → ℝ :=
    fun k x => ∏ j : Fin t, bernBitProb (u (k.val + 1)) (x j)
  have htraj_factor : ∀ (s : Fin d → Fin (2 * M - 1)) (ξs : Fin t → Fin d → Bool),
      trajProb (bernoulliLSInstance d hL σ (hu_bound s)) t ξs =
        ∏ r : Fin d, colProb (s r) (fun j => ξs j r) := by
    intro s ξs
    unfold trajProb bernoulliLSInstance bernVecProb colProb
    dsimp only
    exact Finset.prod_comm
  -- Coordinate-wise discrete van Trees lower bound
  have hcoord_lb : ∀ i : Fin d,
      c ≤ ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
        ∑ ξs : Fin t → Fin d → Bool,
          (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
            (aHat ξs i - u ((s i).val + 1)) ^ 2 := by
    intro i
    let eS := splitCoordEquiv (α := Fin (2 * M - 1)) i
    let eX : (Fin t → Fin d → Bool) ≃ (Fin t → Bool) × ({r : Fin d // r ≠ i} → Fin t → Bool) :=
      (Equiv.piComm (fun _ _ => Bool)).trans (splitCoordEquiv (α := Fin t → Bool) i)
    have hsum_split :
        ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
          ∑ ξs : Fin t → Fin d → Bool,
            (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
              (aHat ξs i - u ((s i).val + 1)) ^ 2 =
        ∑ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
          ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
            ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
             (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) *
            ∑ k : Fin (2 * M - 1), piTilde k *
              ∑ x_i : Fin t → Bool,
                colProb k x_i * (aHat (eX.symm (x_i, x')) i - u (k.val + 1)) ^ 2 := by
      have hlhs_eq :
          ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
            ∑ ξs : Fin t → Fin d → Bool,
              (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
                (aHat ξs i - u ((s i).val + 1)) ^ 2 =
          ∑ k : Fin (2 * M - 1), ∑ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
            ∑ x_i : Fin t → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
              (∏ r : Fin d, piTilde (eS.symm (k, s') r)) *
                ((∏ r : Fin d, colProb (eS.symm (k, s') r) (fun j => eX.symm (x_i, x') j r)) *
                  (aHat (eX.symm (x_i, x')) i - u ((eS.symm (k, s') i).val + 1)) ^ 2) := by
        simp_rw [Finset.mul_sum]
        rw [← Equiv.sum_comp eS.symm]
        simp_rw [← Equiv.sum_comp eX.symm]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      rw [hlhs_eq]
      calc
        ∑ k : Fin (2 * M - 1), ∑ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
            ∑ x_i : Fin t → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
              (∏ r : Fin d, piTilde (eS.symm (k, s') r)) *
                ((∏ r : Fin d, colProb (eS.symm (k, s') r) (fun j => eX.symm (x_i, x') j r)) *
                  (aHat (eX.symm (x_i, x')) i - u ((eS.symm (k, s') i).val + 1)) ^ 2)
          = ∑ k : Fin (2 * M - 1), ∑ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
              ∑ x_i : Fin t → Bool, ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
                 (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) *
                  (piTilde k *
                    (colProb k x_i * (aHat (eX.symm (x_i, x')) i - u (k.val + 1)) ^ 2)) :=
                    by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s' _ =>
              Finset.sum_congr rfl fun x_i _ => Finset.sum_congr rfl fun x' _ => ?_
            have hsi : eS.symm (k, s') i = k := by simp [eS, splitCoordEquiv]
            have hprod_pi : ∏ r : Fin d, piTilde (eS.symm (k, s') r) =
                piTilde k * ∏ r : {r : Fin d // r ≠ i}, piTilde (s' r) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hsi]
              congr 1
              refine Finset.prod_bij (fun (r : Fin d) hr =>
                  (⟨r, Finset.ne_of_mem_erase hr⟩ : {r : Fin d // r ≠ i})) ?_ ?_ ?_ ?_
              · intro r _; exact Finset.mem_univ _
              · intro r₁ _ r₂ _ h; exact congrArg Subtype.val h
              · intro r _; exact ⟨r.val, Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩, rfl⟩
              · intro r hr
                have hri : r ≠ i := Finset.ne_of_mem_erase hr
                simp [eS, splitCoordEquiv, hri]
            have hprod_col : ∏ r : Fin d, colProb (eS.symm (k, s') r)
                (fun j => eX.symm (x_i, x') j r) =
                colProb k x_i * ∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r) := by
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
                  have hsr : eS.symm (k, s') r = s' ⟨r, hri⟩ := by
                    simp [eS, splitCoordEquiv, hri]
                  have hxr : (fun j => eX.symm (x_i, x') j r) = x' ⟨r, hri⟩ := by
                    ext j; simp [eX, splitCoordEquiv, Function.swap, hri]
                  rw [hsr, hxr]
            rw [hsi, hprod_pi, hprod_col]
            ring
        _ = ∑ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
              ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
                 (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) *
                ∑ k : Fin (2 * M - 1), piTilde k *
                  ∑ x_i : Fin t → Bool,
                    colProb k x_i * (aHat (eX.symm (x_i, x')) i - u (k.val + 1)) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ => ?_
            have hstep1 :
                ∑ k : Fin (2 * M - 1), ∑ x_i : Fin t → Bool,
                    ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                      ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
                       (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) *
                        (piTilde k *
                          (colProb k x_i * (aHat (eX.symm (x_i, x')) i - u (k.val + 1)) ^ 2)) =
                ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                    ∑ k : Fin (2 * M - 1), ∑ x_i : Fin t → Bool,
                      ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
                       (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) *
                        (piTilde k *
                          (colProb k x_i * (aHat (eX.symm (x_i, x')) i - u (k.val + 1)) ^ 2)) := by
              calc
                ∑ k, ∑ x_i, ∑ x', _ = ∑ k, ∑ x', ∑ x_i, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ x', ∑ k, ∑ x_i, _ := Finset.sum_comm
            rw [hstep1]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsum_split]
    have hinner : ∀ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
        c ≤ ∑ k : Fin (2 * M - 1), piTilde k *
          ∑ x_i : Fin t → Bool,
            colProb k x_i * (aHat (eX.symm (x_i, x')) i - u (k.val + 1)) ^ 2 := fun x' =>
      discrete_van_trees_1d_bernoulli ht hM hδ0 hδ1 htα (fun x_i => aHat (eX.symm (x_i, x')) i)
    have hrest_nn : ∀ (s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1))
        (x' : {r : Fin d // r ≠ i} → Fin t → Bool),
        0 ≤ (∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
            (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r)) := fun s' x' =>
      mul_nonneg (Finset.prod_nonneg fun r _ => hpiTilde_nn (s' r))
        (Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun j _ =>
          bernBitProb_nonneg (hu_bound (fun _ => s' r) i) (x' r j))
    have hsum_x' : ∀ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
        ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
          ∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r) = 1 := by
      intro s'
      rw [← Fintype.prod_sum (fun r x => colProb (s' r) x)]
      refine Finset.prod_eq_one fun r _ => ?_
      dsimp only [colProb]
      rw [← Fintype.prod_sum (fun (_ : Fin t) b => bernBitProb (u ((s' r).val + 1)) b)]
      exact Finset.prod_eq_one fun _ _ => sum_bernBitProb _
    have hsum_s' : ∑ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
        ∏ r : {r : Fin d // r ≠ i}, piTilde (s' r) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : {r : Fin d // r ≠ i}) k => piTilde k)]
      exact Finset.prod_eq_one fun _ _ => hpiTilde_sum
    calc
      c = ∑ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
            ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
              ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
               (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) * c := by
            symm
            have h1 : ∀ s' : {r : Fin d // r ≠ i} → Fin (2 * M - 1),
                ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                  ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
                   (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) * c =
                (∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) * c := fun s' => by
              have hpull : ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                  ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) *
                   (∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r))) * c =
                  ((∏ r : {r : Fin d // r ≠ i}, piTilde (s' r)) * c) *
                    ∑ x' : {r : Fin d // r ≠ i} → Fin t → Bool,
                      ∏ r : {r : Fin d // r ≠ i}, colProb (s' r) (x' r) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => by ring
              rw [hpull, hsum_x' s', mul_one]
            simp_rw [h1, ← Finset.sum_mul, hsum_s', one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s' _ => Finset.sum_le_sum fun x' _ =>
            mul_le_mul_of_nonneg_left (hinner x') (hrest_nn s' x')
  -- Sum over all `i : Fin d`
  have hdet_rw : ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
        detAlgoRisk A (bernoulliLSInstance d hL σ (hu_bound s)) =
      (2 * σ ^ 2) * ∑ i : Fin d,
        ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
          ∑ ξs : Fin t → Fin d → Bool,
            (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
              (aHat ξs i - u ((s i).val + 1)) ^ 2 := by
    unfold detAlgoRisk
    change ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
        ∑ ξs : Fin t → Fin d → Bool,
          trajProb (bernoulliLSInstance d hL σ (hu_bound s)) t ξs *
            (bernoulliLSInstance d hL σ (hu_bound s)).excess
              (execOutput A (bernoulliLSInstance d hL σ (hu_bound s)) ξs) = _
    simp_rw [hwHat_eq, hexcess_rw, htraj_factor]
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξs _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdet_rw]
  calc
    2 * σ ^ 2 * (d : ℝ) * c
      = (2 * σ ^ 2) * ∑ _i : Fin d, c := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (2 * σ ^ 2) * ∑ i : Fin d,
          ∑ s : Fin d → Fin (2 * M - 1), (∏ r : Fin d, piTilde (s r)) *
            ∑ ξs : Fin t → Fin d → Bool,
              (∏ r : Fin d, colProb (s r) (fun j => ξs j r)) *
                (aHat ξs i - u ((s i).val + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcoord_lb i) (by positivity)

/-- Lift the finite-grid discrete van Trees lower bound to `minimaxRate` over all randomized
adaptive `t`-query algorithms. -/
lemma minimaxRate_ge_van_trees_M {d t M : ℕ} {μ L D σ δ₀ : ℝ}
    (hd : 0 < d) (ht : 1 ≤ t) (hM : 2 ≤ M) (hL : 0 < L) (hμL : μ ≤ L) (hσ : 0 < σ)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2)
    (hδD : 4 * σ ^ 2 * (d : ℝ) / L * δ₀ ^ 2 ≤ D ^ 2)
    (htα : (t : ℝ) * (4 * (δ₀ / (M : ℝ)) ^ 2 / (1 - 4 * δ₀ ^ 2)) < 1) :
    let h := δ₀ / (M : ℝ)
    let α := 4 * h ^ 2 / (1 - 4 * δ₀ ^ 2)
    let c := (1 - vtPi M 1) ^ 2 /
      ((1 + vtPi M 1) *
        (vtPi M 1 / h ^ 2 + 54 / δ₀ ^ 2 +
          (1 + 54 / (M : ℝ) ^ 2) * (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α)))))
    ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) * c) ≤ minimaxRate d (InLSClass d μ L D σ) t := by
  intro h α c
  let piTilde : Fin (2 * M - 1) → ℝ :=
    fun k => (vtPi M (k.val + 1) + (if k.val = 0 then vtPi M 1 else 0)) / (1 + vtPi M 1)
  obtain ⟨hu, hP_in, hW_nn, hW_sum, hdet⟩ :=
    det_minimax_lower_bound_van_trees hd ht hM hL hμL hσ hδ0 hδ1 hδD htα
  refine le_iInf fun A => ?_
  let W : (Fin d → Fin (2 * M - 1)) → ℝ := fun s => ∏ r : Fin d, piTilde (s r)
  have hW_enn_sum : ∑ s : Fin d → Fin (2 * M - 1), ENNReal.ofReal (W s) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hW_nn s), hW_sum, ENNReal.ofReal_one]
  have hsup_ge_avg :
      ∑ s : Fin d → Fin (2 * M - 1),
        ENNReal.ofReal (W s) * randAlgoRisk A (bernoulliLSInstance d hL σ (hu s)) ≤
      ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
    calc
      ∑ s : Fin d → Fin (2 * M - 1),
          ENNReal.ofReal (W s) * randAlgoRisk A (bernoulliLSInstance d hL σ (hu s))
        ≤ ∑ s : Fin d → Fin (2 * M - 1),
            ENNReal.ofReal (W s) *
              ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_right ?_ (ENNReal.ofReal (W s))
          exact le_iSup₂_of_le (bernoulliLSInstance d hL σ (hu s)) (hP_in s) le_rfl
      _ = (∑ s : Fin d → Fin (2 * M - 1), ENNReal.ofReal (W s)) *
            ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
          rw [Finset.sum_mul]
      _ = ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
          rw [hW_enn_sum, one_mul]
  refine le_trans ?_ hsup_ge_avg
  unfold randAlgoRisk
  simp_rw [← ENNReal.tsum_mul_left]
  have htsum_fin : ∀ (S : Finset (Fin d → Fin (2 * M - 1)))
      (F : (Fin d → Fin (2 * M - 1)) → A.Seed → ENNReal),
      ∑ s ∈ S, ∑' ω : A.Seed, F s ω = ∑' ω : A.Seed, ∑ s ∈ S, F s ω := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp only [Finset.sum_cons, ih, tsum_add]
  rw [htsum_fin Finset.univ]
  have hterm : ∀ ω : A.Seed,
      A.weight ω * ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) * c) ≤
        ∑ s : Fin d → Fin (2 * M - 1),
          ENNReal.ofReal (W s) * (A.weight ω * ENNReal.ofReal
            (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) := by
    intro ω
    have hrw : ∑ s : Fin d → Fin (2 * M - 1),
        ENNReal.ofReal (W s) * (A.weight ω * ENNReal.ofReal
          (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) =
        A.weight ω * ENNReal.ofReal (∑ s : Fin d → Fin (2 * M - 1),
          W s * detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s))) := by
      have hcomm : ∀ s : Fin d → Fin (2 * M - 1),
          ENNReal.ofReal (W s) * (A.weight ω * ENNReal.ofReal
            (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) =
          A.weight ω * ENNReal.ofReal
            (W s * detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s))) := fun s => by
        rw [ENNReal.ofReal_mul (hW_nn s)]; ring
      simp_rw [hcomm, ← Finset.mul_sum]
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (hW_nn s) (detAlgoRisk_nonneg _ _))]
    rw [hrw]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hdet (A.algo ω))) (A.weight ω)
  calc
    ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) * c)
      = (∑' ω : A.Seed, A.weight ω) * ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) * c) := by
          rw [A.weight_sum, one_mul]
    _ = ∑' ω : A.Seed, A.weight ω * ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) * c) := by
          rw [ENNReal.tsum_mul_right]
    _ ≤ _ := tsum_le_tsum hterm

/-- **Sharp Fisher-Information Minimax Lower Bound (Discrete van Trees limit `M → ∞`):**
for all `d ≥ 1`, `t ≥ 1`, `L > 0`, `μ ≤ L`, `σ > 0`, and `0 < δ₀ < 1/2` with
`(4 σ² d / L) δ₀² ≤ D²`,
`R_t*(μ) ≥ 2 σ² d / (4 t / (1 - 4 δ₀²) + 54 / δ₀²)`,
matching the Polyak--Ruppert leading constant `σ² d / (2 t)` up to `1 - 4 δ₀²`. -/
theorem minimaxRate_ge_van_trees {d t : ℕ} {μ L D σ δ₀ : ℝ}
    (hd : 0 < d) (ht : 1 ≤ t) (hL : 0 < L) (hμL : μ ≤ L) (hD : 0 < D) (hσ : 0 < σ)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2)
    (hδD : 4 * σ ^ 2 * (d : ℝ) / L * δ₀ ^ 2 ≤ D ^ 2) :
    ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) / (4 * (t : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2)) ≤
      minimaxRate d (InLSClass d μ L D σ) t := by
  by_contra hlt
  push Not at hlt
  have hR_ne_top : minimaxRate d (InLSClass d μ L D σ) t ≠ ⊤ := ne_top_of_lt hlt
  have hR_pos_enn : 0 < minimaxRate d (InLSClass d μ L D σ) t :=
    minimaxRate_pos hd ht hL hμL hD hσ
  have hR_pos : 0 < (minimaxRate d (InLSClass d μ L D σ) t).toReal :=
    ENNReal.toReal_pos hR_pos_enn.ne' hR_ne_top
  let A : ℝ := 4 * (t : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2
  have h1m4 : 0 < 1 - 4 * δ₀ ^ 2 := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hR_lt : (minimaxRate d (InLSClass d μ L D σ) t).toReal < 2 * σ ^ 2 * (d : ℝ) / A := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  let R : ℝ := (minimaxRate d (InLSClass d μ L D σ) t).toReal
  have hA_lt_B : A < 2 * σ ^ 2 * (d : ℝ) / R := by
    rw [lt_div_iff₀ hR_pos]
    have h1 := (lt_div_iff₀ hA_pos).mp hR_lt
    linarith
  let eps : ℝ := 2 * σ ^ 2 * (d : ℝ) / R - A
  have heps_pos : 0 < eps := by dsimp only [eps]; linarith
  let C1 : ℝ := 4 * (t : ℝ) * δ₀ ^ 2 / (1 - 4 * δ₀ ^ 2)
  have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
  let K1 : ℝ := 3 / δ₀ ^ 2 + (4 * (t : ℝ) / (1 - 4 * δ₀ ^ 2)) * (108 + 2 * C1)
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max (3 : ℝ) (2 * C1)) ((18 * A + 19 * K1) / eps))
  have hM_ge3_real : (3 : ℝ) < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM_gt
  have hM_ge3 : 3 ≤ M := by
    have : (3 : ℕ) < M := by exact_mod_cast hM_ge3_real
    omega
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_gt_2C1 : 2 * C1 < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM_gt
  have hM_gt_eps : (18 * A + 19 * K1) / eps < (M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hM_gt
  let h := δ₀ / (M : ℝ)
  let α := 4 * h ^ 2 / (1 - 4 * δ₀ ^ 2)
  have htα_eq : (t : ℝ) * α = C1 / (M : ℝ) ^ 2 := by
    dsimp only [α, h, C1]; field_simp [hM_pos.ne', h1m4.ne']
  have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
      _ ≤ (M : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
      _ = (M : ℝ) ^ 2 := (sq _).symm
  have htα_le_half : (t : ℝ) * α ≤ 1 / 2 := by
    rw [htα_eq, div_le_iff₀ (sq_pos_of_pos hM_pos)]
    linarith
  have htα_lt1 : (t : ℝ) * α < 1 := by linarith
  have hlb := minimaxRate_ge_van_trees_M (μ := μ) (L := L) (D := D) (σ := σ)
    hd ht hM2 hL hμL hσ hδ0 hδ1 hδD htα_lt1
  have hZ_ge : (M : ℝ) ^ 3 / 3 ≤ vtZ M := vtZ_ge hM1
  have hpi1_pos : 0 < vtPi M 1 := div_pos (vtWeight_pos le_rfl (by omega)) (vtZ_pos hM1)
  have hpi1_le : vtPi M 1 ≤ 3 / (M : ℝ) ^ 3 := by
    have hw1 : vtWeight M 1 = 1 := by simp [vtWeight, hM1]
    dsimp only [vtPi]; rw [hw1]
    calc
      1 / vtZ M ≤ 1 / ((M : ℝ) ^ 3 / 3) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hZ_ge
      _ = 3 / (M : ℝ) ^ 3 := by field_simp [hM_pos.ne']
  have h3M3_le : 3 / (M : ℝ) ^ 3 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hM3 : (27 : ℝ) ≤ (M : ℝ) ^ 3 := by
      calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
        _ ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hM_ge3_real.le 3
    linarith
  -- Bound `(1 + π(1)) / (1 - π(1))² ≤ 1 + 18 / M`
  have hpref : (1 + vtPi M 1) / (1 - vtPi M 1) ^ 2 ≤ 1 + 18 / (M : ℝ) := by
    have h1mpi_ge : 8 / 9 ≤ 1 - vtPi M 1 := by linarith
    have hsq_ge : 1 / 2 ≤ (1 - vtPi M 1) ^ 2 := by
      calc (1 / 2 : ℝ) ≤ (8 / 9 : ℝ) ^ 2 := by norm_num
        _ ≤ (1 - vtPi M 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1mpi_ge 2
    have hsq_pos : 0 < (1 - vtPi M 1) ^ 2 := by linarith
    have hdiff_le : (1 + vtPi M 1) / (1 - vtPi M 1) ^ 2 - 1 ≤ 6 * vtPi M 1 := by
      have hid : (1 + vtPi M 1) / (1 - vtPi M 1) ^ 2 - 1 =
          (3 * vtPi M 1 - (vtPi M 1) ^ 2) / (1 - vtPi M 1) ^ 2 := by
        field_simp [hsq_pos.ne']; ring
      rw [hid, div_le_iff₀ hsq_pos]
      calc
        3 * vtPi M 1 - (vtPi M 1) ^ 2 ≤ 3 * vtPi M 1 := by linarith [sq_nonneg (vtPi M 1)]
        _ = 6 * vtPi M 1 * (1 / 2) := by ring
        _ ≤ 6 * vtPi M 1 * (1 - vtPi M 1) ^ 2 := mul_le_mul_of_nonneg_left hsq_ge (by linarith)
    have h6pi : 6 * vtPi M 1 ≤ 18 / (M : ℝ) := by
      have h1 : 6 * vtPi M 1 ≤ 18 / (M : ℝ) ^ 3 := by
        calc 6 * vtPi M 1 ≤ 6 * (3 / (M : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hpi1_le (by norm_num)
          _ = 18 / (M : ℝ) ^ 3 := by ring
      have hM_le_M3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := by
        calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
          _ ≤ (M : ℝ) * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
          _ = (M : ℝ) ^ 3 := by ring
      have h2 : 18 / (M : ℝ) ^ 3 ≤ 18 / (M : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hM_pos hM_le_M3
      linarith
    linarith
  -- Bound `Jbar ≤ A + K1 / M`
  let Jbar : ℝ := vtPi M 1 / h ^ 2 + 54 / δ₀ ^ 2 +
    (1 + 54 / (M : ℝ) ^ 2) * (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α)))
  have hJbar_pos : 0 < Jbar := by
    dsimp only [Jbar]
    have h1 : 0 < 54 / δ₀ ^ 2 := by positivity
    have h2 : 0 ≤ vtPi M 1 / h ^ 2 := by positivity
    have h3 : 0 ≤ (1 + 54 / (M : ℝ) ^ 2) *
        (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α))) := by
      have : 0 < 1 - (t : ℝ) * α := by linarith
      positivity
    linarith
  have hJbar_le : Jbar ≤ A + K1 / (M : ℝ) := by
    have hterm1 : vtPi M 1 / h ^ 2 ≤ 3 / (δ₀ ^ 2 * (M : ℝ)) := by
      calc
        vtPi M 1 / h ^ 2 ≤ (3 / (M : ℝ) ^ 3) / (δ₀ / (M : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hpi1_le (by positivity)
        _ = 3 / (δ₀ ^ 2 * (M : ℝ)) := by field_simp [hM_pos.ne', hδ0.ne']
    have hinv_le : 1 / (1 - (t : ℝ) * α) ≤ 1 + 2 * C1 / (M : ℝ) ^ 2 := by
      have h1m_pos : 0 < 1 - (t : ℝ) * α := by linarith
      rw [div_le_iff₀ h1m_pos, htα_eq]
      have hC1M2 : 0 ≤ C1 / (M : ℝ) ^ 2 := by positivity
      have hC1M2_le : C1 / (M : ℝ) ^ 2 ≤ 1 / 2 := by linarith [htα_eq]
      have hprod_nn : 0 ≤ (C1 / (M : ℝ) ^ 2) * (1 - 2 * (C1 / (M : ℝ) ^ 2)) :=
        mul_nonneg hC1M2 (by linarith)
      have hid : (1 + 2 * C1 / (M : ℝ) ^ 2) * (1 - C1 / (M : ℝ) ^ 2) =
          1 + (C1 / (M : ℝ) ^ 2) * (1 - 2 * (C1 / (M : ℝ) ^ 2)) := by ring
      linarith
    have hprod_le : (1 + 54 / (M : ℝ) ^ 2) * (1 / (1 - (t : ℝ) * α)) ≤
        1 + (108 + 2 * C1) / (M : ℝ) := by
      have h1 : (1 + 54 / (M : ℝ) ^ 2) * (1 / (1 - (t : ℝ) * α)) ≤
          (1 + 54 / (M : ℝ) ^ 2) * (1 + 2 * C1 / (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      have h2C1_le1 : 2 * C1 / (M : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hM_pos)]; linarith
      have hcross : (54 / (M : ℝ) ^ 2) * (2 * C1 / (M : ℝ) ^ 2) ≤ 54 / (M : ℝ) ^ 2 := by
        calc (54 / (M : ℝ) ^ 2) * (2 * C1 / (M : ℝ) ^ 2)
          ≤ (54 / (M : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left h2C1_le1 (by positivity)
          _ = 54 / (M : ℝ) ^ 2 := mul_one _
      have hM2 : (108 + 2 * C1) / (M : ℝ) ^ 2 ≤ (108 + 2 * C1) / (M : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hM_pos hM_le_M2
      have hexp1 : (1 + 54 / (M : ℝ) ^ 2) * (1 + 2 * C1 / (M : ℝ) ^ 2) =
          1 + 54 / (M : ℝ) ^ 2 + 2 * C1 / (M : ℝ) ^ 2 +
            (54 / (M : ℝ) ^ 2) * (2 * C1 / (M : ℝ) ^ 2) := by ring
      have hexp2 : 1 + (108 + 2 * C1) / (M : ℝ) ^ 2 =
          1 + 54 / (M : ℝ) ^ 2 + 2 * C1 / (M : ℝ) ^ 2 + 54 / (M : ℝ) ^ 2 := by ring
      linarith
    have hterm3 : (1 + 54 / (M : ℝ) ^ 2) *
        (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α))) ≤
        4 * (t : ℝ) / (1 - 4 * δ₀ ^ 2) * (1 + (108 + 2 * C1) / (M : ℝ)) := by
      have h1mtα_ne : 1 - (t : ℝ) * α ≠ 0 := by linarith only [htα_lt1]
      have hrw : (1 + 54 / (M : ℝ) ^ 2) *
          (4 * (t : ℝ) / ((1 - 4 * δ₀ ^ 2) * (1 - (t : ℝ) * α))) =
          (4 * (t : ℝ) / (1 - 4 * δ₀ ^ 2)) *
            ((1 + 54 / (M : ℝ) ^ 2) * (1 / (1 - (t : ℝ) * α))) := by
        field_simp [h1m4.ne', h1mtα_ne]
      rw [hrw]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hrw_AK : A + K1 / (M : ℝ) =
        3 / (δ₀ ^ 2 * (M : ℝ)) + 54 / δ₀ ^ 2 +
          4 * (t : ℝ) / (1 - 4 * δ₀ ^ 2) * (1 + (108 + 2 * C1) / (M : ℝ)) := by
      dsimp only [A, K1]; field_simp [hM_pos.ne', hδ0.ne', h1m4.ne']; ring
    dsimp only [Jbar]
    linarith only [hterm1, hterm3, hrw_AK]
  -- Multiply `(1 + π(1))/(1 - π(1))² * Jbar < 2 σ² d / R`
  have hprod_lt : ((1 + vtPi M 1) / (1 - vtPi M 1) ^ 2) * Jbar < 2 * σ ^ 2 * (d : ℝ) / R := by
    have h1 : ((1 + vtPi M 1) / (1 - vtPi M 1) ^ 2) * Jbar ≤
        (1 + 18 / (M : ℝ)) * (A + K1 / (M : ℝ)) :=
      mul_le_mul hpref hJbar_le hJbar_pos.le (by positivity)
    have h2 : (1 + 18 / (M : ℝ)) * (A + K1 / (M : ℝ)) ≤
        A + (18 * A + 19 * K1) / (M : ℝ) := by
      have hcross : (18 / (M : ℝ)) * (K1 / (M : ℝ)) ≤ 18 * K1 / (M : ℝ) := by
        have hrw : (18 / (M : ℝ)) * (K1 / (M : ℝ)) = 18 * K1 / (M : ℝ) ^ 2 := by ring
        rw [hrw]
        exact div_le_div_of_nonneg_left (by positivity) hM_pos hM_le_M2
      have hexp : (1 + 18 / (M : ℝ)) * (A + K1 / (M : ℝ)) =
          A + 18 * A / (M : ℝ) + K1 / (M : ℝ) + (18 / (M : ℝ)) * (K1 / (M : ℝ)) := by ring
      have hrw2 : A + (18 * A + 19 * K1) / (M : ℝ) =
          A + 18 * A / (M : ℝ) + K1 / (M : ℝ) + 18 * K1 / (M : ℝ) := by ring
      linarith only [hcross, hexp, hrw2]
    have h3 : (18 * A + 19 * K1) / (M : ℝ) < eps := by
      rw [div_lt_iff₀ hM_pos]
      have htmp := (div_lt_iff₀ heps_pos).mp hM_gt_eps
      linarith only [htmp]
    dsimp only [eps] at h3
    linarith only [h1, h2, h3]
  -- Deduce `R < 2 σ² d * c`, contradicting `hlb`
  let c : ℝ := (1 - vtPi M 1) ^ 2 / ((1 + vtPi M 1) * Jbar)
  have h1mpi : 0 < 1 - vtPi M 1 := by linarith only [hpi1_le, h3M3_le]
  have h1ppi : 0 < 1 + vtPi M 1 := by linarith only [hpi1_pos]
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos h1mpi) (mul_pos h1ppi hJbar_pos)
  have hR_lt_c : R < 2 * σ ^ 2 * (d : ℝ) * c := by
    have hinv_eq : c = 1 / (((1 + vtPi M 1) / (1 - vtPi M 1) ^ 2) * Jbar) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, one_div_div]
    have hden_pos : 0 < ((1 + vtPi M 1) / (1 - vtPi M 1) ^ 2) * Jbar :=
      mul_pos (div_pos h1ppi (sq_pos_of_pos h1mpi)) hJbar_pos
    rw [hinv_eq, mul_one_div, lt_div_iff₀ hden_pos]
    have htmp := (lt_div_iff₀ hR_pos).mp hprod_lt
    rw [mul_comm] at htmp
    exact htmp
  have hle_real : 2 * σ ^ 2 * (d : ℝ) * c ≤ R := by
    have h1 := ENNReal.toReal_mono hR_ne_top hlb
    have h2 : 0 ≤ 2 * σ ^ 2 * (d : ℝ) * c := mul_nonneg (by positivity) hc_pos.le
    change (ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) * c)).toReal ≤ R at h1
    rwa [ENNReal.toReal_ofReal h2] at h1
  linarith only [hR_lt_c, hle_real]


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
